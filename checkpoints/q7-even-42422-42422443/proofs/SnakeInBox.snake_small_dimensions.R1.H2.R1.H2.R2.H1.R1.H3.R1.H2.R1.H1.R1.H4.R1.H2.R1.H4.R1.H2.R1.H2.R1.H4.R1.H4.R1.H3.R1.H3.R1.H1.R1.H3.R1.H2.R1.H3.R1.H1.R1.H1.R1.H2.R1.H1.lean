import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s19200 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1022407285701640218) (lf 155659) (lf 155659)) (node (lf 1482931) (lf 103364428546074) (lf 1482931) (lf 1482931)) (lf 9003074085041039229092) (lf 3178833)) (node (node (lf 5436088337) (lf 1044959920468590648) (lf 5436088337) (lf 5436088337)) (node (lf 2089151) (lf 1153029268558086192) (lf 2089151) (lf 2089151)) (lf 7315693613) (lf 1409068)) (node (node (lf 3959644179) (lf 6125039685380314759180) (lf 3959644179) (lf 3959644179)) (node (lf 14698520779) (lf 1044956074325377112) (lf 14698520779) (lf 14698520779)) (lf 2056419) (lf 125356405981236)) (node (node (lf 3288670247) (lf 7969669061156398088212) (lf 3288670247) (lf 3288670247)) (lf 119311441748167) (lf 17249067249) (lf 9372026978707803340900))) (node (node (node (lf 1253521) (lf 124807187529760) (lf 1253521) (lf 1253521)) (node (lf 103915996881045) (lf 990893083829141536) (lf 103915996881045) (lf 103915996881045)) (lf 1908841) (lf 3490139)) (node (node (lf 12013707411) (lf 1022435875822960708) (lf 12013707411) (lf 12013707411)) (node (lf 6778626117) (lf 120958627741752) (lf 6778626117) (lf 6778626117)) (lf 8523751535) (lf 139650057355316)) (node (node (lf 12819112091) (lf 120958896668684) (lf 12819112091) (lf 12819112091)) (lf 121509793800333) (lf 8523800679) (lf 7896134317226884448332)) (node (node (lf 12416589993) (lf 1153022669609173012) (lf 12416589993) (lf 12416589993)) (lf 14564384921) (lf 3162383) (lf 1022425976460066828))) (node (node (node (lf 13624270987) (lf 1022435873675477028) (lf 13624270987) (lf 13624270987)) (node (lf 1107989973884518550) (lf 1153029267484344352) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1080992018976014504) (lf 3285391)) (node (node (lf 47830433718291) (lf 15234482256) (lf 47830433718291) (lf 47830433718291)) (node (lf 127008023060679) (lf 17181409374) (lf 127008023060679) (lf 127008023060679)) (lf 62129454063665) (lf 117661569302606)) (node (node (lf 1319057) (lf 140752253452300) (lf 1319057) (lf 1319057)) (lf 131405532684431) (lf 2056379) (lf 8486466157483194499150)) (node (node (lf 11068532859376786292772) (lf 140747421237268) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 16980353243) (lf 3162407) (lf 138003474399246))) (node (node (node (lf 148435143614474) (lf 1022418282294476848) (lf 148435143614474) (lf 148435143614474)) (node (lf 9224227824150620029082) (lf 140750106165284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1958115) (lf 3473789)) (node (node (lf 5972893719) (lf 5903597691702104670220) (lf 5972893719) (lf 5972893719)) (node (lf 5973352521) (lf 140752253911108) (lf 5973352521) (lf 5973352521)) (lf 958515) (lf 138553095848026)) (node (node (lf 99517413531813) (lf 990893082621181966) (lf 99517413531813) (lf 99517413531813)) (lf 745555) (lf 9445872513900345131228) (lf 9298140915524447191126)) (node (node (lf 8707709976289488486540) (lf 120956346040342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 140752254075040) (lf 3522875) (lf 140754333892628)))) (node (node (node (node (lf 1161964990027153418) (lf 1022425977399590938) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1532083) (lf 140747823775770) (lf 1532083) (lf 1532083)) (lf 57731273252903) (lf 3293521)) (node (node (lf 11879456911) (lf 15235252304) (lf 11879456911) (lf 11879456911)) (node (lf 3825606689) (lf 990910677089189936) (lf 3825606689) (lf 3825606689)) (lf 16175177957) (lf 113261241024556)) (node (node (lf 12550627467) (lf 990879888347234316) (lf 12550627467) (lf 12550627467)) (lf 13893197963) (lf 1728691) (lf 112162668904506)) (node (node (lf 3825541157) (lf 1153006176934510612) (lf 3825541157) (lf 3825541157)) (lf 135804250415255) (lf 3227907) (lf 138553901154406))) (node (node (node (lf 1646745) (lf 1022435873407041568) (lf 1646745) (lf 1646745)) (node (lf 9002839869819446395028) (lf 103364831084576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62129454227497) (lf 3342687)) (node (node (lf 14161240211) (lf 138001863393348) (lf 14161240211) (lf 14161240211)) (node (lf 112163609419970) (lf 140750240579646) (lf 112163609419970) (lf 112163609419970)) (lf 8523735119) (lf 119859250413626)) (node (node (lf 10403111055) (lf 1153025967607234572) (lf 10403111055) (lf 10403111055)) (lf 990904631520952460) (lf 17114783959) (lf 8486484170782192386124)) (node (node (lf 3959791659) (lf 120958896734228) (lf 3959791659) (lf 3959791659)) (lf 12765696389844703002650) (lf 3424531) (lf 124803965763596))) (node (node (node (lf 1155085) (lf 140752723410980) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 120957017128992) (lf 12416622745) (lf 12416622745)) (lf 892971) (lf 3359091)) (node (node (lf 152837887811602) (lf 124809335472216) (lf 152837887811602) (lf 152837887811602)) (node (lf 127008023109831) (lf 104459913527358) (lf 127008023109831) (lf 127008023109831)) (lf 141303419363561) (lf 1687630)) (node (node (lf 11476967587) (lf 990873291411587086) (lf 11476967587) (lf 11476967587)) (lf 130855776895118) (lf 208915598884980) (lf 8855419053356566134862)) (node (node (lf 97318390292621) (lf 6789122477532624715798) (lf 97318390292621) (lf 97318390292621)) (lf 52232909938767) (lf 3375405) (lf 1022408384810631188))) (node (node (node (lf 13892722831) (lf 124806381568048) (lf 13892722831) (lf 13892722831)) (node (lf 103916399665325) (lf 990893084231794726) (lf 103916399665325) (lf 103916399665325)) (lf 1859787) (lf 3383707)) (node (node (lf 3825475609) (lf 1152999579327774732) (lf 3825475609) (lf 3825475609)) (node (lf 14564270279) (lf 140750776565830) (lf 14564270279) (lf 14564270279)) (lf 811091) (lf 1884262)) (node (node (lf 1026915284316102818) (lf 1153025967741452302) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14430134419) (lf 9335178535360133824700) (lf 138552827412566)) (node (node (lf 7583703081) (lf 846764701210902554) (lf 7583703081) (lf 7583703081)) (lf 827491) (lf 3522881) (lf 1022424877619511318)))) (node (node (node (node (lf 1335443) (lf 124804905287706) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 140747823890458) (lf 12550824083) (lf 12550824083)) (lf 131407277777095) (lf 3473749)) (node (node (lf 792721505079378060) (lf 15235514556) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4765294659) (lf 140749300285488) (lf 4765294659) (lf 4765294659)) (lf 16980484325) (lf 8855464070661142249516)) (node (node (lf 2214813717) (lf 990888684440387596) (lf 2214813717) (lf 2214813717)) (lf 1679437) (lf 1024117) (lf 117660227125306)) (node (node (lf 7046897705) (lf 990879888884105236) (lf 7046897705) (lf 7046897705)) (lf 972895731106496662) (lf 3383707) (lf 139654889193596))) (node (node (node (lf 1006739467) (lf 1044959918857977888) (lf 1006739467) (lf 1006739467)) (node (lf 12819308695) (lf 1044938478381236256) (lf 12819308695) (lf 12819308695)) (lf 128108608659625) (lf 3408231)) (node (node (lf 434197) (lf 124807857963078) (lf 434197) (lf 434197)) (node (lf 125358017413317) (lf 140750777450566) (lf 125358017413317) (lf 125358017413317)) (lf 17114718439) (lf 138550948364346)) (node (node (lf 855771900466610318) (lf 891789697402585100) (lf 855771900466610318) (lf 855771900466610318)) (lf 1695823) (lf 2023639) (lf 125358016593996)) (node (node (lf 12550774955) (lf 1153025968144105492) (lf 12550774955) (lf 12550774955)) (lf 121510733439131) (lf 3293463) (lf 1022398488803180558))) (node (node (node (lf 112709673787531) (lf 124807187578918) (lf 112709673787531) (lf 112709673787531)) (node (lf 11585104751532957909034) (lf 1044956070567280672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 811051) (lf 3252619)) (node (node (lf 1237139) (lf 140752723837016) (lf 1237139) (lf 1237139)) (node (lf 1035945575865442498) (lf 140750239809598) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1153054011731837160) (lf 126458199326806)) (node (node (lf 1351717) (lf 990876589946519566) (lf 1351717) (lf 1351717)) (lf 12396716465226540220488) (lf 141304224719069) (lf 125358150811726)) (node (node (lf 130304007577765) (lf 1153011674626949142) (lf 130304007577765) (lf 130304007577765)) (lf 1576312102422495310) (lf 3309873) (lf 1022425976996937748))) (node (node (node (lf 1140973581) (lf 138003474677808) (lf 1140973581) (lf 1140973581)) (node (lf 103916332548268) (lf 8560118009296671146032) (lf 103916332548268) (lf 103916332548268)) (lf 1663147) (lf 3506559)) (node (node (lf 12416393367) (lf 1153002877862707212) (lf 12416393367) (lf 12416393367)) (node (lf 15638143177) (lf 120960775290960) (lf 15638143177) (lf 15638143177)) (lf 2023669) (lf 139654083887216)) (node (node (lf 161630893957154) (lf 120955809169422) (lf 161630893957154) (lf 161630893957154)) (lf 5973254165) (lf 14093884496544902529086) (lf 9371972930014716657754)) (node (node (lf 132503030833297) (lf 846773497304055834) (lf 132503030833297) (lf 132503030833297)) (lf 1859779) (lf 3227975) (lf 137998776270870)))) (node (node (node (node (lf 204817) (lf 1022407286104293408) (lf 204817) (lf 204817)) (node (lf 103916265447589) (lf 846773497706709024) (lf 103916265447589) (lf 103916265447589)) (lf 131407143297191) (lf 3359067)) (node (node (lf 1812127763) (lf 17181925564) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 990896383974686776) (lf 13624729795) (lf 13624729795)) (lf 16980484269) (lf 139649520484396)) (node (node (lf 156132798840852) (lf 1153022669072302092) (lf 156132798840852) (lf 156132798840852)) (lf 12249124497688531386380) (lf 16980549861) (lf 126456320278586)) (node (node (lf 15637749927) (lf 990888684977258516) (lf 15637749927) (lf 15637749927)) (lf 1108003719927611542) (lf 3260681) (lf 1022408384273760268))) (node (node (node (lf 11476770955) (lf 1022413883442593828) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974287270054) (lf 882793493264105504) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1080992019110461640) (lf 3342697)) (node (node (lf 98966248267922) (lf 140752723689542) (lf 98966248267922) (lf 98966248267922)) (node (lf 12027664488512367419458) (lf 140751985410136) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1974385) (lf 119860458373196)) (node (node (lf 104464343285902) (lf 120955674951692) (lf 104464343285902) (lf 104464343285902)) (lf 52232104501263) (lf 1007675) (lf 9372026965513663807564)) (node (node (lf 837764100167843978) (lf 140747421122580) (lf 837764100167843978) (lf 837764100167843978)) (lf 1126020867820175514) (lf 3178789) (lf 1022413881966198798))) (node (node (node (lf 112159850864778) (lf 1130522264866586662) (lf 112159850864778) (lf 112159850864778)) (node (lf 105016045559963) (lf 1153012775078117412) (lf 105016045559963) (lf 105016045559963)) (lf 1941731) (lf 3375485)) (node (node (lf 1253401) (lf 17181925596) (lf 1253401) (lf 1253401)) (node (lf 7047028807) (lf 140750642348100) (lf 7047028807) (lf 7047028807)) (lf 1153054011597586608) (lf 139652339056726)) (node (node (lf 10773348927599370633253) (lf 1153009475066789902) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 12396716465226540187664) (lf 141304224522429) (lf 138552290541646)) (node (node (lf 103915460010125) (lf 1153022669743390742) (lf 103915460010125) (lf 103915460010125)) (lf 17248788641) (lf 3391803) (lf 138003474448404))) (node (node (node (lf 2214731789) (lf 124807187726392) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 140750106263600) (lf 1564735) (lf 1564735)) (lf 7584194637) (lf 119858310889516)) (node (node (lf 12416458905) (lf 1153003977374351372) (lf 12416458905) (lf 12416458905)) (node (lf 6107537483) (lf 127558113624144) (lf 6107537483) (lf 6107537483)) (lf 2056439) (lf 7896134304032744914996)) (node (node (lf 15503515811) (lf 140747018584078) (lf 15503515811) (lf 15503515811)) (lf 52232775721031) (lf 9445881521099734106302) (lf 9372026973210245202010)) (node (node (lf 131953274978448) (lf 990893083426488346) (lf 131953274978448) (lf 131953274978448)) (lf 107598678076773038304280644) (lf 3457357) (lf 124804636852246))))) (node (node (node (node (node (lf 286731) (lf 1022413882771505178) (lf 286731) (lf 286731)) (node (lf 12550840499) (lf 140750106083354) (lf 12550840499) (lf 12550840499)) (lf 9003056068993060733092) (lf 3211601)) (node (node (lf 5436219409) (lf 140752723574840) (lf 5436219409) (lf 5436219409)) (node (lf 4228325425) (lf 1153030368069730352) (lf 4228325425) (lf 4228325425)) (lf 8389501005) (lf 139649520484396)) (node (node (lf 6107389979) (lf 6493974566855176880140) (lf 6107389979) (lf 6107389979)) (node (lf 13758980235) (lf 140753059414120) (lf 13758980235) (lf 13758980235)) (lf 2056403) (lf 126455917625396)) (node (node (lf 3825541159) (lf 1153003977911222292) (lf 3825541159) (lf 3825541159)) (lf 119311441748119) (lf 17249050865) (lf 138553766936676))) (node (node (node (lf 1384593) (lf 1022424878290599968) (lf 1384593) (lf 1384593)) (node (lf 134702859460757) (lf 1153022670414479392) (lf 134702859460757) (lf 134702859460757)) (lf 62129454243941) (lf 3539291)) (node (node (lf 14161191059) (lf 1130522266879852612) (lf 14161191059) (lf 14161191059)) (node (lf 11953940561512800755778) (lf 990910677626060856) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7584211023) (lf 112162668904506)) (node (node (lf 10805764239) (lf 103363489021964) (lf 10805764239) (lf 10805764239)) (lf 130305886822541) (lf 8523800663) (lf 113263388508236)) (node (node (lf 15637815465) (lf 855787293226024980) (lf 15637815465) (lf 15637815465)) (lf 119311374549144) (lf 3244303) (lf 124803965648908))) (node (node (node (lf 11476885643) (lf 1130522264732368932) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 891800692518862880) (lf 1515577) (lf 1515577)) (lf 909421) (lf 3375473)) (node (node (lf 152833727062034) (lf 16845094992) (lf 152833727062034) (lf 152833727062034)) (node (lf 118211393151171) (lf 140753059151976) (lf 118211393151171) (lf 118211393151171)) (lf 13577312605488510992464) (lf 119860592590926)) (node (node (lf 2617548835) (lf 140746884366348) (lf 2617548835) (lf 2617548835)) (lf 130855776895174) (lf 2072701) (lf 8855401038958056620110)) (node (node (lf 11068532859376786292748) (lf 1153049057888632852) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 139103053766861) (lf 3227943) (lf 1022399588717477908))) (node (node (node (lf 1216014781417381898) (lf 124807187660848) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 9224227824150619963546) (lf 1153049058962374692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2056431) (lf 3506557)) (node (node (lf 2214797333) (lf 846754804666581004) (lf 2214797333) (lf 2214797333)) (node (lf 7047094345) (lf 140750642462788) (lf 7047094345) (lf 7047094345)) (lf 974947) (lf 139652607492186)) (node (node (lf 125906229469349) (lf 103363623125006) (lf 125906229469349) (lf 125906229469349)) (lf 6107619411) (lf 9445872513900345131196) (lf 125358687682646)) (node (node (lf 8707709974640019669132) (lf 140747555340310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 17181671584) (lf 3350935) (lf 1022405086409916438)))) (node (node (node (node (lf 1204363) (lf 124804905173018) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 990910675612794906) (lf 1466531) (lf 1466531)) (lf 108203214782563847118798918) (lf 3342673)) (node (node (lf 10805715085) (lf 16845865040) (lf 10805715085) (lf 10805715085)) (node (lf 175926021652528) (lf 1153040263674527792) (lf 175926021652528) (lf 175926021652528)) (lf 16980517101) (lf 117659287601196)) (node (node (lf 14698111115) (lf 1153009474932572172) (lf 14698111115) (lf 14698111115)) (lf 14698504387) (lf 9224480056518695862450) (lf 7896134307331279798330)) (node (node (lf 7046766629) (lf 6789122476433113088020) (lf 7046766629) (lf 7046766629)) (lf 118211661586583) (lf 3416479) (lf 139653412798566))) (node (node (node (lf 1646761) (lf 124809335013408) (lf 1646761) (lf 1646761)) (node (lf 9002857884217955877012) (lf 972880884343177248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 13282128667113555558440) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1044959921273897028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026932878649893058) (lf 120959433932868) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16175194343) (lf 126456320278586)) (node (node (lf 12819062935) (lf 882782498147827724) (lf 12819062935) (lf 12819062935)) (lf 1062962225558880396) (lf 2089207) (lf 119860458373196)) (node (node (lf 3959775267) (lf 103364025892884) (lf 3959775267) (lf 3959775267)) (lf 12765696389844702937114) (lf 3162391) (lf 1044959917515800588))) (node (node (node (lf 5167751181) (lf 140754334023716) (lf 5167751181) (lf 5167751181)) (node (lf 101716906541208) (lf 1044923081460154400) (lf 101716906541208) (lf 101716906541208)) (lf 909411) (lf 3391859)) (node (node (lf 118207768879251) (lf 124809066037336) (lf 118207768879251) (lf 118207768879251)) (node (lf 963883583378350274) (lf 140750239694910) (lf 963883583378350274) (lf 963883583378350274)) (lf 141303419363505) (lf 138552290541646)) (node (node (lf 12013838499) (lf 990874390923231246) (lf 12013838499) (lf 12013838499)) (lf 130855776862350) (lf 208915598884972) (lf 9298140911126400680014)) (node (node (lf 103915460059277) (lf 7969714098252183502870) (lf 103915460059277) (lf 103915460059277)) (lf 69825364451415) (lf 3440941) (lf 1022413882368851988))) (node (node (node (lf 13892706443) (lf 1022435874480783408) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021045) (lf 8560118003799113007142) (lf 139100906021045) (lf 139100906021045)) (lf 1859755) (lf 3408255)) (node (node (lf 5972959257) (lf 846758103201513484) (lf 5972959257) (lf 5972959257)) (node (lf 15638012103) (lf 990910678565584966) (lf 15638012103) (lf 15638012103)) (lf 811059) (lf 138553901154406)) (node (node (lf 1026919682362613922) (lf 990899679691046926) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14698569923) (lf 2089087) (lf 139652339056726)) (node (node (lf 7583703057) (lf 990879889286758426) (lf 7583703057) (lf 7583703057)) (lf 843875) (lf 3547567) (lf 1130511268676403222)))) (node (node (node (node (lf 1597587) (lf 137999044821018) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 1153049058291286042) (lf 1482805) (lf 1482805)) (lf 131407277777063) (lf 3178841)) (node (node (lf 1204243) (lf 16846127292) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 103366441697336) (lf 13356277955) (lf 13356277955)) (lf 15906676941) (lf 8855473077860397006892)) (node (node (lf 2214813709) (lf 1153018271025725452) (lf 2214813709) (lf 2214813709)) (lf 44535388921869) (lf 8389566517) (lf 119859250413626)) (node (node (lf 11342766245) (lf 1153009475469443092) (lf 11342766245) (lf 11342766245)) (lf 1108004270019068054) (lf 3178761) (lf 1022395190134030348))) (node (node (node (lf 1812062219) (lf 140752723378208) (lf 1812062219) (lf 1812062219)) (node (lf 16577454265) (lf 140750106132512) (lf 16577454265) (lf 16577454265)) (lf 132506789404841) (lf 3424615)) (node (node (lf 99516071190675) (lf 1022435875957178438) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630279) (lf 14765490256) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 139650460008506)) (node (node (lf 87971266216078) (lf 7969885229540465754124) (lf 87971266216078) (lf 87971266216078)) (lf 52232238784583) (lf 1024123) (lf 8855473095452583051340)) (node (node (lf 11611234443) (lf 1153029266679037972) (lf 11611234443) (lf 11611234443)) (lf 121510733373595) (lf 3326231) (lf 1022399588314824718))) (node (node (node (lf 112711552835723) (lf 138001327112230) (lf 112711552835723) (lf 112711552835723)) (node (lf 11585104751532957909018) (lf 140752253616160) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 614443) (lf 3449251)) (node (node (lf 14429642899) (lf 15235514462) (lf 14429642899) (lf 14429642899)) (node (lf 1646665) (lf 972885277557784644) (lf 1646665) (lf 1646665)) (lf 1085498367919587504) (lf 131955757547606)) (node (node (lf 55528894341157) (lf 6493974567954688507918) (lf 55528894341157) (lf 55528894341157)) (lf 12396576851988690042896) (lf 141304224719037) (lf 8855473096552094679118)) (node (node (lf 103915728511117) (lf 1153012774138593302) (lf 103915728511117) (lf 103915728511117)) (lf 1576329145188302934) (lf 3424565) (lf 124804502519828))) (node (node (node (lf 2214731791) (lf 1044959919931719728) (lf 2214731791) (lf 2214731791)) (node (lf 138551150198964) (lf 1153022671488221232) (lf 138551150198964) (lf 138551150198964)) (lf 9224444023323630321834) (lf 3539327)) (node (node (lf 10805780629) (lf 5903633720499123699724) (lf 10805780629) (lf 10805780629)) (node (lf 1044953874296258756) (lf 1044953867785797712) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2007267) (lf 2064508)) (node (node (lf 1324114368224616482) (lf 140747018469390) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 1531287650886631492) (lf 14093884496544902398014) (lf 126458467762266)) (node (node (lf 97318323159184) (lf 990888685379911706) (lf 97318323159184) (lf 97318323159184)) (lf 1859747) (lf 3260743) (lf 1022435872735952918)))) (node (node (node (node (lf 598033) (lf 1022408385615937568) (lf 598033) (lf 598033)) (node (lf 103916265447573) (lf 792721500716531744) (lf 103916265447573) (lf 103916265447573)) (lf 9076870068535266394310) (lf 3391835)) (node (node (lf 82814444134824463330082835) (lf 1022424880303865918) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 14161600707) (lf 1153025970560024632) (lf 14161600707) (lf 14161600707)) (lf 15906480301) (lf 119858847760436)) (node (node (lf 156132798840844) (lf 855787292689154060) (lf 156132798840844) (lf 156132798840844)) (lf 12249124496039062568972) (lf 16980549813) (lf 131953878499386)) (node (node (lf 11879653541) (lf 1153018271562596372) (lf 11879653541) (lf 11879653541)) (lf 1777753) (lf 3293449) (lf 1022413881831981068))) (node (node (node (lf 13624254603) (lf 1022418281489170468) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974287270038) (lf 990899680899006496) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1080992019110461608) (lf 3359083)) (node (node (lf 12080816274) (lf 124809065988176) (lf 12080816274) (lf 12080816274)) (node (lf 12027736546106405347394) (lf 14765490270) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 62129856913489) (lf 131955086458956)) (node (node (lf 104463940632718) (lf 140746884251660) (lf 104463940632718) (lf 104463940632718)) (lf 100949364644900102929465414) (lf 2072827) (lf 138552156323916)) (node (node (lf 1417261) (lf 120956211937300) (lf 1417261) (lf 1417261)) (lf 9224362949183415074970) (lf 3195173) (lf 1022424877082640398))) (node (node (node (lf 112161729912970) (lf 124809335062566) (lf 112161729912970) (lf 112161729912970)) (node (lf 103916399648923) (lf 6789194542823244169252) (lf 103916399648923) (lf 103916399648923)) (lf 2056429) (lf 3391869)) (node (node (lf 1677910037) (lf 17181728862) (lf 1677910037) (lf 1677910037)) (node (lf 5436416069) (lf 8560262135479863541828) (lf 5436416069) (lf 5436416069)) (lf 974965) (lf 126458467762266)) (node (node (lf 99517413499043) (lf 792711605111881742) (lf 99517413499043) (lf 99517413499043)) (lf 12396716465226405969936) (lf 139104664527037) (lf 139651802185806)) (node (node (lf 130304812884109) (lf 120958896750614) (lf 130304812884109) (lf 130304812884109)) (lf 17248755873) (lf 3440955) (lf 124804502634516))) (node (node (node (lf 3288473613) (lf 1022424879901212728) (lf 3288473613) (lf 3288473613)) (node (lf 8523341883) (lf 990896383437815856) (lf 8523341883) (lf 8523341883)) (lf 7584194605) (lf 125355869110316)) (node (node (lf 14563942553) (lf 846761401736445964) (lf 14563942553) (lf 14563942553)) (node (lf 6107553867) (lf 17181671504) (lf 6107553867) (lf 6107553867)) (lf 2023651) (lf 8412643138097551884340)) (node (node (lf 126455112851618) (lf 5903633724897170210836) (lf 126455112851618) (lf 126455112851618)) (lf 52232775720983) (lf 1153061709118619838) (lf 139652607492186)) (node (node (lf 1080961228892078224) (lf 1153022670011826202) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 107598678076771388835266596) (lf 3490125) (lf 140752723296278))))) (node (node (node (node (node (lf 548875) (lf 124807187480602) (lf 548875) (lf 548875)) (node (lf 12148170915) (lf 1153025968546758682) (lf 12148170915) (lf 12148170915)) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 9731956877) (lf 140754334187576) (lf 9731956877) (lf 9731956877)) (node (lf 4228325409) (lf 120958090870832) (lf 4228325409) (lf 4228325409)) (lf 8389500973) (lf 112161729380396)) (node (node (lf 12550627475) (lf 846764700271378444) (lf 12550627475) (lf 12550627475)) (lf 13893198019) (lf 1859795) (lf 131953475846196)) (node (node (lf 7046766631) (lf 846761402273316884) (lf 7046766631) (lf 7046766631)) (lf 135804250415303) (lf 141304291885296) (lf 139653278580836))) (node (node (node (lf 1646737) (lf 1022425977802244128) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759972) (lf 855787294031331360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 57731273498665) (lf 3277151)) (node (node (lf 10403111059) (lf 124809335308356) (lf 10403111059) (lf 10403111059)) (node (lf 125907840311491) (lf 1153040264211398712) (lf 125907840311491) (lf 125907840311491)) (lf 8523735143) (lf 113262180548666)) (node (node (lf 12819112087) (lf 1044938477039058956) (lf 12819112087) (lf 12819112087)) (lf 130306960629901) (lf 7986798679) (lf 9371873843126332932172)) (node (node (lf 15637881001) (lf 103364025778196) (lf 15637881001) (lf 15637881001)) (lf 1794139) (lf 3260687) (lf 1022435872064864268))) (node (node (node (lf 13624369291) (lf 124809335046180) (lf 13624369291) (lf 13624369291)) (node (lf 1405154423310975000) (lf 990900780410650656) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 893027) (lf 3457393)) (node (node (lf 1252047977019793426) (lf 127558583386192) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 127007486173379) (lf 891817185193279550) (lf 127007486173379) (lf 127007486173379)) (lf 13577312605488510992432) (lf 125358150811726)) (node (node (lf 2885984291) (lf 1153049057351761932) (lf 2885984291) (lf 2885984291)) (lf 113813011087502) (lf 1711436586065756268) (lf 117661569302606)) (node (node (lf 97318390292645) (lf 846761402407534614) (lf 97318390292645) (lf 97318390292645)) (lf 16980353229) (lf 3260711) (lf 1022401787740766228))) (node (node (node (lf 148439304372239) (lf 138001327194160) (lf 148439304372239) (lf 148439304372239)) (node (lf 9224218816401005428890) (lf 6789194543922755797030) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1958091) (lf 3539325)) (node (node (lf 3825410069) (lf 639588118269378572) (lf 3825410069) (lf 3825410069)) (node (lf 7047159881) (lf 1153049061109858372) (lf 7047159881) (lf 7047159881)) (lf 974931) (lf 1867876)) (node (node (lf 125906229502117) (lf 120958896685070) (lf 125906229502117) (lf 125906229502117)) (lf 14698602707) (lf 9445872513900345000124) (lf 126458199326806)) (node (node (lf 1450033) (lf 120956346155030) (lf 1450033) (lf 1450033)) (lf 17181638816) (lf 3375425) (lf 124807187447830)))) (node (node (node (node (lf 1335435) (lf 1022435873004388378) (lf 1335435) (lf 1335435)) (node (lf 1466515) (lf 120956614590490) (lf 1466515) (lf 1466515)) (lf 108203214782563847118798886) (lf 3375445)) (node (node (lf 11879456909) (lf 124809066807384) (lf 11879456909) (lf 11879456909)) (node (lf 175926021586976) (lf 120958090985520) (lf 175926021586976) (lf 175926021586976)) (lf 16175177933) (lf 119858310889516)) (node (node (lf 14698373275) (lf 846773496364531724) (lf 14698373275) (lf 14698373275)) (lf 14698504331) (lf 2007157) (lf 8855364999165921312826)) (node (node (lf 3825606697) (lf 846764700808249364) (lf 3825606697) (lf 3825606697)) (lf 135804116066455) (lf 3514795) (lf 138554572243056))) (node (node (node (lf 109962438312080) (lf 138003474546720) (lf 109962438312080) (lf 109962438312080)) (node (lf 12819308723) (lf 120958896832544) (lf 12819308723) (lf 12819308723)) (lf 13282160193960348811304) (lf 3424613)) (node (node (lf 172051) (lf 140752723673156) (lf 172051) (lf 172051)) (node (lf 125357748953282) (lf 140750643232836) (lf 125357748953282) (lf 125357748953282)) (lf 17114734831) (lf 131953878499386)) (node (node (lf 12819062927) (lf 882782499087351820) (lf 12819062927) (lf 12819062927)) (lf 1062970472097464460) (lf 16577781975) (lf 9371927886321861476428)) (node (node (lf 3959775243) (lf 1044938477575929876) (lf 3959775243) (lf 3959775243)) (lf 12765696388194831515674) (lf 3227927) (lf 140752723214348))) (node (node (node (lf 9887797121270329483274) (lf 1022413883576811558) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1531963) (lf 140748226428960) (lf 1531963) (lf 1531963)) (lf 909387) (lf 3424627)) (node (node (lf 1253527) (lf 1044959922616074328) (lf 1253527) (lf 1253527)) (node (lf 1035941177416278210) (lf 1153040264614051902) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 141303419347121) (lf 139651802185806)) (node (node (lf 11476983971) (lf 1153003977508569102) (lf 11476983971) (lf 11476983971)) (lf 62127843434573) (lf 1711436586065756268) (lf 9371927887421373104206)) (node (node (lf 103915728511141) (lf 990879889018322966) (lf 103915728511141) (lf 103915728511141)) (lf 69825364451407) (lf 3457325) (lf 124807187431444))) (node (node (node (lf 113259362508938) (lf 1130522265537675312) (lf 113259362508938) (lf 113259362508938)) (node (lf 139100906021037) (lf 140750106181670) (lf 139100906021037) (lf 139100906021037)) (lf 2056395) (lf 3441023)) (node (node (lf 5973155865) (lf 7231790286609372577804) (lf 5973155865) (lf 5973155865)) (node (lf 14564270277) (lf 120959567380550) (lf 14564270277) (lf 14564270277)) (lf 679987) (lf 1966192)) (node (node (lf 1026919682631049378) (lf 990900779202691086) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14698569875) (lf 69826438225983) (lf 8486529214475047567450)) (node (node (lf 11216124826914660876304) (lf 1153009475872096282) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1876195) (lf 3227973) (lf 1022425977131155478)))) (node (node (node (node (lf 1597603) (lf 1044959918455324698) (lf 1597603) (lf 1597603)) (node (lf 31339638464533) (lf 990883188224344096) (lf 31339638464533) (lf 31339638464533)) (lf 135805324288199) (lf 3277145)) (node (node (lf 1543675923) (lf 127558584074344) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 120958897029176) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 126455380754476)) (node (node (lf 1812111373) (lf 846777894411108364) (lf 1812111373) (lf 1812111373)) (lf 44535388872717) (lf 958565) (lf 9371927876426256826426)) (node (node (lf 11879653543) (lf 846767999343181844) (lf 11879653543) (lf 11879653543)) (lf 9076770979996205891734) (lf 3211529) (lf 1022405085738827788))) (node (node (node (lf 9597722763) (lf 140754333990944) (lf 9597722763) (lf 9597722763)) (node (lf 12819259559) (lf 990896382364074016) (lf 12819259559) (lf 12819259559)) (lf 132506789388489) (lf 3457383)) (node (node (lf 98966248267922) (lf 124809335324742) (lf 98966248267922) (lf 98966248267922)) (node (lf 47834057990211) (lf 17181409360) (lf 47834057990211) (lf 47834057990211)) (lf 17114718415) (lf 113263388508236)) (node (node (lf 104464343318678) (lf 1153030365653811212) (lf 104464343318678) (lf 104464343318678)) (lf 44535523106831) (lf 1040507) (lf 126457528238156)) (node (node (lf 12550758563) (lf 1153030366190682132) (lf 12550758563) (lf 12550758563)) (lf 1126020867820241098) (lf 3490077) (lf 1022401787338113038))) (node (node (node (lf 112711552868493) (lf 1022424878693253158) (lf 112711552868493) (lf 112711552868493)) (node (lf 11585104751532957843482) (lf 140748226543648) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 109412288176133264657432618) (lf 3187075)) (node (node (lf 14429642899) (lf 127558584336488) (lf 14429642899) (lf 14429642899)) (node (lf 5436416071) (lf 120959433048132) (lf 5436416071) (lf 5436416071)) (lf 1153054011731837104) (lf 1753174)) (node (node (lf 10773132750418941878306) (lf 720654011073822734) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 101553901283135817486237712) (lf 141304224653533) (lf 126457662455886)) (node (node (lf 130304812916909) (lf 1153018271696814102) (lf 130304812916909) (lf 130304812916909)) (lf 17248788697) (lf 3277113) (lf 1022435872601735188))) (node (node (node (lf 3288473615) (lf 140752723509296) (lf 3288473615) (lf 3288473615)) (node (lf 138551150198956) (lf 103365904826416) (lf 138551150198956) (lf 138551150198956)) (lf 7584194661) (lf 112161729380396)) (node (node (lf 12416393365) (lf 846759202713157644) (lf 12416393365) (lf 12416393365)) (node (lf 1663051) (lf 140751984590928) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 2080894)) (node (node (lf 11342766243) (lf 990910674807488526) (lf 11342766243) (lf 11342766243)) (lf 1531287650483863572) (lf 14093884496544365527102) (lf 9371981937213971415130)) (node (node (lf 131953275011240) (lf 1153018271965249562) (lf 131953275011240) (lf 131953275011240)) (lf 1876069) (lf 3342663) (lf 124809334931478)))) (node (node (node (node (lf 598057) (lf 1022413883174158368) (lf 598057) (lf 598057)) (node (lf 101716973625493) (lf 990888685782564896) (lf 101716973625493) (lf 101716973625493)) (lf 9076870068535266394278) (lf 3440987)) (node (node (lf 10134659219) (lf 1022425980218163268) (lf 10134659219) (lf 10134659219)) (node (lf 14161633475) (lf 990899682509619256) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 131953475846196)) (node (node (lf 10805797015) (lf 103363488907276) (lf 10805797015) (lf 10805797015)) (lf 112713566560397) (lf 16443547829) (lf 138550948364346)) (node (node (lf 12416524453) (lf 846777894947979284) (lf 12416524453) (lf 12416524453)) (lf 1549287205854838808) (lf 3326217) (lf 124807187365900))) (node (node (node (lf 10403045515) (lf 124807187562532) (lf 10403045515) (lf 10403045515)) (node (lf 1107986675349635222) (lf 882793494203629600) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1049465172316979368) (lf 3457387)) (node (node (lf 12080840853) (lf 138003205521488) (lf 12080840853) (lf 12080840853)) (node (lf 118211393167559) (lf 127558114312296) (lf 118211393167559) (lf 118211393167559)) (lf 62129856716849) (lf 1671244)) (node (node (lf 1318945) (lf 120955675066380) (lf 1318945) (lf 1318945)) (lf 100949364644900102929465358) (lf 2089211) (lf 139651667968076)) (node (node (lf 24741897609229) (lf 1044956069761974292) (lf 24741897609229) (lf 24741897609229)) (lf 1126020317460381850) (lf 3309861) (lf 124804099866638))) (node (node (node (lf 112161729937549) (lf 138003474595878) (lf 112161729937549) (lf 112161729937549)) (node (lf 103916399583387) (lf 8560081973902582349860) (lf 103916399583387) (lf 103916399583387)) (lf 1941707) (lf 3416479)) (node (node (lf 2214797335) (lf 140753059471464) (lf 2214797335) (lf 2214797335)) (node (lf 5973286981) (lf 120959433162820) (lf 5973286981) (lf 5973286981)) (lf 958563) (lf 131956025983066)) (node (node (lf 125905692565667) (lf 990888684574605326) (lf 125905692565667) (lf 125905692565667)) (lf 1728595) (lf 139104664395965) (lf 8855419057754612645974)) (node (node (lf 8707709976289488486564) (lf 140750106050582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 17181671640) (lf 3473723) (lf 1044959918052671508))) (node (node (node (lf 5435957261) (lf 1022435875017654328) (lf 5435957261) (lf 5435957261)) (node (lf 1564859) (lf 1153025970023153712) (lf 1564859) (lf 1564859)) (lf 8389501029) (lf 126455380754476)) (node (node (lf 14564139161) (lf 990876589812301836) (lf 14564139161) (lf 14564139161)) (node (lf 13893214411) (lf 17180639312) (lf 13893214411) (lf 13893214411)) (lf 2023635) (lf 119858847760436)) (node (node (lf 1384489) (lf 6789077440436839301140) (lf 1384489) (lf 1384489)) (lf 48934106488855) (lf 1148555360443678910) (lf 9372081016405773746266)) (node (node (lf 3959857203) (lf 103364428431386) (lf 3959857203) (lf 3959857203)) (lf 128108474179749) (lf 3457359) (lf 140754333909014))))) (node (node (node (node (node (lf 286739) (lf 1022424877887946778) (lf 286739) (lf 286739)) (node (lf 12148170899) (lf 120956614475802) (lf 12148170899) (lf 12148170899)) (lf 1892455) (lf 3260753)) (node (node (lf 10805715087) (lf 124807724630084) (lf 10805715087) (lf 10805715087)) (node (lf 4228259873) (lf 140749300170800) (lf 4228259873) (lf 4228259873)) (lf 7315497005) (lf 9371864818334892130348)) (node (node (lf 14698111123) (lf 720652911562194956) (lf 14698111123) (lf 14698111123)) (lf 14698537163) (lf 1859763) (lf 139650057355316)) (node (node (lf 3288670245) (lf 990876590349172756) (lf 3288670245) (lf 3288670245)) (lf 119311441649815) (lf 3187075) (lf 131956831289446))) (node (node (node (lf 1384601) (lf 124805307826208) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759956) (lf 882808891795603488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 62129454227529) (lf 3318163)) (node (node (lf 12013756563) (lf 124807723860036) (lf 12013756563) (lf 12013756563)) (node (lf 125907840344261) (lf 140752253812792) (lf 125907840344261) (lf 125907840344261)) (lf 7449927759) (lf 117660227125306)) (node (node (lf 12819112079) (lf 140750105968652) (lf 12819112079) (lf 12819112079)) (lf 1062970472097464516) (lf 17114783975) (lf 117661435084876)) (node (node (lf 1400875) (lf 972880883537870868) (lf 1400875) (lf 1400875)) (lf 12765696389844703002698) (lf 3326223) (lf 124809334849548))) (node (node (node (lf 7453250302387237781643) (lf 1044959919126413348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622761) (lf 1153030366995988512) (lf 12416622761) (lf 12416622761)) (lf 893003) (lf 3482023)) (node (node (lf 152837887819799) (lf 17181728848) (lf 152837887819799) (lf 152837887819799)) (node (lf 127008023044291) (lf 972881979022901310) (lf 127008023044291) (lf 127008023044291)) (lf 13577312605488510795824) (lf 131955220676686)) (node (node (lf 11208532131) (lf 846758103335731214) (lf 11208532131) (lf 11208532131)) (lf 1071970524325265550) (lf 1711436586065756268) (lf 9298122896727891165262)) (node (node (lf 103915728511147) (lf 990876590483390486) (lf 103915728511147) (lf 103915728511147)) (lf 138553297944780) (lf 3309863) (lf 1022405086275698708))) (node (node (node (lf 9731956875) (lf 1022424879364341808) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 8560081975002093977638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1958059) (lf 3359103)) (node (node (lf 5972893717) (lf 990869992742436876) (lf 5972893717) (lf 5972893717)) (node (lf 13490512069) (lf 120959567265862) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 131956831289446)) (node (node (lf 810742502202319010) (lf 140750105985038) (lf 810742502202319010) (lf 810742502202319010)) (lf 14430134467) (lf 9445872513899808129212) (lf 131955757547606)) (node (node (lf 7583703085) (lf 1153049058022850582) (lf 7583703085) (lf 7583703085)) (lf 1859683) (lf 3408193) (lf 138001326981142)))) (node (node (node (node (lf 1597579) (lf 124809334964250) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 140752253567002) (lf 12550824099) (lf 12550824099)) (lf 108203214782563297027211302) (lf 3424597)) (node (node (lf 11879587985) (lf 138003206340696) (lf 11879587985) (lf 11879587985)) (node (lf 1597507) (lf 140752253747248) (lf 1597507) (lf 1597507)) (lf 16175177901) (lf 9371927868729675431980)) (node (node (lf 981886983751221386) (lf 792710505600253964) (lf 981886983751221386) (lf 981886983751221386)) (lf 8043708269824413548682) (lf 8389566565) (lf 113262180548666)) (node (node (lf 7046832169) (lf 7969714097152671875092) (lf 7046832169) (lf 7046832169)) (lf 1108004270019068102) (lf 3547567) (lf 139654083887216))) (node (node (node (lf 1138699) (lf 124805307940896) (lf 1138699) (lf 1138699)) (node (lf 12819308711) (lf 103364831199264) (lf 12819308711) (lf 12819308711)) (lf 132506789404901) (lf 3457381)) (node (node (lf 204821) (lf 140754334285892) (lf 204821) (lf 204821)) (node (lf 125358017388738) (lf 120959568150598) (lf 125358017388738) (lf 125358017388738)) (lf 16175194319) (lf 1523770)) (node (node (lf 12819030159) (lf 1153029266142167052) (lf 12819030159) (lf 12819030159)) (lf 1062970472097415308) (lf 2023655) (lf 8855464088253328293964)) (node (node (lf 11611234467) (lf 140750106034196) (lf 11611234467) (lf 11611234467)) (lf 104576584825607806998102042) (lf 3277079) (lf 140754333827084))) (node (node (node (lf 95117487743115) (lf 1022418281623388198) (lf 95117487743115) (lf 95117487743115)) (node (lf 34638576050203) (lf 120957017243680) (lf 34638576050203) (lf 34638576050203)) (lf 909355) (lf 3539315)) (node (node (lf 14429659287) (lf 1130531064315183192) (lf 14429659287) (lf 14429659287)) (node (lf 1035945575462789314) (lf 1044939574134685758) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 141303419314353) (lf 119861129461846)) (node (node (lf 8338730055520019054755) (lf 846761401870663694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 44535523155985) (lf 208915598835820) (lf 8855464089352839921742)) (node (node (lf 97318390243469) (lf 1153009475603660822) (lf 97318390243469) (lf 97318390243469)) (lf 69825364418639) (lf 3506477) (lf 1022424877485293588))) (node (node (node (lf 1187857) (lf 124809335144496) (lf 1187857) (lf 1187857)) (node (lf 139100905971885) (lf 990893084902883376) (lf 139100905971885) (lf 139100905971885)) (lf 2056363) (lf 3473791)) (node (node (lf 10268893333) (lf 990873291277369356) (lf 10268893333) (lf 10268893333)) (node (lf 15638012101) (lf 140750776680518) (lf 15638012101) (lf 15638012101)) (lf 111830139851395718072385586) (lf 138554572243056)) (node (node (lf 1368103) (lf 1153030365788028942) (lf 1368103) (lf 1368103)) (lf 981902380672499858) (lf 14093884496544902529118) (lf 125358956118106)) (node (node (lf 132503030833321) (lf 846767999745835034) (lf 132503030833321) (lf 132503030833321)) (lf 1892579) (lf 3342661) (lf 124804636737558)))) (node (node (node (node (lf 106663500726410) (lf 140752723329050) (lf 106663500726410) (lf 106663500726410)) (node (lf 11363716797751741530132) (lf 1153012774809681952) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 128108608413863) (lf 3342681)) (node (node (lf 1812111379) (lf 17181728956) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 140750106329144) (lf 14161584323) (lf 14161584323)) (lf 16980484301) (lf 131952938975276)) (node (node (lf 2214764557) (lf 990893082486964236) (lf 2214764557) (lf 2214764557)) (lf 12249124497688531386436) (lf 958517) (lf 125356808634426)) (node (node (lf 12416524455) (lf 846773496901402644) (lf 12416524455) (lf 12416524455)) (lf 1108004270018969750) (lf 3227913) (lf 1022407284762116108))) (node (node (node (lf 10403029131) (lf 1022408385884373028) (lf 10403029131) (lf 10403029131)) (node (lf 855785096216887446) (lf 1153025968949411872) (lf 855785096216887446) (lf 855785096216887446)) (lf 132506789388457) (lf 3211625)) (node (node (lf 10201768082) (lf 124807858077766) (lf 10201768082) (lf 10201768082)) (node (lf 56630687948871) (lf 120960776110168) (lf 56630687948871) (lf 56630687948871)) (lf 1144046262788341966) (lf 117661435084876)) (node (node (lf 104464343318670) (lf 972854491232206860) (lf 104464343318670) (lf 104464343318670)) (lf 52232238784527) (lf 1007707) (lf 131955086458956)) (node (node (lf 12550758539) (lf 120956211822612) (lf 12550758539) (lf 12550758539)) (lf 1126020867820241050) (lf 3522845) (lf 1022405085873045518))) (node (node (node (lf 94567664820362) (lf 1022435873809694758) (lf 94567664820362) (lf 94567664820362)) (node (lf 11585104749883086422042) (lf 1153049058693939232) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1958125) (lf 3219847)) (node (node (lf 1761431) (lf 17181728988) (lf 1761431) (lf 1761431)) (node (lf 5973286983) (lf 1044942872669454404) (lf 5973286983) (lf 5973286983)) (lf 1153054011731804336) (lf 138552827412566)) (node (node (lf 10773348923201055662114) (lf 990879888481452046) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12396716465226540220432) (lf 141304224653501) (lf 131955220676686)) (node (node (lf 130304007577741) (lf 990893083158052886) (lf 130304007577741) (lf 130304007577741)) (lf 14832836769) (lf 3359035) (lf 124809334915092))) (node (node (node (lf 5435957263) (lf 140754334122032) (lf 5435957263) (lf 5435957263)) (node (lf 138551150149804) (lf 120958896963632) (lf 138551150149804) (lf 138551150149804)) (lf 8389533805) (lf 117659287601196)) (node (node (lf 14563877013) (lf 7231799293808627335180) (lf 14563877013) (lf 14563877013)) (node (lf 5302231115) (lf 14764720208) (lf 5302231115) (lf 5302231115)) (lf 2007219) (lf 139654889193596)) (node (node (lf 15503532199) (lf 120955809284110) (lf 15503532199) (lf 15503532199)) (lf 1761367) (lf 115457101795695841518534718) (lf 131956025983066)) (node (node (lf 131953275011216) (lf 846777895350632474) (lf 131953275011216) (lf 131953275011216)) (lf 57731139018789) (lf 3375437) (lf 138003474464790)))) (node (node (node (node (lf 1188989886728962064) (lf 1022418281220735008) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 134702591025301) (lf 1153018272367902752) (lf 134702591025301) (lf 134702591025301)) (lf 9076870067985174806694) (lf 3473755)) (node (node (lf 10403094675) (lf 124807723745348) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 1153029269094957112) (lf 1613893) (lf 1613893)) (lf 7584211047) (lf 1474612)) (node (node (lf 10805797007) (lf 972880883000999948) (lf 10805797007) (lf 10805797007)) (lf 121509793849485) (lf 138554908639412) (lf 139650460008506)) (node (node (lf 15637749925) (lf 990893083023835156) (lf 15637749925) (lf 15637749925)) (lf 14564384969) (lf 3195149) (lf 1022424876948422668))) (node (node (node (lf 11476787339) (lf 1022424878559035428) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974287171734) (lf 8560172043696106668064) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1080992019110232232) (lf 3539307)) (node (node (lf 1237015) (lf 15235514448) (lf 1237015) (lf 1237015)) (node (lf 127007486189767) (lf 17181671612) (lf 127007486189767) (lf 127007486189767)) (lf 62129722695761) (lf 139651667968076)) (node (node (lf 1319065) (lf 1044956069225103372) (lf 1319065) (lf 1319065)) (lf 113813078204559) (lf 2056411) (lf 8412679181188222074958)) (node (node (lf 26941055082509) (lf 140752253517844) (lf 26941055082509) (lf 26941055082509)) (lf 14832853197) (lf 3326245) (lf 124809334865934))) (node (node (node (lf 1171471) (lf 1044959919260631078) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 8560118002699601379364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1941675) (lf 3441021)) (node (node (lf 3825410071) (lf 140754334580840) (lf 3825410071) (lf 3825410071)) (node (lf 7047028805) (lf 1044956072983199812) (lf 7047028805) (lf 7047028805)) (lf 958547) (lf 1785946)) (node (node (lf 125906229436579) (lf 1153018271159943182) (lf 125906229436579) (lf 125906229436579)) (lf 712787) (lf 139104127525053) (lf 119861129461846)) (node (node (lf 8707655931444491223180) (lf 1153029266813255702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14765719712) (lf 3506491) (lf 140752723279892))) (node (node (node (lf 3288604689) (lf 124809335210040) (lf 3288604689) (lf 3288604689)) (node (lf 17114325179) (lf 990899681972748336) (lf 17114325179) (lf 17114325179)) (lf 7315693645) (lf 131952938975276)) (node (node (lf 1269787) (lf 1153006176397639692) (lf 1269787) (lf 1269787)) (node (lf 13758980291) (lf 120960775340120) (lf 13758980291) (lf 13758980291)) (lf 2023603) (lf 9371927873127721943092)) (node (node (lf 2751782949) (lf 846759203250028564) (lf 2751782949) (lf 2751782949)) (lf 52232641372183) (lf 17249067261) (lf 126459138850916)) (node (node (lf 3959840787) (lf 120958896783386) (lf 3959840787) (lf 3959840787)) (lf 9003074085041039229124) (lf 3490127) (lf 1022405086678351898))))))
set_option maxRecDepth 524288 in
private def p19200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x225fec2a108fe145418d804903c605441fd4b81893e0fac5c04ba98a6a2ea2128c53904a1094e29c825284af14e412b45778a6a15da1d5c53707550ebe29b83ae874f14dc1d343ad8a6e0eb21fdc3e907f52f5e1f78bd6882706542094b55811a2d525c9c3ed17252dde29d8b7696f712a45bd4b118a7e2c42051c53f01452d4e2a08b52969b064c5a6457b8a7a15ea2bcc53d0af115f629e857c960b14f458243b98a7e0ee21dbc53f076d099e2a08266877b14fc1de43b58a7e0ed21ddc53f0775159629d8564829f0fcc0a7441f87de107a200c3ed0801100e1f68402883b0fbc20e441b87de106a12fc54104bd09862a0826084c7150413142658a820992202c3ed080915a629d85688acf14ec2b345638a76158a2b0c53b0ac11df6299877c97f7020c16a8bd0808301042394bf9859e0fc414d850a97ef11ac0db81b50a162c261b38369002d17fe5198a97051229e2206c4a508190cf629a84a9067a15dc58485fe89030a6416641538902054c0e04bf5841209f45ce477d8a6e14d43be4bf3824e0f925f8c9f50226244a5f7c9a1022227ea47ec111022e23f25f6c4af17d70bf41a44be99376045c49e4be78a1e2f9623e85478a66151a2e6c6470b992f8e17d8b0e97c304543ff45498a6615220e3c1c708e527b64c9890b022a27b25efc4af09a90ea61b183cb075117f632385fc93d30f2c2b748fb91f6241408a89e891f7044408b88fa97bb0e0428545db8bb613ba5edc17f10bd2f6625784d097af12ac20e462f8c8e18ba5e9c4a50815165e3288597003d2f461ac8bcf979e007a5e5c01f17a205523b0c62d0ca6197a3a5c6130b5719542d5465d81f22f4a325c65d0c9613ba32bc09501891936329864d09dd168632a85a08c07180c5e587608c070f2c1e7874a8b3f180c32b859e97ab035c11e4bd3811e00b25e8c5bb0b292f3e2cb86510c092c36586828a979b03f401646218a460f2c1b183a90c4218ac2ef867104aa113c2bb4bcb879a1d1a5e4c1a904a92f1e1b2829b05952efe29f83b9076e11945df454b890a152a2f0c5e10bd6188a5e2c1a903560552598c27b1662094a2ebc5390206175a5e1c5eb0bc118d632386348ae314d42b884e704a12f0659a8658977f13f42be4bbd8a82158c27b825e97771484252856e97730adc2054bb78342092a5dac04b05420c6a5d9c2fd064d2ec6177802c8b33166400f4baf882e10f25d6c48d09a118f631e845497570f042b284f507692e2e29985230ae52d8e2a08509041e08445c583bc8cb70dac00b458b8b16196a333c34d098d186e1048b6a8b2314dc333866b0b22162c32c861b0cd32d8c223854a8c3319a430c45758a6a15d25d4c4a90ae92e9e0db810916fb09f45be4ba58a82082413e82609743119c5d04ba381ae04d20fbc1a303e507d60fb802303e92e862a0827f16092e7e2a0810d16212e7629880d704812e6e2988240872f035c1c8c39709fa0e425ccc4af08e50c161848305002d151629a854516b62e5e29a8521094a15c2207c3eb081d2dce17e8b72972b120c2a7c5110a9d2e4e0cc8193080118ee1f783f302f517ee2c8863b08a9173e2fd862b0b9d2e462478a3f947e05ea2c6c58d0c412e3e1e6853509b6151432c85910c32199c2f444db879a0bec254853509b6137c2b78b33074d2e3632e861a97170c2c00b4b8983622d962a0820916c92e1e18182ff002d2e162b78b339666186a5c1c1e709892e06211840c8c6718cc3364b7f87e20fcc00b4b7d8a8208241334b7b8a460f3c2b74b798cc217e632385f896ef0f1424b856696eb11ec1a682f700960c622c3c5870b42018a5b9c49b16852dc62508b6f8a6a15c25b6ca371362045c4944b6b8a62035c11d4b5b96b6199a319c6530c652da60f18b67811a07e25b2c27d04bd2d8e29b83a709be15225b0c3650a62035c1cc456f8a6a15ba2fbc6190cd217da5afc0fd04952d7630c8b5b8cd219622ccc6410b312d6614982cc8827104c0bd4b578326051c0b54b5583a6015a051c365076d028605180a10a152d4e101825e94870b5c1708a4296a303d40164b4f87de10642394b4d828e05a25a5c29905fa0b2a5a4c1af02f5292e1f683f1055528fe0ca819303b928e651c8a3f05b6292a5a3c82505aa209a51cc2e305be28e25a2c2e7064d2d0e2a081b108e52d0625982fd08e52cfe0cb802c816b027c05a4b3d813e03d405a4b3b85d600b252bca5709822932324c05700b2126c0ee45bb8cae16ea2ebc25709da0eb22a6c53b092214642b14445888a153432c85910bae1924128845109dd1116222844909de09442edc64d0ca6176a59cc09d01752c7e29f8b1e966f041c0858016966b19a42eb4b338b1619aa583cb0707792cc62738570965f0b0c00b4b2d81ae0e4a595c2030455183630c836105421644306837287ff0fb41ff4b298a62142a593c53f06020eea2f4c53509520bec2b784e5074d163e2c785e8964b08242854b238a96112412842a5854a005a590c53f06ca2c7e18383b4962714fc5894b1b84a6138458d4b1d8cd6176632e85d896370954224854696330bbc21f4b178a6a186430d85910b1619643358545088615ba58ac5a10caa1802589c30716230d941de4b0f8a6e0d841d34b0d8bca2c2e3348666961316343384b0786d60db400b4b058a5615f221dc1a90d0110e621c802b0875) (ReplayFast.packedGroup 6 0x2c2462e838f01a62cba20ac19b02d50e9e0ce8168854703743c880990b460a3e2d680c481e312bc25c848d05fa0d0c1a480f109a60bac1478609058a10bc1518069055a0cac01a805685470694117846f054609241d38b3b010a0782151c5410a7608c4188833104e60a8a1d3c1a50492086459d808503bd0a8e3f3888f1116214c43280e105c2020c0c08354851f182425782fd069212343158473007e0d0c07884d305d6069416482c5082a10bc62d8085167604b4147827d04f216042c1877d045a092428f850b06ba0a8c28a86d50dea1bcc29183e908fa2f94612865f0796193437e81fd0e250a8e3b187850a461dbc3c183cb074d0a3e32081af00ad055e29b85350ef504be273825081e312bc17e83490c561234267812f08e6314c19584af05fa0d240448343091a08cc3f880f1029104be25782fd06921234097812d00d6068462584cf06860a3c1888331097211bc27c850307261fc40a4815706562d5415186d08fe308cc1178bd68fd701d40398a1a8fcb03d410d824a8f2300cc0314653810201dc4a943578b5a030a1a8c35100360d5a315c3ef0c130a3c374444585c223120b9c14302e50a3e17e84af051e0d0a203c8b310ae102446643f58b3a1652147c48d05fa101c329837702920cac2578349006a18ac222832706220cc425c805702ae0a3c2698b5504620f640968233054611cc5bf8c4701260b4c1fa85ef8fde17b61bd88c087eb0d4430285ad07ea0dec3f243f5905e1fe407580c2854717bc17083510c0a16b43f3837b01c2030c04c8812851f0ddc0a481a505d610f411882cf07ea0fb414784730bde0b841a886050bda0a8c454837b0fd517be461837b0fe1055e24682fd02920cac3158311095e055c0f284d3034a0bac1178b3b087a0b3c06c83f507da0a3c23988bd1146216404182db054606042f741578376123417e814906560c44257833109721e4423988bd114621b416d84cf045e073c467885910860d440c283f70286055c2ce86088f23123417e814906560c4419884b907e20fcc1f688bb114221ac16782db099e06841178c570052233412588571082084c0c2814302aa16fc2e383508c570bf425780850691111617e84af088a0d22292c0230042092a222c48d05fa101c329837702920cac235846f0a4a0acc2578279010a0a0462984d3084206941758b3b0c560b3c14d8233045a09f41248c4d0a1614341af87910e3e11143834c538342314a329c281095e123432984d304f20acc210862b0de9178e2f185b298bb2c241c9462b8a422e5c319862a98ab13fc586c5090725194e17e84af0ca602241a44653899e123425782810ca608cc316850301e1194e0f2827904861b645868b9682930b9c32940f183420bf416182bd005a03c41c984f50a1214140a48c5518b70ab41954c598286055262bc1cf02d13156239834918a70724625414987da1004239850b02920d2401f8b0898a3154428c8c4f855a0c9a626c53b17f2194c2a88326989702240f94c4787e214141678349025e0e4a2cfc1b1188e167a624c0f70179311e27b8264988b2d6c2a74c438116017220fc4b302f2107a61dc51b04d6080c2b1845f04c9085e05882168af3082413f8c3b0af130ae23f8c2a988307f41294c3f804207e261ec2f90635167e24c826d0ac5013603e835b0b3e01322bcc52b04fe15e261dc46704cd30e624c8562986f008405b4c35896614b4164841a986714442a44c318a36158a617c20b02f530b628e850a98570a841fd4c2984062fdc5a94c27860a11ca612c54716b615ca611c52d0a15308617e8c058966301260fc51d07fd307601a80168c43040c3104c1b82ca100260cc20304c1144e2898548982f10842004c15804a0aaa609c165182312542024c0f89260ab2606c4470a8d2f3e101850a86ab2f3c1aa4c0b83622d4a604c03900ad301e1b083a6960f0c045834c0585920d0a58bc297055119162a38b5b0add0e9e2888645162e0e9c3358c048bd717ac3024c05889a15ba601cb5b0a8d0b2e14982ca9783151c5e0825296470f145914c01971a0e9a2f7c5ef003d2ffe24885190ac12cb62488b2c97a7069421f444583fa111232ac47f0ca92f261e283e2977312142a34bab85422b82322cb8d0b161912598c0c50b561622596c51907fd2c8e24b8560963711742b04b0f85fa0d0a583c3bf076919a617d83a68cbb0d941da465585420fe21a2c4650689194e14982ce8ca30be4587464f8a722cc2222c5330889191e2998b228baf0be42eb46218a721882322c5330cd1190629f8b068c7f14cc58d463d8a4a2ee231cc53f175517a61e685e8881b0fac206462d8a622cb2315c3eb17a518a60d0865c875314d41d446078a722f222a5c5330a95095629c825487f30fa41fc440b87d6102a2b9c5350ae5171632085c48b4b19042d245f38c82181a2f8c6410be5002632880088bdb19442f645c38ca2170a2d6c6510b5917ae32885f08b6f17ac2db45b58c5616d2313c6470c79185e32386448137194c04d45d38ca6174a307c6530c1d182e329862c8bc7178c31445ef8bc617ba2fac5e30c7117462f186168b8f178c30545c18bc617d22dec6270ba116a631385c68b3b189c2de459b8caa1702277c64f09dd115631f8454813716a404d401f8b3a007a2cac59b003d164e2ca801e8b13164c00f40098b12)) (q (ReplayFast.packedGroup 6 0x6845b3485f801602da40bc321055d0b6664d821d02ae0b640e7878f904216d63ce81170f990b6624c815705b213cc2b1856907da0fc41e283d5055e223464d821d033a18ec2da8371110d16d6230846906861e3c3ed42d98932055c23582d90b6a0774381c21d193516d624c815705b203d423581a1049608745b442d9893211ac0ab881703c20fbc1f885b5059a0b9c17484f30ad20b6401b88210e06217c3e642d987de0fc4166802505b1217e1b88784909b00d4036481787de0fc42da82cd0ea700ac01281f88b6b118423485b503420d2437cc08903f116d624c84f302ae15a423585b503c1176e2ed88730302217a2edc18f030a21322dac46108d20d24203c085006a0b661e2805882af1184234846b07da0fbc1f8849904de055c20385b501fa176c2ac8583197e1c04292824b02fa06840cb8ca1195a0b641668349055a00d4193805885b3234c234846106861e3c45a88d510de0b6437c882709821d4a37cc0e30df201fc2cc809506fe1f2e2d780c48ea70ccc1f78753103621340718bfa8f1f0fbc3ee87d30f961f2426087d10ea70ccc20487528bb7055c2da826f19361184234846b07da0fbc1f884f309322c8c62482af197e1c042928ca100b200d41a482cd0bb51e2e08888108f0b208c08888068e33209c088880a8bb71f7c230846906860fb442488ad11ba22e446d88c707ee0ccc2ed45b58b6a101c419826f02ae14942da8cad09e62c8c3ef81171972214c3d647038faa0444406470180521c0a37dc4c110dd1be637c8b3d195600dc3fa80a516fd1be640787f502222ce43eb45b5880e15641ef440782ae09bc23084690a0a0fbc1f884f3093203e42da86fb0ab2160c65f824b0c5a00ac0d08197059e0d0c37c88bb1196233443584071166130419987528df303e412583f1005611a41f68c4f08c211a41f883ef01f2092c01582cf0686292c65686f9117d1bee24c84f30b6a09bc0ab80f907da0fc459182af195a234438087190df6227c390c3710fa51c661f783f1059e1c0e015824a8e03141431646fb87da0fc4157846109f611a42828343071e1be637d86f9114e0dc43ed46f986660de437c46fb8fa20dc444e46f987da1be43908cb30e7d176e05886fa82af13cc24c881702ae16d61ed83d70ac1055e40b826f09e6055c59188d107ce0fb41f882af198622b20abc81704da09bc23485050ab2160c2bf83b507de0fb421c813d02ae23521f3c0f30179055e1f383ef0bb614540ab87190e061e2c3b981fd020602c413d8253023216d42ef415782ae108c3bb87050e361e3c1b081fd04f6148432688828bb7055c1f383ed07de1c5c3bf87010ede1e140fe81030a2e0d8413d85210bb6094a40bccc1102e33242ac8ca5195533263ef87f903a6045c3d64817998209bc40b85591992203c665c09f017533260898ca50f4d205e13784f3164602f405d80210016027c02c881702261eb2663c583087133164688cc386e21f7a660c8330ab220aa65fc3ed07de069421e80290495326e1f683f3193532f60058058997703740624cb98222205a65bc069069132d60cf81de996702c415087ce99630fb41f882ac995f066411c4c9f87de0fcc64f4cad81ea02f2655c7a7022e1f5a652c1d3194932a61f683f1194f0bb41564ca5905621fc144886e994720ac3d3811702261f5c641880e994303f401681a1033a077a64fc17b04793276085810716fd326e0ce816a910719b45cb47f99066220c144887486fb22dc465837d0ff132660ca817a992f027c64ac03716fd324e28c85689837147460d4baf85d62eba645cb571916324624a83fe975f06645d74c8f85260ab2646c2e907450e36183834887170e2c1c6850a9917051c0b34c89841214bc11d4c87841e06d412f4c85880a067c1ff4c8381ee02d263fc10d16c631fa640c301077e0ee263fc10d18fe099a5b1c50916c531fe23881b5036e190263ec1a501f2092a63dc48b18f309ac61844d9875e16343388b7a89af136422b84d68c7b0fac31e4c778a8e2d743344c75896a2c125b1c3bd061a2d8a601cc0316dd27a629189e898e72e7c086847104cd2d061f78b40964b15045924c71978619cc5b74c6f860e0d0a636c2010a6208ea635c10d174931a6162834298cf2dbc22782508383079c0e04b8388f62e0a546c1f51519319621784ab09a1318e09f83a107c931860a083e498bf18bc30f4c5b894209ec3be4c5385022c12626c2031656089407a80b6988f108c1fc4c3f88ee153a60dc495183530a62a08c288197004400580cb18b930960508be4865f2cbc2c4432988ae11941954325865e1174194431f864a0c7c2394be581e602da597c5ab01852c7622f84710659254e1ea84d48b831474202434b8b8216ca1a2c345069516f6258857c83db16542de81ec919f009c61f40078186001c0b848bd8a5622f23b2c4230ec9161e01985869187027405b48bd850215ea454c2d90b2d228e295857f0af5223e22e847103b908fe24c851b0ad108de11f84ff046d096e053803704b6043a445c0a70a1521b6100850a90cb027c05b485987fa0ab242bc5310725214e01b8058908716ac32b4841841a005a409c3570b4515c65858b350ae1179e2f385e50bb22c2c2b847e78a0e13ec11e477d8a721b4431385dd0cde15c2368c4e309d618ae5b78b1d04a1182618383bc8a3f) (ReplayFast.packedGroup 6 0x125c5d944939a0a0992152c49307fe0a94200415f82be005a6a3ca19121a044c4f84d45803e171c1a94d438802100c173829309260aa26a0ca1d133204444f94c85990a1a0a163c2c7002d34fe1428a1c990b079c3784a9d9546267c1b88a9c8ed70d841d6443199c20ffc1758c8486df10c40cd8400853b0a741b7475b8ef61d6c1e4876a9a7b04fc09a4d3b85523216642843f07fd32be5c9817a97a711ec0e14b19802633da202c401080a0bbc58c8bd3195d34e60138197016e08a2152c15f054934de2028c8502cd2a26544899906e229fa69ac48d095e0bf45f68343197e31d41954d2185fa12345f68cbf0659115617c84550c4e2f0c30f85d6980327a41b183cb180219aa626c03700b52cae1e28d209187080c461809f16560e9c11348c3840631340b48027033a230a699c06906892f065f38659166a2c2c287847d17820954273844f16dd34c60f284d69a5f044c1464d2d876e0ee41b68d2b861a005a185c36b06160ed220fc15b029d0c1629780d7059230141cc841f06d20c12694c48d06022c1c28284729a4f06942204c718cb2113c6384d1f86ca18b231cc365160d159e2b3845d0c71346600681af11892ef624c81b117790a3e06d828e98a3125c6284bf78a822fda68bc2e11a3133be16b8d168da30264677444b88961b42683c3c31a0d330603b8cc0998701dc6614c2d87da30b25edc08917b5343e0468d2699fb0bac68f4ccd860633f262cc2ed199918f60bf8c58894f129c31e4c65891231922cfc26d0b3d107e297841e98af066c62b47eb80ee1faa329c0830ca51036290840c8caf036c32b4cbf806a32fa647c0f310c931d61738c8e909b021442645bd850231d2293c5270b79304e28e8c1285970b9c1654b5985ce2d62103c2071a1d31c659a8250895b12b46294c3184de30c2315c26d17110eae1e683aa889309ec0818c7104a9110e22184490c552f360d08bcc9a4f066c0e781fa9a4b068c220421f81ea087a67bc2a919ee0ab2691c2e101061622690c4970ad1087e10f8cd2983f03842cb404182ce307c0b4403f811201b401f80409a3f105c1664065866e019268ec4af09a6346e22e83489a330cdc1a94d1786f20e7268ac08d19fd344e022804308e534461888ce09a1f081400b4d0d895e0bf42468472979f15045e74d0b85ee0c5a684c0731027168c03245fb8f220264409449f8b4216ac031800101850fae1f5849f0bf5341e1808497076a13d42b44c938922324a682c45f0ad133ee67d8326981f303c1964c4788ea311a681c4f7047534060458cff806e015a67ec053008f06cc0234cfb8936015c1924cf98956134a66dc12107712d2e16d82910666336a30ac5990c2a0e72445c345029233845a584b3069102a6054888a99ef124c2004cf58522337a679c2db0b3133c6174802c998300cc6604cef810203741974cb986220d4a42cc01310b103ee07d8cb899db03f466b4ceb85de0ab2674c2eb059d32460b38c9102d5339e190805899cb022c02c4ce38116015a616c2011859338614982e70551337e16a82b8806300c4038806299bb00d4042805899b70dfc15c4cd9846608b42854cd7834a092a66ac09f17f5334e05080b699a30b541998352999f0a541554ccd86420aa2664c1a50879331e259841c807300e401d8472851f02541474cc3866e018a42cc2ef10b1330619a8062997f021402b4cb9811600b225ac4b50af932ce13d81a90ae108fe137823e86830a5c157433f867e0d042394c4f804e00a420b843e97f703dc05b403f807e01b25edc17b001a01b25b4c03300c1087e10f8cac918b07740f1808d00b121e601e8b7e854701cc15145d58baa21e2446c0730f79218e2608826906f03bc3f148058f8e039c414479d89f6141c093812304811d961f782a10e6e1cd621187348e2f2da445582db11890fd641b8bdb108d0b66267843882af03ac07187d481b3055c16c8c4f194a1d94283846b02ae036413283f107da1264279856907ea0ab45fd81cf112a201441e888707ee1c5c08183c10edd1d9606c8c4f02ae16d640281130f3903660ab846b093203642da81e3033607822dac49902ae036401184f310c615a206cc3ed093213cc0ab82d908d6141c1f9876501b2008404685b481b312640ab84f30ad20fd401680d910c70f1442948439086162206cc0d90932055c16c83ed09e62fec627846b0a0e0fcc0f1816b0426089c07b8879112a1e7444682e50322091603c824487eb2fec62782d9093213cc0ab8569004a00a401582d307ea218a2dac1e302d6219411343f58eca06ec44a8879032203a42da81cf10a6325c41e83210baa221c44483f701020fd22dac8650b691d96235850707da0fcc27981e103ba325c3b24863989e0b640ab887910c6055c6278a4b00520b642798507100a044c3ce81cf044a02f2652c87910c70a24431441587da0fcc20a48c3816e089a3e6c08300ea1ef23b2c22702d51d8e1f683ef0ece1d943b140ef81de230a2eac7cd042a20f2122c5990baa0912627c49909e6055c2b1856907b2208216cc2d917f70fbc1f684f30932055c663856297970fb41f88816906f062c0c2883687eb0fd40ac4b6985c60b7c44f414382862f2a525c7cd02222012441c0f510c90b6624c84f302ae158c2b483d90b060b62435c07901021e8a16cc49902ae11ac16c81dd03c6))) (q (q (ReplayFast.packedGroup 6 0x2d745ca4dbb85860e62593c3bf164d30ce5b78b5b96b630ca6dac2fb1b6936e62b58db7821622f23c1c4230f050b3e17482ce9b6b12a46004db3829a08f26d8c2bd0689170e0068011021d05fe1648430828705fc0a140078b5a170c0034daf83a634521d8c50b01520ec40874dad85da02245e64dab9516266c1b88a8095370a1c54d4da9870a0d120fdc08d03f5369e24684d29b4b042c591426580b631340db82649a2f12bc5d64c2b86c60f243344c23891a1352244c0771a2d019603b8064885f122421741d18a4607425f4c53f18452ef628a8c2a971b14845c64aaf88d62aba32ac5150ca919361368bbc88a32fa452743b58602125c1da42578c3a188c3268bc308a2095a613c51b164530161838c048ccf11e433346ff8d1e30c437f43b98a5a0ee23b0c7610a8d0f0e1e08365078615a2155c2930555130e25084c2885f12ac2174483895e309a127c483049d368e2e885be9863126461845678782159a226cbc30ce6177c2c68363079615dc22683ae97bf122c2c18bde9637040c6a643b985920e621dbc3b7077213d458d41d189520f3c2bb41c5838a07442394da187360f920afc51d02bd300e2218c029b3f16ec0aa4c2387de308a1e1c4f107250ed61e183b50ac12d460d08b5098470d9461143b589ea0ed26accb5b16f52d8e66580bb042209825a9c26b16a6117c63c4b338a7206a417b8d5893d304345b18c7287530ea459989e89b3b146c1358c289b37344c087453d835211ec29e44c78a5e131a1cacb09072934c631785cd0caa070c2108d309b33119c0f043ff89120ffa695c48f03bd30361858d2b07692e36252840e8ed72e342c58c0d0ed5365e643817a8a27198c2894d95860219725edc19517b5210610588408777016c626803b0775364e6a584d49b2304340514d8f99661722633c4a905ee1df25fec58d0ce22dba5c2cce1072d069e2fc862f07d211fc0d38bfc8ca32e1432846278542189a5f1c3cd17c5301e25784d2889714d4225464b8a7217643254bd78796301a319c52f17ad13be319840e8897112c277864d178619b4633444b88a2112a6c6c139026a00f40364d8b95722ab41b889ae9adb0e4c1c883670599358e42681329a7f06540f9457b8a5215ea609ca53137e045c4a0464b896a192a217c42f09a52fde17e832a977f089410f822a9773344c6b642b185da0ac20afc15f0801042e08585810de9289e4828a29062a289a582c3d51a3d2b3e08d8682959303541b480aa958f14c45ea4ac58a0614146864abb851227da557cb7d021204145bf47058a622fda32dcb09071602aa313c6590c32353c1b0865f0c1e19842fc865b1879161e234850a8a8709f463f440585ca1852085c4050a86042c2c2453d9ac6095a263c4b3083512d622884eb04a1129e51783d91575098e1338263040609da205ca7b14dd0fae171859686d7045448442b7821a2df2152c07706a6161c300410b82161bb2127c2f70c4d042e2028705021609e428884770a8e198430b86350bf21964126853d0a86149c2958b05096a1b243748467093a093c36f82a50d7a0dac5ba8680854b1ba436483bf0c722c1c083830b0daa13d416882b7094e2abc210842304e61b941b6800d05490dae18882f7069a130c2638319084607940248c130dc9093e30c84770a66170417d824f07d5042e295851108ee151c332858f0cb22cd433086170c6a173469f8bb90dbe1a041408527096a2c143648465021603fc6408bbf077a1af41ea836b06ca0d3456386d505a22b241bc8ac482172c1424e84570a4e1ba42958c4104a61a7c273810b0dca10e421184c3159e0ccc2054d8382061702609c495182609cc0f04d3f8352079c3038d2f17a52ee659a861906c2040c6b94ba188e2077a2e2c1710b8a16ba382c4050a222e8438d852b04fe12d43ab87050d2e2ee432c86191a7e360c2e04705841206c460582670e0a03fc28986590c32170469fcc7f0eed2e862028ba10d5d29ee69f8a7a974336145d04d8982de2e025d0c6df04fe144423b85470cb218641b0852b174212d407f83ad05f61b226c3c14702f536160868ba0946b0a0c1448a349b0703fc5d0c2091741046614281189b03028405d4d7f860e0ee2202c4050de912ee1a68d0a862f0a8428a83e905f211e431785f90c4e195425d83169afb160c378411b8352070c0258607050e046a6bdc0d7026535e60818d6f0bc3178412a4d7786ca142a6bac39b1a3d35ce1d6845388a609526b8c037021d35be0818d4e9adb02a40874d698466087a616c2f5065927e608889f88cb704541ba44058afe1bca085c2010a3a0594202410799022c1c08581070cb5107e102841e834f069c3134c1b85da0aa22e0c36105f60eb220fc1af083d0c4e18984c6880317046b484009827304c60d8c2d052e35a26b5cc13183635a617782a89acf0bf41964d658bb2181a6b1c4eb0c4d35862968bd68387012c24381c29abf009c01081f29abb09f46054d5b9352248408b8a2c9ab3121c3134d57834207ca6aac197049509a60d8820304d20992605c2691815354e17d83ae8ccf128c3334d518a3a0a925d0c27f1742099a191c99913e60454488431d863a0c8c23943fb8a2a0a841fd8d4f86c2353617c83ac98bf00e402c48c5918a00dc0f143fb98be0fea6a5c08d00b9352622b8465064d0a5614a82ae9a0b) (ReplayFast.packedGroup 6 0x197e230845909a519561f783f319321f9a31bc06b069118d637d88d48c630fb41f88cea8c4f130443a461b994a20822bdc3ed07e607340cd8168847313ec2838238880720c4431881c847308e4092823c875721141fb88a4872b11a41f6845907e20b1e19682ae841f029443c40cf815e033c125410997ea09f430d819701ae14c410483ab01fa083c0848105058e365c07c824900522abc63985410c5a033c62e839106ce1c140a3839518c60f7c2ab862704ed083e13e861b01ea03f45fa81970412035c133820f159206dc1634395859a0cfc09c42c78a6205e41638394875709f41d5840307561bd2206c5ad018d100e085857a87572fd413e861b032e092c0578aaf0a622f3c104870516fa0424584817901fe0da42a0816f18e6100c31a86df0dd236f41d585210a221af4364876b1a1a18c4376840d170210846a886e48c6b14c413e8d9d0de5100e06b827d0a6208245fa816f0c36065c1258d9d18162abc0578c29179e1c145be8109161205e432a81390b1a19c4331861f0c6a0d9c10c8c730c6e2e342068bbb056610841c8839f005a33dc03484030cbe1b2c1e686e08cbf152c5f3867a8c6f2fd40578aaf0a622f3c104827d0e0a2df40848b0902f2302c6ce86368cab1634331861f0c6a0504016839f07220acc5c686378cfa152c375462787b20f1c09c849b067e2f6c42681de8c1f16bc063420f841e05ea2dfc01502f20b322ddc4571a35166e3d687df022e20ca2c9c8411651163e57b8977066a2bb22c3c97306722ba22bacafd15de0cd44bc45739276282408a89b88a8b0bec600449586162cdc69643b7821a0eda0aec49502ba346229ac49b176514ce1578c751ace146e65f83448a1b016402e848f0071137e1438aa8897712642b44475955626a41b88ab6842f145c10b4453847204ac11e444d822e246a225c3631aa50ef629f85870779110e1af852308950ebe13d83cb0a460d8c08183af089a114a216c2810af5106e1f783ed087904be2c686710c462f0c097440f833e05a2107c20f036a099a1f4c03916a90ee62ab8c1709890eae17d83aa871b2c2c5b843758a7e35da1a7c4ed09ca137c13d8443180631c42a3431b826a00f409c4317815e2efa17ac1931a710a560d48d78849f0f2425d40cf89ea13c41d080cf0725088e36783cf0d8506f625486a4825f09ec09740af84461abc1278b79037a36fc23e8b8f0d9209f46058dbf16f211f4057851d0a1a34d45f386270d79093e36f82230d5e13d408683bd08e20ada0dec1bd0de9088e0de82230dea2de46df847d0a1a13d413d854517ce19645858b35025e1b7c3748bd7079a1b541dc86c8825f15d42b9844f025d088e0de822304f61bd2111cb79037a36fc37a8bc11b7e13d407f8b270d7a0a845bc80af08fa14340de86f50a8a1ba42558be70cca163c33085f9077a0bd4111831b03ca34ba111c45d08fa1d8421084d2837b12b405741a7895e0e320b8c4f509e20e620aac3cd175102be0de84f5160e02bc3648b7902aa30143768dbf0dd22f9c330862f0846195435e41558dda1af436a8db7094202bc27a81550c121b220aacb79172a36dc291865916162dbc086814584f61aba057cb7906ea36dc6df84f5079e02bc3b38b07062e1c9a057cdb706ea0f3c2548dbf16f211f429a83e9042613d40578be70cc218bc2fc8635028a2c1c5cf87370e360a841278655177a342c0d5818b05c62f1419985b90b7e166c2fa842d0a4205c4207414589ea0ef407f8dbf062e36fc5cf853304f62f02057c3010d7a0c0428e829505ea11746db84a91b7e2de423e856b0a6a0fa428d821305422e5418b86610c5e17e41278655177a342c18d818b05c605141a7804b0d2e05540d385bb0446164c2c280af13650dd61ba81bd837a1b7a1bacdb70c6e12846df837516f2106c18b8be70cb22c2c2ba827918ee1c9c4f4827b0a650c5e23a82a1062e2e522b7c2a115b914ce38886390e11106e1ba8b7b0cd6162c6104375894236fc28e851b0a1a13d4278856f0cde19b4335862f0c1e162c32f8b1f160e2f9c39d82a10caa108421185330f121da4259835f08360dd463a8ae307b228f41c6811719ba24b232fcdbf0a362f9c3ac456f9b7e146c28685750ade139429187570eb21d1431c872305422e5432f860f1aea0dca3abcbbb04f61d5c60286e88eaf150c38846379b6e15ac6df851d0a3613c461a86610cb218bc5858bbb0f0e362439b82a10caa108431b87570966106c63a858515c518de0de87770a361e346db8dbf042613d431b4d89837a1ddc63bc4f5160d30d628d878d18432f9c6df4637895211f429a83e9160e1cdc15082f7172a198432c862f0bf2093c5858bbd0caa342c18d8bbb028a062c171842d0096367c31b41bd8a3606f437945338842108c61a8788837b36dc6df82130a1a11f45f38bd70a6630840de86bc9843189c39b453398ee14cc6db86ed1b7e2f9c61086610c6a13dc6d182790dd22e742908d889b4736fc610847d0a1a15143744c779b6e30f636a8bd78a462f5a299cdb71b7e14cc5bcc51b0de514ce23e8b8f0d9112ee1b08c76862f2de425d41bd8cbe183c33085f90c5e0d8423e853305420c5c5de8655187a0dd41b981450852109c0de80e702aa368c1ce47618ec219526dbcdb70de936fe28e86e48773035c1dc444185d6067c2204dbd9a9e)) (q (ReplayFast.packedGroup 6 0x62443988470e0a1052211c4230857017c0df811702261f7431b88148847017c1ca81bf02e6111420184230faa32c4014886502262032211c05f00f206fc08983ed07e232c4157802906220f141df847d049f0fb41f7801f0c2a171c2fa835b06a612fc211842b0ee61e2428a824e88471e0c2118511049e1dba23ec7d310ca202a201c11700bd0b1e2a381be841f06945d84173837e0fb41f8845902e611a416341738806083c02f8173101e04443eb4173917e118422c88911b5e134c0b94403880602f423e821b112111f623e820f037e118428383ed08b20fcc279859509a6315c28782248b2b083c45f88910ed605ca287cb550016184a23ec0bd080711f40df43f981d603743f9439581d603a443e435582fa18ec1fa432f810222320b9c6350dd9017e0df835502e6083c02f832f09f61184093857d072a197c1d3c6970f390e5623483ed08b20fc42c280d9197e0b1a197c17307b20d5202fc05f06aa05cc1ec87be841f18c40df417380be06fc1f683f10f6e33ac1ca83f1104e05cc03e879507da205c4154173874e1a5c1078831104e0b8c40c818b065e16542d4881b1062062c1f68c750e4e05ca197cca91052038441b420f9062209c17187c707f21e5403e8403041e0394073881f1b5a20a2107c3a7103220c40c58be107e60fc401e820f002e1f8c049832e88070fe441883a708c211ac1f6845907de100c26986eb03be1a443b08692884b0c44157441b8d2e13ec283824087f33374190882a874f0e542bd8820872b118422c840306f3134c3764355906606fc1aa8ca909f61184234850507da31d41c783431172231c46888db06660de21aacca907b90d1e31388dc84730fcc1f88035002e14142838123023e02aa076c46107da11641f784390836135202fc1bf084a08e402f8bcb1055017e02f846108d20fb41f887950dd201c465488211052151c38d8a43104e0d1c41282af19d6207c19a8311106203b41aa4239884a017c0df846108d208e41ca8ca90a8e0d1c330850f01de0df41d383f88c5f237431388c68a1f06fc02f83950a8e143c330846908c20d1c31781bf19521cfc08a87a50f461cdc3d4473f837e32a43e987db0faa1cde19a83788cc3151c65484fb0a0a0e3a317c7a1022a1f422a3c3ed18e9143e0df83951016017c4048335101211a40df8461068e32a440684fb0a0a0e3c408837986f20fe211cc05f037e118423483ef04720d245ac4239884a08e223ec029196108e60df847d07da0fc42878ca9102e203c2a383110471151e31788b11166151c58a84888c5f22fc66085a70b8e1224464454780ee1e42287c3ed07e2205c469447d87de0cc45ac83a6884b1d5c212847d014a06fc230846900be0d243aa850f07de06fc5ac8ca906f9143e3eb88d3117e1fd432b85af0b4a019223ec1bf072a017c0df846108d20fbc1a48b5908fa0e9e1d388c1066a22da23ec1bf19520fbc5ac850509f60e3c08e837d07f306fc1ec873707f10df61be847d06f20dec3f6447d91660dfc3f943f988c20fb422c83ef0e7e1d043a3847d0a1e151c330862f07f21084211876789a21bb2212c75700be06fc27d846108d214141f683ef105e1f1c1a4882716b201dc19b8825168e20ac6548829071e039c1bc873f0e820f9441085590e8e11f42878be70cc218bc1fc8423084a2f423aac3ed07e200dc1908c1519cd02960528c9486ab0fb41f787550ea2108c21283548eaf06fc31bc09f0c2732c401480b6874f0cdc19c88b084730fc40df83ed055d06fe45283a7037e1f3c3bb880719aa1d9c31b81bf0f9e1d5c453846108d20d24450809f047213ec28283ef07e202fc1c982d1113a33bc30985ab018d1dde0df87cf01de229c3cf88a101fe141c27984fb0a0a0ef43b387e90eee16bc2f988ad113e0b84040810b0ad6221c2ac83c70b0a0c4425c835a8ecf06fc3b387ce8f3f0f54456478d80162f923c2c85f00ad1dde04c877701891d9e06e863781de1fa211cc8a708c211a41f783f106ee0de444e82d10c6e2dfa0dfc1bf10f608e4433883f0ecd0e9e1d38822847308e43cf8117107e208a11cc1bf10f61e1411c87ba8f0b1e343c247bb8d2e21523c6cdaf110d1e1e07c8bb6837f1f9c42a88390f0e219c0c0883f1046038c143889b113e1e343e285970b4611a422c81ed037606fc45688870f3e32fc3dd8b69100e313412c83270ab209d241fc8a5074f0f6445641bf87da0fcc0dd81bf074e20fa3c3c8631046023c0d0846108b207e445283d90f0e1342431c863022e1e7a431c1a1011a221c0e981f29073227c041807700fa219c3dd879f0ed2221a3f3c1970c751f1616983ed07de332438b478d87da0fbc25c84c1087222aa3c3c8a709f61184234850507da0fbc664889f05d60bc444e8343071e22841bc83330d811dde1bb83ef07e20dec1bf88a1059e227211cc16f048608e220ac50709e615ec11384148ed7074c0fa4769806a2d523b3c28910451d8621186ec8eaf0fcc1f8803d013e005a026c4c100991cde1f683f109e62c8c15747278e4e2092222c44505ca0b8c45d4445888a2332393c81b081220c238dc21b19591c4646e88ad07ee2122384c2f108351c1607786548dd31ba408b81130f89106e0d1841a8df7074c6ab46eb8f2a20740df88188dd32f843e34697832a18ea33ec19902f5198e0c4818d1071) (q (ReplayFast.packedGroup 6 0x20403988e48eaf03a406e897c8eab021401646538fd6194c4ad474b83360684114474783ce19e23a0c0df13051bae07186ea8e7f01d44aa473785ce00b2393c07500f62382375c0e701b6272a374c0dd01d62602373c48d17651b4624c8ce503bd183e679860e8d272cfc5ce469188b211a419546658cca1a440c7818114d51a463328a65030a29c2332c1830322063453343eb83220faa1cac8fb07291986089811111e116a619c85a88cbf0b5419985a88c8f2bec4a0831515c1127e2ba8337066625ba211c4231225104e1368b7687fb127c2c442ef8642214a0e2c14708260bbc1fe8b4d038a2e1c667463d88b215822fcc31b021d14f649e8a0d022a26ea25ec13b026a021c0164319809611ec0d482f91ade040c30f86230bf217345e18319038612f429e4637833200b2306c5150c1a353a226c44d144918d649189ab022e28ba319c37b0231121e4fa8a090982284a215c1a9090e10aa249c0af040609ac249444d889a268a2f0c317015e009c0ce8cd3044d09862c18c7a842308440828260862712840d481e704f632cc1c7877d0c860c4a221c51703fa110a0cfc19f034a08a210bc4a509421b9a0b3c21902cd0466070839d0e9612fa061c1e70d7502c610b80b10231001e10082248007060400385a300c2000400180c284a713b4129438f835212840f38d8f17a50aae155834105620e3a2e0c5e10b8118c614088a28c4f064c6c3461386362102219c177086618ca2c5c05b00ba002c61b44e184f62dbc33585d90b16152427086468a9f04fc0a0802c865f153c5ae8c2a861f01141874163865e009c01580b7017a004c0b182ac85eb02bc17a447f8a060d1a19dc34d06750fee23f83fa8beb0f14682420d841a2b22112c0af044908ae057822a844f02bc11345ed8a2a34c229ec5390a79147605788c2838311ec0e044018a3a10022efca3514f5176e29f8d288b8b1d9401445b9839e34520b9c08102e516a606d809506fe00143e545959212292418a8a3a89472c1c64083010c720b2c5e382e9168a0c941ef849b1a0108a6057822885af128c49b82d71261128e16a82e112650ae64208b9c800b16942f88063000a0ae221fc025004610fa11bc237185e08ea1a3c0f7068d0cee17b84a30675151e4d78117124d14de0078013021d0a0e29b8a370506288a29bc2891535143e07080df154512fe07080c4888f177c5e1858d0cca0eb4223854e88fb115c23381e288ab11c419544458ac21264138442b8a6e1152212c4af18dd108e08a89f487670ecc087441b87820f8a20ac4a11705100e2438bb486d726441b589ea874f126c0ef439591d62634089898486eb0b341cc43558a6202bc100837485570b9c1554347989202bc669432f804e00ac05e80b7015e2c62127c53b0a8209ca11cc1c9181100660df80190fc6093c014829f08d211643f780770f66337419383d90ff5006e43780750f7d0066197824f00de00641a382390036355c197824f00320d1c07c850707da0fcc279801b18ae074c1158bb686a7331401443478caa0064197824f0472006a00cc32f049e01bc014829f09f6118423485050a0e0fb422c83ef09e600645f2800b00b2015c19383e706aa08940e983d907ae308c1c984390dda23741a383530ec50d56127832f00322f94037800b00ae0f9c27d850702c2327a1a9c5ed11750066197801917c9006e3e687b900ee21a200cc32f049e006400d806f00520a7c27d846108d2141422c83ef07e2002c0498059064e0f5c1a9834907260b441be80c50b5e16cc2f885d1073a00a4459835511750d4e037824f08d61c0c005871b0c921a5c1a943559696232a1a9c79d065f093c0df85050a0e0fb41f983530ffe02641974353837e209c0df807701061edc40e812d08350cbe413807701061edc40e82c7197e315c05581bb065e06fc40c869710360064109863d165e16e2197ccad0ca90b1e1f983f11839093e127807b00e201f40df88270f7a0e9c434424f837e1e543d1807701061e4c1d3879a837f21ac0df8081065e1da444440c38b8a030a0dfc07f010221a20b9c2d50b3100a60df8ca9037e0fb41f88ceb037e05cc1f683f1102e00a202fc3ed07e6176c62b83f4805300a41278185058e017c1a9802902fa18ea1a9c7c9022e1e62127c029049e0d5464d821911290b1e014824f037e05cc02f83ed07e2205c07a8865082a1c0c0c5879702262002014c24f088a017c01488bb058e03d4432880d0da203bc3f942c7805206fc0b983ed07e21f54157832108061e92014c1bf07da0fc421281bf02e6017c2118173037e11141278395058e00a402f80eb085612fc1a9801f0b8e044c23e87d11106202223ec50f01ea32c423e8865004a00ac1ad84b9098207e4401450f8fa60ccc3ed435380be03ac00f85c706a512fe5e581be885705cc0df8445058e017c07583ed07e2007c2e38403102e0d4e3d187a119a21ea2014c05f01d606fc1f683f119620abc014832110d6007c2e383530f46044c08b847c884701bc197886b006a339a1cac395082b10ac3d54395837e2f2c0b9424f837e05cc1f683f1082a108c12788170f55093e0df8173082a108c02f8395088a0fb41f882af06220c843d287a301020f141df824e882b11ac1f6845907de0fcc0be8415031e06440c5818510c220ec42781690af628fa20ac881031a) (ReplayFast.packedGroup 6 0x4bc1d786e0801309ec2c286cb079e2b44030873b00121bb2030c301077e336c1f1400996f619bc30b85fd0cda0f3c13d852305ee11e41a6833b0cce319c261833d056a07a40f581ad035601842d1800911520d7c06080ad020207fc04d438d8a460e34334847709421a941e785110c8919a6452870c871b09ec291838d0d8e12a461943c98792112a289c87916e1094e1298d7286c70d8c1e485130cd1230608f83488a27163428948559ab22e52325c26b171114e655c89dd06f62b0228bc35f0a2d095e29c82568897040c225438d987e148c1c68658863b09cc1ca405780ba015c18f831d091a00ec19345178a2e192a407c82b10aa203a45cca4b10411fb64d787ed146522de1b58559072907f65f88a1e816307f40588c40916704dc1188132840b09cc13a820502b608a2455c50509f622aa458c4510ab218d2456c803143d22ae2838c9d0779229e2368348914b2d6c5bd48a3922a267408a89f690f311dc62247d58fa621e43ea48a18a7e1174232830118bd1a4637486eb131d18de1758c4f0c6d19960c78664886f00a414f8690843b08741254435886e10d40164895995e2d5a3cfc45d08ca134a0bac4fd0a1205d23ccc2e505c22be226fc4df14f11d8e3cc890c8c832aec4f843078a7e0c1c32088948dcf228425d420f8dce083c2f444d98ec61e7a17dc36305f61362450c4f11a0521b6057886c8ca31284328464b83fa192a44fc4a10751075667f852503a922760d780169137056c18b4895891e2e6241cccbf00b600ec1a444b19382250c08b8a5480f7314c06b84b100f51d6e5088943022a2702001c75b05122584534800313ad1e563ca89568bbf36a441c41d58bbe075451040ed88c2116407684d0881703f45db41d58bbe0754205488d88d23274588488982f2005a0f8c1ef03e200b2309c61304751db609c825902651ca639482a10ed917a62468c068a930b0c42f44db89b6152432c8619161617a2356c27b0d5921f61148276883b21f44d04303860601b21bac41d06e921d616a8874910f26c449481151409108e211899a91032c44589830d00d908564c189d913be27444e982db042921f608b89189007200c4cd487b821209c243cc115090d21d632b80050b5d19960c581910cca2d5c52d4873925e045c4d9486b936a045c49a4869908208ea433c19503f10ece02283b290c712bc65b431388f20c4a251c3bf0945161e04585868dd3038c374485f895e2c3a0b3c19d02cd11fe27e847e877314641dc465b8022196a42ac1130f4d213e0168207033d05d60ba823c908f09bc65f463d89e618f241fcb1719c20e620dcc1af03711c9e12c881a8003018c00080c485070a0c3938a7c8f0714ec136878290730d145ee87ff88d211841a447838ffe043a295c7830a55200650f895900ea20023f7cae50fde2a0241bcbff05da0ab4158483184f61a8a3adc9cd12ae000c50a47458eb6088e11183cd07961d1229accdd0a6a32fa33bc1e70ced20260488808904b26a4516811113fd208e50689bb0222293a0dccdb30371207e40f8a4886130c24023481f936e045c49c47c9801a053432447358e6a1cc22c3ccbd17c90ce619c8ae68aeb1f2450f449f893e161c2ba481b84ea09cc0ec8228903301dc32f480780ee020c4af47e790a604ca2a3c54714651f1e40387c68cc327b433087e7131111162228272902f2ab418a8926902b23e408b8982902306240c18a58901b238447980031201202e07180dd13050ce619c8970901332d401648078faa045c3e94803822e244a400ca1f12b2273c0018a168fff036405447fb949a24ec08b89b88fdf130456c42ad864a125c5ff832d05fe0ab23f6c11114051fae06d80e513b11c9e50f828514e501fe03f87268fd3045449347e7822e23fa39fc9e713aa13044f146538ca61cfa3eec07500051efe03a87be8fab244c4a284c1127513fe27f80aa8fa7266c4e184c113711f4657d87cf951e130458147a383a6352a1b5c7a306d51f3650389b70222292238cc7190fa51f2e4df8a530222283a131c26304e91f264cd811113e91f1e52b8a1e8f7b28643de89968f8b0a2453b47a98f5229423dfc0df00051ef608b890c88ab117c22a4265864a003c1818c0e8407080c13247bb8f7628723cec79d14611e563ca89488f77244408b89988f73116423483268f67096413a4641835e19023d5c56b02151e2601587888f5324fc08b89bc8f4b009401083a28f13009c1d1429785da0a5c67b41d5850e2a620e3c1d5038d14ae295878914b6062c53847a391fa261c08988ee8f43213409b479f96862ee23cec925022e26b23cdc997051226723ccc28912291dde3bb8a288f2f014c02a8cfa8ec7115c6cc47578eae1d8a10ac21502851e5608b88e68f270804114477d83ce1a0211bc45d174101ee140823680f301e403d47638ec625ec06f898a8a571e243be407980fe01e203dc079010601ec48342378a5608da3bbc7771525194e03f86528e7f1cfc329475781c61d5a39fc0830e7d1e260c78187031a1e0c52f477d8efa1e0e0be8c8b0cc91df60c4819114b91dde1448a748ee70654016476981ca039c552407180fa01c44b9476580fa0204485476381ca038c06d89c88ec321dc43a850a80f31d8403c8081121d1d86481807d143501ce039876100fa01dc4704761920e01c44aa407380f2))))) (q (q (q (ReplayFast.packedGroup 6 0x88c14e82ed05f61b1a08dc1ad0012046c65f827d026d046e45b8b3904fa2e9c098806d004202f2086ca1d13e6044c48840b5944227e44cf409b933e288408b891680b706b4004805b0c9609ac0578b2b04c209f45d38b65174a0844643845f08ce11c428e834302be0b14218405b835a00242a081bd04ba0a1c02d827d04122d945d2845f0ac613c40e881ff027e0474183405b801206b412e81bd023602d408d8ba704fa043404d80ff020a016c09f811d0362085c17b405b813603fc08d81f50a820a1c5d3805b04fa04341418b3d115a12c45b6856d053a0ea4176409b823607d42a08287174e016c13e810d013602f4211875b053a0f2c17640b5974e082413e854104ba0a1c0de82b5020a0adc0a0813f023e047405a81b1060e13c40fa8c8506020522183c24104761c0459f41498ac20f5c1a281491b550c062af8a8e8363322466b81b0856f06f412e8541050e0ad466581bd04ba150414381f5190a2e9c02d88ac856b07d46428ba700b609f404d80bd08450a1e15a82b683ef122c2578bdf03ee134212ec1bd04da19342cf8413024207440ff41bd8c5606f415b827d174e016c12e8b65174a119c23888c10b0607d418082b716c60d0c2268149050e289c061430196c61ef212ec5590c5606f415b8ba700b609f42c1810d03ea042c180825d060e1b7c1f3853d07960bb41914307826a2ce445b43018b06085c0868b7d01fe0bde36f83a90da90bb633b86d2853b1d1c36e41e98f76320c1ef41bd8c5612cc13e8ba7037a2d9410881e8837b12cc297827d0a820ad441c83ef021a154c2ab8559164a0a74238825d0136334c0de836b19ae32240918348853b12cc1f7854116fa11cc082829c857f332c6ad40c3818619d215bc497078a17d46b381490a350ad62598497078a2fac5a08cbf163904361e0810d1afd0a9e1e083b6835b07ac2de81ac84af12bc65f8bed1071087e025872c83d71bcc37a8009187a09f463f86de83d3321c2388c69002d06f62978ba7098e331c0d882bf02ee041406884bc836314bc2638cc7058a22220d6cdb9035a06c415a86f6835b06c40de81ad03d21b6415386cc837b06c40de86d90e0e0d8c36641bd835a06c6004825700120adc00481b10a8607ac6ae821f0cb22c2c0de41b18362002415bc5430ef506c600485430d9e22940d8827718d61b0a0d8c1b1056e1b0a15ac6cb1b6a1b5a153c32f090a1a6212bc5430dc1087e2a5868c83d7150c36141e99aba00220decb7b0d9d046e245821e8013002435740fb87821aa2058c52307961942004c11b0b7a0022030c1a90386172430c8b350bad00260308009023606f408181eb016203ec6b7861f0c4617342db8bc3159d03ee05881e90d7d02c60de8499186202c439e83c50bea359c5e483dd0f120bb407d40b1820635bc30e86230ba616dc5e180b10d4107ae08580618012046c03086d483d3309c1388b76834f0be40d3842a80c301840dec1bd0ef606f40f4848b0b062f7c5ec81a303d6160c618875f04f6110c34d41e9837a07a436e41bd83d20f0458f84f5037a1bb210fcbdf17b2068c0f5c1d103e507a60f486df043e12e41e0823f03ea07ac642810b151d087e1e0823f0616125c2fa8d671a0e14cc1538847111507a636f83c1163e13d40f484450acd07a60f4810a83ff332c429854683a31e94630411b8d5e0024318811b001106f624585830ac106ae10f81c28093316c0248c2c823706ac0de81d10d9a1b8c6be8d830206187c30e86230b9a174c2db8bc301621a846188c270d06046c35f41d183a207fc097cbe3079a04ba0ffc27b03fd074636e86cf0d8609ec2c1852309520744337866b0bb2145c25a869b184e30c435c8b330cf106f60d583c1037a0ed4640858301fe35f435686c70da62dec221866b0d3a176411f86070cfd06f637a83c1035606f41858bff055e095c35e86d50dca0f3c2b742578d6a2eac36241bd8b061bb20d5c1bd03561bd210fc5cf16e907fe36086210d8506f637a83c103fe320407f827b0d921b540de8b7b047e19ac6b2868083ff0f040f481eb847e1af4189868083d309ec0dec69f08861b520d5c7450d921b5436f812f0895069e26e81e8820f28cc49381131405040655c8aa9156a0b845f9812112ce0a9450140cd895e143466e88a680130024379406184f61882004c0090b7a018204dc0cd1a79018637a86af00c2002436a8101013612bc1df85db020e06bc69041018136148c0d3842500d6337467086bd02022e5432c8b3504f61384227825501fe1824282830704ea205c55a4101884a33840d38cdd00d614fc29186bd172a196459a827b09c2113c12a80ff0c1235fc27e850506da0f641838275072a289c10f80b70226357c3b1409b8dbe09ec1e5810080c31abc37a86ed00c21b52004c009095a026a060c103069e09ec223863f16ba094a04dc09b0d62026c00480c10dee1b8436b86cb07921634338827b03a1026e00480c101361c7c38981ab037a1514387409b81361bd20f4c4e909c613ac12b83ac8137026c0d6c4db0d91026e06086c301361b3a0d5c4db0e1504062c88b8a81831bcc06086a70d6604042468301077e128c196884d0d4a0f3c2c741018d46215435240c18daa1bd4364809b8a46026a004c009117a1eac004409b89521382030c52304f6144a004c6d50dea0e3438e80090c06) (ReplayFast.packedGroup 6 0x27cc53f81030e51057e0af81030db502f60eb802f028205ac02d813f07b618b41b3839100f616142ab8553007a0ddc05e8c7d0e0218a41258211833a33dc108821715121304376421795e226dc1b88ad4842326f4580837115bd075e017814102d6016c298813f07b618b42848307024e09e40848271072201ec2c28553016a090c11e816f10ce0bdc0a78d6d005605ec5ac82d3169200340a3852b0da2090c01783db00b60e44159807b0b0a00f40eb8a8902be040c36d81c90dc5075e3558da50393085c5cb852109dd057e50389c712a22834041850f066e0ff20a7c2c102ee153a069c79905c62c0205ec9d71542267c551850f0cae16ac54e8b5918ea1cdc1b7817d1a4629ba05ac02f023a016c1ed8121028204fc298815e81370a0402d40798932125c626404d85c20b54575402f807a01ec02d83df18920e7c1d080b51ab60dac228881f009a2edc04d85850aa621ec13681cd0a6e01e4095812d0eae01cc2988323005e09941548c111a4a1ea41f585a319861e5203ccbb705ca016a026c03d00b60f7c05a8ca318920dac6ad83a1073e0c0c29d85530aae02f40968259012209c402682331942119c5dc404d86d6356c12c812d012200b413881bb0a6e04ac2ab80790f76207c02d809b0eae0a242988323005e010c13281df10120aa40c987a90b2a28e4026880c817b016c01e83df189202d46ad830306d6035c298810906360c8a05cc38517b902d602d803d07be312403d80b501721dac41240b987be0e7c1d0808d0ee634546d788530392075c0e785850976324c27884f509ee34940a780b9017a2e1c095879718ea05c205cc39f0026034c65382fe816b016c01e83df18920c0c29d80b9104a154c10880b519da2d7c06b853117460974106819d026608b41638535052e142a108c211007a0f7c62480b90512350205cc30300b600f41ef839f006e02e42928b5f0a62042467f8853033a14dc1918326817300dc108830300b600f41ef8c4906ee02e4095812d0eae194c29881091ae2029c1b48bd507320bdc1918c9313b62af433283008647154c3c1827086031ddc3cd82e310850bee17d8338817300dc02d8531021202e2108c3030a76016c01e83df18920c8c10888250aa6155c1808b5f19da035c12e820d033a04cc29a82c7052e3362180c05b07be312441188250a76035c0998cbf19ba03640e5825d067e0c02108c03d042228b2193c4bb111e314217fc5f51a920c9c17f837484230c8c01b83030a76016c2a982591ae214dc138836904210c8e02d8ba300b60c0c01e83df07420e7c01b8323065a14940848b3f0a6e0ae2196c16b02721b9c65f432380b600f41ef83a1073e096c19185250d250c8e12d8b6b00b50c0e03d858486031f346a08083016a06341888991148a039416a83331a890bee199833712d90b9606b85310c25082606b853104110b7e375869101c225ea162c2e5058a2bcc16f8ad285ef18dc20b843e85cb0b8417b418f96b2063c195802509010ad6584851f09fe005a104c31b056d066e298827c831f2fdc181832a82d7035c02d403d80b6035c1ea805b056a00f41ec8cdd026603ae29882e4807b016c08483d5056a016c5c2805b01ae01ec2c2803d01b20f5402d83910aa215542ac853b07b20ad4298862d01760d9c1b488b70766366c2e184d908fa1d4c0cd816b1922104469d403d80f60f5402d83910b0a15442aa85590a760f641bb85310c5a02ec2848505116e03ac10483b10b8600f469b807303ea1ef417d84530e02349c0c742fb975e063e0c7879c856b01ec15a42f785b60b8c56d42ed8c2a101416e8ad685cb00dc08482b6858b0b741728ad6831f063c2024209841228aa15bc5c318ba034c08742b5878a1612143c0bb072a0a06084827284fb035c5868b6a84bf0cdc15240eb81d626340738a2a81d703ac07189a684bb035c6b142398b6a2082111c9c5129e1efc4f7411b93fa269408a891c81972694065811a843f2f542858b09028e1f22108c0d90b2508264d38117123d07fe0d78b0883d3104425b411382261902065c117123902f62b48d5b09ee00dc12f810e817702f405d8c4901950756170839c80f7016c2de828101ae14a403d8d8d07b604fc0afc3930a120c1a03dc2810a4e16f406b8529004a008c6b68b5f00f5016e02d815f1179074650089ab022a248a0dec08d04720c7a0d8c115135106b62bc800882bf016c2bf81ac829326844fd8115123104c60988a02826f265c486811513e104c63f489ae823729242ac8a288227044c3b1410d8bee100a068c21f0d1d02e629b810f01a221a202dc1ad001202e4153805b0d921bd436f8db50da902e600481ad00b618ac05c8ba50216043408d8141027e0474090820916ca0c1c22f84f10ad1046e6658d5b19fe1e941ef410d974a18ac6358223078a0f646268ccb0c6902e60d685830012016c31585590a86042c086811b0c56160c2a181370a8615642c1862b0172046e1118a8c817318ac05c8ba719c502e609f81410b0618ac05c853d0efa046a05ccb390172002c036827d027504360858009035a016c2a1862b0219046e08d83cd07961d0a08dc749079e1d72086c1ad0ab2160c00481f50236043412c81d5035a160c0fa855903d1043608d81ad0b0607d42ac8009021a350465f8b3904fa04c208dc1ad0b06046c09bc0ff0efa)) (q (ReplayFast.packedGroup 6 0x16c0018377152e27744d7802f0cae16cc2e88abf06ee0f5c55c81d51569008602d828100421d5c04780e50006016c1bb81370a8e343c0468abf0a8e1fb451989dd135e2984177865703122ad455685af010233ca047c09b020203940ca808f00b6000c1eb8391037a0af42a781a31a2e2f642dd811f11020f1a0dec05b00fe06541eb839101ca000c0de82e71b1506f61eb808f027e153c3b981a31ac208b20cac02100b60394140805b000612e41bb8547011a05e62a38abf135e28cc3f689dd0cae214c17785af06222ab455a85f305b602041ad40218042016a09bc137029636bc54b40e580b60a04072414793422a941b88a9e81cb016c06b80e48203000c55f40e580062afc0a3805b00060ddc1eb80e507ce04c408f8a9714f2277455c89af156a201c0c6809505c2037a072c3d701ca0f5c0a08211078e0c440cd8279024e2b044b38ab5066e04020a5c41d144500860108c4910ad051e001809b0bfd04de5f78a22822b01d44b940df81be2cc2066ca4d1326291c4ac89cf093e21d201cc1db007200f4021c299002d008627a850309fa14146c040038006010c3c3805b0006010c06b840b00421334265810f0006010c02d80cd0041043e298815f1a3e0e4c281850502b903360d080d7099a133c459813518962edc38080f50a621fc45af8391072635b428185050325010e02d8043019a0f6c072c12103350336021802100061334265805b019a035c29881090caa039415f824f04e6344c2a9832306ca0c2c2c940e580b6042429880d7019a010c0108003011a3454429803703de365408785c306d231741cc83a119e1033602d80d707aa010c0108003099a132c02d815f0a62042432a8d1f0c5a140c5dc40438042000c266805b0086033404783db01ae14c4084865503360e441c981270a122f540ca8d3f01ca160c09f814f04e61cdc64c8325028e3462072c003011e06541ed805b01ae14c41c98503027a008426684cb07d2317c188854f05a6129c4b28ab304be27fa066c04300b614c4107805b0a62028c01080cd01762092021c3d90042000c26684cb00b601fc084823301ae195429880430a060f541c94043811a010a03fc05b0a6202ea021c1bd18bd000e010805b029614c40018d1f16c22c8432e80a306160ba4166830d092a10cc420817916be114a001c05b0a62035c001804300fe0f6c07c83930a1235545ce407f80b6000c021853107b609f2021c00300b614c406b8021024e010c63e83db0fe231f4380821e8087016c010810900fe016c01080030086049c090853101ae052c05d83db027e050409b839101ca04540a781d10056066410fcd1d1ad9074639b84748087049c06b804318fa0f6c3f8862d07220d9c3808d1d0599010e084804300ff160c13940438116049c29880d707b618b41c8815f0a061424282836717aa087c0a7800d0cfa05ec68e802b0599000e02d810901ae000c0218135063614dc10482b901fa3552021c00300b6042429880d70296008403f85c3025a088c15f824f04e209cc191848f0aa6036400580430a4a1c040e88483194235b2111c1090a6e14c406b8d71006e0da415b839916be0ba42928433059a2fb4429407f80b614c40a5807f041f02ec1b5407f80b6035c099800302960084066825d19ba021441280f5041d000e02d81090a62035c00181350a6e184a001c05b021214c406b814b0042088c127827104e6123c2a980cd01760dac3dd87570b8604b419181d100fe010c0ef889500050336084827304e2036412785310396033401b8322819b035c12e81331a1a01a40664243882e19f2111c14b145a1f1454a414b8042016c0a58583023507461f784ab02b9046e58283c6822b046c0e88137114600bc1218223022a238c47a83370bf5090e4bf8995128e1efc4cb414b80b6035c010814b04ca10dc12184c9091a016c31c83d502be18b4281815c84cb090c02d83d50c7203aa121c02100b6160c1ec82430a620a1a121c3d507b2008402d848d01ae14c4316825d02660e4405d85030a0a064c12b418f835e06c20a5c3d90042016c0c7863907aa03ac0a58243072d063e010805b1b4e12ac06b818e848717a42468cf916b108ce45b831c845b14c46b6418f804212342f4805b026621340c783d507210846588888d1141039603a808312c500be072802e82bb14c40848bb8829712343cf832a80f71ba416f402f81be25fa010c02f00b608446c8807b0146332c010814b045a09ca0a5c65d08ba028c6ad83db023a0f0c2c24021805e016c10880a30cba11a4238845d0c720d9403d83bb1142125401180210496161411988c502ba15a45ab814b09e22f52119c07b00b600bc1088585045b1974234830b06ca0c3429f85530b2508460178b0500b500f60e581db08e500be01783e70079075e3be86ec8363005c5848dba83270b0c035833f035e0ad20afc4f109ea0e4a05ac077066e1e4201ec0b5005e050409f83db007a01ec02d858501ae14c431684f50a122cac25d830700ba048405ec921036227fa05ac02f07b6016c0b58391017a0af42a7862d06ce042413880b500f616142ab8553007a057c63e86290421057e01783db00b60e4415e854f02fa0b240a08531027e18b42848307024e09e41b38109056600f411e817502de219c17b819317260ad467b8ccd058a042c0e486ab02be) (q (ReplayFast.packedGroup 6 0x1ffc16882f302db0924016414789e622aa098c46b193604c2066c50509f60e4c0ab83ef07e233a41be861b07de0fb421c84b90032057c0148cc9004a214c18880cd06b618142d680c502871fcc1b887c2826f175451f814282631494324401f803e040621b84f311560f1a00fc01f192e03bc0b6810102662134188850509f60e4c09b84610a0e14041f783f109e60cc45878ce917f200ac31d81308203141427d850709e60ef409f401f88d6141c00f857b1b5e074c13b8263015608c4114401f87ca13ec282850709e605dc0bc80a5077a0f1c1888507014a118422c881b02f612e4269810103b2051c0b3815702be007c2e3835b0e3105ee235850704ce09fc2c2417982ee13ec28380ab0e4e08ea0bbc3e509f614140bb80a5072605e42c081ea82f3141427d80a5072611842c2857d04b200220bbc46108d20fb422c83ef015605dc2698cc905d608c41a187a082ef13ec2308585046215f2055c5070a0a02ac163813282eb06843f2417188c20fb422c83ef09aa10e431786ec82db0fb41f981d9044205b20b7c029053e11641f9819d0081059e0df8827010620720a1c83d028621420a3c1470cc6061c41d413787f204da0afc02905b60b7445d415782ae20120a6c0f7011a074c3c2414b905e1e2c3ed41498f6a1edc08887b0828f198c430413f8b1603641e3413187ea04c209bc82901c21f8a098c01900520a7c38b8d45117617bc176411583b2059a080c50707da0fcc207887c819b00a439088ba818f0a2443f40bb8ec6241204dc74b03f5025e41886be811f00ac0f94071995620aa02dc2d5057601662f58358808f132c0e34039895610f2010c5310479000e010803901f2000c02d807119ae1c042928bb702122cfc65684d7008e016422284f7173a04843ea86ec80b3000c55f804780b2016c0018039004203e43808bb701ae14c42928b3f195a092c0ce810900e20f5c3168509173a048409381310abe09c40ef8237008e06bc62e4071800600e401080f919ae2edc03884d70fa21bb2038c039004203e466b83d700b614c438080d700b20f1441f82c5195a092c66e817d176e000c1bb808f0fa61fbc39f80db012a2cc44038070811f008401c80f9176e000c66b807f89ae1bb202cc05b004200e407c824b033a32b4001810919ae09cc55f80d707ae057c1c88d4318ea362a01cc00307c601fc29d802100b2016c1cf83c1078a149406b8109011e00e42af855d04e203646508467035e06cc0ae8b0919b204d201cc05b0006008401c8058811f33743f3407f80b60084084827300b2000c01cc0d70a4a33b4205837718922ad40bc803914f1016600183e4807700dc06b85310212347c2e18c5c8073130456140218042000c02d810900fe00e4090819b16d60f5c27b84450ac900e603f8141027e016c29880d70176000c01081090a7600e419880590292025c047839f07ae15cc5ff863d157e20dc2a78271088a156c0be84f7013605c45ea8127175e1dcc3ea803a811f016c00180210a62035c05d807f007201641068109072e066c1c982bd0262049c2a78271061205d40d84059866214c406b853b0202126406c8059073e0f5c5ff8abf154e15842a781cb03a613dc0b8817d067e2f5463a8baf012e2bec3e7803b811e00ea04bc7eb0e81023e17182db15c9016608080d909320cc429880d70a760ddc1cb815f07260af40c98b231872142458b854f0f462f540be8199028e0b1402c808f090e1f4c39f80970229023e01d89b915b201c61b88af48077201c5e8403980fe050409f805b0a62035c05d8003004210b4084803900760e7c1eb8bff157e20dc15684450c8e13dc0b88b6b17aa0acc5d7827902de053c3b984d70faa1ce401ec1c90e6500ee001805b0a62035c05d80390eb6052403f810900420ddc0af839103360e4c59181270a120d9c6708bd5029e33f41668b2d00560b4c5ab817b07ba15cc0a6813104e2157c0ef8753097200f402c803b00e201dc47440598ed21d0201ec1890322298a01dc59917a216bc19b80c7129900e602d853101ae02ec106807f0006008421681090a7600ec1cf83d717fe18f455f8271088a074c27b817117aa2ebc2df814f09ae12dc01c403b828210b429880d70a76057c1c8839316461424282836700b2310c5ea803b093230e40a7803d03a600bc25b407f80b614c406b80bb00060084084853b06ee01fc04785370c2604b40668bc907ca306c09b8547182609c42ae87fb0bbe01cc0a541378212170c2988d7110a6029c011830502f62f52066c003011e016c29880d700fe042429b8613025a02ec3ab80210a760ddc09b8547182609c41e2855d01b20f9460d87fb00e605ac066814b0171033603987fb019a127c40a886b018e0d2c67a413780b601fc084808f0b8614dc29880d70006008429d803701ca35c462e80d9014e0da41cf83a117aa0e64166841902ee00b40468055061e00f42ff408f80b614c406b80bb0042000c099808f026d04565988807022a2a1a0a5c16b0376052c2a38757025a08d40c781cd115a0a24400418f9022183c10a416b90e6290209bc00300b602ec330410199c6310c0078b23078a125c2fa85190a6503965e48c4c813713dc27a84f1027605c4055806b031e0cfa047c4070f9501fe0108003083500be26b84d505d612ac166402182d6016c140807f0042) (ReplayFast.packedGroup 6 0x172065c1a51675031e00183d907ae0e4400481ad187607aa05dc01707c102c61358002808311ec0f385cd0c2e010201ec03d03d501ee0f3867480f30e3c0f38d2f0c0d01ce00b83de80bf000c0048201158d01060e08151077100f600184930011007e0d9889c800b01dc19a800480370f345684017802e007c1e086de802f007c00b857f07c9005e001801f078a0f0429d801b00821264618826f0b06042c32580090c5a035c02f853104020da41b3839104f2045407680d51ad60abc1598441002e0b140d980f3026603ac0f08073119e219406588b10f3a01ec1e687231a8a0c140c287350079010600d8003015e007c1e283c10a7601e400483e50aaa160c2ac80d70a6208041c880ed01aa07d4020813319ba02ea03cc01b0006007c1e2826104d6080c03c810b03ea02c405dc0c31a8d02c607f80b102121ada058c89f0d7501e6001801f04c201e200dc01f018e006c0048003003e0f141e0853b01761264618826f0c5a035c02f853104020d9c13c811501da035462e8d6b02a206cc079813301fe043c6a783fb093a042c2c680b10ce214840aa8751060a1dfa079ccdd0df2078205dc01b0012000c057801f078a0f0429d83e50aaa156406b805f0a6208041c880ed01aa07d46708041017604ca020cce10b8603cc0b4804102fe07a2063c58307c902ee66e88b7018e044c51340b18c5a017c1ae827917fa353200dc003003e0f14130826b00f2042c0588269003607d40eb8d46816302c45c4800303ea080c0eb87bd110602ec02581090d1502c605886ec80f309ac6188c79187601e40fa88830bfd01e63f680790a8d011e3468c310df9006600c8046823700640ae40b9803202e202bc01900ad045600c889a8203006443640f380322ee2078c019038903b600c85e081cf006423f40e580320d5206cc019068d035600c8316819b00641d840c7803235a201fc019007d02a600c80a88167006466940ab80320cfa052c01919b1028600c838a813b0064612407180320c7a035c0190141016e00c8472804f0064285401f803e15ac02d401f803e0efc03886e100e2016c0f5801f077e0f94084806b004e1c72035c58517da15240354071803e0efc03886de8137035462e407183d6016c038810909b60304352407183d6007c1df83e50b0a15245f6807100d7000c03582070a62017c31680d70a3e03c40dc8ac480e3006442f82bd0a9212bc24682fd0a822dcc2398d3504ae06d40db84550006218c1038017015e041432d80b3086a058c016405f84122e8a02dc10b07c900de08181a6805335ac157401f8052007c2c083e4805307ac08d83e4804f04bc3ac401f878e0f9400f8d1f0011007e6c28584803709a41014019803200a414f801b11aa007c3dc8026803f00dc1ed801e804f00a400c805b0f4e009c02f8019006e0f9c014829f07da224411083ab0e61017e18a88be80b700dc2c3802680370064014829f00b61ee400d405b87de0fb421c803707b60bc4076401b87de0fb421c84b9003200a446482dd00361e9c45f831500fa0d6c30280190052232416e8037004e2f941f3809d0fea307c448871b044221fc0c488448037006466e88c9006e161c3eb80e70052310c0dd82dd097222443d181d910de006c422818703d900de00c8029053e1ee401b83ef07e220ac0df805f00b60ba416687ff19ba203c66a807080b70064469846911aa00a445f846108b222d41a182910666026c25c84d300b6102434b885a8137006445f833311aa00a414f87b907da0fbc376873505421d4202fc01907da0fbc38482f110de3324063403780320f7a013c019005223241b887d6803f235c00cc02908c20fb422c83ef00320f540138437006e017c38484d1003e237202fc3d507ae225c38d87f8803f231c3d685c5062a007a01bc02700320f541eb859a804f009c00c83d5112d009e00c83d507ae009c38d814d0ff1009e1ea84610a0e116401387a303a61c241e284d1013609da013c3d507ae0fcc01381150ff1009e1ea846108b2254c1f783ed087218bc1eb8027197e1ffc01b805f01ca02943d98138804f0f541f783ed08c211644a984390c5e00a414f871707ae059c013405f8e32052c19b8148806f0fbc1f6843900520a7c388874e804f0fbc1f6843909f6141428384f3037620cc3ef876111ba2124071818b03d9006622c84f30032009c1ec856302e20d4c0ba8704804f006406c8029053e141c1f6845907de0fcc01b83e50b06156421c878f047221946658883004e0104112403787820f1406c813f189a0f942ac88b88033040401b801907b2225a01bc01907b20d4c04583d901e61e140e9817080330064080401f8e6a1cba00cc01901de0f9400c8c97003e00dc02f8655011a0fb41f983ef05b2141427d839300520a7c235850707e206845a882f316ce0b445c887ff048203c466e405f803e006464b803708d611640ee87030c3500de65f81328033007c00c80a5117100660ab801f02be11ac1f6845907de0fcc00c80ab192a024c44b803718ae34540dd81370a0e0fb41f98c5704560fbc16c850509f60e4c00c815f005211ac28084f303421c045fc837d16ce2e4402f8b31028500de00f861b003e02ac64a8093112e03342838037026208ac0b7816108b2118426984fb0b0a15f40a383c700aa04b428284fb072600a414f83ef07e2)))) (q (q (ReplayFast.packedGroup 6 0x310c004804b01da035c02e8341022223da030c003007a03ec03c4005807a2ffc0028c650922000c63c83c50a9a14ec00480ed06ce100410c862700bd0016002803d000603ac045400580c200f4001849118f203ac5ff83c503ea01a4035800501860c64357406b80d200f400180eb03ea01842488c7917fe0f14356800501860a543574069807a000c07581f517fe0f040344061807a000c0758bff078201840674069853a0012030c00301d61a0c00180eb0cfe00f4001849118f21abc01e800301d62ffc1e2806100cb01ec035406182060d8458d80498b1a19c43118bc30942193a01bc061006e079424e84d4808300f429d81f718c201a42ef87a4807b042c01e80a701621aba01ec09b0b06075c2c186ed014e0124020827b013610ec01e868d00ca139c290852304a21a543458bc3060a19cc0aa868880cb1284224403d8b0602fc37680a70092010404d855300ca10ec13d8db9010e18e45b8866b0bb2095407f803c80cb026c21d85830dda02fc05380490082026c342847904f612842f3857118b60a3432182f9027a1314346842106160f7c60d8b2c808309ec25081a90082179c2ee8064809309ec05385570b061bb425080bf018e028c0d4838f015632cc18980490bce1724398828d0516054c213842901d20912051c09b0d01021e29085230d2a1a2c5f480870145031e2c1809b03ad029e04d8583017e07d40eb8a76813702fc08040959b721612023c21300f20f0402340878a12082c0538c0c80b3016466f402180420206123816c803b09d400e405d85c20b5c670892a8073002c00885310135009606b8c6d0005008e6a5805d1b26135c0128023007101e60578561091608fc03c405b8a06016a02bcc0900ad009e1038027022a2c2201ac53101b100a627c850307250076014801d12ce01dc55a401d805201bc00e80ef010200d455f8ce71b150206014892700fa2ad2014c0290102007429c4081812a05f406f81190102181400e802901de362c55f801701f22b0455a80db12ce021c39b811f018d036e00e8ab901de26bc01489dd0b5212246888ab0812b046400e8ab90052277407789af012a036c2c485ab097d037e08c802913ba03bc4d78095152e037c00e80ef01e2362a08cc01d15720b8455a408180522774077828f135d007600e81191561007609480ef15822ad42a3811d003a28cc040802913ba26bc04a80db06660dfc32f80c512ce16bc66e85f31971046607781290fda151c08e82e9025616e40468bcd02322982095c11d025228cc00284df0bfe06041178a6c823b04a451980810052277407789af01b604744b38ab502562b042cb83371025047608e8ab502570b5416d8ab1155a0a4c09480ef0a8e316455f411d825228cc040802913ba03bc4d780db0b12151c3f685ab197e000c096865718160ddc004411380ee2da2077cab501de04a455c82e1005227740898a0302222b02089cc8f01df02ec07b802913ba28cc560889901de0ddc05b8cd501b2004c049838519762ac42d78abf020e17c462c8ab5155a0ccc67a40ef81762b0407b802913ba28cc44c80b719aa0364009809301de2ac41bf810719762afc2d78c59156a17c45a58aac81df0ba408982ce8053035c08e802901dd047606b811d024a000c60c800882530f5c55f40f1952e06240788a608233062454b40ef81de1fb2040c081156903c654b8899030606340c88a6d14f22b0c42c80f0822714b41d14111813218ca087cc3b017e124a080c23f000503f658480ec81e7091c0b0800681db14c408040ab894202aa075c23f017e30c206ec41f1611033e14e806a817f0f641ea8072815732cc321841481430bec2c7408b83ea321400240858bf204d2013c0af040e009a02dc49b00b606cc0ff407983ae01aa024c47b035201241c7406b83ea0012032c27b00f1003e0508b9a800b2a3c03289d510ee003c54583d701de287c5488a871336020407180850aea200c0948a7912be04ac19b806b07120e0c1c38a8305aa001431283d1050634241d2859704b605f40678026810b0ddc0078a8b07ae01944ea80ef133601ae50f806513aa04444fa8029825622f400481eb16a6000a007c06513aa0e6c00b8a8705c22a44014812312be0cdc08e89f5054a0c44672800b17ca003a014c06513aa0e6c00b8029023a108a014c02900cb2a1c032808b002e2a3a032c06b12be01940458a1f19aa03dc54889f5066e0a8c1bb837f191a2a0a035c06501162a3c0558cbf002e312466a82690012022c54780ab00ca005c62480af10ee2fec035809301ee021450f80dd06ee0e7c1c280c5005a2a0c2d7817d02e502ae032808b151e07f466a801680cb022c50f88031336022c50f80ed151604440458a91143e27d4032837706fe2a0c055812d14fa0a1453980fd191902ae4fa808b00ca0ddc05f8a790eda0022032c08b1522287c04080bf10ee195c2d785f30b4a29e40758a83015601944af40ab997e3374042849b039604b40558d8c81d7197c0758cd081db3684045ca8f07ae2a2c04589f501322a441bd8a8705c20462075c95f06223372045c08b151d02a60548d708117323c4cd808b15022a1c1eb8a9115160dec170811f12be201c2d48657150616bc67085f306221222045c29f191e36ac1eb8a8e805303bc4ea400f81162a3c1eb80031b56339c190800f0052) (ReplayFast.packedGroup 6 0xa41cc800f045200d456381cd02c2018c04180370485003e6dc800501ae00a41cf8003000e012c018800d0046018404087e1106a045c46c800f0f5d00360dd80d70a620ddc10080af0426088410d8087158e003401480f7073e02dc00980110126090c67b88af0ffa212c44288df019206241fb85b10b3a0562006c0d9013a02ea003c0030402001c1138249015e008c6dc8005009614c4006839f00c2020400b88251ab6224c0544017800608ac113819d004600140308017073e02bc1ea801d0a8e01943aa808d00a235ec02d84630199005e0108547157e005c007c055003900366dc800501ae14c4025802300060804003822b007218b4014839106ce003c010801702ca00340138c7507ba00745c3849b00a60caa007cdb9000a035c1c880290096008c0018201000e08ac113819d049202bc0398141009a1cdc03a800f08ae01a4032816900ae00742e180bc801f36e400280d70722000c10080070456089c0ce824900e6050439b80af01ae0e440ce80730a9e0b0415e8141009a18b41b380290046189c0078033000200bc1ee8d57039e0ca400e403380021d9a003cdb9000a001c01c8be500e5001e0038db9000a14c406b808701b203dc22d8463016e0044019804504861d9c1ea8892806736e4002853101b2118c22d8cd5073e001c06b800300c202044498133011201aa003cdb9000a14c406b80870096000c1008021002e03cc019800701aa092422d846f005200f40f1808d19e100ce0108db9000a14c406b8087006601143138305029e02ec66a825d020d021e1c880e70731020e3e3807e80fb01242588959139e20644c9404d81f2032a011cdb90099006600c802280f734ac011402f805e008a02bc057004501e60f8802280ef218c011407587fe008a036cbad004501ae4a9802280d3123c0114065891a008a02fc4b9096d017625c81f880b7135401140458096017a019c0f500b9008e01988bd0de2008c026805a80872d3c022804280c336e403080638a9e0e7c0024061848e000a02ec19d043901060ad804080b7016c36f80c10d5d016e2b5804a809b000c0728004809704240024047815e029411780dc80830da45c3805a807b116c23781dc800b00140f54037800a081201ac005103500ce00280948063001413a4023800a1bba00cc0191a55007600283c68003001409381250282048407c83d907b600c400e802312a2282c4e38a0d00ee0cdc1bd809509720002018c00507b60f64578812513c203840908a0701322bdc1bd80c50b5e169409389710066050407c809515661c6c10b8031066202845ac8c750e6e068421740318062018c49c80750df62a12011c005024e04940a080f907b20f6c00e8035006e008c4a58977013203841bd80c5012a25942d784b90be60d441ac8311010601f44ae87a311cd00de1ec80f90282049c02083db006a049401b80e101320d5c01e4041800a0f6409380f902820284065833107b600d404a89650e3625241b8896b0e6e0b2c5ac81971ac100f62d1811280430014010403792960cdc4f24023800a01dc0118790806b001400e8aff12ea02d419b80770047169c2e38359004312e404a401d809a032c069400181c20d6430286010b5a1684000401b873e0af46d881230721005e002801c802b06cc0d780fc801b00540068026800b00f445e800500050026010802c800b00f4020848b04c200dc03c80eb008e14ec0048035002e05040a281f7000a017400d4005807a01e401a80170282010424580eb184e00140118261001212e401b853b028a07dc02e8acb12522b34170807d06b218042d0803112d2047c025405d8282049462a839101da00e402c829b011e00ba02cc1410a9e008617a80208097049c036878d110d00d601e807900820984004848b015e158c1eb8035008e00dc0208261007a01e4004848b184e001415883d706ee03ac01184b90a76335402587fb096205ac0248765079a0b6c1488058809702bc10080b8809321ac523404180821bb201ac53b1af6211c01a8660808300f403c804107ae309c075804904d6043c1018cd50a8d0126357803d184e03ac032803700820e6c0758047000a0c4c33d81030c19010601b803d00f2309c0758047002e04f4376804104f6040c024825317862cd433985e516e20a342728d4d00f5010601e8079002e1abc01e8b530242043a01bc037008209843574041806e1c7c01e8079184e03ac5a9826b021e080c090801703ea321466a87bc806f00f4075808b007a309c07580370d0e06a41268047020602bc1008041012e17043924037808e00f4075804b091600dc341404b81d6011c002869905f20c643c0810d1add011e01e8047078201e40014047808e001401e853b0ee2012c38a80030012084c05780eb184e0ddc37f872d01a206a463182a100ba1de424580230a62035c05982ab11da24b447b80ad07a6178c064405d8a2a0a840f381ab03861d342e583050c16311c3ba4047808e012e001803d054e03ac6138b5304d6043c1018261020a048403981f5053a2fec3de40478006011c25484a5007a01e41e080090db60c143614047807a000c023803d000601e41e08c2700c2012c37683130e55012e03081a9007a000c03c83c1184e03ac13d80050a761cac3b785150bda0a842ee86110cde181c12884ed09ce0dcc2bb839b002e)) (q (ReplayFast.packedGroup 4 0x2e4231846d06f20024009800b001e027c0cf884f0eaa01dc67e882d10e21f643fb87c110ba038c3ee400f802236e4002800700060834121821b0089002606b8201001235c403b825c8003001c6dc804b00620034010800501ae000c0148039001e005c01d807301ae14c410080af013a01643c9801b0002213409d4017807214c406b839306ce007c014806900460804057801900f6119408d8073013a01643c9801b007e000409d400f800e36e40258031000a00e429880d707260d9c00f8391005200340108069017e000c1008219044207640ad8ac70c4e053c021836a801b001c6dc804b0062001406b80230006080400780ed06d20d9c00f800d072202ec0a0805900560bac17383dd003a009c1948041002d009e0118db9000a035c1c88003040203b41b480bb00b20f7400e82c105d6006c003804b00620d9c00f81d300e2017c03f4017800e36e4025803106520e9c02e806c801b001c6dc804b00620014001800f01da0da400680d7004608041c0839f074201640048085002e1e4c0238067009e01bc1bb83e3003a1fec2588049062201f4668880b102a103430240179b720014001800f01da0da406b804b04020e7c02c83a10012001c01881d9039a056c58480670121003e00180071b7200140258031001a035c29882010a06) (q (ReplayFast.packedGroup 2 0x41cf800d00420e8403c83db017e000c005807b043208840b0802506d600b40968090801711bc00a40099b720014000839f001a0f6c06b85310096008c00180af0012021c1cc87930a0602040548d3304b900260038db9009600c40028001073e003401083a100f20f6c03480bf01ae008c0018201015e) (ReplayFast.packedGroup 0 0xe36e40258031000207640044001800e36e40258031000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19200 : (runProg 6 (evenMask 217) (s19200,get4 s19200 0) p19200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h23 h30 h32 h46 h60 h64 h78 h79 h87 h91 h96 h104 h106 h111 h112 h124
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4241 u23 23) u60 60) u87 87) u124 124)
  have u66 := (R (R (R (R Z4242 u23 23) u60 60) u87 87) u124 124)
  have u3 := (R (R (R (R Z4243 u23 23) u60 60) u87 87) u124 124)
  have u67 := (R (R (R (R Z4244 u23 23) u60 60) u87 87) u124 124)
  have u14 := (R (R (R (R (R Z4781 u23 23) u60 60) u78 78) u87 87) u124 124)
  have u42 := (R (R (R (R (R Z5274 u23 23) u60 60) u87 87) u106 106) u124 124)
  have good : Claims4 f s19200 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6238,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z7359 u30 30) u111 111),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2608,Z3689⟩,⟨⟨(R u4 Z352 4),Z6526,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z7666 u64 64),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,(R u53 Z2760 53),(R (R (R (R Z5070 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R u14 Z605 14),Z6780,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u117 Z1905 117),(R Z7844 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2939 121),(R (R Z5405 u60 60) u124 124)⟩,⟨⟨(R u4 Z976 4),Z7048,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2217,(R u112 Z3298 112),Z5859⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6310 u30 30),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1331,(R Z7440 u46 46),Z1331,Z1331⟩,Z2666,Z3739⟩,⟨⟨(R u65 Z421 65),Z6610,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u42 Z1729 42),(R (R Z7719 u46 46) u104 104),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2808 53),(R (R Z5207 u23 23) u87 87)⟩,⟨⟨(R u79 Z734 79),(R (R Z6844 u30 30) u46 46),(R u79 Z734 79),(R u79 Z734 79)⟩,Z1968,(R u57 Z3010 57),Z5654⟩,⟨⟨(R u68 Z1013 68),(R Z7127 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u112 Z2275 112),Z3382,Z6002⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6382,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1393 91),(R Z7467 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2718 u124 124),Z3823⟩,⟨⟨Z497,(R (R Z6662 u104 104) u111 111),Z497,Z497⟩,⟨Z1799,(R (R (R Z7767 u30 30) u64 64) u111 111),Z1799,Z1799⟩,Z2878,(R (R Z5259 u23 23) u87 87)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z6880 u46 46) u64 64),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,Z2022,(R u121 (R u117 Z3149 117) 121),Z5720⟩,⟨⟨(R Z1098 u30 30),(R (R Z7171 u64 64) u111 111),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u112 Z2377 112),Z3498,(R Z6088 u46 46)⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),Z6450,(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨Z1496,(R (R Z7530 u30 30) u64 64),Z1496,Z1496⟩,(R u117 Z2742 117),Z3877⟩,⟨⟨(R u4 Z555 4),Z6716,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1836 4),(R (R Z7814 u46 46) u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2918 57),(R (R Z5290 u23 23) u87 87)⟩,⟨⟨Z901,(R Z6988 u46 46),Z901,Z901⟩,(R u57 (R u42 Z2089 42) 57),Z3205,Z5794⟩,⟨⟨Z1126,(R (R Z7279 u46 46) u104 104),Z1126,Z1126⟩,(R u112 (R Z2503 u111 111) 112),Z3596,(R Z6168 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6266,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7387 u64 64) u104 104),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2623,Z3694⟩,⟨⟨(R u68 Z366 68),(R (R Z6546 u30 30) u104 104),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1623 32),(R Z7678 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2780 117),(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R u79 Z639 79),(R Z6789 u46 46),(R u79 Z639 79),(R u79 Z639 79)⟩,(R u117 Z1913 117),(R u121 Z2944 121),(R (R Z5529 u60 60) u124 124)⟩,⟨⟨(R u4 Z984 4),(R Z7067 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2225,Z3321,(R (R Z5866 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6330,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1338,(R (R Z7447 u30 30) u104 104),Z1338,Z1338⟩,Z2679,Z3757⟩,⟨⟨(R u65 Z431 65),(R Z6620 u111 111),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z7740 u30 30) u64 64),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u53 Z2820 53),(R (R Z5227 u23 23) u87 87)⟩,⟨⟨(R u79 Z742 79),(R Z6855 u64 64),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z1972 u104 104),(R u121 Z3037 121),Z5682⟩,⟨⟨(R u53 Z1032 53),(R (R Z7133 u30 30) u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2318 u46 46),Z3405,(R Z6018 u111 111)⟩⟩,⟨⟨⟨Z228,(R Z6398 u64 64),Z228,Z228⟩,⟨(R u91 Z1423 91),(R (R Z7475 u46 46) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u53 Z2725 53),Z3833⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),(R Z6674 u46 46),(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,⟨Z1808,(R (R Z7784 u104 104) u111 111),Z1808,Z1808⟩,Z2890,(R (R (R (R Z5265 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z6897 u46 46),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2027 u104 104) u111 111),(R (R (R Z3181 u30 30) u46 46) u64 64),Z5728⟩,⟨⟨Z1105,Z7191,Z1105,Z1105⟩,Z2412,Z3527,Z6118⟩⟩,⟨⟨⟨(R u79 Z316 79),(R Z6470 u104 104),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1531,(R Z7584 u46 46),Z1531,Z1531⟩,(R u117 Z2747 117),Z3881⟩,⟨⟨(R u4 Z563 4),(R Z6730 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1853 68),(R (R Z7822 u64 64) u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2926 57),(R (R (R (R Z5304 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R Z913 u66 66),(R Z7008 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u121 Z2125 121),Z3209,(R (R Z5814 u60 60) u124 124)⟩,⟨⟨(R u32 Z1200 32),(R Z7297 u30 30),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3619,Z6202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6282 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R (R Z7396 u64 64) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2645,Z3712⟩,⟨⟨(R Z384 u104 104),(R (R Z6554 u30 30) u46 46),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u1 Z1663 1),(R (R Z7686 u64 64) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2784 117),Z5179⟩,⟨⟨(R u14 Z653 14),(R Z6825 u46 46),(R u14 Z653 14),(R u14 Z653 14)⟩,Z1924,(R u57 (R u42 Z2952 42) 57),(R (R Z5556 u60 60) u124 124)⟩,⟨⟨(R u4 Z990 4),(R Z7078 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2237 u111 111),Z3341,(R (R Z5872 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6342,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1373 91),(R Z7451 u30 30),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2696,Z3786⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z6630 u104 104),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7753 u30 30) u64 64),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 Z2843 117),(R (R Z5233 u23 23) u87 87)⟩,⟨⟨(R u79 Z752 79),(R Z6863 u104 104),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1977,(R u121 (R u91 Z3041 91) 121),(R (R Z5695 u60 60) u124 124)⟩,⟨⟨(R u117 Z1058 117),(R Z7144 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2328,Z3428,Z6030⟩⟩,⟨⟨⟨Z258,(R Z6410 u30 30),Z258,Z258⟩,⟨(R Z1469 u30 30),(R Z7484 u46 46),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u53 Z2732 53),Z3854⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z6686 u64 64),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1817 u67 67),(R (R Z7795 u64 64) u111 111),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2906 u104 104),(R (R Z5280 u23 23) u87 87)⟩,⟨⟨Z864,(R Z6928 u46 46),Z864,Z864⟩,(R Z2051 u48 48),Z3196,(R (R Z5740 u60 60) u124 124)⟩,⟨⟨Z1115,(R Z7214 u64 64),Z1115,Z1115⟩,(R (R Z2423 u15 15) u48 48),Z3550,Z6142⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6480 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7641,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u117 Z2751 117),Z3885⟩,⟨⟨(R u68 Z580 68),(R Z6747 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1864 68),(R (R Z7833 u46 46) u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2930 121),(R (R Z5309 u23 23) u87 87)⟩,⟨⟨(R (R (R Z938 u3 3) u23 23) u27 27),(R (R Z7023 u46 46) u104 104),(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,(R u42 Z2151 42),(R Z3233 u64 64),Z5827⟩,⟨⟨Z1224,(R Z7333 u30 30),Z1224,Z1224⟩,(R u121 (R u117 Z2550 117) 121),Z3645,(R Z6212 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6294,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1325,(R Z7424 u30 30),Z1325,Z1325⟩,Z2658,Z3733⟩,⟨⟨(R u1 Z398 1),(R (R Z6568 u30 30) u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R Z7701 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2788 117),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z6838 u64 64),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,(R Z1948 u46 46),(R u121 Z2977 121),(R (R Z5578 u60 60) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z7114 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2241 u111 111),Z3355,Z5978⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6354,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1389 91),(R Z7462 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2713 u124 124),Z3800⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z6650 u64 64),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R Z1787 u3 3),(R (R Z7762 u30 30) u64 64),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2859,(R (R Z5250 u23 23) u87 87)⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z6870 u46 46) u104 104),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,Z1995,(R u57 (R u53 Z3123 53) 57),Z5704⟩,⟨⟨(R Z1070 u87 87),(R (R Z7162 u64 64) u104 104),(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R Z2345 u111 111),Z3488,Z6054⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6432,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1476,(R Z7500 u64 64),Z1476,Z1476⟩,(R u117 Z2738 117),Z3873⟩,⟨⟨Z546,(R (R Z6700 u46 46) u64 64),Z546,Z546⟩,⟨(R u4 Z1828 4),(R (R Z7807 u64 64) u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2911 u104 104),(R (R Z5284 u23 23) u87 87)⟩,⟨⟨(R Z890 u2 2),(R Z6945 u64 64),(R Z890 u2 2),(R Z890 u2 2)⟩,(R Z2055 u48 48),Z3200,(R (R Z5750 u60 60) u124 124)⟩,⟨⟨Z1119,(R Z7247 u64 64),Z1119,Z1119⟩,(R u112 Z2496 112),Z3591,(R Z6156 u46 46)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z6494 u30 30),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1553,(R (R Z7651 u30 30) u64 64),Z1553,Z1553⟩,(R u53 Z2756 53),(R (R Z5065 u23 23) u87 87)⟩,⟨⟨(R u68 Z589 68),(R Z6763 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u53 Z1879 53),(R (R Z7838 u46 46) u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2935 121),Z5364⟩,⟨⟨(R u91 Z958 91),(R (R Z7035 u64 64) u111 111),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2194,Z3259,Z5834⟩,⟨⟨(R (R Z1233 u87 87) u96 96),(R Z7349 u46 46),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,Z2581,Z3675,(R Z6222 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6246,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1268 121),(R (R Z7361 u30 30) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2610,Z3690⟩,⟨⟨(R u4 Z353 4),(R Z6530 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1611 32),(R Z7672 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2761 53),(R (R Z5072 u23 23) u87 87)⟩,⟨⟨(R u14 Z609 14),Z6781,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u117 Z1907 117),(R (R Z7851 u46 46) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2940 121),(R (R Z5409 u60 60) u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z7052 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2219,(R u112 Z3304 112),(R (R Z5860 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6318,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1333,(R Z7443 u64 64),Z1333,Z1333⟩,Z2667,Z3741⟩,⟨⟨(R u65 Z422 65),Z6612,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1735 u2 2),(R Z7723 u46 46),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u53 Z2809 53),(R (R Z5223 u23 23) u87 87)⟩,⟨⟨(R u79 Z736 79),(R (R Z6845 u30 30) u111 111),(R u79 Z736 79),(R u79 Z736 79)⟩,Z1969,(R u57 Z3011 57),(R (R Z5660 u60 60) u124 124)⟩,⟨⟨(R u68 Z1015 68),(R Z7128 u30 30),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2292 u106 106) u124 124),Z3385,(R Z6006 u104 104)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6384,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1394,(R Z7468 u104 104),Z1394,Z1394⟩,(R u53 Z2721 53),Z3826⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z6664 u104 104) u111 111),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨Z1802,(R (R Z7768 u30 30) u64 64),Z1802,Z1802⟩,(R Z2880 u64 64),(R (R Z5260 u23 23) u87 87)⟩,⟨⟨(R u1 Z814 1),(R (R Z6882 u64 64) u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2024 u104 104) u111 111),Z3158,Z5721⟩,⟨⟨(R Z1100 u30 30),(R Z7172 u64 64),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2382,Z3501,Z6102⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R Z6454 u30 30),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1497,(R Z7566 u64 64),Z1497,Z1497⟩,(R u117 Z2743 117),Z3878⟩,⟨⟨(R u4 Z557 4),(R Z6721 u30 30),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1837 4),(R (R Z7816 u64 64) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2920 57),(R (R Z5291 u23 23) u87 87)⟩,⟨⟨Z905,(R (R Z6995 u30 30) u104 104),Z905,Z905⟩,(R u57 Z2095 57),Z3206,(R (R Z5804 u60 60) u124 124)⟩,⟨⟨Z1127,(R (R Z7282 u64 64) u104 104),Z1127,Z1127⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3613,Z6174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6270 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7388 u46 46),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2634,Z3696⟩,⟨⟨(R u68 Z371 68),(R (R Z6548 u30 30) u104 104),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z7681 u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u117 Z2781 117),(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R u79 Z640 79),(R Z6792 u64 64),(R u79 Z640 79),(R u79 Z640 79)⟩,(R u117 Z1914 117),(R u121 Z2945 121),Z5533⟩,⟨⟨(R u4 Z986 4),Z7071,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2230,Z3331,(R (R Z5867 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6334 u46 46),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1339,(R Z7448 u30 30),Z1339,Z1339⟩,(R Z2690 u60 60),Z3763⟩,⟨⟨Z436,Z6622,Z436,Z436⟩,⟨(R Z1761 u66 66),(R (R Z7744 u30 30) u46 46),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2833 117),(R (R Z5230 u23 23) u87 87)⟩,⟨⟨(R u79 Z743 79),(R Z6857 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z1973 u104 104),(R u121 (R u91 Z3038 91) 121),(R (R Z5684 u60 60) u124 124)⟩,⟨⟨(R u53 Z1041 53),(R (R Z7134 u30 30) u111 111),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R Z2319 u46 46),Z3422,Z6022⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z6400 u64 64),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7477 u104 104),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u53 Z2726 53),Z3835⟩,⟨⟨Z523,(R Z6678 u111 111),Z523,Z523⟩,⟨(R Z1813 u67 67),(R (R Z7786 u64 64) u104 104),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2894,(R (R Z5266 u23 23) u87 87)⟩,⟨⟨(R u65 Z845 65),(R Z6913 u46 46),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2028 u104 104) u111 111),(R (R (R Z3182 u30 30) u46 46) u64 64),Z5730⟩,⟨⟨Z1110,Z7197,Z1110,Z1110⟩,Z2413,Z3530,Z6122⟩⟩,⟨⟨⟨(R u79 Z322 79),Z6474,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1533,Z7586,Z1533,Z1533⟩,(R u117 Z2748 117),Z3882⟩,⟨⟨(R u4 Z564 4),(R Z6738 u30 30),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1854 68),(R Z7823 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2927 57),(R (R Z5305 u23 23) u87 87)⟩,⟨⟨(R Z914 u66 66),(R Z7012 u46 46),(R Z914 u66 66),(R Z914 u66 66)⟩,(R u121 Z2126 121),Z3211,(R (R Z5815 u60 60) u124 124)⟩,⟨⟨(R u32 Z1202 32),(R Z7303 u46 46),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3620,Z6204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6284 u111 111),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,(R Z7397 u64 64),Z1288,Z1288⟩,Z2646,Z3725⟩,⟨⟨Z387,(R (R Z6556 u30 30) u46 46),Z387,Z387⟩,⟨(R u65 Z1689 65),(R (R Z7691 u30 30) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2785 117),Z5183⟩,⟨⟨(R u14 Z654 14),(R Z6828 u64 64),(R u14 Z654 14),(R u14 Z654 14)⟩,Z1928,(R u57 Z2953 57),(R (R Z5563 u60 60) u124 124)⟩,⟨⟨(R u68 Z999 68),(R Z7081 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2238 u111 111),Z3351,Z5954⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z6346 u64 64),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1374 91),(R (R Z7452 u30 30) u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2699,Z3787⟩,⟨⟨Z469,Z6634,Z469,Z469⟩,⟨Z1765,(R (R (R Z7755 u30 30) u46 46) u104 104),Z1765,Z1765⟩,(R u117 Z2844 117),(R (R Z5234 u23 23) u87 87)⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z6864,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,Z1982,(R u57 (R u53 Z3110 53) 57),Z5698⟩,⟨⟨(R u117 Z1059 117),(R Z7151 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2330,Z3430,Z6034⟩⟩,⟨⟨⟨Z264,(R Z6412 u30 30),Z264,Z264⟩,⟨(R Z1470 u30 30),(R (R Z7485 u46 46) u64 64),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u53 Z2735 53),Z3861⟩,⟨⟨(R u79 Z532 79),(R (R Z6690 u46 46) u111 111),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1818,(R Z7803 u104 104),Z1818,Z1818⟩,(R Z2908 u104 104),(R (R Z5281 u23 23) u87 87)⟩,⟨⟨Z882,Z6934,Z882,Z882⟩,(R Z2052 u48 48),Z3197,Z5743⟩,⟨⟨Z1116,(R Z7226 u64 64),Z1116,Z1116⟩,(R (R Z2424 u15 15) u48 48),Z3566,(R Z6146 u104 104)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6486,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7642 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2752 117),Z3886⟩,⟨⟨(R u68 Z583 68),Z6749,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1865 u104 104),(R Z7835 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 Z2932 121),(R (R (R (R Z5310 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R Z7026 u64 64) u104 104),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,(R (R u42 Z2157 42) u46 46),(R Z3234 u64 64),(R (R Z5829 u60 60) u124 124)⟩,⟨⟨(R (R Z1229 u87 87) u96 96),(R Z7339 u46 46),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3647,Z6214⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6298,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1326,(R Z7428 u104 104),Z1326,Z1326⟩,Z2660,Z3735⟩,⟨⟨Z410,Z6570,Z410,Z410⟩,⟨(R u65 Z1700 65),(R Z7704 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2789 117),(R (R Z5200 u23 23) u87 87)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z6839 u30 30),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,(R Z1949 u46 46),(R u121 Z2979 121),(R (R Z5581 u60 60) u124 124)⟩,⟨⟨(R u68 Z1008 68),(R Z7117 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2242,Z3357,Z5982⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6358,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1390 91),(R Z7464 u46 46),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2714 u124 124),Z3801⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R Z6654 u104 104),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R Z1788 u3 3),(R (R (R Z7763 u30 30) u46 46) u111 111),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2865,(R (R Z5254 u23 23) u87 87)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z6873 u64 64) u104 104),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,Z1998,(R u121 (R u117 Z3136 117) 121),(R (R Z5705 u60 60) u124 124)⟩,⟨⟨Z1076,(R (R Z7167 u46 46) u111 111),Z1076,Z1076⟩,Z2346,Z3489,Z6070⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R Z6434 u46 46),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1479,Z7501,Z1479,Z1479⟩,(R u117 Z2739 117),Z3874⟩,⟨⟨(R u4 Z548 4),(R (R Z6706 u64 64) u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1831 4),Z7810,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2914 57),(R (R Z5287 u23 23) u87 87)⟩,⟨⟨Z895,(R Z6976 u104 104),Z895,Z895⟩,(R Z2056 u48 48),Z3202,(R (R Z5751 u60 60) u124 124)⟩,⟨⟨Z1122,(R (R Z7253 u30 30) u46 46),Z1122,Z1122⟩,(R u112 Z2499 112),Z3593,(R Z6158 u111 111)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6502,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1557 32),(R Z7656 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2757 53),(R (R Z5067 u23 23) u87 87)⟩,⟨⟨(R u68 Z590 68),(R Z6769 u30 30),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2936 121),Z5367⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z7038,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2196,(R Z3260 u111 111),(R (R Z5836 u60 60) u124 124)⟩,⟨⟨(R Z1234 u96 96),(R Z7352 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2585,Z3677,(R Z6230 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6254 u30 30),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1270 121),(R Z7369 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2611,Z3691⟩,⟨⟨(R u68 Z361 68),(R Z6532 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1612 32),(R (R Z7674 u46 46) u104 104),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2762 53),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R u79 Z637 79),(R Z6783 u30 30),(R u79 Z637 79),(R u79 Z637 79)⟩,(R u117 Z1909 117),(R u121 Z2942 121),(R (R Z5412 u60 60) u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z7058 u30 30),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2223,(R (R Z3312 u96 96) u124 124),(R (R Z5861 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6322,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1336,(R Z7444 u30 30),Z1336,Z1336⟩,Z2670,Z3754⟩,⟨⟨(R u65 Z424 65),(R Z6614 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1744,(R Z7726 u64 64),Z1744,Z1744⟩,(R u53 Z2817 53),(R (R Z5224 u23 23) u87 87)⟩,⟨⟨(R u79 Z737 79),(R Z6846 u30 30),(R u79 Z737 79),(R u79 Z737 79)⟩,Z1970,(R u57 Z3013 57),Z5662⟩,⟨⟨(R u68 Z1016 68),(R (R Z7131 u30 30) u104 104),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2295,Z3386,Z6010⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6386 u46 46),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z7470 u46 46),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,(R u53 Z2722 53),Z3829⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z6666 u104 104),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1803,(R Z7776 u104 104),Z1803,Z1803⟩,(R Z2881 u64 64),(R (R Z5262 u23 23) u87 87)⟩,⟨⟨(R u1 Z817 1),(R Z6883 u64 64),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2025 u104 104) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z5722 u60 60) u124 124)⟩,⟨⟨Z1103,(R Z7178 u30 30),Z1103,Z1103⟩,(R u112 Z2388 112),Z3503,Z6106⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u15 15) u23 23),(R Z6456 u30 30),(R (R (R Z306 u3 3) u15 15) u23 23),(R (R (R Z306 u3 3) u15 15) u23 23)⟩,⟨Z1498,Z7567,Z1498,Z1498⟩,(R u117 Z2744 117),Z3879⟩,⟨⟨(R u4 Z560 4),(R Z6725 u104 104),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1838 4),(R Z7817 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2921 57),(R (R (R (R Z5300 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨Z908,(R (R Z6997 u30 30) u46 46),Z908,Z908⟩,(R u121 Z2121 121),Z3207,(R (R Z5808 u60 60) u124 124)⟩,⟨⟨Z1182,(R (R Z7287 u46 46) u111 111),Z1182,Z1182⟩,(R u112 (R (R Z2505 u104 104) u111 111) 112),Z3614,(R Z6194 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6274,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7392 u46 46) u111 111),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2635,Z3707⟩,⟨⟨(R u68 Z372 68),(R Z6550 u30 30),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z7682 u46 46) u111 111),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u117 Z2782 117),(R (R Z5169 u60 60) u124 124)⟩,⟨⟨(R u79 Z641 79),(R Z6819 u30 30),(R u79 Z641 79),(R u79 Z641 79)⟩,(R u117 Z1917 117),Z2946,Z5538⟩,⟨⟨(R u4 Z987 4),(R Z7072 u30 30),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2235,Z3337,(R (R Z5869 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6336 u46 46),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u91 Z1368 91),(R (R Z7449 u30 30) u46 46),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R Z2691 u60 60),Z3778⟩,⟨⟨(R u42 (R u14 Z447 14) 42),(R Z6626 u64 64),(R u42 (R u14 Z447 14) 42),(R u42 (R u14 Z447 14) 42)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z7747 u30 30) u64 64),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u117 Z2834 117),(R (R Z5231 u23 23) u87 87)⟩,⟨⟨(R u79 Z745 79),(R Z6860 u111 111),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z1974 u104 104),(R u121 Z3039 121),Z5686⟩,⟨⟨(R u53 Z1043 53),(R Z7135 u30 30),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R Z2320 u46 46),Z3425,(R Z6026 u64 64)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6402,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1447,(R (R Z7478 u64 64) u104 104),Z1447,Z1447⟩,(R u53 Z2728 53),Z3837⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z6682,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1814 u67 67),(R Z7790 u64 64),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2900,(R (R Z5267 u23 23) u87 87)⟩,⟨⟨(R u65 Z849 65),(R Z6916 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2033,(R (R Z3183 u30 30) u46 46),Z5731⟩,⟨⟨Z1113,(R Z7198 u46 46),Z1113,Z1113⟩,Z2415,Z3531,(R Z6130 u30 30)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u87 87),Z6476,(R (R Z330 u67 67) u87 87),(R (R Z330 u67 67) u87 87)⟩,⟨Z1535,(R (R Z7596 u30 30) u64 64),Z1535,Z1535⟩,(R u117 Z2749 117),Z3883⟩,⟨⟨(R u4 Z566 4),Z6740,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1859 68),(R (R Z7827 u46 46) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2928 57),(R (R (R (R Z5307 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R Z915 u66 66),(R Z7018 u46 46),(R Z915 u66 66),(R Z915 u66 66)⟩,(R u121 Z2128 121),Z3231,Z5823⟩,⟨⟨(R Z1205 u23 23),(R Z7306 u64 64),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R u121 (R u117 Z2538 117) 121),Z3635,Z6206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6286,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1302,(R Z7419 u46 46),Z1302,Z1302⟩,Z2647,Z3729⟩,⟨⟨(R u1 Z389 1),(R Z6562 u30 30),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),(R (R Z7693 u30 30) u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2786 117),(R (R Z5184 u60 60) u124 124)⟩,⟨⟨(R u14 Z657 14),(R Z6829 u30 30),(R u14 Z657 14),(R u14 Z657 14)⟩,Z1937,(R u57 (R u42 Z2954 42) 57),Z5565⟩,⟨⟨(R u68 Z1002 68),(R Z7097 u30 30),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2239,Z3352,Z5970⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6348 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1378 91),(R Z7457 u46 46),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2704,Z3789⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R Z6638 u46 46),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1776,(R (R (R Z7758 u30 30) u64 64) u104 104),Z1776,Z1776⟩,(R u117 Z2846 117),(R (R Z5247 u23 23) u87 87)⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z6868 u64 64),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,Z1984,(R u57 (R u53 Z3116 53) 57),(R (R Z5699 u60 60) u124 124)⟩,⟨⟨(R u117 Z1067 117),(R Z7157 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2342 u111 111),Z3456,Z6038⟩⟩,⟨⟨⟨Z270,Z6418,Z270,Z270⟩,⟨(R Z1471 u30 30),(R (R Z7487 u64 64) u111 111),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2736 53),Z3866⟩,⟨⟨(R u91 Z535 91),(R Z6694 u46 46),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u4 Z1825 4),(R (R Z7804 u46 46) u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2909 u104 104),(R (R (R (R Z5282 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R Z885 u2 2),(R Z6940 u104 104),(R Z885 u2 2),(R Z885 u2 2)⟩,Z2053,Z3198,(R (R Z5744 u60 60) u124 124)⟩,⟨⟨Z1117,(R Z7237 u64 64),Z1117,Z1117⟩,(R u112 Z2492 112),Z3585,Z6150⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z6490 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z7646 u30 30) u104 104),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2754 53),(R (R Z5061 u23 23) u87 87)⟩,⟨⟨(R u68 Z586 68),(R Z6754 u30 30),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1871,(R (R Z7836 u64 64) u104 104),Z1871,Z1871⟩,(R u121 Z2933 121),(R (R (R (R Z5311 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R u91 Z945 91),(R Z7027 u46 46),(R u91 Z945 91),(R u91 Z945 91)⟩,(R (R u42 Z2161 42) u46 46),(R Z3235 u64 64),Z5831⟩,⟨⟨(R (R Z1230 u87 87) u96 96),(R Z7342 u64 64),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2560,Z3651,(R Z6218 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z6302,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1328,(R Z7430 u46 46),Z1328,Z1328⟩,Z2661,Z3737⟩,⟨⟨(R u65 Z415 65),Z6602,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1703 65),(R Z7708 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2806,(R (R Z5204 u23 23) u87 87)⟩,⟨⟨(R u79 Z732 79),(R (R Z6842 u30 30) u104 104),(R u79 Z732 79),(R u79 Z732 79)⟩,Z1957,(R u121 Z2981 121),(R (R Z5584 u60 60) u124 124)⟩,⟨⟨(R u68 Z1010 68),(R Z7118 u30 30),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2267 u48 48) u60 60),Z3359,(R Z5990 u30 30)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z6362 u30 30),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1391 91),(R Z7465 u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2716 u124 124),Z3806⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z6656 u104 104),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1796,(R (R Z7764 u30 30) u46 46),Z1796,Z1796⟩,Z2869,(R (R (R (R Z5255 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨Z758,(R (R Z6878 u46 46) u111 111),Z758,Z758⟩,Z2001,(R u121 (R u117 Z3142 117) 121),(R (R Z5706 u60 60) u124 124)⟩,⟨⟨Z1082,(R Z7168 u46 46),Z1082,Z1082⟩,(R Z2347 u111 111),Z3495,(R Z6078 u104 104)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R Z6436 u46 46),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1481,Z7510,Z1481,Z1481⟩,(R u117 Z2740 117),Z3875⟩,⟨⟨(R u4 Z551 4),(R Z6710 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1833 4),(R (R Z7812 u46 46) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2916 57),(R (R Z5288 u23 23) u87 87)⟩,⟨⟨Z897,(R Z6978 u46 46),Z897,Z897⟩,Z2083,Z3203,Z5792⟩,⟨⟨Z1124,(R (R Z7256 u30 30) u64 64),Z1124,Z1124⟩,(R u112 (R (R Z2501 u104 104) u111 111) 112),Z3594,Z6162⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6514,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z7659 u64 64),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,(R u53 Z2758 53),(R (R Z5068 u23 23) u87 87)⟩,⟨⟨(R u68 Z592 68),(R Z6775 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1900 117),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2937 121),(R (R Z5394 u60 60) u124 124)⟩,⟨⟨Z970,Z7042,Z970,Z970⟩,Z2198,(R Z3263 u111 111),Z5837⟩,⟨⟨(R u57 Z1242 57),(R (R Z7356 u30 30) u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2602,Z3684,(R Z6232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6262,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1271 121),(R (R Z7384 u46 46) u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2613,Z3692⟩,⟨⟨(R u68 Z365 68),(R Z6538 u30 30),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1614 32),(R (R Z7677 u64 64) u104 104),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2763 53),Z5137⟩,⟨⟨(R u79 Z638 79),(R Z6787 u104 104),(R u79 Z638 79),(R u79 Z638 79)⟩,(R u117 Z1911 117),(R u121 Z2943 121),(R (R Z5416 u60 60) u124 124)⟩,⟨⟨(R u4 Z982 4),(R Z7064 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2224,Z3318,(R (R Z5863 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6326 u104 104),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1337,(R Z7445 u30 30),Z1337,Z1337⟩,Z2678,Z3756⟩,⟨⟨(R u65 Z430 65),(R Z6618 u111 111),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1750,(R (R Z7729 u46 46) u64 64),Z1750,Z1750⟩,(R u53 Z2818 53),(R (R Z5226 u23 23) u87 87)⟩,⟨⟨(R u79 Z739 79),(R (R Z6847 u30 30) u64 64),(R u79 Z739 79),(R u79 Z739 79)⟩,(R Z1971 u104 104),(R u121 Z3036 121),(R (R Z5677 u60 60) u124 124)⟩,⟨⟨Z1023,(R Z7132 u30 30),Z1023,Z1023⟩,(R Z2316 u46 46),Z3390,(R Z6014 u46 46)⟩⟩,⟨⟨⟨Z225,Z6394,Z225,Z225⟩,⟨(R u91 Z1422 91),(R Z7473 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u53 Z2724 53),Z3830⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),(R (R Z6670 u64 64) u104 104),(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨Z1805,(R Z7782 u104 104),Z1805,Z1805⟩,(R Z2883 u64 64),(R (R Z5264 u23 23) u87 87)⟩,⟨⟨(R u65 Z840 65),(R Z6891 u30 30),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2026 u104 104),(R (R Z3180 u30 30) u64 64),Z5723⟩,⟨⟨Z1104,(R Z7184 u46 46),Z1104,Z1104⟩,(R (R Z2399 u78 78) u106 106),Z3505,Z6110⟩⟩,⟨⟨⟨(R u79 Z309 79),Z6462,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1499,Z7576,Z1499,Z1499⟩,(R u117 Z2745 117),Z3880⟩,⟨⟨(R u4 Z561 4),(R Z6727 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1848 68),(R (R Z7819 u46 46) u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2922 57),(R (R Z5303 u23 23) u87 87)⟩,⟨⟨(R Z911 u66 66),(R (R Z7000 u30 30) u64 64),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u121 Z2123 121),Z3208,(R (R Z5811 u60 60) u124 124)⟩,⟨⟨(R u32 Z1197 32),(R Z7292 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2507,Z3615,(R Z6196 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6278 u46 46),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R (R Z7394 u46 46) u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2639,Z3710⟩,⟨⟨(R u68 Z377 68),(R Z6552 u30 30),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1659,(R (R Z7684 u46 46) u64 64),Z1659,Z1659⟩,(R u117 Z2783 117),Z5171⟩,⟨⟨(R Z650 u78 78),(R Z6823 u104 104),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1919,(R u57 Z2951 57),(R (R Z5539 u60 60) u124 124)⟩,⟨⟨(R u4 Z989 4),Z7077,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2236 u111 111),Z3339,(R (R Z5870 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R Z6338 u111 111),Z175,Z175⟩,⟨(R u91 Z1372 91),(R (R Z7450 u30 30) u111 111),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2693,Z3780⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R Z6628 u64 64),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7750 u30 30) u46 46),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u117 Z2835 117),(R (R (R (R Z5232 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R u79 Z748 79),(R Z6862 u64 64),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z1976 u104 104),(R u121 (R u91 Z3040 91) 121),Z5694⟩,⟨⟨(R u117 Z1056 117),(R (R Z7136 u30 30) u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2321,Z3427,(R Z6028 u64 64)⟩⟩,⟨⟨⟨Z257,Z6406,Z257,Z257⟩,⟨Z1461,(R (R Z7483 u46 46) u111 111),Z1461,Z1461⟩,(R u53 Z2729 53),Z3841⟩,⟨⟨(R u79 Z526 79),Z6684,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1815 u67 67),(R Z7794 u111 111),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2903,(R (R Z5277 u23 23) u87 87)⟩,⟨⟨Z859,(R Z6922 u30 30),Z859,Z859⟩,Z2034,(R (R (R Z3184 u30 30) u46 46) u64 64),Z5739⟩,⟨⟨Z1114,(R Z7201 u64 64),Z1114,Z1114⟩,Z2418,Z3533,Z6138⟩⟩,⟨⟨⟨Z334,(R Z6478 u46 46),Z334,Z334⟩,⟨Z1544,(R Z7639 u46 46),Z1544,Z1544⟩,(R u117 Z2750 117),Z3884⟩,⟨⟨(R u68 Z574 68),(R Z6744 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1860 68),(R (R Z7831 u64 64) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2929 57),(R (R Z5308 u23 23) u87 87)⟩,⟨⟨Z917,(R Z7021 u64 64),Z917,Z917⟩,(R Z2131 u106 106),(R Z3232 u64 64),(R (R Z5825 u60 60) u124 124)⟩,⟨⟨Z1221,(R Z7322 u30 30),Z1221,Z1221⟩,(R u121 (R u117 Z2544 117) 121),Z3641,(R Z6210 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6290 u64 64),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1311 u30 30),(R Z7422 u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2649,Z3732⟩,⟨⟨(R u1 Z392 1),(R (R Z6566 u30 30) u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),(R (R Z7696 u30 30) u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2787 117),(R (R Z5187 u60 60) u124 124)⟩,⟨⟨(R u14 Z663 14),(R Z6835 u46 46),(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1945 u46 46),(R u57 (R u42 Z2956 42) 57),(R (R Z5574 u60 60) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R Z7108 u30 30),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2240 u111 111),Z3353,Z5974⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6350,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1388 91),(R Z7460 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2705,Z3794⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R Z6642 u111 111),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1782,(R (R Z7759 u30 30) u46 46),Z1782,Z1782⟩,(R Z2857 u87 87),(R (R Z5249 u23 23) u87 87)⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z6869 u104 104),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,Z1986,(R u57 (R u53 Z3122 53) 57),(R (R Z5702 u60 60) u124 124)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7159 u46 46) u104 104),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2344 u111 111),Z3458,Z6042⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6430,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1472 u30 30),(R Z7488 u64 64),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u117 Z2737 117),Z3868⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z6698 u46 46) u64 64),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u4 Z1827 4),(R Z7806 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2910 u104 104),(R (R Z5283 u23 23) u87 87)⟩,⟨⟨(R Z887 u2 2),(R Z6942 u46 46),(R Z887 u2 2),(R Z887 u2 2)⟩,(R Z2054 u48 48),Z3199,(R (R Z5747 u60 60) u124 124)⟩,⟨⟨Z1118,(R Z7244 u46 46),Z1118,Z1118⟩,(R u112 Z2493 112),Z3589,(R Z6154 u46 46)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6492 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7648 u30 30) u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2755 53),(R (R Z5064 u23 23) u87 87)⟩,⟨⟨(R u68 Z587 68),Z6756,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u53 Z1874 53),(R (R (R Z7837 u46 46) u104 104) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2934 121),(R (R Z5312 u23 23) u87 87)⟩,⟨⟨(R u91 Z952 91),(R (R Z7031 u46 46) u111 111),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2189,Z3237,(R (R Z5832 u60 60) u124 124)⟩,⟨⟨(R (R Z1232 u87 87) u96 96),(R Z7343 u30 30),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2576,Z3671,(R Z6220 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6306,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1330,(R Z7433 u64 64),Z1330,Z1330⟩,Z2665,Z3738⟩,⟨⟨(R u65 Z418 65),(R Z6606 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,(R Z7711 u64 64),Z1712,Z1712⟩,(R u53 Z2807 53),(R (R (R (R Z5205 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨(R u79 Z733 79),(R Z6843 u30 30),(R u79 Z733 79),(R u79 Z733 79)⟩,Z1959,(R (R Z2998 u106 106) u124 124),(R (R Z5585 u60 60) u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z7124 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u112 Z2273 112),Z3373,Z5998⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6370,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1392 91),Z7466,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2717 u124 124),Z3809⟩,⟨⟨Z493,(R (R Z6658 u46 46) u104 104),Z493,Z493⟩,⟨Z1797,(R (R (R Z7765 u30 30) u46 46) u64 64),Z1797,Z1797⟩,Z2871,(R (R Z5257 u23 23) u87 87)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z6879 u46 46),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,Z2016,(R u121 (R u117 Z3148 117) 121),Z5719⟩,⟨⟨Z1088,(R (R Z7169 u46 46) u64 64),Z1088,Z1088⟩,(R u112 Z2376 112),Z3496,(R Z6086 u46 46)⟩⟩,⟨⟨⟨Z281,Z6442,Z281,Z281⟩,⟨Z1495,Z7520,Z1495,Z1495⟩,(R u117 Z2741 117),Z3876⟩,⟨⟨(R u4 Z554 4),(R Z6712 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1834 4),(R Z7813 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2917 57),(R (R (R (R Z5289 u23 23) u60 60) u87 87) u124 124)⟩,⟨⟨Z899,(R Z6981 u64 64),Z899,Z899⟩,(R u57 (R u42 Z2086 42) 57),Z3204,(R (R Z5793 u60 60) u124 124)⟩,⟨⟨Z1125,(R Z7271 u64 64),Z1125,Z1125⟩,(R u112 (R (R Z2502 u104 104) u111 111) 112),Z3595,(R Z6166 u64 64)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z6518 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1592 91),(R Z7663 u46 46),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2759 53),(R (R Z5069 u23 23) u87 87)⟩,⟨⟨Z599,(R Z6778 u64 64),Z599,Z599⟩,⟨(R u117 Z1903 117),(R (R Z7843 u46 46) u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2938 121),Z5396⟩,⟨⟨(R u4 Z973 4),(R Z7043 u30 30),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2207,(R u112 Z3293 112),(R (R Z5854 u60 60) u124 124)⟩,⟨⟨(R u57 Z1254 57),(R (R Z7358 u30 30) u46 46),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2607,Z3686,Z6234⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19200 ok19200)
