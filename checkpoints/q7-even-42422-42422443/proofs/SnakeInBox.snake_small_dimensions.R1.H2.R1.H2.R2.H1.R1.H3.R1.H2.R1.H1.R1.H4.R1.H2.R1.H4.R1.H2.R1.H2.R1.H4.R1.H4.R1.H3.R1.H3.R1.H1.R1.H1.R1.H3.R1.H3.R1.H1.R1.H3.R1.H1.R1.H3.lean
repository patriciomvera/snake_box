import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s43287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 12550774955) (lf 13825065006) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 1022413883442593828) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 7969840197942238478356) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 126452763508782) (lf 10403029131) (lf 10403029131)) (node (lf 11879645328) (lf 917558) (lf 11879645328) (lf 11879645328)) (node (lf 131406606508239) (lf 1022424880303865918) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056371) (lf 1153049058291286042) (lf 2056371) (lf 2056371))) (node (node (lf 954846693886673028) (lf 917509) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 9371972926716181774420) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106488855) (lf 8559982881516640485388) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 990895283926171696) (lf 3293443) (lf 3293443))) (node (node (lf 11476967587) (lf 14362591318) (lf 11476967587) (lf 11476967587)) (node (lf 499769) (lf 1022418280012775438) (lf 499769) (lf 499769)) (node (lf 843875) (lf 990883187016384526) (lf 843875) (lf 843875)) (node (lf 3408193) (lf 1153030368875036732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 16912449582) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1022425978204897318) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 1153040261795479572) (lf 8389501005) (lf 8389501005))) (node (node (lf 774698310208405636) (lf 1135006071070359604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 12482986042) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 1130525565549002822) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7969840206738331500580) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 1144039658604183652) (lf 10268893333) (lf 10268893333)) (node (lf 4094124085) (lf 15301640282) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962176198) (lf 7305703363693911605260) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326223) (lf 8191246178216592326704) (lf 3326223) (lf 3326223))) (node (node (lf 125905692565667) (lf 9297969755648862617644) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 1022408384810631188) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 7674728318260832927758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457357) (lf 1044956072580546622) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1613957) (lf 1294471) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 954862084565925940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 1022435874480783408) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 7231970436092025864214) (lf 7449927759) (lf 7449927759))) (node (node (lf 927820697673220230) (lf 12482723847) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996881045) (lf 13690945612) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 17181925596) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 6936768496512700645414) (lf 2056379) (lf 2056379))) (node (node (lf 102265185853578) (lf 10603642926) (lf 102265185853578) (lf 102265185853578)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564368537) (lf 8191201122429109239820) (lf 14564368537) (lf 14564368537)) (node (lf 3227943) (lf 8191201146618365050936) (lf 3227943) (lf 3227943))) (node (node (lf 92370185240710) (lf 11543461932) (lf 92370185240710) (lf 92370185240710)) (node (lf 56630687899719) (lf 140752723279892) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 7674539170375017906196) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 1153049061244076102) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187973) (lf 954857687928700972) (lf 1187973) (lf 1187973)) (node (lf 91277957880799342247591950) (lf 13690830902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1695823) (lf 140754334187576) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 6936804518712649908250) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013707411) (lf 1026937272199315540) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 138552290541646) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785989) (lf 7674512144379207122956) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544902529118) (lf 1153025969352065062) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606218076311) (lf 10604118070) (lf 122606218076311) (lf 122606218076311)) (node (lf 34638576148527) (lf 1022421578413490188) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 1153049057351761932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473717) (lf 1153043562746331192) (lf 3473717) (lf 3473717))) (node (node (lf 11342766245) (lf 12080021550) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1022413882771505178) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7010555462912068419604) (lf 893003) (lf 893003)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 837764100167843978) (lf 1144027563506122798) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638012101) (lf 1022425978070679588) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 1153024868632461332) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 139646903238702) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 1144040757645852726) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 140754334236734) (lf 113813078204559) (lf 113813078204559)) (node (lf 137454121795762) (lf 7010555471708161441828) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1135023662652325972) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151126) (lf 7231862344203410636812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 7231979457584931782704) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 15436333158) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1022425976594284558) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 7010555459613533536270) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 1153035866433257532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 126452897726469) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 126451354222638) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 140752723427366) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1153043560330412052) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 442373) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337364) (lf 126456320278586) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513271052884099144) (lf 124809335406672) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 15638143161) (lf 1153024869706203172) (lf 15638143161) (lf 15638143161))) (node (node (lf 14563877013) (lf 1144040758115811430) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 17046683738) (lf 8389107771) (lf 8389107771)) (node (lf 999917328870719638) (lf 8191147079233580695564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162391) (lf 8560226095687728234544) (lf 3162391) (lf 3162391))) (node (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 846758100450377748) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 990906276760911886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 8191246189211708604484) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 10604306544) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 125356405981236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 140752723509296) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449731119) (lf 7674701301061115166742) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 1135009369605242938) (lf 11879456911) (lf 11879456911)) (node (lf 846776247694688404) (lf 13691125836) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14295916691) (lf 6493893502061884063756) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065756220) (lf 8560081975002093977638) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 221197) (lf 1294382) (lf 221197) (lf 221197)) (node (lf 1135011022429913260) (lf 1135033558256975974) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12765696389844703002650) (lf 1153025967607234572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3391789) (lf 7969849224932702535736) (lf 3391789) (lf 3391789))) (node (node (lf 126455045701766) (lf 11543642156) (lf 126455045701766) (lf 126455045701766)) (node (lf 98531217821732469624815622) (lf 1022420479572934678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1153006176934510612) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490139) (lf 1153049061915164752) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 94567060602924) (lf 1253521) (lf 1253521)) (node (lf 3288719405) (lf 1135020364117164086) (lf 3288719405) (lf 3288719405)) (node (lf 52232238784583) (lf 1130511271226540092) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 7010609509406131847194) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 14362386518) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 1135020364117442638) (lf 12416622761) (lf 12416622761)) (node (lf 119311307415701) (lf 1153002877862707212) (lf 119311307415701) (lf 119311307415701)) (node (lf 115457101795695841518534718) (lf 1153035864956862502) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014031999119) (lf 1135009371282964538) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 1022435872064864268) (lf 140200551866527) (lf 140200551866527)) (node (lf 1576329145188270158) (lf 1153002877996924942) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3424567) (lf 7969849227131725791292) (lf 3424567) (lf 3424567))) (node (node (lf 11879653541) (lf 102258474139694) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 1022421579353014298) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 7969786154746709934100) (lf 909355) (lf 909355)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 14362001454) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1044959919126413348) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1153029266679037972) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 918833288956182580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 918836586081779770) (lf 12148170899) (lf 12148170899)) (node (lf 131405532684431) (lf 124809335308356) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852564565) (lf 8560081973902582349860) (lf 7852564565) (lf 7852564565))) (node (node (lf 1252047979033059334) (lf 17046683653) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 9224227824150619963546) (lf 125358687682646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441748119) (lf 6494001588452941152268) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 1153025970023153712) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 1144040759793533030) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 124809334865934) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 990893082621181966) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 999920076172542012) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 98966650806324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 102266661453876) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1022420481317765168) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 7674593214670058078230) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593105863866925062) (lf 125353251864630) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740197) (lf 1026922977138868282) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912791199944) (lf 140752723771472) (lf 114912791199944) (lf 114912791199944)) (node (lf 15571026104) (lf 7674728330355460833316) (lf 15571026104) (lf 15571026104))) (node (node (lf 6107127827) (lf 138546787516423) (lf 6107127827) (lf 6107127827)) (node (lf 499757) (lf 15301738596) (lf 499757) (lf 499757)) (node (lf 189121973370964) (lf 7674674273965792755724) (lf 189121973370964) (lf 189121973370964)) (node (lf 3326231) (lf 1044956071641022512) (lf 3326231) (lf 3326231))) (node (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 1022425976996937748) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 1153043559927758862) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 8560226106682844512324) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 139648581034110) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 139650057355316) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 1022421581366280248) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017630414) (lf 1153049058022850582) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14027202705) (lf 112159112429644) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 9298185946023162839116) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 990869992742436876) (lf 1744981) (lf 1744981)) (node (lf 141304224653501) (lf 8560118003799113007142) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4093861901) (lf 98966650142772) (lf 4093861901) (lf 4093861901)) (node (lf 138551150149804) (lf 1022398488668962828) (lf 138551150149804) (lf 138551150149804)) (node (lf 139103053717709) (lf 990906276626694156) (lf 139103053717709) (lf 139103053717709)) (node (lf 3359023) (lf 1153025970560024632) (lf 3359023) (lf 3359023))) (node (node (lf 3825541159) (lf 1035922479812231212) (lf 3825541159) (lf 3825541159)) (node (lf 127007486189767) (lf 1022425977131155478) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 990882087907393556) (lf 15638257893) (lf 15638257893)) (node (lf 3514795) (lf 1153049062854688862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646745) (lf 8925921326) (lf 1646745) (lf 1646745)) (node (lf 3288703017) (lf 1144030862041055286) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 1022435875286089788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974931) (lf 990896381961420826) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1106010) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1135023662652145748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 972894631594852500) (lf 1153003977374351372) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140203773386943) (lf 7674674293757002055728) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 855771350710796430) (lf 113260301598798) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139650796044446) (lf 1044959917515800588) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699514015) (lf 1153003977508569102) (lf 140202699514015) (lf 140202699514015)) (node (lf 3359035) (lf 1153025970828460092) (lf 3359035) (lf 3359035))) (node (node (lf 15637815465) (lf 7516635182) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 1022435873004388378) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 6936804515414115024916) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 138546787336238) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 1022420480646676518) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 990906277163565076) (lf 7584194605) (lf 7584194605))) (node (node (lf 95117487743115) (lf 12080701492) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 954865383100809274) (lf 1482805) (lf 1482805)) (node (lf 8781587041621250719886) (lf 1022431477910601798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800663) (lf 990893084097576996) (lf 8523800663) (lf 8523800663))) (node (node (lf 711652314142883974) (lf 1035953267681312868) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124085) (lf 139652339056726) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 990883186882166796) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 8560172052492199690288) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608580) (lf 1135001672419229740) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 140752723230734) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 1153024868229808142) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 1153049060572987452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 565253) (lf 113260301967438) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 9371783757939645825076) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 1022425978875985968) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523751535) (lf 1153018271696814102) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124972175) (lf 139647037456438) (lf 113810124972175) (lf 113810124972175)) (node (lf 99517816152213) (lf 113263388508236) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791167120) (lf 124809469722718) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007707) (lf 1044956070835716132) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776331) (lf 837764099294576684) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570810925) (lf 138553901154406) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564384981) (lf 7010609501709550452748) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 7010609525898806263864) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 116559775957036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 124809334915092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071984270166999206) (lf 6493947549655459119124) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211609) (lf 1153049061109858372) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187975) (lf 94566925910060) (lf 1187975) (lf 1187975)) (node (lf 25841409253391) (lf 9372080995515052818484) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 124809335210040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722695729) (lf 6936768489915630878746) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812111379) (lf 13825515598) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 13825163342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308434414017740820) (lf 6789068428839538032652) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060609606910140) (lf 990895283255083046) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 4093812749) (lf 113260301500470) (lf 4093812749) (lf 4093812749)) (node (lf 8523341883) (lf 1022413881831981068) (lf 8523341883) (lf 8523341883)) (node (lf 16913244364) (lf 999920072951316492) (lf 16913244364) (lf 16913244364)) (node (lf 3522863) (lf 1153035866164822072) (lf 3522863) (lf 3522863))) (node (node (lf 7046766629) (lf 98959670804526) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 1022439171270885398) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 990883187419037716) (lf 15638241449) (lf 15638241449)) (lf 3457381))) (node (node (node (lf 1006739467) (lf 116557158711342) (lf 1006739467) (lf 1006739467)) (node (lf 97318323159184) (lf 737334) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858300559) (lf 1130525564877914172) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 999920073890840602) (lf 679987) (lf 679987))) (node (node (lf 117108257235091) (lf 15435874309) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124557991190806554) (lf 14227996756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775721043) (lf 7010456379322219577356) (lf 52232775721043) (lf 52232775721043)) (node (lf 1148555359906676926) (lf 1153022671488221232) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581552427150) (lf 1135020366399242318) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228325425) (lf 1022399588314824718) (lf 4228325425) (lf 4228325425)) (node (lf 139652943691934) (lf 6936723447322287325198) (lf 139652943691934) (lf 139652943691934)) (node (lf 3506491) (lf 8191237177614407335996) (lf 3506491) (lf 3506491))) (node (node (lf 3154485291) (lf 1144016568389681198) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 1044959918455324698) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 8560117993903508357140) (lf 1941707) (lf 1941707)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 1026933971449659438) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 1022418281489170468) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 990895282047123476) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 8926396462) (lf 11476770955) (lf 11476770955)) (node (lf 97318323159184) (lf 16912449590) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609573945487) (lf 1022425979815510078) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859795) (lf 7674593222366639472676) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 1089648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399583387) (lf 1035944470044786772) (lf 103916399583387) (lf 103916399583387)) (node (lf 47834326425623) (lf 1153006176397639692) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 8191201142220318539824) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 1294426) (lf 12013838499) (lf 12013838499)) (node (lf 499761) (lf 1022420479036063758) (lf 499761) (lf 499761)) (node (lf 1876195) (lf 1153012773601722382) (lf 1876195) (lf 1876195)) (node (lf 3440961) (lf 990906279847919676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 17046683694) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 936839988602601510) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 999920073488187412) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 102263507337270) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987297813) (lf 102262098313274) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 1044959921408114758) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248887001) (lf 990895283120865316) (lf 17248887001) (lf 17248887001))) (node (node (lf 12416393367) (lf 1144039658738401380) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 15435874394) (lf 68723570860085) (lf 68723570860085)) (node (lf 999917878962176150) (lf 7674638245168773726220) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195157) (lf 1153030368069730352) (lf 3195157) (lf 3195157))) (node (node (lf 125906229436579) (lf 9371756731943835041836) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 792714904921833492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044961022799544484) (lf 8191237152325639897102) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440975) (lf 140752253861950) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1105927) (lf 125354929872996) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 124809335144496) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 7674692293861860409366) (lf 7449927727) (lf 7449927727))) (node (node (lf 927828394321764486) (lf 12483354682) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 846777897163571364) (lf 112157702963276) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107619411) (lf 1044959923018727518) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 7010555472807673069606) (lf 2072701) (lf 2072701))) (node (node (lf 102264984453258) (lf 102265185058862) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 1035953266137808996) (lf 139100906021037) (lf 139100906021037)) (node (lf 977398781112287384) (lf 8560136003903971360780) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260711) (lf 8560136028093227171896) (lf 3260711) (lf 3260711))) (node (node (lf 1035920284480454790) (lf 94565516918828) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 140754333892628) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 990876590349172756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 999920077514719312) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253509) (lf 11543814188) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 13825065014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 855787289937690684) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 7674674281662374150170) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 116557158940756) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 139651802185806) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785941) (lf 990873291277369356) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093884496544902529086) (lf 7674728331454972461094) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014032031887) (lf 918836589168787514) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 1022424876948422668) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 6493920524759159963662) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 1153049060304551992) (lf 3506485) (lf 3506485))) (node (node (lf 11879653543) (lf 1026919677798285358) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 1022418280818081818) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 7231916391796985692180) (lf 892971) (lf 892971)) (lf 3539303)))) (node (node (node (node (lf 286731) (lf 3375485) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 14227767342) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 936838889090973732) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 990896381558767636) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 139647037456430) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 138546787516470) (lf 3959873587) (lf 3959873587)) (node (lf 122609439694991) (lf 1022425980218163268) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566565) (lf 7674638258362913259556) (lf 8389566565) (lf 8389566565))) (node (node (lf 1252030384766599174) (lf 16912523388) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 102816351084699) (lf 1144030862041284692) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038389123694614) (lf 7674584201973245181964) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 7674701315354766327856) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1294448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 936826794463068174) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 990910677894496316) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 9060614149) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 138546787516462) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 828759095103651888) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 1153049057888632852) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 1089590) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 12483166266) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513271052884082760) (lf 1022439175163199568) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17181769944) (lf 7231979450987862016036) (lf 17181769944) (lf 17181769944))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 125351842578522) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 1153018271025725452) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 1153035865627951152) (lf 3211543) (lf 3211543))) (node (node (lf 6641602578041397330052) (lf 837764096207568940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1022420479438716948) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1153035863346249742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260753) (lf 8560181070686570725444) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 138549069389948) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 126455917625396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 140754334122032) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 990906277297782806) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 954875280114745420) (lf 14026940559) (lf 14026940559)) (node (lf 846777897163456660) (lf 138552156323916) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430134467) (lf 6936615359831718608908) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065690684) (lf 1153018272770555942) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 499739) (lf 126454441230382) (lf 499739) (lf 499739)) (node (lf 138551150198964) (lf 1144040757645934694) (lf 138551150198964) (lf 138551150198964)) (node (lf 12765696389844702937114) (lf 1153029266142167052) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3440941) (lf 990896383974686776) (lf 3440941) (lf 3440941))) (node (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 1130506870629826582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 6493992585651732906004) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539291) (lf 140752254074968) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384593) (lf 1135001673023848492) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 14227767350) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 1022425979681292348) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 7674692296060883664922) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 12416622745) (lf 117661971955796) (lf 12416622745) (lf 12416622745)) (node (lf 121510330671253) (lf 6493929530858903093260) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358887647) (lf 8560289140584953397286) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218043535) (lf 13691502668) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819316894) (lf 124809334849548) (lf 12819316894) (lf 12819316894)) (node (lf 140202699579599) (lf 6124994650483552600078) (lf 140202699579599) (lf 140202699579599)) (node (lf 3473719) (lf 990896384243122236) (lf 3473719) (lf 3473719))) (node (node (lf 12416524453) (lf 113254932594734) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 1022424877887946778) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 990888684977258516) (lf 811083) (lf 811083)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 117655261069358) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 140752723410980) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 7674737328758622568468) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 954862085975212084) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 113262180548666) (lf 12550824099) (lf 12550824099)) (node (lf 131406606491791) (lf 1022439174357893188) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564533) (lf 1153018272636338212) (lf 7852564533) (lf 7852564533))) (node (node (lf 118207768879251) (lf 17046741118) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224218816401005428890) (lf 126458199326806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610110881991) (lf 6936723446222775697420) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 139648580960368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 1022439170734014478) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 7674692289463813898254) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 1044956072446328892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106501) (lf 10604290102) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 8412553066105004310580) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386436) (lf 1130506872374657072) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1135037413527748780) (lf 6936768487716607623190) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1216014783430647814) (lf 126452763508790) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 101716973740181) (lf 1135009369001164858) (lf 101716973740181) (lf 101716973740181)) (node (lf 941365585509941392) (lf 124809335472216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753059381432) (lf 7674737337554715590692) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 6107127819) (lf 139646903238768) (lf 6107127819) (lf 6107127819)) (node (lf 8389107757) (lf 138553766936676) (lf 8389107757) (lf 8389107757)) (node (lf 1549287205854937160) (lf 7969822179145682452492) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3375389) (lf 140752253747248) (lf 3375389) (lf 3375389))) (node (node (lf 8412526040113757855876) (lf 8486421102795223040044) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 1022431474555158548) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 1153049057485979662) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 1153035866970128452) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 94566925844524) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 9371972909123995729972) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 1022424879901212728) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856913489) (lf 7674593216869081333786) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936845489248256140) (lf 1135019265209892940) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772698647) (lf 7896161339924160348238) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 5682263784414951669772) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224522429) (lf 1153022670817132582) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 172045) (lf 918833290633904180) (lf 172045) (lf 172045)) (node (lf 1564735) (lf 1022401787203895308) (lf 1564735) (lf 1564735)) (node (lf 138553297895628) (lf 1153035863212032012) (lf 138553297895628) (lf 138553297895628)) (node (lf 3408175) (lf 7674728341350577111096) (lf 3408175) (lf 3408175))) (node (node (lf 7046766631) (lf 9371981911925203976236) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 1022431474689376278) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 1153011674492731412) (lf 15638257865) (lf 15638257865)) (lf 3375461))) (node (node (node (lf 1646761) (lf 102263507337262) (lf 1646761) (lf 1646761)) (node (lf 7583703085) (lf 14362001462) (lf 7583703085) (lf 7583703085)) (node (lf 100949364581849158054887438) (lf 1130522266342981692) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974899) (lf 1153025968546758682) (lf 974899) (lf 974899))) (node (node (lf 5704425491) (lf 8926396506) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550665754) (lf 1144030862041104468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990909030104334484) (lf 6493947545257412608012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153061709118554334) (lf 990893084902883376) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 999886538786652302) (lf 13825720398) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17047216286) (lf 140752723214348) (lf 17047216286) (lf 17047216286)) (node (lf 139652943757518) (lf 1153006176531857422) (lf 139652943757518) (lf 139652943757518)) (node (lf 3391803) (lf 7674728343549600366652) (lf 3391803) (lf 3391803))) (node (node (lf 15637881001) (lf 139646432886830) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 124809334964250) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7010591491709087449108) (lf 1958125) (lf 1958125)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 15301640238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521035) (lf 1130506871703568422) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 8191291198819703324692) (lf 8389501029) (lf 8389501029))) (node (node (lf 112709673787531) (lf 1026919680013271092) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286629) (lf 9298113878533520130106) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297806) (lf 1022435875957178438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800631) (lf 8560118002699601379364) (lf 8523800631) (lf 8523800631))) (node (node (lf 7895918115861830975622) (lf 125353251962980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124077) (lf 1026938370301657174) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631447) (lf 6789194529629104635916) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 1153029268558086192) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552483) (lf 1144008871808188460) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 140754333843470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 990896381156114446) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 1153030369009254462) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 117658348478550) (lf 1155205) (lf 1155205)) (node (lf 130304812884133) (lf 112162266251316) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 936845486160740400) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 6936804516513626652694) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124955787) (lf 954865384510095418) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916265447589) (lf 116561923440716) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912656949392) (lf 127558584336488) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007675) (lf 1153043561404153892) (lf 1007675) (lf 1007675))) (node (node (lf 837756402512576650) (lf 11544018988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389107765) (lf 139653412798566) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 7305757406889440149516) (lf 14564384969) (lf 14564384969)) (node (lf 3227941) (lf 7674692312553558081592) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 954857686519414828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 1022439171136667668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1044962122311188646) (lf 6789095454835348815892) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227993) (lf 1153035867104346182) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253511) (lf 837764097616855084) (lf 1253511) (lf 1253511)) (node (lf 34637770743823) (lf 954865381221548086) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132620) (lf 1022439173552586808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 7674638252865355120666) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 13825531982) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 125358150811726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237843) (lf 6936642381429482881036) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153060609606779068) (lf 1153024869840420902) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1279055281267048460) (lf 1294390) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 4228309039) (lf 1022418279878557708) (lf 4228309039) (lf 4228309039)) (node (lf 138553297895628) (lf 1044956069225103372) (lf 138553297895628) (lf 138553297895628)) (node (lf 3309873) (lf 999920075904106552) (lf 3309873) (lf 3309873))) (node (node (lf 3825606697) (lf 837768490630152238) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 1044959918186889238) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 1153012774004375572) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359079))) (node (node (node (lf 1812062219) (lf 8926216238) (lf 1812062219) (lf 1812062219)) (node (lf 11879678120) (lf 7516930102) (lf 11879678120) (lf 11879678120)) (node (lf 122609573945543) (lf 1044959920737026108) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 1044956070164627482) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136283283) (lf 15436128358) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559987) (lf 138552693194836) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232775721031) (lf 7674539165976971395084) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249067261) (lf 7010609521500759752752) (lf 17249067261) (lf 17249067261))) (node (node (lf 1335331) (lf 963886879093735508) (lf 1335331) (lf 1335331)) (node (lf 516153) (lf 1022401787338113038) (lf 516153) (lf 516153)) (node (lf 1144036915261587614) (lf 7305658328797149446158) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3522875) (lf 1153029269363392572) (lf 3522875) (lf 3522875))) (node (node (lf 3959791659) (lf 13690830894) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 140752723329050) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1153022669609173012) (lf 1941675) (lf 1941675)) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 12550758563) (lf 1035941170838618158) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1022420480512458788) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 8191201126827155750932) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 9060614190) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 17046683702) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 124809335259198) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859763) (lf 6789194542823244169252) (lf 1859763) (lf 1859763))) (node (node (lf 954862087049461892) (lf 917511) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 9298194957620464107604) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232641372183) (lf 6493992581253686394892) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 8560136023695180660784) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 10604118106) (lf 11476983971) (lf 11476983971)) (node (lf 466993) (lf 1022421578547707918) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 6789194530728616263694) (lf 1892579) (lf 1892579)) (node (lf 3473729) (lf 8191291220809935880252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 125351842578478) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1022431475763118118) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 1044956069761974292) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 112159112134710) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93089501971846011145191444) (lf 1135009369000984634) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434569) (lf 140752723689542) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248886969) (lf 8191201135623248773156) (lf 17248886969) (lf 17248886969))) (node (node (lf 14563877015) (lf 126452763590758) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 917594) (lf 4094124077) (lf 4094124077)) (node (lf 972895731106496662) (lf 7969786150348663422988) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277077) (lf 990906279042613296) (lf 3277077) (lf 3277077))) (node (node (lf 99517413531813) (lf 927836086473244716) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 1022413882368851988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 1153029266276384782) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457359) (lf 1153043563148984382) (lf 3457359) (lf 3457359)))) (node (node (node (lf 122887) (lf 126454441500774) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 12080332852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 1044959919931719728) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 7969840199041750106134) (lf 8523735119) (lf 8523735119))) (node (node (lf 927828394254614662) (lf 1026922978548154426) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 846777897163571348) (lf 125358016593996) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430150867) (lf 140752723886174) (lf 14430150867) (lf 14430150867)) (node (lf 1711436586065756268) (lf 7305703377987562766374) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 112160789856302) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100905971885) (lf 9371981942711529554020) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909840411) (lf 1153024868095590412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 1153024871048380472) (lf 3309863) (lf 3309863))) (node (node (lf 1035920284480454790) (lf 125355869110316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 1022408384944848918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 8191048004439824875540) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440987) (lf 140752254009424) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384581) (lf 1026915281966759980) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 1026933971449659446) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784587) (lf 1022421581634715708) (lf 52232238784587) (lf 52232238784587)) (node (lf 974965) (lf 990893083426488346) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 1135023663390621780) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 1035941171509903438) (lf 3825639465) (lf 3825639465)) (node (lf 121510599237829) (lf 8191020978444014092300) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902398014) (lf 990906278371524646) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122606218076303) (lf 12483543098) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216705583) (lf 1022425976460066828) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 7674512145478718750734) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 7231979464182001549372) (lf 3522869) (lf 3522869))) (node (node (lf 12416524455) (lf 1135006070465789998) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 1022420479841370138) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 7305703368091958116372) (lf 909411) (lf 909411)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 116555749425198) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638077641) (lf 124809335046180) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 1153025968144105492) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 98964972421172) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 139646433361974) (lf 12550840499) (lf 12550840499)) (node (lf 131406606491847) (lf 1022431477776384068) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566549) (lf 990888686051000356) (lf 8389566549) (lf 8389566549))) (node (node (lf 1252047976952643590) (lf 16912449543) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9224227824150620029098) (lf 9372081013107238862932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110882003) (lf 8191093036038052151308) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211529) (lf 990896383437815856) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 16912728188) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 1022431474152505358) (lf 5033730115) (lf 5033730115)) (node (lf 64328477483077) (lf 990888684574605326) (lf 64328477483077) (lf 64328477483077)) (node (lf 3195205) (lf 8191327249606954909756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 94568604295212) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 139646433361966) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 1022418282294476848) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 1153006177068728342) (lf 16980484301) (lf 16980484301))) (node (node (lf 1215997189164187654) (lf 442375) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593222676) (lf 138550948364346) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858317001) (lf 1130525566220091472) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181769912) (lf 7674701308757696561188) (lf 17181769912) (lf 17181769912))) (node (node (lf 972878684850667668) (lf 138546787516421) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499765) (lf 1144040757645852762) (lf 499765) (lf 499765)) (node (lf 48934106603593) (lf 6936804511016068513804) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 990910677089189936) (lf 3227927) (lf 3227927))) (node (node (lf 8412490009117514285188) (lf 7600977387255553949740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182403) (lf 1022421578950361108) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563297027211302) (lf 1153040261392826382) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342673) (lf 1153030369411907652) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1171591) (lf 138549069406332) (lf 1171591) (lf 1171591)) (node (lf 26941189349415) (lf 12080513076) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 1022420481854636088) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1153035863883120662) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 13691297868) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796951) (lf 139651667968076) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 7674485122781442850828) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 6936804525309719674918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812111373) (lf 10604118062) (lf 1812111373) (lf 1812111373)) (node (lf 138551150198956) (lf 9372081023002843512934) (lf 138551150198956) (lf 138551150198956)) (node (lf 12765696388194831515674) (lf 990900779068473356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457325) (lf 8191210153817619808312) (lf 3457325) (lf 3457325))) (node (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 118210990497987) (lf 1022421579084578838) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227497) (lf 7231862348601457147924) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162463) (lf 140752388325470) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1646737) (lf 1144008872278605868) (lf 1646737) (lf 1646737)) (node (lf 3288719401) (lf 116555749425206) (lf 3288719401) (lf 3288719401)) (node (lf 52232238784527) (lf 1022431477239513148) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007735) (lf 990895282449776666) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 117656670568534) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 14227816532) (lf 101716906541208) (lf 101716906541208)) (node (lf 990910679573217476) (lf 6936651388628737638412) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141304358887615) (lf 6936804530807277813808) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122608365592727) (lf 1135019266887614540) (lf 122608365592727) (lf 122608365592727)) (node (lf 17047216314) (lf 1022439170599796748) (lf 17047216314) (lf 17047216314)) (node (lf 122609976598687) (lf 6936651389728249266190) (lf 122609976598687) (lf 122609976598687)) (node (lf 3522871) (lf 8191210156016643063868) (lf 3522871) (lf 3522871))) (node (node (lf 15637749925) (lf 442414) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 1022425977399590938) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 8191147083631627206676) (lf 811051) (lf 811051)) (lf 3539307)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 737326) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 1022413883576811558) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 990900779605344276) (lf 8389533805) (lf 8389533805))) (node (node (lf 5167751181) (lf 98964972716084) (lf 5167751181) (lf 5167751181)) (node (lf 12550824083) (lf 9298086856935755857978) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297862) (lf 1044959921273897028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852433461) (lf 7231952429390097743908) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 17046683655) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227823600260169882) (lf 14362214486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610110881943) (lf 7674593209172499939340) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 7969876242132420296752) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 927836086473179180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1130525561790906382) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 7969840194643703595022) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 140752253845564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 172037) (lf 10604306486) (lf 172037) (lf 172037)) (node (lf 130304812916909) (lf 837768494254080052) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531386380) (lf 1022421580829409328) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 8926396470) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915996995749) (lf 1144016568390123578) (lf 103915996995749) (lf 103915996995749)) (node (lf 941365585509941392) (lf 1022439175700070488) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024123) (lf 990906278237306916) (lf 1024123) (lf 1024123))) (node (node (lf 6107389979) (lf 1144052852877934716) (lf 6107389979) (lf 6107389979)) (node (lf 1024061) (lf 139653278580836) (lf 1024061) (lf 1024061)) (node (lf 189121973370952) (lf 990893082486964236) (lf 189121973370952) (lf 189121973370952)) (node (lf 3490077) (lf 1153043562209460272) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 9298077842039919706156) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1022435872601735188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 6936651393026784149524) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 999920076709412932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598057) (lf 94567060062252) (lf 598057) (lf 598057)) (node (lf 61026184060967) (lf 9371981916323250487348) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 1022425979412856888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 1153012774407028762) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1144026464464650316) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 116562057658446) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308436063486623812) (lf 6051198665889813790732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104127525053) (lf 7674692302657953431590) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 499733) (lf 12080889908) (lf 499733) (lf 499733)) (node (lf 4228341815) (lf 1022407284762116108) (lf 4228341815) (lf 4228341815)) (node (lf 14832795852) (lf 990910674673270796) (lf 14832795852) (lf 14832795852)) (node (lf 3440943) (lf 990900782021263416) (lf 3440943) (lf 3440943))) (node (node (lf 3288670245) (lf 1135001672419770412) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 1022435872735952918) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257833) (lf 6494001592850987663380) (lf 15638257833) (lf 15638257833)) (lf 3391845))) (node (node (node (lf 7379454317793767374980) (lf 112159112134702) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703081) (lf 1035945568885194806) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644899552838074382) (lf 124809335242812) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811091) (lf 990906277566218266) (lf 811091) (lf 811091))) (node (node (lf 5704687637) (lf 15301910628) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550600218) (lf 125358553464916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 990910679573102740) (lf 6789095450437302304780) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153061709118554302) (lf 8191183127821809025072) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 999903581552459926) (lf 1026933975342153806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228358201) (lf 140754333827084) (lf 4228358201) (lf 4228358201)) (node (lf 122609909481630) (lf 7674584203072756809742) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440955) (lf 7969876248729490063420) (lf 3440955) (lf 3440955))) (node (node (lf 8560118009301034123428) (lf 12482723886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 138003474497562) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 7674674278363839266836) (lf 1941731) (lf 1941731)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 15435874350) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 1022421580158320678) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 1153035863748902932) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 1026919677798285319) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286613) (lf 9371900854828492554298) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125265038) (lf 124809335324742) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 7010609514903689986084) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 125351842578439) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499771) (lf 1035945569556414550) (lf 499771) (lf 499771)) (node (lf 118211661586583) (lf 6936768482219049484300) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 7674737344151785357360) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063587) (lf 6862999537914772619308) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1022401787740766228) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 1153025967741452302) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342663) (lf 990906279982137406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1220741) (lf 10604306522) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 113261777895476) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 1022431476434206768) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 7674674279463350894614) (lf 7584210991) (lf 7584210991))) (node (node (lf 711647915559436422) (lf 12482723845) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447573) (lf 9298113888429124780108) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 17181671523) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 1153049058962374692) (lf 2072827) (lf 2072827))) (node (node (lf 86871821664394) (lf 94568604106796) (lf 86871821664394) (lf 86871821664394)) (node (lf 8389107757) (lf 16912449648) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 7674692288364302270476) (lf 14564384921) (lf 14564384921)) (node (lf 3309861) (lf 7969840217733447778360) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 9371900847131911159852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167501956) (lf 1130525562193559572) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071983720075411622) (lf 6936669407425293664276) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277145) (lf 140752253927494) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384583) (lf 918828890909671468) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 12482723894) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 1044959920468590648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 990888685379911706) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 14227767301) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 126457662455886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307530437) (lf 7010429357724455305228) (lf 119311307530437) (lf 119311307530437)) (node (lf 1139548160517701820) (lf 7674701309857208188966) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 87421577519247) (lf 125354929586230) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341879) (lf 1022420478901846028) (lf 8523341879) (lf 8523341879)) (node (lf 138553297895628) (lf 140752253452300) (lf 138553297895628) (lf 138553297895628)) (node (lf 3375413) (lf 1044956072177893432) (lf 3375413) (lf 3375413))) (node (node (lf 7046832169) (lf 963869282075574318) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 1022407285701640218) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 6789194534027151147028) (lf 909421) (lf 909421)) (lf 3408231))) (node (node (node (lf 2885804043) (lf 1089582) (lf 2885804043) (lf 2885804043)) (node (lf 97318323159184) (lf 15301640246) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967751) (lf 140752723607612) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056419) (lf 140752253567002) (lf 2056419) (lf 2056419))) (node (node (lf 117110136316053) (lf 15435874311) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559979) (lf 139652204838996) (lf 105016045559979) (lf 105016045559979)) (node (lf 65427317923927) (lf 990876589812301836) (lf 65427317923927) (lf 65427317923927)) (node (lf 17249059068) (lf 7674692308155511570480) (lf 17249059068) (lf 17249059068))) (node (node (lf 2617548835) (lf 14228373588) (lf 2617548835) (lf 2617548835)) (node (lf 516145) (lf 1022408384407977998) (lf 516145) (lf 516145)) (node (lf 1859683) (lf 7674593210272011567118) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7674737350748855124028) (lf 3350935) (lf 3350935))) (node (node (lf 3959808043) (lf 1135019264605519918) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 140754333941786) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 7010609506107596963860) (lf 1958115) (lf 1958115)) (lf 3359091))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 1135020364117164078) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1022424878559035428) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 8560136008302017871892) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 138547391594542) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 1144039658134208566) (lf 3691421747) (lf 3691421747)) (node (lf 122609439695047) (lf 140752723623998) (lf 122609439695047) (lf 122609439695047)) (node (lf 1728691) (lf 6936768495413189017636) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250813060) (lf 1106032) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911276699) (lf 9371981933915436531796) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151174) (lf 6936714439023520940044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 1153024870511509552) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 15302115428) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969646010416) (lf 1022424877082640398) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 8560226102284798001212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 113258757996549) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 1144039658134208558) (lf 103915460059301) (lf 103915460059301)) (node (lf 927853687049044106) (lf 1044959919260631078) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484325) (lf 140752253517844) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 116557158711350) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 125356808634426) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513254010252525640) (lf 1022435876628267088) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248755897) (lf 8560136017098110894116) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416393365) (lf 1135033558861054054) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 16912449626) (lf 68723570860077) (lf 68723570860077)) (node (lf 999917878962077846) (lf 990888684440387596) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326229) (lf 8191291214212866113584) (lf 3326229) (lf 3326229))) (node (node (lf 125905692598437) (lf 11543167020) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 1022418280415428628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 1153030365788028942) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 7674737355146901635140) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 10604290160) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 98963563429940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 140749300326448) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 1153024868766679062) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 102263507779642) (lf 9731956877) (lf 9731956877)) (node (lf 828761849185206420) (lf 126457528238156) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916739) (lf 140753059471464) (lf 14295916739) (lf 14295916739)) (node (lf 14020088513050675347516) (lf 990888686185218086) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 221205) (lf 113260301500462) (lf 221205) (lf 221205)) (node (lf 103916332548268) (lf 1144039658134306916) (lf 103916332548268) (lf 103916332548268)) (node (lf 12765696389844703002698) (lf 990896381021896716) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375405) (lf 7674701319752812838968) (lf 3375405) (lf 3375405))) (node (node (lf 126455112851590) (lf 126455380754476) (lf 126455112851590) (lf 126455112851590)) (node (lf 98531217785703672605851654) (lf 1022413882503069718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 8559982885914686996500) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473755) (lf 1153043564356943952) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646725) (lf 94566926385196) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1035941170838618166) (lf 1450033) (lf 1450033)) (node (lf 44535523139599) (lf 1022424880169648188) (lf 44535523139599) (lf 44535523139599)) (node (lf 958563) (lf 1153022670011826202) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 14362001413) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291048) (lf 9298194954321929224270) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 121510599237781) (lf 8559955859918876213260) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544365527102) (lf 8191291208715307974694) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122608365592731) (lf 102265185501242) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216672815) (lf 1022431474018287628) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 990873291411587086) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 7674701321951836094524) (lf 3408183) (lf 3408183))) (node (node (lf 15637749927) (lf 1144013269854748718) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 1130506870898262042) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7674638249566820237332) (lf 909387) (lf 909387)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 1135023662652096558) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 1022439172210409508) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 7674728321559367811092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 837768495663366196) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 122609439662223) (lf 1022435875822960708) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 8191147092427720228900) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777044238822162438) (lf 16912539772) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150620029082) (lf 14362034262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441748167) (lf 1153011673955860492) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 8191210149419573297200) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 17046945918) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 1022435872199081998) (lf 13356277955) (lf 13356277955)) (node (lf 64328477483045) (lf 1153018271159943182) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227973) (lf 1153040264479834172) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 10604306478) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 12080037940) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 846773493613166640) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 7305658333195195957270) (lf 16980484269) (lf 16980484269))) (node (node (lf 1216014781350232070) (lf 1105974) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103916265447603) (lf 139650460008506) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858316945) (lf 1044959922079203408) (lf 114912858316945) (lf 114912858316945)) (node (lf 17181638840) (lf 990896382632509476) (lf 17181638840) (lf 17181638840))) (node (node (lf 1269787) (lf 138547391594608) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 126459138850916) (lf 8389107765) (lf 8389107765)) (node (lf 1549287205854937160) (lf 7010591487311040937996) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3277079) (lf 1153040263674527792) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 7896125292435443646508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 1022424877485293588) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777095) (lf 140752253468686) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375445) (lf 8191291225207982391364) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 139648581017726) (lf 1237127) (lf 1237127)) (node (lf 26941189349391) (lf 138550545711156) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 1130506872911527992) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 140752253534230) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 8486529206778466173004) (lf 34638441930791) (lf 34638441930791)) (node (lf 963886882651390098) (lf 7969633027961332547596) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141304224653533) (lf 7674674288259443916838) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4093861909) (lf 139648580960302) (lf 4093861909) (lf 4093861909)) (node (lf 1135011022429913260) (lf 1022395190134030348) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825607806998102042) (lf 1153030365653811212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522861) (lf 8560145035292481929272) (lf 3522861) (lf 3522861))) (node (node (lf 3288670247) (lf 9371972904725949218860) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 1022424877619511318) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960214593576) (lf 7674584206371291693076) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3318163) (lf 140753059414120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384601) (lf 98964972404782) (lf 1384601) (lf 1384601)) (node (lf 7583703087) (lf 1135023662652096566) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 1130517868296405052) (lf 52232104501263) (lf 52232104501263)) (node (lf 974947) (lf 1153024869035114522) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1089626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 116555749474388) (lf 1531963) (lf 1531963)) (node (lf 990910679573217428) (lf 7969669056758351577100) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141304358756543) (lf 7010591507102250238000) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365592719) (lf 954876381304094798) (lf 122608365592719) (lf 122608365592719)) (node (lf 139650796044446) (lf 1130525561656688652) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699579551) (lf 7305586271203111387150) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178809) (lf 8560145037491505184828) (lf 3178809) (lf 3178809))) (node (node (lf 12416589993) (lf 126450682740782) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 1022431474957811738) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1153018271562596372) (lf 614443) (lf 614443)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 7516930094) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107553867) (lf 1022418281623388198) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 1153030366190682132) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797121270128132100) (lf 12080685108) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 837768498751226002) (lf 116560715481146) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8191291231262545068174) (lf 140752723673156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800679) (lf 7674674287159932289060) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171532435) (lf 17046757502) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 7969741114352389636108) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 990899681972748336) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 11543101484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1044959917650018318) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 990895281644470286) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 1153043563014766652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 303109) (lf 102265185689658) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 9297996781644673400884) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124496039062568972) (lf 1022424879364341808) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 990888685111476246) (lf 7584211047) (lf 7584211047))) (node (node (lf 113809185431691) (lf 138547391594550) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996995733) (lf 9372080998813587701818) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912791199888) (lf 1044959922616074328) (lf 114912791199888) (lf 114912791199888)) (node (lf 1040507) (lf 8191291207615796346916) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 94568603566124) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074925) (lf 15435956326) (lf 4094074925) (lf 4094074925)) (node (lf 189121973354568) (lf 1153022669072302092) (lf 189121973354568) (lf 189121973354568)) (node (lf 3178789) (lf 1153049059767681072) (lf 3178789) (lf 3178789))) (node (node (lf 56628540203047) (lf 113261241024556) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 120956211978260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999238) (lf 1153003977911222292) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3178841) (lf 140752253911108) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1188989886728814596) (lf 810742499852582956) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 34637904994319) (lf 1144013269855240244) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1022431476971077688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695761) (lf 6789194537325686030362) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 963883579015348302) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 117661569302606) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623764) (lf 6493920523659648335884) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153060609606910172) (lf 7969840207837843128358) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 499725) (lf 102265185058870) (lf 499725) (lf 499725)) (node (lf 4228341807) (lf 1022408384273760268) (lf 4228341807) (lf 4228341807)) (node (lf 16913244372) (lf 1153040261258608652) (lf 16913244372) (lf 16913244372)) (node (lf 3457327) (lf 990906279579484216) (lf 3457327) (lf 3457327))) (node (node (lf 3825541157) (lf 1144008871808729132) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 124809334931478) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 7674593213570546450452) (lf 15638241481) (lf 15638241481)) (lf 3424613))) (node (node (node (lf 1138699) (lf 113258623778862) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126824) (lf 117655261069366) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122609573945547) (lf 1022439173821022268) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 1153035864151556122) (lf 811059) (lf 811059))) (node (node (lf 10182981059645083369476) (lf 15301640199) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178115550791936065562) (lf 126458065109076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1761367) (lf 6936669403027247153164) (lf 1761367) (lf 1761367)) (node (lf 1153061709118423230) (lf 8560118009296671146032) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 999903581552459918) (lf 1035941174596911182) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516157) (lf 1022398488803180558) (lf 516157) (lf 516157)) (node (lf 139652943757470) (lf 6494001589552452780046) (lf 139652943757470) (lf 139652943757470)) (node (lf 3473723) (lf 990899682778054716) (lf 3473723) (lf 3473723))) (node (node (lf 1400875) (lf 102262098051118) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 1022439171539320858) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 990893083023835156) (lf 2056429) (lf 2056429)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 917550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980291) (lf 1022424878693253158) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 990910675210141716) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 98964972896308) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092016033906830) (lf 1022439174492110918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 7674692301558441803812) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191877664902) (lf 1135032459349426276) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107771) (lf 1135024762163953750) (lf 8389107771) (lf 8389107771)) (node (lf 122609976533143) (lf 7010555458514021908492) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 990900781484392496) (lf 3260687) (lf 3260687))) (node (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 1022407285298987028) (lf 55531042021443) (lf 55531042021443)) (node (lf 1062977070778040484) (lf 7305793436785970806798) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375437) (lf 1153040264614051902) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1351813) (lf 1294469) (lf 1351813) (lf 1351813)) (node (lf 130304812884109) (lf 116560312827956) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 936845487771353136) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 990893083158052886) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600770206283894702214) (lf 12483338298) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973625493) (lf 117661435084876) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 17181728988) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 6789194543922755797030) (lf 2089211) (lf 2089211))) (node (node (lf 102265185853586) (lf 1135001674701570092) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399665325) (lf 17046683760) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564368585) (lf 990895281510252556) (lf 14564368585) (lf 14564368585)) (node (lf 3162407) (lf 990895284463042616) (lf 3162407) (lf 3162407))) (node (node (lf 127004935774371) (lf 117659287601196) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 1044959918052671508) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7010456383720266088468) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 1153043563685855302) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646727) (lf 954857684640038917) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 1144016568389681206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 140752723574840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 1153018271965249562) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 13825343566) (lf 1515577) (lf 1515577)) (node (lf 119311307530389) (lf 7231790286609372577804) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089087) (lf 990896382766727206) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031895) (lf 126454441230390) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341871) (lf 1130506869958737932) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1153043559793541132) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 140752253812792) (lf 3424565) (lf 3424565))) (node (node (lf 7046897705) (lf 98962086723630) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 1022408385213284378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 6936768486617095995412) (lf 893027) (lf 893027)) (lf 3424615))) (node (node (node (lf 9597722763) (lf 125353251864622) (lf 9597722763) (lf 9597722763)) (node (lf 11879678096) (lf 15435874358) (lf 11879678096) (lf 11879678096)) (node (lf 114912858267791) (lf 140754334220348) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 1153043560733065242) (lf 2056403) (lf 2056403))) (node (node (lf 810731505810817156) (lf 15436144742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 1026937270790029396) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232775720983) (lf 8191048000041778364428) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7969840213335401267248) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 117658348109910) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 1022413881966198798) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 7969741115451901263886) (lf 827491) (lf 827491)) (node (lf 3375425) (lf 990900782289698876) (lf 3375425) (lf 3375425))) (node (node (lf 11611234467) (lf 113255738097710) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 1022408385884373028) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 7674692292762348781588) (lf 2056431) (lf 2056431)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p43287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8643eb88050e9544ce1349132a2770a1c17082d8a2731d5c3bb500ba01619ea3a8c81b0ea144de0e68c26a26b40143bf513383f2097a898c5390a4144be3fc87d8a25b18fc2d4470f90061c3c02b49238952248c02b510980ae44240c9512b824601d2894c5130a2e05e2890c7b70e53201c3944ca18d7e32823ffc80f0ffe19ea391c8090e4532862b991211941449e06b810ca24b2c8c56c83c3161d448635f91212247448c57185611631448e2b1856515ad448635f911f96522b642b38b0ea0671afc819511d824a046288dcb41164e158c58b511987c2127a3b4c8050ed1445e3498801900a200433d51158a6e444e38e87bb90061eea38dc8070e3542ae34b863f093612642af83bf0dd242ac2d451118fc21dda38bc8090e2d443e20586aaa21b158c83a510b80ae0654884c7390e191c4629b80570e221ef2883c2bd0695248e491870ea20b1eec491c8030f511cee401873a924324844918074a207032c03a4fd79fae0e1a880c12b00e91f2629c855682831a642b184c30a921f243e8877910460bd42f486e8827f0504012813e9ffb191c34c8ffca1ff07ec19382f4a1fb3f6c34685e10d8943ee17a877b0a9d43e61cb838f09d943de31183330d9543d614a8293216d1dee3bd87890f9543ce35f864b0de91ed640287b4a1e3034403a50158d7604d480a50ef8f121dea876c76b0fc31fe43f050738d760d8c83950eb84d2098a40cc8190ee21b8e35b86e30ce60bc2874d0051015439e35d835520e5424630c9090a0ff160483f50e58d2e18fc37050e3878616a2870c5c10cbd437e20e8454a1bb102403a50db8e22015a869c4c30a111c263848746a0eb1f0c370480d8c721b823f5c7eb0be11c0e381880c8f871ae440c881d0e121c0c40587c320ea178436550a9876611523e0c6b921a642a43e086e10e12199440586c4a1b3206c3e050a98d72152c2a485e721511b9e35b86e69fef1b047fb50d7901a203c3c050d58d361b92869c6b510322074384870310161f0c2a585490bc219a436250d18ab23f327efc35f1fbd433e26384c90061433636083690df109fe834875084f709fc035827aa197191c35b869b06ce1b8a864c425084600c2863c6b70d8a43163ac90c38d6e1a5c31f86e28b5b16042d650c18b0a19341ed85bca17f107484b50bd83ce07842cf41c38b0a16240e147e78e121f9c2f847e98be2097c3f4880f0ea542ee2f8880b10361f9a382c7050f9142e640787c2a16f108420f8030a16b1b8425bc4b70f8542ce016813ca163023c1cc80ed006142be1a1862f048542b6139865ea1571f7c40f50a98ce21b82853c5870b1200c2852c6990ace1b823d0c7f90f41428e30c84a30826025421a50a18942126a84fc137027200c284ec65f2137203440787f2a1333f543f850978c62412a84ac63921271adc371509184e6198a847c5830c4e167a846ce0d02a63522845c187039142262c1862b20951d6683488188e0f1c1c3ac507b8d6e07e483d5087868641321bfc37f05b142163aa87df900a1f7a841c1fd04bd42060fc826b04bd3f767ee85f0a0ff0f0c2d6507d819a0a0283dc35f04d2419e374906704bd41e62f887c70ff21faa7fec6b903fa0d9409a8ffd0dd141de09a8ffea0eb1ae42a386690d9141ce14582f0a0e307f414582f88dc31adc370506f8a8e10d43e0881b0f3d41b60fe826f04bd41ae3e090699036202a3abc7f90ead419e3ab87f910411c463f78710a0cb0e3c1ef45b180a216c40e15063807e07840bf81aea0c301440f181c0814300ec11980a0a0bf038c0708688a0bb0a34186505b8d0e148282cc50d0d11415e07684dd099d41562c285b50c1d414e0bf81aca0a3014c1ca841d07b9413e2c18587076d41360f181e10485412e36082010c1d41263269047883a183a81fc051207d411602881e500e9410e06f80fea083037c09380fea07f071401783e0a07b0ffc23d84b8a077014c2018074a07317440d7503784660a0a81ac03b204d40ce360836ea0631614817c6bf0d1140b611c901ea0570b24176502985760bb2813c0df057e03fa812d01f0146408e3188242a0430bfc09d501f8076028239cc8090e71406e028901aa03b0784028817f0389406e0e2801900e9406602881e3038d001e00680070002015c1e2870b0f2b201c3ca46cd8e12202c36650178d6a1dc43bc87090e0a202c3e485490a9619a42f086cca02b0bdc33c854ca027080412482430626020406680a2a0231af431386d8a01f103403a500da01a1b3440587090ee21ff417885ed0cf540362ef85e30cf60bc4805c801100a1dd2804c0dd0209401e0348542a00b206c3b850038d6e0a2c34d82f91fce1b8a25bc703103912c6258806d096d40061ea80309fff1adc1b2864703fa1b9c7fecfe705e93fee07a84d69ff30a34164459d8b0616727fbc3110bf61b727fac72d10061c727f9c6b70c8a105c37086710a8d1e1e38387869fe31b2c2f182f09fdf0eac0184fed83523fae2c183b30b493fa6347862306721b1a7f3c81d0ee7203c3b94fe585120bc27f1c6b70f821f0c38487031016207436285dd0dc13f8638d88070f4d3f7e35b86e5103a1c0c3e184150c4a3f7c33a85469fbf1adc32381f90dc617c440e8fdd901e1fa27edc6b90982151a7ecc2690c8e0d7c1c386e31faf1dfc7eac81b10313f4e034806f0505) (q (ReplayFast.packedGroup 6 0x470e0d482c2a38341ac36351bf8c461b1a82bd0b90e06415a8dec7290dfd46ee29e86aea15318a485451b98c5a1b5a8dbc087017d46d629586b2a367188436251b18c520ecc2ce51afa0d61b128d6d0e905e946ae06580c2a3531e943e351a78c5a1b628d2c62d0aa21b5a8d1c4c3234310542a3519f8aa20ee28cec1e90365466e0f885daa32f105c2a351958f261f128bfc4150a9544b61d08592a24f07f417c51198c9e1bca3d1c7a30f6a141a87fc0c9018543f60fc87cc892f180424b50fb871e0f8287bcfdd0fb9438e20a8fdaa1571adc85550d582ce04f2843c04b232d420635d90faa0cf1adc833506f8d7241ba81cc1eb2071404e3609012a01b1ad48064ff18d6a3fc283dc04d232941c62c1917ea0d3007488c5015882a40520a0c6bb0281415e35a90fca04b00ec8124fd98d6e3f62813c69d21c54086323907a9fe715947f9500386c6400a259c43909653f960aa8cf690371aec7f2480f808e449a404c5812259201e35b9068900b1aec87f48038d6a43da3fec12305d91fe631e90808fef18bc84347ef86c241c23f6c6b721a91fae28690568fcb049c81347db83d640a23eac08120411f46066903685eb1aec17a45938afe164a2d4c5810b51065601b8194832f00dc0cb4193806e064a1d2c03907490e8e01c83a2874f00e41d340978066025a087c047021d0436023810c8223011c088410b808e042a07bc03501ed02b602280ac8163011405840af808a02ba059c045016506ee02481ba837b01240de41b9809206e20ccc03703310f1e02583c68793012c1e443c580960f121e5c04b07951b9635b86e48b5716042d54749901e1d223e7c80f0fa919ee40d867a8f57206c3ed40138fde004a3c8c7ef0f211d0e3f787428e3f1fbc38f479b8fde1eaa3ccc7ef0f351e3e401878e8e83200c3a0472d90061cb23c4c8030f311db63c4876c8ecb1e243b2474f8f121d3a3d9c7d10f651cd63e887348f9b1fe43f547b18ff21fda3afc8050ebd1e4e40287b08efb1df43c947bf8efa1efa3d6c77d0f591e763be879c8f1b1f3c3f2475b8f9e1d6a3a2c7cf0e891cf63e7873c8e7f20243c64715900e1f32389c8070e7d19ee3fe867a8be31fb42f840578e2a015a386c71300ad1c2e38680568dff1c2c02b40138dfe004a380c70100250bc635d82f085f31aec17c42f38d760bca17bc6bb05ed1b1635a86c48d971ad436546e98d6e1ba22a5c6b90a95153e35c854e8a8f1ae42a345498d7215222a6c6b90a9916562bf85948b2f15fc2cb518780a6461a88ec04f2239422e028908a8b63078c2d840a1819a028285ec583217941960299064a15f080485750a58c8a429282ec6c120b9414e0f09052a08300f48205043807a410a81ac12720694666040902c838301440e041c580a207120e4c05103910f8602983e087cb014c1f243df80a60f7a1eec05307b90f8e02983e28def1afc37b46f58d7e1bd2379c6bf0de51be635f86f8838f01440e341ad807e06b218ac6c106291b6e35e86da814f00ec05340a38076028a0c5c58903150e6e2c3839a820b00f40824101807a040207fc03d01fd030602680c0818b013406245bd8b0a16f2804c03d2011046e027811a823b013c08e411f809e047a061c04d018502f602680bc817f013405f40a580760292054c03b0151040e01e81028233013c08c4107807a041a2cfc5830b3d168e2c185a28b7716142dd45b98b0a16e22dbc5850b6d06ae01f81aa836700fc0d941af807e06ba0d8c03f03610ede02083b6876b01041da43bb80820eea1dcc04107710ef602083bc861b1b04186430f8d820c3a188c6c106210c4e36083129fd31ad47f445a18b0616822d2c5830b491b7635e86dc8db31af436c46d78d7a1b5a552c6b51549457601f915c838701440e1504f8082413a687c213041e343a8cbc3eb1245465605e808913ab022c307499993aa09bc139899893ab28ac13489d4a3270f842c383970d11464634480ef2315463e3038207040a1a248c6c4cb099a00c28c5c6070c0a024485351899e8a0e147834f7f9efe169c76c44b388ee12ca8c3c39507bd2a9635c86bb154946162c1859f0d5a07ac8b351838c3e064410c5171a2e246060298526a2ff162430381af04893b861c28f609b3b36741298ee0a2ef45dc8bec38522f7397c8bcc1491a5545de6fd81471ccd45d629c86aea23300a42129118a2e714e429351718a4e148c1cb83dea2df13142784d479a8e054c705516d884a02ec048516b828e054c67e51698a7a14928b3c6ab0d5a04ac176516589c21a228b1c41d0935458629e8526a2bf388c0a98d58a2bb017401081aea2b7007400f813ca2b314fc35546cd8d6a1b328aac5810c861a7c8aa515783fa20661b28818a2ab06dc2d548198c8e1dc635a88188e131c243b851538d16186c363c6b50d8d1d363fc874ca2a33aa4704829f1e89453e20b8fdaa29b0f0c64f514b807a00fc7fc51498d4240328a3c1fd21cd1b2635a86c89fcb07f47f251458446183a834c4c30ac6152240cc6c720d220627b2cf651edd1e963fc87a49ecb16447b251438ac61b8267bc14702a633da366c6cd0ee1450640b8787070d431635a90c50d8d44fe28786888e9706443a54bad975a054c5b0513d852e1a223ecd0ed22751d863ec87f90ec11f5e0fd831b21cd1d2e349857f0c3e09a40fc832b0b2a) (ReplayFast.packedGroup 6 0x4e861258247033e080c018539f8d1e0c8c363539d876613ca9cdc31f0d9549863159260a4f31b0493c42dd8fc61db416e53998baa47b42de5397a71e44729cac4b10976032c24f41138056009408992e4a58f0f841ee9051258d4e4e0919391823a4e3e07480e70d114e3603f80c701794e2e1e287218f3a1c829c4c4d3270f035c07b53858be6180422c53838b7a176a22fc45f0bf2115a9c0c4530882183a9bfc28f05d94df6149820506254dee315859ea08f0ee41da8629208d4de6394810aa6ef00cc37f45998b3211141db53758b5e12441ef53738bf6183422d53718056009c0a1535b881a12ea24ec79d0e61125e24b849c8eb7192c37c42778e1a1d6c13b4a5f86be0d5c1ad8a5e8e6f01cc03682808e27012401b817d26b606ec38987370dfe172c0ca536f89b61a229b6c0d109754dae06784b8a6d34d0c25d52a980de4aa29b3c10b001e06e29b2c1f10d594d8e14081ef03e21aca9b0c1ef05014d7e20183e2a2c7193c8b1535d8be6180422d4fd18cb63f429adc0370b8e1704885535980e601ac25c510f881a443a9abc7db04894d562e083a4a6a7039488e535189ce4d3e82f8100a61b1854986534d87de1c3a9a5c0d1097201cc14053498c2a479a9a3c5f90c1a090a9a2c62f0db94d0e21d844d0c1d4d060eb8037008e436a99fc4dd0d114cf623f80c0a67703ac040830102854ce62cd83b8a66f03ac3445335830606ba999c2b901fd4cc60f081c0a65f13a4080532d8a2e0472995c6290b3d4ca627b8542a64f037c0805325819612d2991c08101454c86046813ca63f0e3c87d85d107714c76315860f0452167a98dc07901614c662738100a62f01fc06380be8dc73f5480286e2a62b1aec98a87cd0eee208437153158cde19dc989d09326233f9c1785001a31a4b94290811720014c3e0f481aea61b4274362530ba1924b1a984c1eb03590a9e14382e1054d4c1e97980db0e3a1cb408650dd80824372982d0db00ae1cbc3ce810f00220f12981c3f71245268618d89a0a603133c34452ff898612fc57852fd93520ccc55652fb8456407a97cc56316414bde2ee9092a57b4af41c346738ce60bc297ac0db02154bce03d80ae9e2b0fdc1f88f14a5e31cb408552ef806a00e401b8dcca5db01a480f52eb87ee32ba819c0c9206641ea3c6c73d0e19173e386878d0b9d2bce26184bf15e54ba634f900ca5cf03d46ef52e5a31a148a900c68f24014b8e3438522a5c307f413150fb87fa43ea0c9c17d03254b7e11781aca5bb2efc1508c10a5b7032413c52d986660c7c197899ca5af188c36552d58d820a3418986070d114b4e0948106a5a3080418852cf8eb21b2a966c29506254b2e3ac86c8a5931c8c39552c78c9a183a962c08102794b0e043813ca5831d7c15452bf86820a3436c85fb06254af63a48780a5771a541708287257303d415452b7850e497295ac1d921b54ace19e92b18d1a46fa957c3110c061bd293ec61d24f94ab6144831905e54aae18e833113554aa60348280a54f0e5c26752a5882a10da951c0f509b14a6686d9298a543191c50f4733a1b21cca94fca4d166206444e451c9a3921b6294ec0ed2537133c014813ca5331ef42995297a31e0c3294ac62f06861b62949c6210d954a46072811a85b70b8414382daa51f0dac37a528d8c5e1b62945c0690201419e3239066a51319341ed85b6a50f17bc17c52858646206a941c68d0d91491692286d8a5030eac22c527f8982152293ec3a10b2d49ee0d482c8a4f30a348c7905ca4ef0c0434452758492113c2d2524d865204d49265273a31e0c4a90cc41d0c9a4862938c6290b3949be2f58546a4db1884564526b80fe00c2934c6471451050609a8140a3cf1a3c8f352678c460cf410c52658c42470258ec69f0d422c72931c121023149860d4859ea4bf06dc12f525d8b021a7c40050fd8c9243f292dc5bf0b71496619d868f0d91495e33d880aa4ab1c3c38e52538ef6152a928c60d048d493e14582f2a49b405c179524b824a047a924c41d0ae9491e0f281c6a48b17cc37a524380da0eda920d06b0a9548fe19a86caa47b01a425d523b851a0b1291cc2ff027d48de11d860ea46b06a4919c62b0b4948c631483b8a45f0d0436e522d863607ec17a522b84020c32914c28d0d11489e40e87030d89489630d868b0d89488e100905ca443081490fc207219d4876041901ea437067c1214fe389823f8a90cc3db0929485e2e891b0a42b0e4c1da52138c961bca906c62306661b1a82bc69510013f8e34690571fc6151c40e920ca4231e243d4520f9faa151c906c5e70dc1482e0138296a41316fc1df85b6a3fb17448fe52078e0a15228fec5b70b7617cc85e91fd038148163ac86c6a407060c0d5520181ea0cec26c86c723ff1ecc40a51fd82fe167a8fdc38f07b947e636391f7a1d20bca8fac64b0802103c2db51f3898a13b28f8c1e7038147be09382eca3db061c0e051eba0be0acc07f51e9a172151a8f3c33b0d8d479634691b28efb0e8c3be8056a3c7189c36b43b18c520ec42ce51e18ffe20728efc6270b39477604380bca3b71ab420786aea3b30d041b551d7a3a61aaa8eac0e5024604628e9c1f30bb547463018310a39f07bc17645078a0e1ed43e251cd824e03fa8e5c297004e04ea8e4c5f50d11471e04380c4a38b417c07f4ee19dc23cd2896c61d2259))) (q (ReplayFast.packedGroup 6 0xe0c61654a187020e14618549f8b061624987549d880e467e8cf83b6a9370b140d75499824203740805497a92e2eac14d8b9ea92f0a7414f8c0495a705546368c6718e231ac63b84d315a5525622580a297ff07640e98bfea9271e340cc549187f20fd4646510982fa4422a47d48f02aa052c5ce548f9756051c5f2548d89d6113c1dd548b806a00e45d7548981920a02a3fd47f16ba054c5d5547f82aa51faa43c01d00b2028a572c5fd0c0a12545728bbaa90b0afca1e4b7d809201145be548380fe0302a40d04d038951fe0ab8b50984f51fc62281cf184d51fe0ee81d3182923de02488f7184d512e200944aa8fb0e0c5d2547b8e5e0432843c469006a421a572c585177e2ecc5d28ba10cb62ec423485a715c951e60a38bf6a8ef051c5f55475828e2fbaa39cca928e3196c6214ad388d213ec569546f821a4484297546d81be0412a35c7bd0a6d51a6821805b224950660909418a87b160c2c4943ca8cf2f8c5ee829f17395196060836d02e1518e025804717a151861c28c36a8bf009407f545d8d0616142c385250a4611ec1ef545b80761a0ca2d8529009e045c03a8099214d516e2fe86050b0a161c02983df00ea516605c849aa8af0e1461e545585ee514e2f7854ca8a3160c2c481ed035d513e0f68244a09f160c2c383b9234a413aa26c5830b0e13941dc54358b0616148e99434a89716142c3851307c11f6634f835b22aa06dc3ec544789e21552a15c443080a0edaa0fc167027d449601e942a9617049c0834b07880a033c22384ba9603160c2c28b01161617045834bfb903a1dcc17948fd8b06161402f805d0bb5170e1a1834517f6449436985c311fa23e434185830b0a17143589427233610242768107283b2dac0a98bb891fb170c47e52ada84e1ac2597c359283923f611988f998b20e1462145c596d6054c0a48bb928022fca2e1c6a50d4e32ec2e283590b8517162c1858515522a9c2e08aaa8b872cbc47b857d0b0a23e44808aab149a2cdc14486930c7e170c2e288fc965f160c2c28aa714922cbc861881d0ee64ab409a8b2091f318e42be85850b82172c2e68aa911f2292c144869311fb436c3de8cb30d6e14d429b8699097e478484948f78b06161447b88fd0b822412892d41f224a511aa24c12b00ea07bca22544786b2321aa22c1eb0489510e2ed9166a8830d0c1b6543f8ace25ca8a6c5fd0c0a1a0c2c2804f009a014c47f8529093e23ac8a688daa87b07ac0d7543b889650e606784baa86f134c51f54358bb61ab40f8943398be0e1462454318b0616142ed542f993e32d42808bd8a83f0d0c8928c87283b0d7452e512586861b7c1b64bfb868617f45fd8aaf0df61bcc4b28585155216242c385710ade29740e489f515260f9454f81b7078630825fdcbfb026a449437d8b28a24b17f42c285890b0e449459486f3130615c42b78a790392285459183e5036e3082892cb290bfa161437989830ae215bc8924bfb8bfa5074a0f86fb0dea1bcc0b38bfaa85b07cc176541f868a1a0c2c185850c5e294459d8b35283e1b5c59f85c119761a943519427285a410c0838be309da0e14204919b17c150b634184ef15fa03d45dc542b81be50a604090a6a84f160c2c2942580e201bc2ed541f8da62fec369834514a20a2418b941f255a0df41bd8c4918be08cc820942396e6054c5e0541f8b062cd452886930eea1d7ca0f82a905be1abc5e0942189ce4b4aa0fc7790e0a1ddc3d08583166a1a0c078815301ea2bf48d28b29159a187420a84370a9a0e7426184f10a722c62a0ec98f06861bec09f8bfaa7271f2c87782f2a29b159c8a64dad881a35c606884b89737158c54f4b99808e35c45cd8b99009601246d38d831b5a16cc35586ad0a2e4e4aa0dc187052d4cb6831940b207f18ac2ce4dad8092360c0258da717362e646d681c50056061ca09903f023946d6092932c9b5b012c6d3807300de46d46d6851707c200b408e51b58092360c0f281e72369506606e80fea82f504c1599174a82b0e3c1dc47918f221ef2a09c51d0d1140fe038806f207d50460f281c4a81f0374a06c1210239502e0bf81aaa813033480f49e38d1e1a2c4f154078526081418651f18b7a47c42db54058b4a07b42ce54038c620922a00c12920853a966a08ea504223c0a9ffc0cd01a211629fec69b21254fee0f581b2a7f3059c2bc53f78626059c1b953f589e2113c27753f386821b629f8c4c50d1142962a7870510464292932d26523454fbe90286e0a04f160481353ed8d8a41ac8cb53eb8c9e15c486653e98f6242b29f3d20d213642b29f2c2870d4219ea9f1c27318911c4e0ec8712a7c3048c08f53df90261ec432e51438d32450a9eec5510db94f6e0408310a093161482453d9a1de209484953d786ba424a9eac5c10c6e42b29e9c29120be0b229e8d0930bd20bc29e7c273043142b630c90aca79b1f9c3a353cba42a0ed41c78520a79344bc3e353c783da06ca9e2c4c70d564f0e20483b6a78318e41ac9314a77f174435853bd85be14ac3575135a26a0e1a9ddc273070d4ee61ac81fb05e14ede35191b0a76b16fc133865ea43f1a1c9be921f06253fb63188feca7670ea41cd53b1858213d29d7c28d1ff20b0c0938100a75b185491f53ab835218ac12153a9881a12e29d3cfd521254e9627582caa74718a422a845d0b3a033c2ec85d700e9) (q (ReplayFast.packedGroup 6 0x80c048554983fa400aaa3c631203e117aa84c1911d0d4de61f8838b08d254223b7d33f0a850b9e17393790edd55161ee94e707c13fae3148feaaa8708a430755418716546aa9fc3f521b54d0e9a180a2aa7b00e41f890daaa77007c00b8129081601d2a9cc40100e954be03d94d28497092c070952eaa6f39640a38ddeaa63436c3de8534a92b111c051533d81964cf2619c0cf29291c9e39387bf2a61092e6ef81471cb203b40758c32848309042fd824a986730c46198688a66f03b499b553588fe12e2a99cff5021554c62808532aa5f30c461980e30d1154b6012901e8f231e44297552b8b660712a94c4090771549e20183e0aa4b06ac81f81aeaa47113c0515521871e0ff41da551f880e150aa8ec56b2985546e1f583c4aa3307cc03a55178b22261aa8ac5f9093d544e03c80aeaa234e3c08d550f88020f72a86c0e50239542e03f80c70145542628283c4aa0f07b481d485181ba0472427c851109e01d2a82c0812049540e06f9318a69b012c9a65501851a4162a7fc017003e01d2a7ec183052d53ee00a801d00e953e61588688a9ef0fac23484a6a9bb0584a6e54f580d201ac15782eca9e70e441db54f18ffe1f742d654ef80960e2c3be54ed856206baa75c10305661a22a74c38f21f60f74a73c64d0b71539615e91cca9c703b40a154e1857a4102a6fc083010a183aa6ec5152521536e20581250a2a150aa6cc59b076d535e23680aea673102499c54d584ba02b2a05c1e12815534e23580aea9a30e2c2d383c6a99f058c8ee54cd846a09eaa65c44929894cbe06f932ea523049494854c9818e407aa63c479090a183aa62c40b09751e5e1f4838b078a0e8c39f8796a987193c37c54c186320d5c40d46e386b207ec37154bf8ad64462a5cc69b06ba0b847eb9092a96f0d149a254b587260eea244c4890922183aa53c1612521525e280810c843f084404b4217842e178c10f5481824a145408d547d80920fbc2d3870d0e8a06f2a23c037008e0fec95a531982524c62803c06d200d50de0e6817d032d4e260f981eb0b3d4b76262853909e100163cc90db000a0f12807c08901813f96068900e9a5f071401380c099a700e41f990da973f101422184eb07692b4e03d80ac913b3f94669814b19b51c96392838106f634e2392cd2d06ee34ba2e1c62f0b861b7456980250e4a2e7c44e80fb0aa9442ea53815702962d4a5edd4bd06f631925d5c24304920334051489d8c5e170c56980250e4a2e7c36c8685113a1a9c1624b9f8c0e160c2c494ad014601ac06681af0485227656985c3113a0394a47489d8e4a2b4c31785c30dba1a0c34285830b0e03bc44e932300da467ca23489d8b8651fa392c62f0b861b74a4b8725089651fa392c62f0b861b7436c8ad30aa2525ca47889d0d4a1a9c5cf943d053207ac0728725089e51fa47bc50117b51c962c48585038a181422c8c11045e309c47b87248f9f16543e787dc8e4b522c86d872517560554a3e4bab9756319c638938917912e7e3038249089e160c5cf92dd2972442c0aa80f5180a164457a510b865a2eaa5cfc6850592160c8858bbf173e2ebc2c88a48a2170554a1b489d803e181c34285850b120b14a56844f013e112ca2d82431806520444e86a322162eaca1bcc67286e31c2885c15507022e9a44ec20b113a442aa4bc62f0b861b742a88ad3003e1b6430394930c0a1a142c18587296e52d4353949d284204a416181a5292e112c205824727fe01d2a4bc68528420b0c3029496a97b0e041bb8c50a96b181c35894b5161552de30286850b0616143529427020e0b0c0d285db081a1024a4bc45928b708bca504ad38c5e170c36e94970aa252f45698101284e52da569c62f0b861b7436c94970aa252f4a2d81a50c0e160c2c38ad3233e113c03694baa8b7181ca498583295a457404e90a695a7523ca5e8607292617f430286850b0652fc123844b013a429c0a1813d00be0174026805100a6016c47e915d061a059c24c82c515ca516c3538ad2a97f52f430281e927fe0a02a5ec6072926090c124809d214e529602e94a4a92f18bc2e186dd0b06161ca4b919f077601b403984eb0c0e524ca47942929770a0412354b998ce301c1508baea96f041408082bf02521ac2a58c087214d4b7696e8c7aa92f18bc2e186d90df6181c36e86830aaa52c4a4b86a709e24734a5ac2e9057e090c83e8248a96731ec0a58bf8a92f525c2aa86b109ce523aa4bc5550c0e524c34294970d4e139c16294ad2853521ca1454ad8c0e52b2a4bc6830c0e525c27886b12082449415f8248a9631a0c2c185850d4a1a8c27894b103da176c0368281294152c634282c30d62509c07f5497809e525aa52c0590501525e2fe86050d06017c026805300b212ec24c85250ae65292601d497180631341508ba6a10f309c6168c5d18ae315462d865b210d52be1f3943b182152b6124949f048d52ae2739498a923035c085513788164db2608d491192a0fc46574bff97fe44dc60854a98542064a885d48b18f630146338c1917fe52442c8804902fa442aa53cbe502922d72a52d14d122d2276991844b224a055444e8bbf07f22ecaa51cc4d02ae2d6aa49c03f0076092244ec6850b06082c1179323224a0b0c5cf844f29162efc5d38baf03ae0a6c2c8889d2925526e30386850b0616241238243224a526aa50d4a1189a) (ReplayFast.packedGroup 6 0xe441dd561b880e0ee2aacd55906255866198832d1345585e31e865eac2b17442dc50b3805242cab09c3910769584668e81491cb1583e02b87ad094d58362e891fd145b167c2d183fd071e18a41da49d79bd6051c72e499b945a266c4eb560b8252040a1ecc05307b200c2a84c32b2a115826067954c8f571eac3f8560783e20a0a516c27304d228b2b02d3370279580e1cc8688ac0313042a655ff809e01340bc55fd81a20a0a1ccc399099d266e137899aa23b416c88e8528abf7186410d55f988be116c02090b6abef00a42674fef8c5216742cf81a31fdd57d62d29405035557cea0a8458a02b0d749fe45f1882a17c43e690ef0f8e40528f4d1430986158c8f4881cabe3573c90d55ef8102029a90dc28d2436037c7fc93090589486e14693af035a01bc0f5810105892a760fe828b036e1dae16c825f0eae1daa538c1ff2435046e091811a94b7296c1ac835514e1296e54e835d14b557b62df865eabd702e424b55e981ba046aaf3c69b1faa401484985e921cd579630f82690292086aab4c63d2ad1578e318845ca48310549209224ab8300c402995c0abc3067c0c555df8402090aaeed5cf26f9576e31c832b04e652e2aecc32b04d207e48c155d785c20d5479c55d5863e07f48a990e921cd574e18f86c7101640141ac869b21ce17a490250e184de4382ae8c6430b8255a2987c63128064c3c12355cf804e00ac09e53cd84d607e49e6821aab9b009c0ff8baaab97025419b8d06a7b7029c04193da8f9f184c2e087cf2b8d0ce619c81f904d63fa4ae4d183273f1d3c40b5205a40a424a942d39f21d24a12ae3c5c122a953c62c094f0a6d3033c9b4530b8b0a4c2a800c56d200149ce3609272a52f1b0494b50ab8b0242aaaddc6092b75489e30a9226ab531854ad452758c5249d2087c3ed021d0e8e1f983a2a9df0fa4a77547d83a651f2a75c12729d557162c28688a93717d4a4d4005809600129e2c4dd27894c762c1931ca31f1b048c7519380a6464a837c41520dd40e601f9038a7b31a6c9ec55b9863256e2ae1c069264d1e461f68790aad71854ab555698c2a55a2371c31b0dc55406360950097372e6c550411380c6044a931c0dd24c541c62fa9070ab7b0a2cade55c18c9647c29fec63927f94c161f69304a9a30fd4a6854e987fa53a2a54c1cd295150a601d94289a5f03246974bdb85be2f6a98fc409263d567e066959eab1b100cac6558983da56222ccc40d0b3155c62019570aab70d04aad554b8842552aa76c1eb29d94cbe094932ea9b31024a6c552b83ce54aa0c9c1cd032552b62fa94aca6eb100c9ba50278c82409a96fc1e925bd202634b8808ab7f078c0e247f784021fda3f7c6bb0fdd1fae1c987ea8fcb00f43f247d183de1f42a64c07f2991403e064900e973301145cc541587fa5052a41c0c729055136203944ca7bb18b49ee51fb87fa47ea832c3fd20c9414e01f9052a7b30d8c9ec9072ab7b07ec1b182f0ab774cdc0478144ab6b0c6413795b8ab670cbc13791412691489e91393fcaadf0a44ab755a9a40a4ff255dcaf90c3218544dc8afb2b522a5c94a86fb157556b60a98df0ab4f06a491a844f28052aee57c861315ea185457d8619137256a454b929506862aec1968a3f051a49840d486a505852aee57e95ad0bba569c84988210eae56cc57c8619137256a454b82010c2a2becad6861715762bb435e85dd0c22178c2b28ad5209256eaad9c5dd15fa2be430c89b92b522a5c30a8afb068656b4ad39093103a42e457685e10a96151c09784bd25aa28fc5358a0b04de52e2ad3d5a715f956a657685e10bba178c18e81352b662bf41ac95a905ea19c43bc87050a9956ce57c861515f62bb409a831d0bc2178cada82f50eee1de43ab87052b661bec2af8af90bba178c90995bb95ee282c137825f036e29aaadcc357226a5302adbd0ef102e1b22adac35514d556ce57681350a9556c61a286d8ab5f439c53555ad86ba29aaad5c5650a9556a61ac813527b20bd2ad3c69b14d5569625b86e8ab4717742f19312ab4315bc3ad510183de4402acfc1e9045e0a0a3c8c38b0a021e441d3559da6fa07023b3c7ff0ece0b62acdc127269d4cae1da932b0771566606780a8ab2f0ffc23d83e2a36f05748db530589f611a41e2410f80961404982800500061cbc0875595808e1c3aac9c59d035906560e9859102fa0652ac8c0c90182403c4ea558f8ada149a058c00d016156362d983deab1705948db55898b3606baac3c101020e0094a7f81a5203d5616066954cab0703248ee4fe19fc2129aac0c6030c1a127aabfc069097155f6067844b264554ee094953b020155ee2f98603048555e60c48208aaef032c0604fe583e23f92abac08f011a183aab9c08f084d55c62d7847d07bd52560679494aadf0a3c018533182fe4cc25cfc38f173d4c96241932487471e441d152298d8248a2ab6c28f05224322ab5c273241a426e84d8662aad309bc32f5257a3ce0a1c92b55678b0e161434185212acb0ffc1ef55638e3a0d7c0595533a5e6036ca9955618e361ca405780090215557e31e82628cdb19bc33685f0aabb189c36e555ba0ba55662fd86dcaaaf20743b9924eaa8f551c22a5555a1e6176a918d23108b5115e22b845b0c525052aa9d0a7071e1a241498030aaa3204c8978596aa9f161c2c183b8aa9b020480f554b813a)))) (q (q (ReplayFast.packedGroup 6 0x401440d5783826a2852bc0c13513050c8607a832105514e9e2c08b3a8fff1ffc2ef85e5274e1b12bbfc6392b5156de14595b6aefb0f642de57778be65ddabbdc16525855de630a86c4aeef4d7422e840509715dd614682c901be4ebabb9c1b713115dc607a8e22aedf0f541cd576d8c72191456f576b809e01340b85769a5822042adec3252b79598e0fd93d885b306dc3ba876905b149be07a867b2cc54826209865d241211c2888c8111016200486c926e8fdf1fbc8889154aecf048c08e52278c72489abb2c1fd0fcd514e09a945305f15d8e1458a78ab6f07ec19395b721d20bc2bb0c34120ba17ec9f956638eba0aa2b22c4132c894bdeb3191548fff1ad43ff8801103a204497b47b38f66135abafc6472ebb201cbadc4b7228549e61a09278aeb355d40a1571f8d721b8440f971f1039592e19281fb0c32592a989c3650c8e07f4989575784d6197abaac6190c2e26c2ba9c8010f8a151a8cac4d7232a151aba8d02716711f9e32484130fcd5aae20b96aaae9f1bd437b864f0ae95d363018246a5ef4bdc362574b87b20eac1cd4819864e07ec3118818ae93158c4c051afa35e453a8d6d1ad0d9156de19392b086470c8cadb57478c261f32ba2c081028934be0f18d2eae872b2c57084a316795cfeb9f8a3aae83060c344573f949a128c51e573d8dc61d1a6abcd550da6355ab9dc2b50d115ce62028494a4bf07e4134925eae5b09ccb9657379faa1d1aaf4c2090c1d048609095e8ae6b0f6c32691f0ae670d7cb8e573186625cc23f4c5810c8606dc3f45731866a272a85ad0b521c55cbeb7789c92e5b09a450f572b866a0c7455657039c4e3f2c2698fb6a5fb5c0c97e5729863a28c2b93c335065a293ab92c1b70b595c8eb2e8a62ae433f9cb45571f900242e493755d3ab46574a7f1c5631fc55c763239092a87f50fc4c053a7a74e202aaf2c33103f25792b8dc3350d915c666f78ddf0da637aa95ec32b2bb209a495e5717896e465a7ecc3311fb109960558264ae2b05e40ba8087018156deadb881aae275c4c527832b13955c4e1978333133d4b2e323835f066a4b2c8495711931e260c2b28972ae1f3e3c7bd84d31c115c36311833324095c2e2018526ae133d7c1c28f32ae0f0d64b82c35714455a162c084172d095c0e18f831b13955936aba964cae03287c0fe90e715015bfe71381531ab95bf62b786f6adf709ec79956c3ad860c52b7cc1fd2b6e439ab7bca452d6228f2b7ac56f21995bce05e8498ade3107422c56ef84e609bc4cb56ed86620cb44cf56eb82e21bbc0b951bda37a0432b74c57129855b9eaba966eadcb0f648f8522386d2488ab71c343245557c61a0955d2be15b86b24874f0f9557c6a5b83412ab60a3436e83690bf657c2b6fc64b0b6d5b761379616adb7101c1de56d98da63beab6bc26f0c7a198ab6ac041007e1692b69c05900615b460bf82448e67188c906826903f21ccc40956cf8b02190420b87cc8ecb1d9440b56cd870a3982b65c1f904d25922b64d4df014d452618f86b506aa0a2c8a456c7a00a5afab54c28b0d1a5aa2b62c3fb2a615b0e1008350ac97592c17b56c1826a1532b5fc5ed0cee0bc2b54c4bf2d515af62df9622ad770c5418896b9851a0d42b5bd69b1de55ad63148458ad670fe438749cf939e17044e956b18ac2453ab57d0e924195ab620987ccad5719243e65695ad2a4bcab54c6a120195a9e09a965cad4b07ec139922d2d470524afd56a180a2014c2de569f8c1a09122d0c5a110fd1d0e0dc87430e5d5a761ad894c927b24f4134894ca7770d6c9dd569b86f63c329ddc1b70ff1435e90690d72775168631585a089b300d401c84d8ad3318a42d0569784f63c029ddc33327755a561fc9254a10b16048424761a0be0412153c761054d44f6016802f227944b63d9876288670e84348857f082a185c89787a10f9a44b43298432ad2704d4b48c35703fa0bd2b47d2db02e55a363f09026ad170d54927401380261cba3b0c7610b2d5a262c086410f995a1e3bd82f4ad0b19043f35683805e0eacafa5681a1721dccb3fc54d2cfb17bc17a567b8496051c0a98e591a3a59e60408142acef0ee422f5675826a58d2a2ad0d9200a5152b39c025020159c63d494f6acdf4cdc0a147338e9a086a0adc73302b559b678096211a7d39960a38e64acd7542c0b8566986ae3beaaebc3192bad599e31e87570f621fe492d90aca10b1a7440045ab84be42142d556658eae1ec412f865f24b706d492d513583fa09bc89a82f08e031cf438056638b7e4982af0c28f2bc1598632585b8acbf101c1da565d8982105c2a655e183fe5782b2dc49b2cb317e43068248acaf00fc01d8240acab126c20887cc885b10b433156538b4a594c2cf564f8052593ab29c40907692b4630b861315a1594620e845aac9f00b40a2564da66e051249fc969063624fab25c6770f991cd63b1873502b5592604a86250435591e70181531a7d591631287ccac8707bc13c5641824e4c9ab1fc201051a0cfc189563d867e488ab1dc4170a9d58e621f84510c1d58de04995faac4b1a441d096252c6b1304b174e639cc6052469856339cca052469a563182aa055c673562f882a1532b16d4df014558ae79c83831ddd58a65d580810491589e0f88280ac4b4f242cb562385be1ac2b10c0cd0151587e2f9860108a957c6af88312ac3b) (q (ReplayFast.packedGroup 6 0x454ac31c1ed2a0e61862079382a90305aca40585f8176126ac2ecba509a630daa38d47119752dce6098c4904222dcac2dc1e7038561662c18585307701b4c1d57f38b0a161cbf958578d164c324e7c5830b0a273ac2ac4072a9d614e32d8c48b0a31bf4356584f81ba462ac26c5830b1208b4c25c1e9035951cea398cbab09330342c88c90b08f2d8c0a48beab08b1abc207919aa9630394a5858438b0616140f398418d5e60fe20785dab07b31441c28c34b07701ac2ed5839853a0a7c7515837881612e2881c40b220560d61af826f1e2160ce799837d1f455b0eb61830eb06318ac2e8859eb05f09a41398882b05b081c0608170aed35da4363582b8a721aaac14c2bd05d9609e0a981491c4e4c9c73e55158be654527dfcdab08de3eea6d8cfc71f7e11ac6d858258c9e107424f582380b2017c25d56a18c965a82c10c40108161252a83c03f2a0d607e20091b50a2e00b41ee4d159a2a34c4c0ec1e50381606e58a8563164943ae0fc90eaae3b0ccc311835f259e5c72c0cc62b03425732b8dc04f00a614a23b2c68f25721d94b8d5539a1962a02516c5d114591f8e1c1837d1ee11db62b681748e0f014ca9c437f8c920a2c1aa86a1036e41fc3ee87e30ee61c1c3b6914706fe420ac0bc39b207a11527c5cf771c06134c7c540b180ae1c3c3ce871d01620f1a3b3c2870d2a0b843b342dd85ba16b2bc7c64330151dc63238770ae8f1a64bc7526f8d72130434a926ea3531a64b8e4475882e5edc8d48474a50f054c69c42f98ac6130cbc7928705f220742f486e8ac77130cb1d56c787fe0f8283fc69d20fd0b6634f82d8a0af130482b426584ca127ab55c4250176127ab3ec3590ac61a64261831d026a153cbc7967ca17715fcba346cd8d761b1c409880b2d8e5aaa33bc57f0c3642ec8a9467590161b2a17bc6cd05ed19be33a86670cde19dc8065815a1de205c3655813819e4d6ac08d4c12f6a5b72988c68d2e351dc63b898110cd64c42c08d0930cca1dc2c07c36327f9603630a86c6a7a3208c3bc828b0d364f42193c3270c4607ec3bc8815026a1b1c33582f68ce71c1441187cb21de0d64339580b86c2451c0db913904bd602699881c103ca0b0ac03c1ed0359601614982050629600ea6f80a08fd307e413487e8b0030eb4279578d9faa436426185632f1a450a83fc64120fd56ae20b95aaa59b0414a3692ccab6718848f3527b86b656ca8e1c33f2c7e0a3493d91c31fda5902bffc08100615ff6323835f0dd15fee0ba808702f15fe618e8335156d5fde01f803d058d51662579458a4b70b0cacd82c8926f09cc49b4a2d8c9628b4b6f4f2d9dfe1b4c7964a2d945a16e23fcc63d0c2a1b14409875704d61fe492d930ca047080419f9022a1d301248844805864e20148749152afeb19e42a757f388060f7abb2c6bb2ec909fe31e85cb008a09fabf8c60d08a95fbe78d85911d255fb61b39226a41f436490757eb87aa1252bf4c63108a94fa69f488208fdb0d743f647598eb21b9abf3cf011b2e094c76c46e5827e4c8c1008246886f17bc21b46738dce1b942f48672ad5707f4b555073a382453a7b2cf651d39402e35b828b201641ca908d541242253da7f1c6991fc55f9634d9716a4ab18e4373427f83fa0c7c137915304fe098a2e5c26f0c7a1ad4309857f063e0d5c0fe91531026202c3ab87b10f9a401484192e12dae5b74b4881d308ce172c92a92f2ad1b5a343e357e38d36574abf0d63520d64792ad2c5632b4a201a504c63b0c7a28229e4c8130f6255a221bc20d086d0aae143875f055549f687193c924f95f7e37d94beafbb193c24a57db892a5f6620083e0afaf14e42ba57d5810e0512a8cc40d2a3141be312809520dd5f4e2b897d18df64462be7c5712231203634c880c9ff71a547fd57cd8aae11529ebc69b27ad5f2e9ae97c989ca4e12be3c4c50a72148abe2c2e12b6544260e69108a6cf1cb43a09366af8708ccac24119a71e0462be0cf2f1bde134c78d57bf86864d12952c4150c4a025421a83f125493d461be8f50af7b029c05495ef2c42009403480ff13ad1ece06682828ec71ecc3b150f7a1ee4552bddc0a72bde081c18957b9804a01a407f57b7898615848cb5685ad0a202a9d8cfeb07664ec2bdac7b10eed5ecea37800325315abeb5787d6ad0b1ae4b4256cb86625b2ab41c6292d05044e02d8112af63160c914527d8d2249f2568c61515a153b60c194ecaf5f40ec03a804d092d495e3479256aaa7014caa957adae2a03240bc42d985160b648a357ab83fa1fa22efc4c122221b1c2ef85e110021f147ed57a986d61bda516d33114595e9e0c281c8af4b192c99885b8929b0d844a657a38c4e5b52bd0d0e9228d5e7e0fe82f0a3ef0c7c8fb86c8af170c74bc5579d83fe0702bc9c38f076d4a1e3b990b9250d4ed605c80d2936b185c4da4701806e1c04a1b53aba4c24ed49d543af89da13bc1d79792a50f4a1c2a756ad8c425ab2bcdc60108b95e6635d864703fa1f329d2c1a9274a48d2bcbc36d02ed5c5e32285652e2d5e56212849aaf2703f403a5791873a13caad8c62f2b615e3e87788250ef21c1426185630dd25e362f3854eaf1704d49275789826a58ba322c6450aca1ba2ae9c28b06c6574a110c2210462183aaa4c6472a915d2e8c690b72e9600c2bc3c1f904d65922af8c5552be11ffe26087feaf0b) (ReplayFast.packedGroup 6 0x2f3c06d80d705ae2fac5d781b903a2073462987e5180d27a65c38c8112560354049804f13d22fac8c580d9007a2eba4f4c04f190217f40b086f904aa27a41ae887093d34fdc1ac835d13d124ae2c2858904ba24aa4a7c5850b125354495c1c9183d0dbea5e8bdb18990a9ec2186ac84ab0a9c12a835b04aa0d4c84f894e854f0dbc15386fc86df28e452942a794a6170c1b7892b04aa0a9c62e8375161a331a495c5851512160c4958a8694a70a9c12a8a5306f630b2529c37d04ab0954542492b8b822a3212ac255125628e61538a278b061614c2286ac93a716142c495be84ab095437e49a38d165aba33bc677182924ae15382550dfa50ca45cc3150695222e01e85890b0e021c06f80308e670bfc1a5467785a62f1a12ac2550cee0d042e18aaf139a160c2c287d70eee2cec3d88b3527aa2cfa33bc25511160a9c62f82a70ced1b0e0b480ee8cef1b4c62c436fb0b2581a12ac2550cee1b0c632836f0e6622e42e182a70d0a160c4d1892b0585268e51c89a314a61f5c3bb8a570f624f52399c6c3054e3134399888b85c229421b7c2a7189a0dbc17082a713ce1cce34286070626313444585852fee0b0c16293f7203a1cca1b7c8b913a62f241538c4d1116160c2c2858906de057c0b48be529422e0c03d95bf183202b438e873b144e294c52c8a39293e1a2c60296af0325289e34285830b125fdc16182c525be613a4e9c8b9054e313430386850b0617d42c2858905a630640e2901d03ce41341618c0518f6268c5298a591472163cb5748b9854e0b84626488b809e014482746c38d86222c2e1961891170cd41968a588d870a9c34282c30b061624361805d035a170c45c46c38d0a0954303888b0626274c36197f893a71a14303825511160c4c15382c3063a2adc2e1892bb0965282494cc51183a0b4c5e6488b863a0a9c34297f70c0e27e418693f706e519de2c28677144e1614494892b054e1a142c18589189a31941708a5505860b1480e8c1905a62f2493180dd02be05a4a5092df23151cce931904e8cef16142e189d3054e1a141988c4d05c229541618b4b309609cc61842558b0a16240e4825506da30740db8677169a170c4e9826904f630d233bc5850b12072412a836d183a160c0db8b452baa2a7212ac2a70c0e1a142c1858504aa19dc1898317111606dc5a287330b8608ccb1f8b4d14aa1a2c30d828705c22f8c5ad814d2ed1222e2c28589039219dc5ef86850c0e0c4c12a8733046605245ab473384f6095233bc5850b1207241538677182e307417f8381183119de2c2888b036e24a49fb899084ab0a9c2c29881111606dc494825527ee0dccc1e42558b0a160c0db8b45054e181c3428313062a0c5c1b98255185a2f841708a55067e0d044e98b4d02921cca12ac6850c0e0c4c18b83150b0a160c0db8b45054e0954129824d04d2274c2e1963f169a295435a82e117c62e040b78c5b0cee2cb2c40c5850b12072460a85850b1207241538385182d19de2a28676b0bb14e49694ba7989a0554a519125174d554689280592a99413e5e482d318312a7655481b713f10d8634f864306c22a724dec4a7220a14da3edc07100e60bb2153d5510b861f6c2c18585054e01b4039828316762cd44e68b3f0b8209cc62242a7aaa226f43ed85830b0e467c15385831976187e59a85c1167d0a9e4de954f0b06161c1db93dd062e170c1ce858515122d144e9861f209e29543498191054d413e4de954f0b06161c1db93dd233e413c34182bd0d4e13ba612cc25193155464de9551289a60a637e8cbeaaa31f6ca15c6fd0d554bae97583fb07f2329a975d2eb196d32962c185872855309665785a718492c065808cc69883186c3459551244930a61fa83fb191d304e0939828978316142c49410960330a42d38ca4926b1a0c27884ed057a1b4c1a848b9866a24d2445c8b9125606dc44549bd8b12160c4de81eb035a170ca1e82bf05761bf463e81551781289e19a8b4c939f07bcafe49bd944e1bf45138b0130ba2cfc4de85830b86273c1988c409603289c59f89bd0d4e160c58086fd0b86273c1988273182631066028c670b222cd2609d4b30da631043e8941c937b289c3ed8c951826620437e87db137a2c3663d86d3197526f61988335161a26f2c40c7db144e617463d98810662170c4e658818dfa289ac2ed85d30ff1b4c37e585d8d06615e35384eca9670af45854c138fb6134437e8cbb0d4e1b4c65b84d3177e5904a594b47998e325c2c88c12944f2d1c2c2858903de07143ed8583198e325c6098c290b222d1454381b7144d2d1e3ed8583198e325c6098c490b222d1c1378a26a7ef04dc09c90a6961b170c5864c41b0ba31029f1c6070d0a4fdc1b6510982ce0c4a3edd85903e62cfc35287db139a0a0c9f147db83e6509c17682990b0a2cec59f86370b06474c1f38b35122a24443528589038a16fc10585c3168230a4c2b8383221231f43ed8c12a13f181c34285890b0e22244f9888b06aa27e484f8314b0fb2cec51187d9150961ee0669879a9f6407ac3bc15302922e72c25c5830b12612ab69c5890b0e0184b695875835a0aec123587397c20e145f147338d161ccac38cbdd17c208445a9427980ca018413c586f873a13c25c1cb8107022e0ac36c245069961ae22383b6b0d30ccc39958678b0a161c28b83e0b0cb13a4c2a5141a282))) (q (ReplayFast.packedGroup 6 0x2ee207ccb812a9a518c5ef8cb325d62ee401a815518ea08e460681d92a61010e07c8c5301b22f1c2fe8605075e063c9938b81224a13440298a59290e12642148043172e23dc5f588d68087014c97580430f5a1efc29b8ca7171e326c23584a6808718142fe80530932014402192eb0b0a1b0c6138057104e20ac4148b7f18491b0e5c085830b124b7c36143af81f203645e38c53075e52146408107283213449758c5e99030ebc15e8c6797e6052c63a4a89809e2a221d7cc530d6103e606c8c5300821a0c2c1858700e201bc02d80692a9e0edc1d784ef01f247343584c5f99761b0e6598c0d0d862f5a62ec3f7094e44142974c5381b21024a1881f303e223e2626d45718ad2dfe32d8b7f08d630e2620c04b009230825efcbdf193930de635838118a930a601b803316a9307e0e581c317fd30662fe8605290602f40b7849491ef32dc47b8ca2982f07240fa4c1581b651ba603c2c128a1301688086ac97d732bc2358ca297c70fb43874bdf996614045eb4bdb8d06160c2c383bb076e101c2774bd58dde15e25e7c61b0d1643125e4ccc730a632c25e3c5830b0e1014c354baf997232742828bd6961b2c34655846b193d2e1ea178b8709f613fc5e84b87993614145ea4b838b06161c040844f2486548a5c0c04f01ca294a5b1c5830b0a466a5a6cbc10d612d2e3698556968b1b4c2ac4b2daa9e01c40804b0d88da11bc64c4ad3821a2ade39887bf0a692a761fb853494b31a0c02780530a49295e026926a926b09141a846c3a88e51aa0dec44b0ab90366648893514ae15642258b63006606f45d7894f0aae134406c8a59192a1ac4361948503b2301a52cca59192e03643778c810d4a0dec62946c3991e06f45d78585192a1ac41fd86c3024e436c3de853309ee565c645850110a22f3a52bca57192d24d664b8a9d14b2036430285f50dde320452b8c910aae156422c837706f60df46338c53186e08cc49a4a9d94b22a7437d8c96953b06f45d7894f19212a2606e90a6950f59cc80f4a59992e1bf452bc5c314ae09ec61b4a57837a2ebc3418383070a319c62986d330ae52ca4a7c4e70aad24ae27394b291170374a40473b8896566206cc0d91921165e067844b0152170c2ac418f809a222a06cc73b0d06324c06c818f0b2e1484ab3847f170e5c6c0de8baf007a148c06e90a700ee118427b84d1191e24ac38e80ae92571eec2984597991e160c4738c8b09f62c444958b170ab2112c2cb89bf129e0634620494f8b062c4430d868b0b0a2c4c30385f504920c5c3638813225e164c2e08b148b2f160c588861b0d1606f45d7833d241a319c409912f0b2e164c0c885bf14860af4358492b8b861544acc874116c5239e2c285872d8d1d064df8095157d063e39d8c8f01b2324c0de8baf0d06160c2c494990aae2f3c4a785230b86011c495853511ce2c444df87bd21b6072c0c781ad180d1cee06c81bd175e139ca818beb029215542258b6281b3324c0de8baf01b22fac39d8bcf14b21cc40a4814b0f7e2d8c6338a57191e139c98c8557296600942e186d3281250ca39dc0d917d606f45d7803d009e0374853874100fe1cea3a0c1bd175e037401e804f214e01dc6468c93170e535c38e94ab0f76295c64740d9991a324c0de8baf007a037ca818c8f0e82295c3db871b0e52036402794b1214e2e1c03b94d681b306f45d780df0d062f3c291810d11d62604529888b01b22d8a52cc0db1256043252bcc8d192606f45d783f70a6a24ac3a080dd179d1d0664981bd175e00f42fe86050b0a161c27b892b09f62f3c645804f02420f94c2f90a6837b06f462994610e8251dc0aa97c318cd294e2c4858700765ffa51cc40d0bb506f6a3b81bd02a62d8cabe8c908e7705245b146c380922f0460f41bd81e200d434186850b12161c5e08c1f009206f461b81cf06fa320451c8253170e013439d8a530076031c03f80310d8602f2529d8470e7706f461b8bc1183e00d402481cf191a0df46408a3904a62e1c39d8163238e11849818c8f0d4e325a51ccc8d0e7628e4387871d0c0a17d413b83830416294c64b8c6716c653245c38ad317d657bc17f845514ab1b4c1a6473b8e76325a529c5830b12082c1089309180d06f63a081ef019a40dc2c4858325be301c5e08c1f037a1ce463394a904165024040814f17d51d060a98b62837b2f043958035183e01240de87410e162f3c2c2858707ce28e44a786a9192a0fbc64583e109ee203a4a7c3e70d0a19f42c28c8f07da51744a74a39991a0fdc60886a9191d27a606493608e77196c3528c94837b325c60f873b186e073c02480350d4a32540de870a8e77325c60f8049006a1a9439d8c9503a61c2a3a0c1d30e823252495c4f70b0a161c27f8505191e5f6464547418d4a325a39dc5830b0a0f9c0de919b192906f61f38c2907de619c64541b98d0a6134162949e832708cc13d40d9970e024c022800f037203640af8167179e324c06b8baf037a1c743a081931256307a0dec0790b0a161ca6b80af191a118423795651915064e019873b037a064c62941bd8e5a1a1433e858503a20b4c0de870f02220f9c27b83c1129f464c64540d981aa2fac06c80db175e2f3c01e804f2315064ea708c670fca41046038299042a064a495cbc113a6518462941b9970e32044958079129e1c743a0800f0b0a16240e48c1f13d2) (q (ReplayFast.packedGroup 6 0x21f242ec8950eca185431c803f2ef24894365868f062e227c41087b110ba3fac44d914b2736231242ec03f008221d446788910b4648d42df975710b9227e020803d0eca5de496e8665188122563b28639007a010496e88e9185223ba40cd0cb11551d9644186470eca238c40c803d00824b7447988ec9033225440c8765007a00fc02088e311a2227c4338feb0c62246c30d8c91191a1a6496e88ec9923220c1b388b4991b1a3c4418647250a481446383170402524a3b8c1fd0ee1225640c806100ca234443382810eca238c01f8feb12361a2c5f7888300760904811831722ae231a40cc765007a00fc44a88e3110623447f5891b0d1620644638ff9051a0c5cbfb826906be324244ac765007e238c44188d1113e07e47f5832f1fd209a4ae4891a8ecb22d46468c9b112a0cbc17082870ec9326e1ae869b0d1a1ffc14392cb10dd323634d868d191a326c965887299371a6c346803d007e3fe418b86c910163f54b998882991b1a346464c99850e309264bc91b1706234264ac11d02f1324e260971699230b7c8a04c8f86ba09cc7eb9014991b1a6c18f95d299173f5c3734c8190ce405442c4c7b8c72197a636c6392159317e01f80412465315e62b91a091e730a44794c578e0a208c3f64c53828605c2620c6390dc223a42b188ee985b1a6c8054c29882a47a25e3cbc708b930962bf91168427084c7474bef8c22186c30a96d512352fae30a86ca97c31a1c2794bdf8d0e13c25edd3930a912f4e3188244978f107425c4bbf8682452a5daccdb029236f25d2c8c52f4623225d0c8b12f4622da5cec33f22952e5e1ef8528970718a4b6a4b7f8716015ca77879d09a24ca41e24b5b81962d6a5b8c3fd2f252d9e0658b5d87fe54d25adc3ff08fe12d25abc4891a5e16d4ac84b558d7a1b041a54b4f89be1a225a6c22524392cb614f8e0694af295c7d7846b1f51295e237846d1f4d27a62258558937b0c340a14935807616242c38a5691ef1a0c29283ff28b9235e23f874285f31a6c14582f88e8716142c39564821710345b140f987160f1206cc7430215010e07c80d90086513447c86a7197d20ae0e581dd03be07644158c2c90530fac86d47ad87de436a255cc57070231b207cc0d900865134c32941d01f25f0c5dc80d9008651340aa8c7481f30364021944d30ca0eba021c0d901f210242c285832336036407c84090b0616148e980d9008603e420485830b0e0edc227952909d6467c30386850bea51fca1881ed058e24d207cc0f90d621eb425545378b06162461392df17fd12ae07c84ab03a614dc5a688289057181c2c185f50b123004c3a943c90532e840a98b56895714dc07c86b1177e12aca1e82bb02aa31ea413c0c9299d1eb625585830b124b7c361cbc1184d14de07c86b1290a12ae5e08bfe81f31ac406c80430b06161c07c84ab09d652340938b69264e05245f844ab81f22ed406c8043028e2fc42558b8316d112ae07c8153176903e635880d90086329497588290b06161c2558429077603e446b84d105be1b0c38840f98086036465292eb0d6220a42c38583095610a41dd84d109d603e41db806d11ae2e0ca8580a300ee14dc01a81470e1e2fb45bd871d29a514de5d88b9d16ee4454a9740f991ae036465280f9176600d494c44ab8086036465292eb0d62209c414882b11ae0b7c4de89e90d8623dc02b87ad029212ac5d88bed09d65902255cca5165a13ac093954f0a6e4c9c03680730956196c1408be0965b11845d98b9d095611ac234865b16ee2eec5d280c92b1523de46b82df0d86015c3d688f693d3036465285830b0e52342278bb3176211aca858b76937b010c06c8ca525d61ac441388291056235c2c18587006a015c3d6815311ee113c1dd84d10e2123de06c8ca516ce2d94255846b0cb62d3c4f48b589057235c16f80d9194a160c2c3882b09a2553c1dd8071089e1b0c02b87ad094e2d9c0a481530a6d1b0e01a803700661b0c5a848d797823102415c0d9194a20ac4de80f989ee036465280410c0a181c2c18587193213ec2808cab17a6048ca538bef028e2ecca468a8901f20242415c52f0f7a31740028c98905303640218ca50b0616142c3906507fa43eca0a8461076e13dc26884eb0852113c62e8b6702a62eca413c0d9008632942c185850b0e32bc413906507fa43eca0a8461076e13dc268842918b9209e0218829104e2dc2414cca3009603640218ca525d6160c2c3948d089e2efc1dd803509a24a6447b8b81028e2fe2413c0d902a605245df8bf909d6037c596453797664c9c5f740438d06036429b84052a9e13bc2688043006605240ab8cb317e631d40c794e117223164022882719760fec0ef8710904f1a0c06c8537080a553c277814917e6055c63a94e116c623e2021c04316d514de65980d90b06161c2fa80430c0a116c1db83fd07ce0eec2688bdb0a6e14bc3de882716d600cc64e804b21b6077c0ec8c59290a3032413c0d90b06161c2fa860508b60edc2048cba8a6f03642c185870bea010c302845b076e0ff420483e700e601c41dd84d117b614dc35885850b1252140e28bfe8d872d54a428b5a8a6f13dc29b85830b121c440198c29290a06bc1608b5b07022d7229bc85128c503e627b850109f62f4c655816b0241010e06c8683008613bcaa7806d0b0650546298bc7197603e41d7cbf3028e) (ReplayFast.packedGroup 6 0x198c363892e849b093c00b8867049a21aa3f3c4a3120511ce01e803b003200fc6708d0b1a460a7c1298d14849f093c481425b802e24bc31088970d1e1ad4324806100ce20cc21484b510ae0054060803f181635d442391b31026202cb56976504b6231c1b48eac849f01840338833085212d400a80c1003200fc03284a3049a093c6ba81c11d060a041298e8a849f093c030803d00ca0a041378de6849f225c0308065053e093c140826f1de1093e127801700c20194140826f18be3cac48f86a50b223ca2127c06100820194140826f1e25093630b88970d6a1a3c36284a30c2e1924209806100ce20cc21484b510ae0054060801900ca204c40587a50f62198c32e85bf049e11cc5c583bf0fce5b7c12681c51af9093e25186170032019412782530fce0704611483390ae212c419826f10f9212e42583532dd2211a425c017125e220c4198897305e219c62f891b0c364a1444f4833912e005c031806100ca0a044198887125e212c17688b705c20d6c77783692b6a2322425c833002e212a419c897065e224430a9349102e1e1c453838705c220cc3278571219a21c494288a2914f0d4cb74883e9123225c44188912b72227e46393eb108d224644b82e11169216e1a5965682b3130c2a6401780c201941408159305e216c00b803b007e21be7838d2b042a3a4a0acc017007600fc1208867002e00ec01f824110a6216c01e826f1e0e37bc0ac8d2a90b71bec42b401790ae005c37d885a802f005c1a088be90b7005c1a088570032006c033885b0c96484c879886f23e1216e42d97a300ca019c2ed485b862e215c44886ad05be216c45a8883124a0b661aa82d890b721f442b889111f6005c1a2885b062e18f444d980b1155226ec17826f10a5224e0a9814719e5224600c8065111f0704b3048798dae18bc1a3486f86d65f3c2b783dc90cb07f4bc74017802e20fc42b86fb2f460194033836921e6510a00bc8570df65e8c032806722ce005c1b59554802f215c37d806500c60bb435791670032005c14b97a300ce5f3c2ed88570df61af400c801b00ce1614325921323e241641ee485b83fa07ec429485990f23d0c1508df890af10bc489476594ae36846d184691b3d17c635c85f0885f21bc42b81fd0c8e01840328281085e595c18b93d9115510be42b82ef10de240c137835f00c20194140842f2f46191c3b286df007e01041b68e891e1221643f8885b10ca229c5d0485b8c261644b6e485990ae21bc3238fd50dc6320242bc86f120609bc1af806100ca0a0421786470eca1b7c01f804110ae2efc4488ba510b60db44518e891e12432c2c893e890af21bc481826f00c20194140842f0c8e00fc42b9657215e0c5c44f888e90af224c437890304de191c42b832d29722162449c331120621bc137806100ca0a0401f88931d0e226c0c88896913710bc48197a30eca226caed8ba0912721bc481826f06be01840328281085e1d9401e803b111e224c4628ba4911f21bc481826f06be01840328281085e00f401d888f118b232c6f78d2b118a60d2465c03d00761b4c6a382ff13ad224e481886f04de01840328281085e00fc020874b0322224cbf748a78636598a450c61306be191c8709099218510be2178061007e01944508281114e3a4a450c765125e09bc437442f8eca24bc437826f114e1d94497886f00c200f401f804100ca0a041af8def1196228421782a1053e21ac1c38c5f0f0a247c3d886132fde31ea465c03b00c201941408d2b007a37bc4378765125e60d436f803f06da3fe4462c2ff1177053472f442f914e1d94497886f0c8e1adc030803b0082019410581f90c32064413e891f1e3634ac62388b317061fcc469842f1fb922ce01f80412daa168c30895ec91630a8414f8d2c914f1b7c37e48a585124c4a44fd4b91145225609a887a90df21bc44a8765110e220c31c889110a622941a0889e914b1d94443886f1122214c4418639112a00f401f8ff9113f21c4b31887291230184032834511212256030803d007e019418b8ff910e60c6c42988918502595a437c88310de1d9444397a310fe018401f8065050222444298191065609cc7498e8711271b4c746489180c201941408765110e18e401d803f0c5e42bcb2b824510e60c5c0fb93d910e12236309803d0082197c2c88de290f30a6c596485d807e0104b4c48198c62185401d803f00820904b2c826708b2128484d97788ecb21e440c885d112a1d94446887310e20d8c913488d912621e640c885d112a218443c8891111a216244ac68d0d162e0c47048918eca21e413581f910ba185431c803b008222341af920d066655ac8628813094222cc9c29664911b5fb43b248798eca217443088190c7221e443888530d1a1a6c1ae970c90c3018401d803f00ca18c410082810489217644a835f10ba20643b2888d173a0a348a597f7062e0b7c448868d114e323c43048918eca18e4ad490d710b12236448888d0d1e20643b28615007e5de48639227101622cc4538fd52c1a4254458867107424802448c8190eca232c44888a4912b1d9443a881910f247944058fd5202a21c242ec8190eca224c43a887910e647944058fd510b9224e40c8765112622ec451868d2fd9224e3b2861506521dc2446c8190eca223444988918d1a489a3b8c3650ee12176c078870903321744058fd51032))))) (q (q (q (ReplayFast.packedGroup 6 0x274e00a918e92ff0054838493f802a464249cc015231524ce00a90b0925f005487a4927802a4322492c015216d248600a90ce923f0054853491b802a4112489c0152075242e00a9012806300540184075802a01d2481c6c1027d233e32388ce91f7349c79284311e2d23d66a282111d5123ce341979100851d663ac980c91df192c0e248ed802a102c878427f86ae09fa2efc6b50bbd23a60aa967a914f18f44534829809620a201fc3f7007d238e35c905691c3274c5ab48d982524d3a46ac04b17c511d62b0847491a71a1c88e48d1806e43a221bc5e3086d233e34c95a4919b1a348d748cb8d1a41ca0bec04902f9225e309889690a719fc42944138946104a464c0452a79231e2069430918b0d8c9e848bf883a5162190c6950641187630e9624916f4f14a5a40f987d203e22d0c28d0b4100ee200803a916b132cbb748b38c722822192c3252d4922ae35d964a914f18649e648a38d6a495a380d57521a905f60be87008fff1a343ff489f8c025dda44dc6b92221225e31b90e0912b553c823432185120c82448c69525710c8e3478322911f18649e744338d7210ca446c3852d3522261ae95e6910f1814add4883807253ba440c3552f1513862cd839309c254a22d9c5b3232521fe06b8505001a51ea43ec93f063e0ccc49c487b86f63d1243bc329235921b6262886c90eb131429c84ee90e717cc2fc849882770c1c09d487186825572436c053009e14e4292486ba71a1262433c12926a1124e249848b0c1d218e1a6835106020b1a430c45d08b6101406584b88f330054a8c471f82522d3c9a7400d8e3e1e64057800d078921761c583e9074d1f56072815f0fa9216e26291308acf159c4bf485787e20fe47d548538252137c9a7484b898615849f648478c761ec43d284a32411104e209863b08e120fe04390689067095c1298ede903336346c082511b351f9e264813c8ecb18640fc826b04311d2e70481531a891976014802d0285168619f82c2896b0e147a844738c62080c04e8244885f0054343971b2ede00c219cc98f12b60d8c4b242a382be475213cc0372569096e14882c8849b128c549420d86823fe2033cf332c423572032c77921de1c1440b854d0bc21b2a031c01500ea44049b24061802a03447f28c0480835e2c3bd962e807f13fc29a9121101d00f600a804f225500ee28b91b5005a0f8200dc2d12921006634691c12c01005e2f986030491005600a801b007e010401d887310e2005c43f85a3246a006442988830fae17443bb88810f6218dc4594017802a00ec4398871051600f400b831f0c361a2c44a91f8807b005401d887306aa21c201dc0170036010401e803b04de006445a92352baa246a01dc357002e0c7c0fe8bef00761b2a01ec015117d00ee00d880b102e40143c382f1070e0a1416f97f6802b005c00d842f00c6018401e803f00ca019c7fc8317067e09e400a888910da188c13481f9007623545c189210d161b1c409874d0f62086c10c89330c7a054c446403b803600f401f8ff9085e005400b833f10da222418b96cb0e9a204c9494019b05e226c4334015803600f401f8ff9067e005400c982f10a5006600a801b007a00fc7fc833f04de09a44334015907e4fac1b480650032070401d801500c2030400d803d007e3fe419f8279041a054c6b18dd504ba3782106c01b007a00fc7fc833f04f2005c35a888310ee214c43d863b082e025443a88031706204c43f90bb041a054c6e5403b803600f401f8ff9067e0da400a806127d603040328019038209e401d8d111a3e332412e887c802f005c485401b802e00640328857003609342df825b125e234c42e891f0b82223c493425b8036233412d886310fa09342df885d112e0a8c19c88f48547096c12685bf10ba01840328281112e005c01f891b305e0d44a84424d8036225c12682a311a2096c433874b192d0a8e126801b112e005c12788d304b621ac3a58b83123d096e03080650502005c430885a849f4f249a4424d803620cc44b8017110e220c43b88750d1e18ec9f3885310c20d2c40c401b9066236412688830c76225c00b88870d1e128c00d956b10a5006e1268883094618ec00b88870c42104c0308067106610a425a8857112e006401f8065049e157c00d95b310261e943d884710cba0efc2df825b2dbe071444085a71d05006e42b8897007a00fc020806500ce3ac4707829f1ea60a8c00d86a521e6317c2ed401b90ae0104419801900ca3ec44478019003601040328067038a0f7c4408ee30b4e3e9a151c0410dde3eca127c857049e093444184a30c76005c4438621112e006403295b310261ec432e85bf111d096e01f80410b7e16442d0424f849a220c251863b002e221c31088970d1e01840338833085212d400a80c1007a006400d803f008201940e283df11021d9412782a308de386c75b825b1dcd0a8e1268883094618ec00b88870c42225c347806100ce20cc21484b5002a030401e803f1aea35946be825b85421b1c2d393de849f005c44386210d1e00f401f8e131d660a8436388130f62317c32e859110fd093612687e700c20194127827d00ce20cc21484b5002a030444b803b054609ac12d821108e63332151c62503f20184032824f04fa19242098067106610a425a8897002e00f401f8c3f1bce3a2c61d82a305423f74b2287f31026) (q (ReplayFast.packedGroup 6 0x1afc35e86fca77b17d43028458a7471a8c84753a1856e1c7a768c2b90d113b2627581009d7f3b2475f81dd039e3b4275fcec91d7e074c77b4ec983a2077c0ed8ec89da73b4c0e78ef8a727588480f862929bd4dbe0ef96b2a6cf11247bf4bb582c2148244ecbb502ae22729b2ca8106ce287a67bc02f2be92ed667b8bb48017094c00553518292051c674534d94c64d0c1708a3ca6872b745498a0105b2298a43fc3eb08d221fa994c2af26dd4c2e3178282a61311bc43f53059f8a35742188fb6a6070e6c60552eb9b1e11ac7914da79b6211b42348da69ad3062c5044d0f9ad211ac70b48f583ae076c749486f90de343c47a51ad9bf635a46e48db7235a376a45dc8bb1a554b9615d9166a5bf3c447cf92b9a552150a95ac64f0ad65faa87ac6810d0a1a1ca7c82b521e94a8e99894e6a52f1becad850f5a02243d2384c1fb06361f5c384888ea5170ea40185287880a12ea93cc11d02e1226e261889aa4e70acc82045078986141cbdb526b8d2a4a8a934d213283e43ca92bc925212d326e2c1862b0c1d1e3e06f92c48f13013464d476f880e04ac82c876e878f0e2c3c4878f26aa0f1a921c1e9045a0a0a91ec1890d11489e029961521f6131429c8e8f03122d5a910c1810355487e06d83f715a548360ef80352699482e2ff86090931482630285fd093147fe1118235091100060239561015e000437f51f188d6001ca6951d78a3e05c28eac501260a127408651c38b3653b434484c51dc5046e072811aa38319ccb3e518ba662079c75b4eaf8b061694afa802b03064c02705d18b0c1d36fe7578f4b053e382a67ccdbf02a633e2738ce0b028e39c2455c027115507160c381c4a36b17d436b5045a08a27028d9ca110ac6285253ac69b0d2e1a6453a51578512455a8d7c0c900e946b61699532a23b4cdc88e5191af022592109c213131d463e29c84c528324714be385250ada5fca8c6c41d0c9a12628c5c189041222ae01282968cab33a4acc8e1c886b025430c81fb082a59d409a87c70f961e843a690ef086a592432a88aaa2af0a1c52e514b850e1a6cb8f513580a2079c03a5131828e38a2190c289098204d4a2a83208f5f4f943d7512b96e25ce41de5123a33a572a890c1830361447e99b8689223b482c0a151178db644568d38554a22318f431d86371409440e1ed83cf23ad41162b189be9d4b17e42f9804d00a6127a686d2dd16e2216a10aca450ac6290a109d7491305083e7528213041e0854694421384263432322c4b70c893ec682281551f61440650f84a3140116563488594a1eb0a3cc0386aca1e3128c4db4e059a82054c7024f799ef238142698f8ca1d308542c889c4a1c32aac126c24d151d3a0672f8e770cb63a0286aca6306c62b8a867c63918514326c1090b6a18f5c2c3554d09807200dc0198d08a18b2cbcb828aae936704d4bae49af8b06478c2aa91e30c4e1af435784db09ca1a24afa81830b4926b64d689b3204e26ba85ec5390aa942de891911ea1631394b6d50a78d0e0a5c08b8524a13f00b40178296a0e753eca7f8142a0e301cc0378542a0d70fbc2e75057851a0d04aac504f865a52e2823c5e10cd2151a822d2871bf940ee2f78546a06f0a3c0d65013ae424052805c68909da0e7402150018df6469a7f7d557301d3fa692d806f03d64d3c1624fe580d20bb27eec295026e0c3a7ebc6432e493ec60ab8cdc9f5f07040f281e70d591b8e85e81c0885b18e40fd827306b20c6c3718dcd262a1fc421648899112568c405939a9f570cc469f4fa9a1e661043564f7f80e248f27a9c1ed03e60b1a7a8d23516693c2631f863924d13bbe15d81aa9dcf0af4a0c4ee388120e4c1dc4edf83de07ac1204eb785863ace14781c09d63033c11494df26853ab61f685010a6917962f385e52ea53a3e2c186888cdb09bcab496bd070d18960fc84152d9618943a7866c9c3719cc93f40d9806a1bfa005c1cf26ce1c74056800900160362709c12909d2547a707c0db09fe04326fcc31d228d378e1b681749bab17443564dd18a2615ca3aec67905e50c863d7875d0d2a03d419093bd09ad37360fd863904e65cf4afd4da3ad0e5972366c3570d99368609a8d809b3f07f418f863d04de1854b32877710265e7c335980c8d9b0c7c3664d9b86ae0c7c3374d81863e5a448778065102e19a4364466f8cde07f435a86150c7a09bc365881310161d5c3d887cd200a557c12f96d72dba5a4423381d32d2935f687d84989aeb09acb0b4d65875a03ec0184d2f883e0e6a68ac0ff005606aa688c0a7015200949454ccd8c521b043079097040e5a0c0184cc9806600dc01c80351ba233542278dcc998f3dfc7c94217806600dc139821689b31a3426c91ff2ef132de0f582ec99630d5c89a4caf86ba5c5a652d05f2c15136626084d895131b2c83597b68f4718ac100833f2c7e06a48e196288c831a741e186410ac2105c26187a308e1005600a8a88993700548814c97802a4fda383c0150e0d324600a97ae991b0054ba54c81802a5b9262fc0152ef9310600a927887b300541ec4c3f802a3fba61dc0152b81308e00a956c98170054ab74c05802a44025f7c0152aa52f8e00a8fe4977f0054a244ba5802a4e825d0c01524412e7600a921e971700549d14b83802a4c2a5abc01520012d3e00a9272965b00549724a57802a4a5a504c0152319) (ReplayFast.packedGroup 6 0x23cc37d86a70a7e1a8c9a5970d08be1374aaa836aae1b444413394f317c20b1c56895d32dca198c3f98703131a4d244aa570ba66e5c1617f9758ad8f23cc35f83692b225b9c0b94dcf8d4608d4111839504661bec35386f926964d746e793d5269640646a396c722020d6c4ad56e595b65b562e08988ad8f0b3c4ad4dcf91e6150435f93912f59356e71281531ab5342e6e781531a155ace2c184e926661692b57c0ff2832009406096eaad5b5984b52c3dd005e07027a1c225046e183a56dcadb09462b12782cf051e860e0c77b569f8bea181c12353338252417c999871ead370da409e51f18102037c0a14d419ab6055c7c94ccb8e3a1c64b4d8d3b199633b46a0850523e15a6e04b84311eed5a660bc963d027d5a5635f8081044a4c8cb1c86ed266e5c5409e5687aa8e028ab3dcdff028e39aaa1ed67501620554a1e8de081633afc125865b016159d67c981551c4949462fc9250acd301d4a7f915b219a050ab2ec5f32e99278e49089e2ac8f591c0ab815519c5595e1b48178ac9739ec0a38e24872b47d41ca5645849a0d544ad56258d7e5b9ab0cc40107c548de1139236ac2f4cfc22f560d824a4fa2b05c129238955beab79607870a398a4eac6ed0d7e5bac060820313a95806af3865d076d538e04094e2abdb08acb1c9556872b1afcb3096df072a41527a3c38506fa3d1aaf3c63108b5574e8b58e2499a3054c66855cb98160d2aae4c45f084e022ca2bc0d329f54b6632d89d69edf302c1634f398d7e1ccc37682ff058e5cecaba94e29e1f0d2c09f973b034a57fca71945700e93b361be96b69d0f0e141bd8f0e93c7600401849db9d0e3bb414f8dde93b309bc4f289db13b227744f1914893433b3451883551342092c32d8f6e9d9b5c4c2d349a1a5b2268271dce3b1e720b5c7665543847a550a7c3c53f207e4dec0d081a7267e53fc14b4f858bf25a7a7becdff1efa3e1c7218f851b2657061f793089ee7109c26384f29ecf09bc8804e9f9d3e3e1c2c88f728fa7137489e83b68b271a4c2c997850fa5169e125865b10b102c66bd8f671f0e3b547c28f7d1bfe364c12883ef0b4e11bc01a80b0ab7f00c4490839aab7709bc18c96689f4f0fd41f78fa6a03724e43444eaba0363d1c1bb8f3a9d2b00e401b8e9506f63aaa7a7d6b70cb63d3a753cde7028e396a6facea71bea37fc14f8e9e9de30494a864df39be63782753cdf5053a0a6c6e7485990b23a9a745cde71de20a7c74549b58c2a18644da53df8c2a4f7c74bc68f301937d674b8df505423cea6bdc04b009201146bd552988025512a8cc22d04f5337e01a80390066337aa0dd525266a5462874c39d00861afc11681e924064cfa80dc37b07023d9a6b7c04b1add3d3e1be83851e9d3e869ac95fc9dbb072c0e38ebe9d9f0f84bee4eb99e3254a266ac035006e00cc66a4c45860e1a22618d661283640c2600c40b178d2d66021824116b230c462290e918013a66043849a9c933c347d0865b1f39215e1f588569c7b3ae474c4e318396406c75f42cf859e3d1c72482d31db90b3e7678e3d059e38c2767c2d105ae3b3aadcd38d0ae2520aad4c96b12aa25944a4898d0c2e4a12ad2c5fb2fe1568e077891ea27b161c89e558ba81640fc831556f84de251c25189449ad7011c6b55511aa223cec1c18ef0926f09bc49b556d8c9e126c24b842307c138be0238e2eaacb551424b84269be70e141be8df2aab337741c08ddeaaaf0e740218239047e08ac2cf94f30c1d555635f955385f61a22a9ad661232554ce0358bc69e3307740ea81db265a3a6a789cf191e2554a69968e90aa4744840d895198b121a22996c1cb265a3afa78cc3f107f23c62748c1d703be3a42a88c381070a3bf2782c38507023c12698cdf502a634c21cac39507b94c6e9bb871b26354b1e5b8838f258d38be02580491c5d35ae02480451ad53a6674c81d91eb93ae60eb81df1d715426a8485c1065e2ce2a84c32f1665527ea4f81e92e825492a77c05103c601d2a74c37b1bf94a1e37e84b10c9e4a1c03584050ae20704a749394976b2ed42924123824660ac08e4e8383b2074c74154d5ab26096aa69c08702c60512a5ec5fd0de931266258c490d110e9e1f883a6a96b3c1c6f7814f1cbd46be02691ae9e53014403a4f139e520fd478949a3927626344b289871346256aa58d6e90df952a637a8576a94f529c7e483ef1f75529e1fc83eb1f81524e0f481ef0595348617486b099d733ac6948d210a0a203aa46c19d058d3c2e778837b1e15520649084f301de4a2a8d6cd0f235951ee99f845ca8ef4dbc38e546ba98a1c1cc1284b8a8c3013406380749bcb37b46b1846f1bc937866ee837b1bc15176bd4928f0ae95166204838f16e217441ef5457810e034aa2ac28f0522302c1ec839a978f2f1c25d544d8bee182422d528f8c9e5f3c947499584e609bc4ca5303897611ec23b805926055126133838323113d661c28f58a20344044fd544780a60ff403a5443838a4074164543d8cb63862a18c1652fa9084610889c49adf01146b7542f83162482a04d1fb07ba0e5c27953f784e6271242ac27304de21529f6c5890bea1a14ac982c6a7d31afc9c847ad80961eb29f2c05d03594f5647986fd0d62150443a86bf2a214f46092811ca79f50ec583840b09e14f3635885410a7204729e4c38f0061085610a8a50a78b))) (q (ReplayFast.packedGroup 6 0x5b94a8845cb84825a7c99944ab8a82022c0cc86a70d7e23e46e7408b833214fc35f88f3011612ac9ac84b909624dac02c863104824944123845d03024cfc1d481af05222e92255c6a7033214fc2a088f309564fa404596470dda1afc2e5895f058a0b2c5f082292c71257e04f8631013a520c37688f30d7e257c114915d0c1e58e403a841f09e6066c264803092bf18c437688f30d7e4d1c22a9097267e0dac4a5c6bf223a5baa2e5c6a30d4e066429f854111e612ac9f4808b2c8e520c37686bf12960b2c2e5494b91e608f4114860f29be53cc7b945cb8b9613cc1db87d3216625546fa89d70cb63c123e9c6bf06d21f4a2e5c5cb12aa37d4389c96b094625ca32cc0810fcd19064aa898d1bea0cec32d89da8b970da4a7196ea898f28045088a1d0c822852045c3170a8223cc25593e90dda1a8c29f94092dbe066437d86a70d7e022c11f8239290657b45f084f3058e3ce425e96eb13ae592c32c865b12ba25544c682870d1e1ad474b881310221ec492e96d71295022e25586ed11e6066437d85410d4e14fc35186bf0e26089c11d860f01165cec0d2819f098e132426e95c9097212c402c89248117063447993e9062e1bb4a0496df0d7e0d2c399915d2aaa43342e59111098e022c2508955131a4f7c155c955131a45ac3478e9710220aac4ae408b88be109c372808b2ade257a389c4ab0dda14fca0481990d4e1a8c7c289d5067e0b1c148828f17c21c4c25c939500b211cc94547139f0a5b7c10596010dca07244eb95d304de1c4a4eacf8511e61bb437d86a70d460d2c39990cd212e12c437289551a620e1474546e593ae196cae944ab8a7e1be40cc84ab2cba4daca41957b0d465024b6f85410d4e1b941628291203a04740bc9699059d1b9629f86f9033212acb2e936b290655ec30185f30d465024b6f88f30a821a9c35f93e902f2418c8ae940911e6275499f9335030601ac372809d075250f401846e58fa61b9418849d597c213cc18694e3059d257e7898f271bce362c78e93091c6912ae25582390df218042f986a30a7e5024b6f88f303321bec2a086a70d7e257c19f973b034a067c26484dd11de1174258811d1e1e222a4afc6010be623cc35f82f126b212c499a947a85e33d3c1788f0a89571be42f9860303320914a4186a30a7e5024b6f85410d4e12ac1638291051e04740e48be1267605e458382ce89571be42f9860303320914351853f28125b7c47986fb0a821a9c35f834b095613cc3448b0726760a54845811d111705d4167c9d72c96257432d82ce89571be42f9860303320914a4185410d0e132418a8081192a1f9a178c37d1f39066635386a30d7e0bc437784ab111606641b7933283331a8c17884ab111615040cc80cd046e5294a4186eb0dde1a9c2ba895f0d0a449416196ae92bf1afc8e2905f29be4fa4b1e8c5283331a8c255888b0ca606624aec95f0b8225720ccc2f10d461a9c37d86ef0956222c274853f1ae2150410586bf238a1c7c14c93e92c7a23fcb30819891ff078c75b41998dde117cb0c88ff0332254656d824d22020d5c18e8f6491ff078c0e2488b89d214fc6b885410d7e08b41198dcf08be375a3a9d4dd111624e239ed043072912ae17886eb0dde14fc6b886fb0a821a9c35f88f309561cf40f482212b3e52943a9933f29e60e4499a842118151d4e5f084f308be0b142638427004e06ba39ec6eb0d7e591c2e6c8f3019a089411b94df29de52943078bab087e2f84a1784f2895723cc29f8d71045a08d411182330c1e529425585cba67e53cc1c8892f0842572a255cbe109e6117c16384c72ae60e56b61834a85e31504353853f0d46082c1ca895109be13a417884df10a213a46b886bf03d24cccacf949f235e070c2c385850086304422f80fb1ad60f7401c84ab15b63504a5185cd0b8223fc387891f00ee0e0466542f190a2172c3768d710df61a9c35182f1019a089411b873d0d0a1814161945f2d0d1cf637686bf238a1c7c82f94df0c1e48a414780a3028624944ea884085e30bc4329c5f50c0e0922178d6591ae2117c1a9885104ce082c35f91c50e3e417c914828f050a4184b30961907363a542fd873d15a22b6c1268d410b82194c47f8c0b012202ac88081fd25c21d4c3b9831d05e12b466b88f8307023d5a39ec28f20c25984552828508be2b441a98267025e444439e910115b609346a081fd0afe170489387770eae1f34970846715b91cf614c81999c5e35047418fa71a121c3439e81990b823a7c19a8b388333066475a4e958c1e5d64807817306d5172e6b886fb0d4e1afc3ad86f92c3217cc30085fd08aa471499997ad2c7a3a5480c8e2f1d56440456d824d0b9626324a8c54111e62544376853f072a1afcb2380cd045e089411b94df29de183c051843f17c213cc0c5892100ba41f2729c2cb1bea25524a8c6f92696180430185f30d4614fca0496df11e60e5437d85410d4e394cbd69647019a08bca7782cb27421154b4a831112a259d4165865712aa2634a84868f269a25244c186cd12c925461658df5059e25429d0d62906223aacb2295a89ca723cc2a093e8872b150435186bf045a08d4119839509d2373c302845d1baf12c465d8ca930922b6a6e7d3a123890e564798dcf0dda08d4116854127d21afc111860f2d8e1a8c1ca82332e165c32389cd0b0e26394c0a38dd6ae1b) (q (ReplayFast.packedGroup 6 0x13423f95be89bb193c35f94392a161b8c24d8dcf266617e4306842517550aae11e808b0c9e1be42a086a70a7e1a8c11386bf11e60aac04e841d0c62027c307822b044a07fc47f84dd1242332c02e804d28d523fe279844722c6533c42142ab847a022c327853f0d46089ca1c950b093655b42fc860d084a539c051806b05562eac0bf81c090873254a8842ab844e022c29f94390c9e08f4a85849b084a028c06685f90df223ccb0686bf2e1605cc4af42278116089c2748d4d047a14fc35381290d7e0aac37193332c16373c47f82408dc7161c2c2860507c21b8a155c64f0df204a435186bf05561c7c82f93332c16373c1209659051a44dc24d94d3106b20d40a5815719f920d669f81491cd90aae2c386052a8a1b8a113c8f3047a022c32786bf0a821bec37c93e9044e107431890bf08ba183c1d4933f04060aacb234833870a34b2155c64f0d7e0d2c605836b009a014c41942278a821a9c29f86a311e608f4045864f0d7e089c1558835226e210c5b88be1058a464ca7381e320c646bcb2d4843afba125cb2c81e9235d20d635f824124a21b8c5b88be1058a464c83194e68dc7193c4f142ab8c9e150429f86a30d7e18ac81f937b3032069c1d682ab226e08848d784250dc65592155c62b0c9e1be4928824721120dac101864f21121a8c9bd81a7207e498437d85410d7e07049438f87244e57aa113c6a7011623cc11e864f0df20d4c37d853f0d461afc41a8843044e08b411a82230c1e53cc5f082c7131a25544a497c512b5089e11e853f11e61a8c37d808b0c9e1be442188350d4e1afc155805316e22f8427991930992539c11382c70e66257e4eb826f1291089e11d822702fe2e0a155c23d0a7e1a8c045864f0df21a9c155895f1f0a278e9ca97dc92bf23cc32786bf0476089cb8594c713ae574c32d96069087498481f834b09ba5552155c6a32dbe022c11e8835062e23cc32786f90df614fc35f8497093e41a4a6285f91f0a0164b85818d108653cc2798921033e0aacae9484391e6498481f81a113c60d2c14a933e906b1504479864f0df24fa437d86a70a7e1a8c35f93eb069649844218833106a013489b822d2fba22e661182c690872dc45f0919325460b1a41ac64f0d7e20cc02680b900ea53140d28f852fb920ce24f81730bf25c2a32cd33304910e564198818847b022c2b886ef0c9e1afc351853f0d4e150437d895f072a08f404e841d0c62027c32c84df09d2605c665847b2dbe20d4421822506de4da2421c8430486181c10091c50e3e1f9c6054843a9424cca41ac5410a7e1afc11982391b9e162434281c90e7a07d419f80750fcf230c41a8843109a575441746598c62107404e88f327aa42fc307813f045608a411281ff0596314ca4a8be12902230c41895bb105d08f61ca895f0df61504353853f0d46022c377864f0d7e50e4a43950b047a17346e791c50e3e308c7a18ba48b9b512c904423d8ae21bbc32786bf0fce08f4acf85cc847b1afc32786ef0ae21f9ca859439047a4d1c24c8b7109e61964629423daa161bbc32786bf0ae24f544799439047a375ca6f848729e6028cb6f84f300d619640e382ce8fcf555c11c822b17c213cc163865911710e56045839509d21f9c6a6c41d2bc51f9e3f3808b0ae20e546a6895f0a821a9c29f86a30d7e44dc6f98653238a23fca738d411c6b5b544c34df3a66607a4a2591af24111f9e0458571072a13a46a6895f0df61504377855f0d7e08d46e786850c0a1cf422e833f131a260c4c39191248225aa1cacd4d12be1bec353853f011615c4377864f0d7e591c479822d046a088c3078425083a53cc5f084f3058e1f9c1ca4d4d8d7e35342e596469baf193c35f849916e24cc45f094e72325353637d85410dde1afc6a68d8b9b9e17d4342860715a21cf26a6c6a70dde34224afc6a70d46022c377864f0d7e160c31591b1207e167cb59933f0342257c11c822f1d62521c98e892701d6314e64a8eaa92bf1a8c315859f0b061afc81f933f2d66022c93086fb0d4e1bbc4af90e92c8d257e315859f034249842c1864f0d7e257c23b8c9b044e591a4afc95f174b3d3c755495f8ae2193c35f82270696183c14a8841124d022e62986eb12be022c2c186bf0d4640fc99f83ad09d249848d886fb0a7e2e946a69647192a55cc98e4d4daaae0d2c18086e4974b314c37586ef12be1a8c045903f236212c42c186bf267e13a493086fb0d4e14fc755955706960c045d24c5392be1a8c045903f23f65b7c8d884b126f6069c0d085830d7e4cfc26e84e924c21504353853f18a608e4a41948700ea02644f180eb271e0a540e296eb06d650f2629d6470d4646c425885830df61a9c1a59555060239243728f2506f2398a4afc6a3011640fc274926126f643a4acf9646833309bc1ab831d1df5022e04586ef03321504353853f0d7e314c6a684e912bd353629f936b1a1134c60a98d4c9a133b346a34ccb813a027caa34c95a5b259d2629c08b0dde066435386a305e12e968b58df280371cbc00d44ab858e0e52045c1990a8214fc35f808b09d2257c2554ad1858209124afc4b126d618c42e5845d0c0a373a255c1990d4e12aca5086bf0332022c25585cb2906150442884e90d4e14fc35191c50e3e417c999828d051e4d1cbf4948712be0f7432e96eb13ab1c4ca88495fadbe56fc04096eb1e0a) (ReplayFast.packedGroup 6 0x1bec70983e18aae08a68b58dc30292338a110c4072db60ed49bd8391246d02c635f93368117051c4418bec8037022c27384db04424f3c268853f0a820f8400d80b10102366c21486310882027c11485870b0a17f402189dd07ba59a40e588831762055463542298d7e4cdc41c813d0dda193ca86971481630f8404584e7291e022c11086bf09b6139435186fb207e0f842ac84410c621a9c27393cf0d1202c43769381209608a411281ff05960a5c165832f09ba23a447f432f9bea0cb42d340b18d7e022c26d86890442139435186fb207e0f8400d85590882027435384e7279e1d6c37c94c325a2586431a9483073605dc7418c0b016255ec1338955131a1a3c986895d2bae2592058c22f030605dc8ae958b2b7e25544c68f05065e02c21b7c06b2835006e1f086fb0a821a9c29f86a30442022c27284e709a21afc37786eb06de53740408559085218c4220809f10721a14021944b291652bca31922b028653fc0e5888321b6320c5d88c5500362f4241cd04b2dcd0dbe37783e10d4e0dbc04582211b360f8437792d10dd61a8c37d86a709ce136c9e786bf270208a411295b9107220ee165895512d2190442c48398d4e1a8c35f96eb271e4f321f0c6fb0a821a9c29f86a30116139c26d822109a21afc11c8e3107c24cec34482c70bfa1ccc37c43e189a2022c27382210d4614fc35386fb045608e435f8c09085220e437693810b0e161434283e1058e0d2c1b48c1f12aa39840a394669073022c11084d109ce1a8c29f86a70a821bec7188c09013e08e411983170eb6530c255948302ee20e403a81f5030e278a41cc84d107220ec41e8e498c2a2a22718c22b04661afc37786eb1c921614a258b450852027c7188cfd99fa010a724d3811689381e392837706f656b26ddc8931b7133d667a81531b75309e89e83dc8443022c26d822120621a8cb30818720c2309c11086a32cc24cc41204969863a0cd44b44c278116136c11090310d465984b6f86fb0c965a848fa84e50d7e15642c2863120a2415422c904b04060d2c60583d726b25e725a8d101049a18f417987770eae41b23f3d6311a86054c703423182aa055c670422196a2022c35187e709ca139c35f853f0d4e150437d8e631c9248eca4982cb058a067c14891af037208c49e68d9b184e1bb411096e7083a2494b758e839186213441c883b107a185418f8a889c93398c04584e50d461f9c27384db0d7e52b4a4f80172cb23922731c08b0fce139c35f969f24a25974724cd9b0c62425cb73889c96a31a8c5a886eb0fce022c27284db09ce1afc6cd86a71c920b2c16281b90442067c14894a51249392631886bf295a527cb2c8df3a12e589444e4d9b8116302637d855896a31afc04584db0fce5a7c344824109ca494437586ef09ce337c2a086fb16a258f40d293e9288615643188459048e5894acb878904060e6c71796eb181621344178d9b11852d4637d86bf0116136c3f3969f0d12090427286a3207e53b4928941b16a218c422c93590ae238d47824b518ab2022a3f3c08b09ca139c26d84d10d7e0c5c36987e716a208b411a82230d461a9c29f8541168a10a461383530dda37cc19f82c7050a1a14148828f27d25c2c3078925009a5bac4c68615232230226f9c6bf0696555439982fb0086307c8c988831762051c5f64c278df2530c6b8938496a31f9c04584e509b6139c26886bf16a210a46f986a30d4e14fc2a08b530df239242c385890d0a010c1f082c7034a07046138b6591062ec40a98b649cc3010c4418bb09c931afc5a9833f0c624fa4b9d86892e163e14147845903920dac0fa87892dd537ce5a887e71be6022a673c1470292339a6f9c6310da6139426d84e70d7e1a8c1a5903f04020914a0d8df32aaa1ccc4ef4df38df2530c9ac93849be3375cb6b87f30ee61c0c17986cb1559375e5108a1b13ea1a2c8fb4c0991860bcc87788170d96243a5a9c5f30c0617f4b9d82448fcf14fc375808b0da6139427384d10d7e2d4c2b8855908521074318845908f612bc3f3822d0446529460286a30c1e1504342804329de0b1c5ff88831762302462a8ca3853e25523f3cb5301161b4c2ac841d09b61394318845908f60e6c2b886eb09ce328c19f8fed027e277c19f86bf0fce314a651cb5301161b4c2ac84e50dde1bac2b8841d0c62116423d842909a21a8c4bf834b207e072c10090bf048a1a14021958b2d8653744418c8319462f4461082d712b92d4e37586ef01161b4c27284db09a21afcb0c8b5326b212e42588d7100b210a421c86a30d4e0e6c4bf8c530086070c6138cfd9106320c1bd8c5498a71a2491b8c3788e6302a4bfc34b12fe425a5a9c6ef01161b4c27284db0d7e2d4431884590aea1814210841f0d122d4ca528c0b125e0d2a5a9c4db0c0a1a24210860d0c62139412286a32e76060c81f952522ba01ac49280c1271e4cdc0b84b51968a022a4efd87716a2051c5a949d993b21c7a4eec5870c0a3b3a4ecc2b72c1523feaac8385070637c245cce61028e37c226ec26f13b2277c26189dc855707c48d7423d91720d2a113d7950145022e113823d0116193c26886bf0d4614fc35385410df20aac274885109ba10a404e841d199623fc2c4858511ce6094a3081cb13c6010c4418c3693c708cc11c8c1691ff18c420e84e90a82471438f905f217e0a3cbac836b02e6)))) (q (q (ReplayFast.packedGroup 6 0x6c1a6827b07560bfc1b4855912bd0eae35386fb00360d441a683ab04f612c435186f90bfa48a426d82f087571bec353801b0dde1564150c27b1a11089e1a682270c0e5aea113c34d06a20a34c0296bb24524cfc25585fb174216749f241458d7e4cdcb4d96e68037172c00d81450d7e1a9c11392d311b21a14a2d82c2844f172c00d8227013e35bc83886fb0d4e1a8c0a286bf0542193c20e83ab06a61bbcc108543024a13744358281293521ae20e86311071137632786bf083a4c74318809d12ba183c11284dd10d5257634286832b451376225841d1a1642fc47f89d7028e09bc26e91571bad21ae32786bf083a4c74bee941512b90eae32786a30d7e107498e809f0df652c42ab83ab20fa1afc3538d0b1b16550c4aa8c1f1b7d0eae20e8ccb282a21aa150c5cb0036089c04f90710df61a9c3518145306e0a844f186ed192a41f41d54a71980625521d5cd6f20e218c404e86bf29364cdc1d582cb268e090c8258b5103fe1a2484f8030875718c4aa183ab14e2249264ac5cb003641c483e85cb0036089c04f98370df61a9c35181452a22155c64a49e38b96006c11386fb0d4e1a8c04f9071306e41f44f14c1f86ee0dec79f49e38aae0bc24eacc0b05890eae0d79335005e00ac98042a18b96006c113809f306e35bc83886a70d4602740a286bf207e4dec1d5844f087e47ec11781a1263a00c437686eb183e520ca1e42379812326a113c5cb028a006c35f86a30d4e401c83894c51ade089c094932713c608dc37689d502521c1c24a85f90c0a02142118281194a417c5388030846f1bec6f942278036401c2e593230036172c35386fb200e531411b86a31cc63a2c15090070dda4e3411342a1803605142e586a7046e41c4a858e82853b276c150829d1d093a2e00d81450b961a9c80394c5046e41c44ead4831d0641f44ea4e8382e6583483e94a09cc741c46f9d07d11dd08de00d9007298a1bec35386a30b96051437786eb200e4c8c80386bf1be6154c17882372a16028c2e694de9be74b4435f8df3207e154c1788eab2b3e0b2c56d90e12e7e0c647bb8f930b223a8a6f9d6db18124c726b7c05f00b6150a685c2c505961a14aa145cb8036401c8388281028a342c35f85ca9a17006c83890070502051400d90071a16531431890711ade60dc20e969f1be53986169800a9a3734741c08d1a9a173984318801b200e051483886fb0aae342a730c01b028a1bec6f8c55d2c8d35be140965c9a174dcca5d4145803605143518d0b0b866154302900720e235bc09481012a76348a6b7c1450b8617f46b786f90d4e006c2c286a31a1608e42c397d90c0a1a0c34282c71be2102c9b58543093e049449a873301dd37c611985c30aae51ca6b7c01b028a1a8c68582330b86615430286ef200e1a9c6c58d6f02520404691c0251a45362ea62844b11f135be11c85c30c0a1a1425580811a47155cb434d0b828a006c6918d0b0252170cc2a85fd0c0a160c2fa85430816608422c8553197632a4a388adb045a6122691c14500361bbc80390711a1604a42e186bf0502362a685c1450036170cc2a86050bea342c2ae941c9a17155c22e4ceb82524c9a62ac0471add30262039612859f573c09f833f035d08ee376864f2e29088614782c6828b006c35f90070d461bec1679337028a08e4115823f2646088411d86010dda193cc1b8b510d12583418097152e892d461c9895d8aae332a1c9c40707264caa11dc6bf2e161be2110c6bf266e1bacb12860f0602580a0a2c1450d7e006c16790070df61a8c11086310476193ca61841d299e48dcc12937b282a3022474cdf10c2a23463098b3284770884318801b200e051435f82cf266e1becc1b823b2e0a1be241ecd2302a6379a1ccd0db0e1e1cbc3d484a71bca054c675423b8aae4d72110c01b20e2401c14081450d7e0b3c99b86a3298a08ec32794c30442533c81f8399093508ee00d9007298a1afc16788d90df61a9c351883d0dda1afc110900720e20a0444581c72c320bfc1a9812f062e082c2ae8733053208ec16382851ab623a46858ee51f4e2342474c8570cb62d444688e8c847708ecb85483d8036401ca6290710d4e1a8c37d855d12b90516375801b0d7e0b3c99b90710d46401c14089e30c6255d441e8571217e051241ec63120e2401c35f983711d240fc41e845891d318c435f87eb0d120c04b12488ba3ea5ab4b6f483da66e0e667c2839911d10b3e00d86fb200e1afc41e888b18aa1804376864b0c9e1baca41983702ee2364730924b2906006c83881c7059d398611f97cc859f006c80381770d461a9c119983704724dec37d855d059d3536115823f0c1e537c11c841f11b23dbc1a54c558036401c41e822b0d7e08fc3078c5529be1a8c1198d4d08822364718c9d72c96196c6cdce19028e39d26a6c01b200e028a635c37d1e95315621d94c491df154c178488b80361a8c41e823926f608fc115823320e21a9c35f8e13080e2c1c963932b2db6150caf696df005e113c09286ed0dd623bc4454c1f82fe23ba41ec01b0df6401c41e8c1f298a60dc2ab8d4c983f006c41e86fb183e155c22f4c1f80361afc46c86fb0aba08a2604c5571803300422f49e380361bec2ae89e297db08d48a24bb19d723c6474281d91ded278e00d86a30d4e1bbc80394c520e2257614082f091d35ceca0d483d8036) (q (ReplayFast.packedGroup 6 0x22c8389007014a04a470986a7306e006c14189a11879339e7258f571dca39846d44c3d8df61afc9a78173277a1c4c2ab8dbb187902960459007003636fcaa6808b1b7e029437d801b10d633462ab96468477054c0aa8d1c8163117cc2a8407266e359c0a140a58036022c8038dbf2a9a022c4d086f90be6401cc1b80a50c02116c37d8556814b006c04590070df636fc05880a510d637c2058c01b0116401c6df80a520e21bec35f80b1024a150c2038cd119cd029604080a48163022c8038dbf13421be400d86fb047617f40588ce71be20d3494d92289b7f022c37d85571b7d381e49d8df384e61d4a6ebd85507c536fe00d808b0d46401c8388283306e38c26ddc3851ead362e06081729acf117c01484212461340649b815099cf401c05483511be1338601784ce99a3049435386a327da4e4264acf471e15313621080909343022c37d86a70d461bbc00d85571341300ea6f96bb069a523a4d1c89d127e5ae41a649a1a00e41c4141983705e1252e14697ba91274f440b947258ea6172c32d872490fb13a42c193330b4520ee25585ca8e4b339c3928dc68ea736ec449814919ad1c960a98d008b97172c67081491b81172e0a3815319f508766688d6682a3349c0a98dea8117006c35f86a30a7e150437d81512362022c27484e7043a4daca6483e30e3e582c82f828d27d21c94035954d0b951c9614694c930f2026c0a185cbadd6268a1f1c5f50c0a115210ec08b09ce13a4351815123621bec2a086a700361afc22f84a11f4260dc9ac878900b20cbc6e7871f2c16417c142828f124a11742f9821d051a04bc1f186f906a65bbc68d815711d10f8e00d8151011613a4273845f0a820cbc35f8dcf1f421a9c377872502ae5bbc780421d89d2139c35f832f2c1615046e784df0d4646c437d821d10a24b540b989a2865f17d4302845c843b1bbc2ba817101ba1d4c9f4408b8d4605448d886fb0d4e006c197808b043a0f8caa6806b08a2006c04583e32a9a01acac2808129921a9c37d8151065e087435191b10d7e06cc2e5883b0286528499b483b9de2595a2e5c13d14e24cda1f1c01b0d4e1bec0a8832f0116087435191b10b964d641f1845186ea0b121f1c01b0d4e150437d8151065e022c10e83e30b964d643c4964709b604fc778947f08a1172e00d832f02a2022c1f1813f04f61a8c32e950f0d4e1bec10e91b10852150435f964709b613949c286f92a1a058c9de868908a20dd416581cb20a638bc3f385cb19be215c32d839888a31afc4a5868887c70544197808b00361a9c37d821d0d4646c42a08ef107c6136c272845126b21e2444596571c6a1f9a228c6bf270a1be4183947f0d110f8eb23821d8a7e1afc1a6835110d6218c18086f90be618042fe973b267e136c22e936b08a9022e19786a30df61a9c00d808b1342024ca6483e324760b2c4af818d02e621f44b2898d127618540fd821d0e9a204c9cd43e39342022c19786a302a246c437d86a70a7e300c26d83e308a2169ea47960c88a3006ca64936b04f605cc35f952310750f8e35f801b0d4605448d88c0309b6548c4d08453088214fc045832f0df61504353937d08a20da42d383e32cc240c418290548b4f09ec9b596df039207d4729987912aa263402c809b066a169c6a04c03803609ec4d0853f26d6022c35186a710852686045889c88a3474437c408b865e1a8c0a891b108521bec353853f09a2006c35f834d06a2089c17e82fb06d21bb413d82c72496414cb308ebf2c3211449b589a12702010c0458ae4934309ec1a989d7131a24ec9fb83850d16435a255c9d70cb6592a228cc03306e46ac02c893f09b609ecb7789d6865f1a8c0a891b10df61a9c29f801b0d7e1bbc37584ab189a3254aa6936b0102561403580591b1611442728453028600aca6a81b31d5626841978a2e88a3538c47984f308a258926c5c081280e24846c58575192e4e0418586889b1723cca0493371a813256351801b02a21a9c37d86ef0dd612ac6268c949a83249494595be9a13136c88f4c959c0e3ec2626d1b10a7e1afc1a68863060609ec626954d26d601ac0d6858927020bc2626d1b110c60d3418083510d7e300c9ac81ad0b121a2426d8d0898072d4426d84e5277a48a25a8c8f32c2d257e1628291279912ae2ba86ef0df61a9c351801b09565324b7586bf044e1504a4793e889571bbc35f801b07571a8c35386fb044e22721bad037059505462a086a700361afc25881512bde53240539621004a0dd41d5885102e61c4ca888c4d13b10eae37797d7281a05c21bac01b02a2029c0129621299257bc258854106ea04740b98713127609cc7534375803605440538025299257bc377854124f25f5a0a8c4b10df61a9c351801b0756257c0a8837510d612ac43584e71a82196c43589e384f6254678081571a4d21ae17f834c86eb150482184df09ce13a425886bf0df217cc2fe96b31b9e4ccc914895106e905461d584e7106a006c35186a70a821bec1d584df09d2139c4af815109621afc1a689d906d21c4c654415189621afc37c85fd1b9e09ec435815092bf0eac27386a70d461bbc00d84b104f60bc21bacf9d1f060dd47ab41519cea3e0c0a88d5090d751c4999960b0b464b5456d90e1063a3d9479f83791e01172e1188f7c87571bec2ac83ab2c8d137612e8ec6895709eca8843ab8df6) (ReplayFast.packedGroup 6 0x4e6405240e18ab2616402c9235267e0eb40708c0a8277150435f8123a72205c208fc01b0d5a016403597cf0d7e53d48b3888b248e56c4af0855911e61a2449080e1813208a205fc6ad0d7e1bd40b885fd271e048a045cb5109b613949de868881130ad4901401b811204a400d8e63011602fc327801b011204a435f8101005a038c07090312fb2125430288d8817f0eac00dc0bf011204a427484e709be047c20586a70036037c821813f027a48a4040832f26da23e200dc6bf0112047c094840b0116139c05f84df09d2193c00d813b0df208240f084af05424b541b542a181fe4714012901f065d0826205864f0d7e276430288e70dc60cbc9c6849e82771bec353840b09ce137c32786bf0dde11dc23d848302760d340f084af04f61afc26f813b069a102c104921d29424da2104c6bf09be04ec1a684e709d204a4600832f0bf6471438f905f01220a3c6a0885512a10786a1c8834823f022408f808b09be04a405f864f01be410c09f915b2b9e42cc09e828d124e021c81897d90931047e04484e909ce006c04581e11342117c05f84df0c9e1afc29f86f9023e1b8cb05828d06d5078600d827b00361afc04484e70dde1a8c37d84df02760d343538ba482775aec30380bda452582a044c0bf0116193c00d86bf03c2022405e840b0276082480385430d4e12eca658fd30df20a8452a94a12c990a8620e864f0d7e0c1c18491dd2092464c24f42098df602fc09d84db01120784045864f00361a9c37c886b027e1afc183923b0d123a3ca918a70827702fc044813f017a102c05f808903c2022c32786bf0412401c25d86f9083a0bfc18491dd093e239c09d4209811623cc32781e1017a102c04486bf0df20bfc184813ba6d2591a05ec0bd200e022c05f81e10112193c37c864f23ba126c2fc8605084a051205ec0bf0112078404586fb0c9e14fc37c80bd09b61114043811f01d604ea08fc6bf0d1240c44ee40bd8c9e1afc47993372b9e456c09e89271d31022604486fb0aae210a044c6fb003609ec05f80890116078415040898412022c0f084db0ab210a4272864f0df2150429f80bf09a2006c35f811f107650ec22484af10c61e2423f80bd20f6072c044868516ca0d441894863883a193c35f982500a6239c49f83050c1d20ee4d093bd2aaa2272222d1630ab10a86327836b0df1082600d8209299202fc7034209811623cc327853f00361afc150834d041220ec2578445112520eea1c889c888b48749b442a191e6022c32781e10df214fc35386a3017e006c35f820905426094029883b173a13cc34490fb088a0c14824483b86a20bec6df42a1a872381a104c6a30116078400d89a11075078604581e10036401c8388283017e1bec35386a31ade082432786bf027e42ccae785572a9a0a8420584bb2c8e218c18181ad112a49c2150d5cf216651cc99b977b124e12640e0952883c31bec05f82090116078423d840b22b6573c09f84d10dde006c35f86a30d4e5b7c2a082a109b613942ac957d24e210a4257807503962d94a91827b182d2d96914848b96ca010a150c6bf11e64cdc09e80810541078637d82090116006c35f848b04f6078242cce1902a63542245d77b0916532499b85f5008623cc1ce864188b215620f0c08b0a8214fc10480bf027e1a9c351915b2b9e42cc327801b0d7e173499b813d124e020424c80d30e0e55140f088631ff219043f342098dde022c327801b0d7e082437d90070aae216420584bb0452113480f921d1805216610483ab8036401c83882830df61a9c35185570dde0bc2104c01b0412102c421943b0dde1afc1d54843817e006c13d85a7926e275a113c41d2151082604580bf00361afc37786a70df61a8c113864f0b4e136c2ac91b104f61afc44e948f27021a240418189203e08240359229035a26343208955066a21622d3c6bf0dde1a9c37d86a3044e09ec42140bf99ae04a405f93270b4d335e05f86fb0aae394a05fc5a7011615c4327801b017e335c27397d10df221ac13d8e4badde254266bc6fb1ca6392c045864f0ae2169c35f94b102c60da42ac8449304a239cb73423b8476335c0ab8dde9ca71bec04585a7003602fca58886b2c8d392e2d3808b1c9610747294e4b8116169c37d85711c9614fc3714e538ae2193c24d81630df1392e2b8864f0d7e52c40b18369266e126c2fc97588b4f169c045801b017f15c4a6489a1019e02fa4d0d4c90c9e126c8b18425014d169e04585710c9e169c37d89a10252394c7258e638816150a729c543304210742a94e4b9342169c00d86bf0d4609ec71ad47311b136fe35f82c72f4a464a6d4c45f26e610742038895071e125261ec41d0c5a116a2d3c08b0ae2193c00d86bf2fa243341a68c3d1b52136c2738559083a11242d38173009a02ec4ae86892af2183a6d4cc3d0a8214fc04585710c9e1afc4d08e1309be21440b9804d08fe11e405d939507360cbc38f8c0b238930f600d808b0ae25f4432790cd069a30f4273889c987b022c3278571219a5f442a0853f0d46006c35f89a11c26214443e845f02e61b8c319804d01761c7c8e28c23051e57a24d0c01b011615c4be8864f219a224e1a6889c817f553480f80251125029699882c68117022c05294990116029409493270116401c052812900362a1c0459007014a04a44d08c3d020200946c580be987b))) (q (ReplayFast.packedGroup 6 0x3fac4ce82c5034635da4ced18911170c7419683311339096e2a0801b0d7e354435f802300361ab44d180bf19ce016403585410ae205c4378888b248e459cb0c825b11da033413d808b2a9657846bbc2911a81268e2a084e909ce300c1f180cf065d096e035801b111658648b386ad00b215048d286bf1aee40ac12d868726fe3504aa5809b134535de035801b2362016435f889d013e026c06781ad12ba06046b5d381135d02fe2a0801b00461afc05f985927221afc00d8023017e61644ec86a919ce016403585410a7e46940b886f106d20d341a58631013e3fb42ed917711da088c045860f20a24e62215c1d1085502fe67385410ae21afc05f8d5182da038437a4ce780d615043c4816f018e5f2c37a40bf8d5a016403591a50d7e02fc1b494f51826222c0e39167069a5784aa5809f124224fa613cd7708d63b122d3c0cd20fa01740314319849a4404b9f826f06323c1a011c0230036401ca6290710d7e0a0440c88d90b4d218ea24918907023be20f0c68511e60b0c07f40238046006c0f08d5110c507860f0886309ce008c00d85590db218bc4d0c9370889218e00d802306eb3e540a58e7c83c3150429f8023003607844d08d511069078600d97cf03c21aa429f80230d7e218c27384db0ab2404436c862f0be617d437a868906d2339c2ea939906ea309a673d83b01522272431c01b2f9e12c40f086a90a82008c35f8863281e339c2c290f3238a05bc1b4918b1ad5339e00d8863281e008c0f097cf09621aa429f88352a1605c41b48ce70bb6079c6b5cba52202093418e97e699cf12c435485d9038e2e94126831d23112e966738f2483c3150400d86bf0d5a0784b3081e5174a136cae2937f1f5d2e9601181e12cc2006c35681e52b3a1afc2a0858518065b7c879853f28125f3c1b541e18036008c0f08d511749168e2d18e8e9aa3156466bd28d04f5305e2e697d698074714159871e976703340314ba58046006c2a0853f03c21ab40f791af0d7e41f414080592c8e137c8e780fb0566406a0f0c01b0d5a14fc01186bf03c2139c26d84e5174a2ecca1c9325298a12c4035805908ee156436c93e10bf624fc048930322cd2ece00d802303c2139c26d8ba509ca1ab435f8bc90d12168ca7685590db215d43178bb32a16029c4398bbf80525f625d9c86f1275168e81f85a3056207ac9014ba5af9e12c45b2ce810296051c70441e1803614fc01181e1135d2776be784b1135d25b66958d610cb6354a4b1cdef1c56196c70e4953814608fca6f40238046006c4ee812909ce24ac4a2d1db0a850ef64b6895312c64a144a241038252597c1de9215005a3a3c15b810296a30af435649dd8046006c35f89ac935f3f14799865b1f9d26b60948cbf1b9d2686066948700c5249e1199620912b3d4cc304893afde3cda431c01b09b9210e34486ad055e459a41dc26f2abd20662c28583307e2f22011c0230036169e2aa84dc8b2707b490140238a8214fc00d85a7009a008c255c0c900c5008e2d384ab090614fc00d8023286a2f22011c5a70046006cba785930d7e206426d868905f60daa40cd4c90451169e2c9827b00461afc00d853f0956169c34286830b9a12eca1c985900b21ab49f0893e8b4f008c00d974f0d7e169c26d86890fa70beca2e45a78046164c2d3477da2020934bcf87770fc21ec46ba90f11359109e1a8834d2f6248a41468585084d1c966f7865b1c551b961c28dfa8cab51d45d945938036008c15086550b251b8e70e81471ced195694a836a8b27006c2c94627870a3d7a2c9c55909bb389c0a38e7c8957008c2ba442797923d4c2ed42a180365d3a05ace81028e3872011c0b50046006cbe782a0872b44041c6c3951032137478642a1815212c413d85cb220209bc3a9413b828e37ba05ac02300361afc0358059027605bc0b580b50dea43cc4ae85f30c060a84354983b014a26bc36b84db09ca5cec2d242a18d5a1bd42f986bf05420d341a393290dad0a8637a86032d764afc8b3413b80d6008c00d97cf096214fc35f82a130b204ec1b486f104f60d3406980a70052009ca6f950f0382189c9c142a18046006cbe784b10d7e1ab4a7a827b01a6024c15084db17921a22150c27b09623a0425581470ca90296b5d834c8047006cbe785410a7e008c026948302de1bd42f98603014a01d40318bbf048a07b435640a580365f3c37a86030be6520c2a0806b01920914052811f8d5245da052d0290d59008e05285410a7e0a8489a85bf00365f3c35f811f02da1bc401181cb0baa07b42ec838d1ea656c42ac8be1278600a40518228871b006c8888d6b06d20d4c25884d1062e1afc1a587d30b8618bc36b92ef09b61a2489e82851156109c051860f03ee0e342e5442b870a3b2a1c6d101049a5cfc56d979f0d76184c3bb859321760fc4215838d0ef9008e89a870700ea53ec9c1802311fa521c213923724661394114411f8a82006c08f44459bde0eae0a38e5e8543006c35697cf0a8214fc25886bf04120da415082e903de0d2c2e1862f0dae136c34488ab01461c92150c4b100ea0a048b394872b6215643728fc48413150408fc6bf0dea05c4070c5fd2721029608f9859003601acbe7853f0d7e04ec1b486f1014a0d1431786d709b61394344913d1156543c2139399246e48cc2ed40a58d5201ac29f855906965024070983b2706) (q (ReplayFast.packedGroup 6 0x209e00d9159128a120c011857513ba136c44385cd104e2f22443c6bf266e1a24183888697c304fc2ac8307239127762ba86f10d7e23cc99b813f2b9e26bc380977b060e4184a9a887293472514241895da472008a443c6f10aea534c443964f093249a4bec49458542120e241802302ce2514040801b0dea17f435f895d200e268c80f92952cdd257604086f50bfa180c35f9159236215044ae93370d5a169c6b5814309b648a434482ed267653b40359504934741c483e872492bb101c04086f50bfa180c35f91b10a824cfc99b86ad0b4e4ceca7681432a0a417403582ec928b120c011801b02ce1bd49ae9385080e13942a1812b0d59120e01184830102006c0b386f50bfa17cc35f894512ba4cdcaf78559252a050a4a2d07120fa25124aed1590a82169c4ee44838036008c0b386f50be6120c8389007050225162aa86d70e49120e011801b02ce1bd42fe85f30d7e089c26d86890d5a156436c8301055e447217ecd5302a63872113c01b2dfd048e32d8fb2817f117c31691e308b6107c1dc40238046006c05f90070246102cc1b85432f9e193c20e812b02520bf41134427813a257414e42fd889a112c35f8cbf26d248747af8e271d6208ac685983912a9089e05f81230816150c95480bf0246102c2a18129200e60dc24194db0046227435f8d6f0816150c09484270036401cc1b97cf2e9e41c411397cf088a08a449b95b10aad089e20e864f0d7e089c316860f05fa4a3a40cc14702aa39ba14ec6310456183a091c0bf200e41c400d86bf0502206409186a911b202d2091c01b017e41c480382811032048c01186bf053a2514800862d0dae15d4220864f29be4bec3074945853a56e405f900720e20a040918023003615d439285570c9e107424c931f17c10a7600d80bf20e2401c14088190246008c35f829d0c5a1ab42ba864f083a41ec22c931f09310a7605f9071200e0a04091829d0045115ea248ef8853b401c00d85750e4a155c327841d081e115c6b396f28247006c01180bf134641c48038281103256e435f829d0d5204ac09186f105da1c9480083450c5a537c80f47258aae26ba05ace81016a051c392429d817e006c83890070502206435f88d90046268cadc89450de20da414e901f29be18b4314834d1aa10a7600d907110321afc318829d20021b5c1159380853b006c83888190d7e35bc2ab8d4d053925160b881251289177e34f868d0bbd268e05f801b20e2401c14088190d7e23644d186a91d0205244b64c3b896a4b7c5dfc37b1df125fe2678e8e927f047c8b3429da8923cca14dc29d1bba0a6c6e544278d0a1a0c49f422792fe0d4205fc023017e15d420e864f00361afc21384e7044e11ec24184af177e113461d80fb197e5acc27485410a7e300c6bb86ad00ba0144c304d77a6d2537c90e81ff2b7d30ee35f84e70a82471400d8cbe977f139c27485410a7e300419785fb0c524714601905f0e3e3134356828f2b7e44d402e9860844f139c27485410a7e107432786bf08be0f8c665822729924714601905f0e3e1264356828f177e30ea213c023017e15d400d84271aee381c257841d0c9e1afc6fd828d251d37ee6fd89df0c1e11241144d77817e008c2ba84270906006c6bb8e07895e107432786bf0896113447994df203e412c9474d778c9e006c8d2841d249635dc44e4dfb8bf6181c99f868909b630026bbc34b06a218c4825954b12ba017447e9166977f01ac2ea8bbf203d30ee48985db01360f5c61d44279aee150429f8023017e15d420e864f00364e3424c8053176635dc21380bf004615d4327801b234a56e4a2e85cd217e24dc7838335131936fe31895e709ca11626bbc89d084f35dc01180bf0aea1074327801b234a1afc6df808b1bf61afc045801b084e1aa43e882e91032210c99f84db17c3332c49b8f32884f1afc045853f234a0b1c5f0959f084e24dc26d8f329bf71074327834b06a218c482595b90b9936fe17d928e829f05340a78d449aef02fc1504d6bac3e1bd2673c1531a052d96be4889e933b394471c865b1c99096e31881ff048908262f9979a817f006c2a0853f0ae2008c8d286bf017e12e4104825b09d2139c26f83e32b4a117c60193332c1656e42d392d5204a552c6bb425b841202fc00d85410a7e15c4011825b0de20da45b296270d5214fc2a0801b19ce267416581ed00ea2154a5a499d8d52006c4ce4ce78a8214fc89a86a919ce3fb4165950703da4e0a673c6a90036462418e832d14612d9625c86ad26c22d9212dc01b2ed61bd4957806300ea096c35481ed059655ec4ce425b89722d92104c53f0ae202fc25c854100461afc10484e909ce0f8c6e742098a7e15c405f84b90036008c8d286bf04121bc41b4834d0696096c3548be12c4e339a5f0c23904560b1c34293812c722f82673c6a91347006c8bb425ba34a0d2c1a686bf0d5a0ba41578281011620641158d6a8413150429f91a50d7e5dac37a806300ea180c2fe820903da029423980c10245082637a86030a8214fcbb5807500c6469435681eb0412029423980c0817f150435f825b30b24e4412d80bf0036008c673805900d615042b8817106d2268c47680cd113a13a4273845e93471aa400d91a51346139c41a809f1aef4bf48c449a38d5201ac00d889d013e268c90b8d5188a226724d1c09b013e016400d96193076) (ReplayFast.packedGroup 6 0x8c045812901be540c0f085a1264e03fc99784df010214fc2d1936b2f9e04f22d1c3e32c3e48a437a81672e8916860f080230116540c09485a11c26150c205845e8b431afc00d802301160784a8184e909be0cbc10486890dea0c1ca0f42a7a45204fa0f0c0230116037c09486bf03c2020407f94292bde300c99985a102850786045802302524c9c011808b01be006c35f84df03c2063c34482a70c9e1bd41839430854f008c0f08165238d078615386bf0036008c04585a312ba18cc31586f101be07842c287008b47540c36b86db0bea27620f0c08b004618ac2d1895d0a7e176c0f686f10d520a9ca8180df02521afc31989db03c21c024edc0230c560a9c435495d804618ac0b3808b09be1afc6bb8e8e904f4444880865f2f6a449a315c5a30d520a9c29f808b09be13a401195030252537400d86bf21e61bd42f985fd0c9e1a24315919b0962209a315c5d90b4a0ae490145a3854e14fc04584df09d2008ca81812900361afc35694e10b4618ac4ed82b318062f04ae2919312ba4db49828b4716022b3a4aec95d16b1276e0459401004518ae15f93fa854f022c09480230036276c3548b530de218ac60c85f50c0e616451382a730c6091260cc01b0046022c5a9816709be1afc6bb868897c309340fe91008c571bc4011808b01be1afc2c1862b0e012d4e4ed86a90a7e1afc87986f50be6180cb598fa92336513a4edc6bf0d5a53844ed94850ca5276e76f84df02521a2415982ec85370a6c4ed4945a442183a164cc0b059111de4b6815312c50c662ac96fe8543375cb0241459d1e586a045c02300361afc045840b054250e49b5844b2f9e193c37a81450256150c4798318828b008c150801b0116102c9b597cf0c9e1bd4a1c844d160e112c35f814508ee169418c858511e641c42ed447780361ab20a2c40b26d6193c37a97cf019e50e4226959f0d5a07b40a24319a87211349b483092c99051691c8081203e456ca4d81448543006c04582a1200e60dc32797cf298a008c09f86f505fe400466842a188ee008c09f831904f6006c01182a108ee5d3c35486bf060e0bfcb2384db28661a22241d239202111de15086a90632022c205802300361afc2b88167096212e46d693590dea3ea4c2c83b31fd6082426d868924065cec3b742a180361ab418c85410046022c205847705421bc42418945249246c42ba84af027e0c244e786bf22b601d40f596470476110c22493f7168e183a4a2d4c500d6251409f495d968e4fda4a2c6ad0a821afc183902b2b9e06b45f08e8e89070a8423b895c85430a8423bc08b00361ab418c89cf00461afc2b8816709621bd48d2847709061dbeb77823a89070c044a244778bfa1dbc22bc68909b6082218cc3190116115c068962688af006c011808b08160c6435484830aea193c23d847708ae09040f6813f21124cc4c3044578116006c011840b06321aa422b84838d7e15c40b384b1097236b49ac90f30dea3ea48d2805930b25974acb8feb1fda068499b8d4102720d2a18cc01b0d5a022c18c80d126c10c6600d80230116102c18c974f090648e4b4f448380361ab435f848304823b7c5a98be189b6591a5a9c6ad29f2459a241c08b0816008c00d831908af48e4ba743198d5a15c40b384b11ae24d6437a86312cba180c972824481170c64045802309061afc20784570a86509c4dad3372589115e18c808b0906008c35f845701024b1480f9859266d115e011808b0632006cba7923908ae020435f92c509b62f842ba9337013e512c60c85cc88af008c35f88f3266e022c96283198116120c354802300361afc2b8816721e61bd4b0c85fd266e0c646b79071200e41f47d4954d0bfa180404084572af6166c0d0803107361a1c915814288af4cec11c86890fd648ca18cc01b0046022c0b386f50bfa1afc18c95ef08ae008c241808b0ae2059c00d90f306321afc37a95ef0bfa4cdcb0c860101021a1c4da84e5203e050c1cd8059174926d637a860121e642a4c1d954c88af4cfc34484db2c3d0c662a0801b0046059c37a85fd0ae243cc24186a90116103c35f85a708ae4cfc34484db1ad626d4162922b063232524dad323047248ccc1d4457a67612d422b837b1e210ef64da93050779268e30185f3048a2d4ca7e408b9346006cba7848300461afc207808b0a86509c99b813f060e4a6c344408b9876268c01186bf1aa6022c6bbc307027d354e61d89a30046006c35f813f05fe354c36d84db17c1354e09f82ff0ab2591a61dc2a11347120c011801b02ce1bd4354840f0a56089c4d1938509ca41c48038281187535466f08d1f82a634aa5d2c139052600c24d1c2270aaa089c24180230d7e006c0b386f50bfa4cdc2f990f3081e136c272868913462e948cd827b246648d4a7e4ba58036008c24181670dea17cc11386bf0bfa136c34489a30ae21aa464a9101110e09bc68f81531bc1268e18086d90ab1221e12683572201209e0699135072b0e545d24483904e401c8388483110e49244d1801b0aea193c356812b0e0e56e424c49dd8b864cda4d1c4830046006c443974f104e48e480085572492008c00d845b08be579c31484070772150c017964f0256486c0d8898d12aa0cd48a84945855e0d22443c9a3104e401c83889450de2120c011801b0aea221c2a986d90d5a17e4095870723ba1262443c281135d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11561f189d90bee182422a45cb9ab2052473c44e9a662072414782c28487037ca00828d02850626a7e82970312090a1d4ce5d0cb639ea045c1e901150c660a88d5b0cb621620d3c1a726f50a9e30986191389022e22881b2804710749ae8d7d08bd006e00d80232232022a104cd5d029239f20a2c2c110c5022e00d80230cb2022c90996190e6e43fc6b887d28117008c00d808b0cb2520c9099619041205141534209a90614fc9b587d28117008c00d86f30bfa022c35f886701161964011801b02520c641049326854f008c00d85ca84131bcc30185f30d7e17f44ec82470dee1b5c1a984e909be082434482a7060e0ea218cc02300361bcc04585fd0d7e0c6232cc0230036022c37887370252169c13d86f30bfa180c2f986bf13b21962255c04d09551bc6045801b00461bcc2fe86bf10ce022c00d8023281e1bdc1b486f1290647c40b946f18046006c379808b281e04a4378877d104e4cbc104482789621bc23bec17326b21e22378c02300361bcc2f986d70dee0da42fe808b02521afc4d7840f0a86417c26f86890de2597472546f1856e268c1a443198252373c41a408b8036008c04586f30bfa5832045c08b0632006c066828100ba41c42a0853f00c5172e88c87d28633006c011911901161bcc2fe83190d7e172c3be89b50de11f4e2cd89728efb112c25846f18036008c88c808b2906484cb0c83190de2251c13784448edf302c1a746f19b4e1b8a2e5c02300361bcc2fe808b06321afc4da84dc8b37369c7df8db0894b0d341a58239058d0e6611c82c70e650c6600d802301164464a4181730de617f437b83690d7e08de040966e844f08dc81f40c5a6a2339c6e440c390f20d2a045c0c30256008c00d86f301164464113951f0edd030e00d80232232022c06186f30be6031436c82cb0d5a484c20781ed0bb6166c3b78df081cf1aa417482bb0726210a061c0e70036008c378827b22321bcc04586f70bfa0314b0682270ede401cc1b80c323b221ac2e540e78036008c378827b22321bcc04585fd2c1a089c3b7840708520c5c909961920e2401cc1b8543038e04ac35685db0b360c6466a8e2f0dee0da413d91190efa039c3e984a52dde0e646f28c2702a6073468247d3a4265bbc5498a0115ba2194531477d84f65bbc3a946f18036008c88c86f301160314113876f080e180c2f9921325721bc2380ccf102a636da378c245057606940d485db0d590c667ac883c844f022c2aa822681d3185484d980c818b006c0119119018a0c6404586f30ede101c95c40e782c6471a062c02300361c04bd480230036039c06286f702c62272073c7010632008c00d86f30c0617cc0628247011644643b780e901ce1bcc2fe86bf02e61974b0d911d0de11c06011801b0de6180c2f980c5048e1bdc1b480e9926e08ea062c01b00464464379808b06321dbc07490070dee446406286f30be60304014961b0e0211cc1a340c58d7e0bec1b480c5005200944bf961a8edf18042f9814508b103a600d80230de60c642f986f701d2110c36b873309b91c062cd9184828b401cc1b40e98046006c04580e70e02172a073c6bf024a047401680e901ce0512380c6f30bfa1bdc35f82ff08ae1974378961a8b97008c0b984070116006c37986030be6484c2a180b5284a166c3a98245126d168e2039215227a597a1dec15702aa33a218cc5a306310ea625883bc8633008c00d86f70632022c37985fd0c0617cc90986bf0b96103c99b83a90db20bfc1a3824503da176c0d082970de34cdc74795f72cdd0ea61d4802300361bcc2f986d706321bdc319c7332c8d18ae1fa83ef1f59172e18c802300361bcc30185f30dee172c36c86ad05fe04ac9ab83468b97022c2ae82268b47022c2d0d071200e0a022adccf50292051c66c44c7a72205ca1d4c08b0ab50c6600d808b20e2401c140893e84a744e4970408b8046006c37986010c0617cc90991192c321afc2a0853f0116094c18c84c70b420a4414683a9028653ec2d184e527fe091c3b745a38632591a1d4c4c70d0e180430185f30752139422c839b306e1e242d143a98c02180c2f9845d113e21841d485a380b2313460545a18036008c379808b0d7e094c2fe86f70b42115e18384568b430c6444e44c780d6131a18cc6bf0046006c379808b04a614fc88c921306320abc15a86ad1fd6176cc1d84c7a6b22d9222bc6bf22390c66011801b0dee1afc379808b04a60bec8d2834a84a717f499f84568117008c00d86f30bfa1bdc2d0808b2dfe136c914836a8117008c00d86f30be6022c36c83188117022c011801b0dee058c1b485a10de617f435f9337025e44642f98353242614ac0a180271f5e5bfc26d84e50ab21a24b9d85a52b620a1415786ad0b7e09ec25885a31b563ba426382531e55168e126910115b609bc30988268b43008c00d808b0b421bcc2fe86bf266e1bdcb7f84db0d120c1c8e545a18116008c00d86f706d21bcc2fe86bf1a125bfa045c01b0046446425886f30bfa17cc37b835324261afc11384db09ca1a24142808b2452156436c95b121ea0c5c15785a50d5a16fc2e58adb0c261df20f0c5a50bb5022e04586bf0046006c37985fd044e136c34485f30dee15643e986d88117008c00d86f706d21afc37985fd044e136c34488ab0a824e4488c85f30ab21b640b98d8b29ea03248bb40238036) (q (ReplayFast.packedGroup 6 0x12ec25880cb0b8a02c409f82ff0d46118406c85110a1e33420c0c22916aa14e40588c7b266e4b0c29c8c7b04521a8c0c0834b0e660364288850d0693143c4468ce6830308a4058813f06863402058c0b103020af429c8b0a830302c46a989391a9a02c4095818108f2032c24294c50f1246e417481eb06a20d2c1a4820117a5354e35380b0927324e40588d4d8d4e1aa44d74939816204ac20586a71272033c583943908764dac48d88b50ada52fc17d960901024cec8cc822b031633c461dc1792bfe039401842fb8ada268c0b985110a2e34c417d493981621f4e35396fe8edf4694a8543a9a99208aca6340b181625c221a4d4c9198232fc14e40b181621f4c29c853d0d460d24a4c8101004a038c37e86bf0ade5bac71a933d0a510d2649c83a92a1624e41d4807f009a0d246a987d31bae35a435f9483083a4ad4bee93eb0c9e143c6a6876f205d0ea61a48d530fa624e405889a318a605cc28b93c50dfa1a8c37683691ad60ea461d8f671b7535ae0278dd71a9a0d321a4c93908164daca1c843b1aa61f4c058853d1ad21afc9f5864f2dd235ac026847f00fe51840b484270a520d24343948d141135ae32796eb0a2e127a6b4c7d30df9354e3e989ad8ade1bf23e9c539127226b46a98d670fa6375c6884d53935a02c460cc6a31c6126b629c8939160e102ca1c843b26d622d42b686d10d7a02c44d6804f0a22145c08b86fb05f6268c03f8935006248f4a6342fb82d20bec24f85fd0d1126b649c80cf13ba102c9b5856d016226b40b949dd82524b4c1a28a86935b102c9b58485009a50e421d86bd084e532249cc53913ba24e466089ac927327743518d53127251cc60c4d538d7a27746a991b511b1359e35e88d89aa71af449c89dd19c71a8c71a493993ba02c467194c509620164065856d02e6037428b893913b234c62ff8609093d0bee17d979699c714e44ee8ce318f6306609492d30202038c60c4d0982524b4c08082c1005a4cac19788d91a0b17dc304845c99c714e435e88d918f761541974c538ada125c28b8172980317643564bbf83da062a5d8d61b282a132c29449dd816208a24dac68905f60db24d1c1710a2a05da477c2ff094923a6360813906060c0464b88619ad21a221f7cd5d1c4e36bc1f78e4e816302c4b8442d19e2238e41688ef888af057c178c4b5177e3c42058c539016106060659836816302c4043816302ca0604b7486f9290603042f986010196218435186fb11dd060605886fd0d461b4429d815d02ca060417843938d7a0d0c22b42f182c60bc20c0c6bd010e013406598370976325423f8c010a52553c1c98a090302531a15ac497016644fa058c0b10a7233aa058c539016102ce30285fd093502c615a93c505fe02c4059933b010257bc252845793ba050a059c6a301660c621ccd32d176102c605982b5278a0bfc6eb93372cf202cc15a93c505fe02c215ac0b322520ad41cac56d092d0ad605986a3056a013c072851103ea050c0408318856b1a8c05981790a1a0ad4a3980d8856b02cc29d86a302f20ad42b7831918f602040358143005607041ca42b58a1a375c06c82b526764f1482c42b59ace5134b3740b38a7202ca06cc6c124ed02ce06c82ff016615b420582b500ba01ac25d841d07320f54287847d08ae1afc37d873310d606946298685058d115e17f86fd0d7a1b4464a8bc72a9e5b9a1ccc40b00d612ecc12836c856b02cc35180d905fe0d4c2b6840b094204bc18b82b528720e64287847d2a42115c35f86fb0e6621ac91a941d0d120a14474445785fe1bf435e86d12dce170c9f68346873302cc2b680d905fe057c29484cd19e2193cb558142856b14f420584af28d60db206cc2b5016615b420595ff02f244a408a85110d464a2406c9439073207d636081f4873305e407281432d5617fc2fe868913465bba15ac0b32d6e057c27b82b50df6115c0a8933b0732553222bc461019e349c71b8d8d1bd60fbea898ff5101d0ad605996b70dfa1b4435e815f05fe15b415a847d18865b9a15ac5290d0605440678c4c83eb0c0464b868881b30394257841d00ea127c2ff85fd0d120c0484581f5056a53f2059c0b302ce102c9b5815106fa351a059c6a308164dac22b91291a8e457c0a88d5b043a26d40ee804504ae0fbc23780b30e36036498d8ce288af1a8c205936b02be115c6738cf5870a054222bc2ff0cba1a8c20593590a1e0f7c3a18cf1205e115c759966099e30bfc1b641239f72048c78d4ce79c7e36446fb8f5d1eaa57047ad4c3b9b1a3c9478f846b18753366b28935d0bee36a266ad3232dfd334662a8d5b02a2351c0ee89b5043a0fbc12b80b326361c7469a920d19c53256b0485c3189931ee9918dd70dfa313635e9337010255341a1814298773bcc6c68deb1e4a3cc402292f3006a51da613cf2b08d23c8a60cc2c113b248a42fb860b30d9300e14e901e96cb1074aa34b599f8e3f4479a4b538d021a144ec4adb939a09ac51140bfa3c6101c05f96da959f3e947b083791e69289e82289cc93b73f0c6ac84311f6926d66988e1492ff3a1c77a837d1e99257658892f9166924fe84a909918f521e62c385850c0a17f4bed483d959a2b042b18abe87530ea473a4827a81e05ca3e9c6bd0b8627623becf91029639e2378c6f10efa052c6e1477d82aa1bc670181471cd9196673c81471c45) (ReplayFast.packedGroup 6 0x12d208cc17502e653241a19483016f52fc1b6400f801e14e410f400f800e1aa43518539081e02c405b81192876112423b82fb0bb6047c6bb890304f255d42d79353001e48e409f929505410bee0588539000e11dc08c840f28761aa435181ed023e09e42399239054324dc6a8411f8162046400386a30a7211dc207943b023d0466003853d081e0a8417d853d0a7202c408c80b7000e103c15085db016214e423b86a90d4614f41e3844128c211e435e84830a2646342bc96a10c96111421389368907484c90c97111dc111e63e480b08793120c8d643c7800e02c429c8477078d0a861e482a1016104662ab86bd02310f261e48479010209e223cc0b10a72001c23b86a90d4611e2241c1471c5a399c6b98e611ca911e62ab8445126e56c44aa86e501ea25f21e4c0b10a72001c23b86a90baa02dc351840f079245dc6bb8279176200a4047938508b2126c36a83df001d0f26058853908ee0f24043827888ef359c2ab43c9800e0f1e35486a322ed0bee13c808105f502de00380b70bb2103c29e86290162113c2d2823930f2026c13c80070d4614e405885570d7a23644d040b7816202dc150c5391272155a05bc0070162103c2e880b705421aa435191771aee09e401483df001e120c37b9711159d0a86433931910a61afc01682a085f709e4043945684f3240cb0240b7800e176429e840f016e12bc4208074816f001c35185d90d5214e405880b70aae1af446c9176816f14f42078d771206324499b80d3016e04f210fc5550161048e369855c801f45cc2ab400d901e0034397400983b2077c75f90631d09001e29d80b1024650ec00485171a9a2d4427b800f298a12c4065846104f2087c0038d2b1e463c6c17d8d8e843f35847e08fb905f636ca003ccdf0c560774003821e85f703e403c8721015d001e5cc870f000e1bfc38e8795015e03e46d242798a2e145469894bf0a2214e48588c091d1e1ab4157847905f603642d1400f8a7602c4091943b1a9a2d4400481bb16a2003c2218b5119be10a428b84f70c56077410f804b0dfe1c2c3ca873f04f2352c0a98e1084f30e2c9aa83c8843f385c0a98d4e8247353400485150a2e02c45a8853d0a7214ec27b8555294e258c01a8b59085211dc2278123043e3cac6138f371e460f1cb38421f88522d6410f8fc91f8211a4908421f8852529c0ee865b1f76012c5bf84612906166a004c2790162353485e853b28762d4438080090377347c6f740098892110c2ce853b16a213dca1d8009001f35840a98e2a8013011ca1d844319be10a40ee87ad19d238441fa870d0e161bfc3a287170e7e1ca40868009001e004404b821f074a082c1358dd30b82414c0dd8dda8f5b011c40781530e5e54fc6a5470196a21c0213cc0b11a9a2d444b18035133a011c27b880f0e5e1ca43d6896d1e563cdc1fc86ff04f2074c0ef8e931d963be415d823928151eb66a6899d09ee02c45a88963101e1cbc01a853908ee267402387ad1f92155422784530b3a3ee4a9e81db03aa3d8c75e82bb04724fea3d6c1dd0cb61eb486d8fbb07ea048c227952096a32d44a10496d9a9a02c44b68d752a0611da6bbc50d18f535d60a48e809ad7036c0864d69a252125a6a9c6811c1535360588d098da61f22680c26f10c9339e75d829f1c51338e07292c4817f469405f845e99a3196c65447598c721d62274d24709d12e9609b8ba483c7078c1404ca58d725b3a651c1f126153066047814297df18646ba442d8c2e10b22b3c5650acd2e4619692ba8b9b173405948b583b63a423f4c1eb1ddd069e2ec81a68847108c45a47d38c7a5992030c40b00c11c961ad87e883031b045f7410395c6128c56640b182061aa435380b1030214e439240b182061a9c6608cbf02061a9c3e986a9160e02c427b89d908f2389c7998fcf1c9e3edc01a81dd07ea203c39480470dfd1f4e08186a7197e040c353853919821f4c15e8ca48fa71f4c081418182061a9c35489af02061a9c8dc86d70bf217cc8da86bd0d5214ec25d806b1086143428793948207040c65f8181020633044ec41038a72060408193c519c50a862bc8b9682070a842588539016214ec0c0853d0d4650e425d806b0196040c37e86bf09ee33ac2309499269e2f5c5f993071721040e67586bd11b21b4408185890b86564c49d987117a705245b542a1830214f429c82a1019e27740808b530dfa038c47c902e8543060429c86a30a7634220c0d70917a6060405886a3278a306404082a1290e4cecae7947314121a2264ac08107250a8629c82a09833060460c4bd397a65c2263dc0d9027d300e24b82b50936014c6114bd38d46060418c495786b60d5c4ab444d88be0d341a595e724c2107cb0d434997160084afa4181ae1214ec0588181019e4dac1a48c952472547437e443b98b22ee46518c0c869323e429d8181287211349b5843b019e0d2437e86bf0c9e0b3a1a4cbd301620d0437d834897a714ec0c0936b287210ec22680cf16aa0b3c5e9864f0df92f4e05886fb13ae5bbc1a1834986e20ce473842cfa9be300a0c0c5390d4614ec058818104520d242fa85830d0a61541638bc700d60b3c9f64349845206040588c7b045202c4481933703021a8c37e8bd319a204fc09e922905fe021c1a44cd1aa0204fa63dc341027d2f4e35f847892731af423cc53d0231060629d82290302))) (q (ReplayFast.packedGroup 6 0x143463d86d30a7a09ec1a283430a2a2764354823306d605341bd855a8b4714e42ec80b70d7a02c400385a3046a08cc1a1822d0ce223641b6862a8ce302fc22d845f0d460e44203932a8bb314e400385a3045a02dc1a18233032615e42aa86d30daa1af4058853b0a7a12ac2ec89a32dce19749c2949d2656174432845d98b46510405b41938a72064c05b80070bb21beca6686d68bb302dc35e853d1b9e064c00380b1062e113449396ff0d46168c1a283430bb218ae6a3885902060d6412645d986a6356c42c915f0cae5cfc1268103116644045f0881b114a4c543bc867108ca1c1456c97891571168e13d8006889b02c400380b723721a8c29d862d2a3209ec9bd823305f5064e00380b70da6113405b86d3000e14f40c98515a39e1ab20c9c1930aa9144e1ec86508327001c05b86d303261136ad8827a878f43545494193800e14ec05b86d3078e484c0c980b10de64e14832853d095609ec1a183170b364d321e3c6a9078e02dc35e80070a7a14ec36984ab089a373ca8c97111ec2339c4aa444d82f2268caff851103ea447a1e3c0b70da6001c29e853b09561af41e3853d016e1b4c35e8dcf24725c441f7d1311cfd0f1e1e3851113690f1e678817285f718ac22d40b78a720fbc1e382fb2a3a1bf400380b72b06155c9c6820887df0f1c17d951d0dfa001c05884f70b46143428a8513089a482c2ab823311b20fba2d1c3c705f6547437e80070162125c287844d046617642ab8cd885f702dc1e380b1000e168c37e86ed05f61bf437786e3092e143c23c45a3816e0f1ca5f837285f7533481940b7878e02c4003856d016e35a4a5885a2847b10746df40b78a72001c05b948903de0f1c13d9519009a168c37e86bf27d60bec46c823c8b47032402685a2816f0f1c2b680b118a61ccc17f80b70dc71bf437686bf1805184630496e6890b139c71443c78a720f1a23ccb552aa60d2a23bc5b9172d11361a8922906990f1e003844d08f21bf435186bf0a7a373c23b855f0a1a144c375905918f65b7c1428557062e0f1c1148611300511de003844d062e11dc23c86fd0d7e14f46e78557000e113405885df090a1be22efc19326b9121691c8193045111e62ab8007089a02c423c857903261afc46c85df0dea4d7424245df8aae48e411444798aae001c22684790d7e064c46c96fe88ef099c23b863b0c7a251a23bc71308ed11e637e8478878f177c1e3898c8bbf25c44bc896f12b2177c4bb444d889a1574003892725521b8c37e86bf1b9e1c0406480c1010e08a2380c00725521b8c37e86bf1b9e1134a8c827b0ade1a9c2ae892701621c044d197ad0a2203646a3888710b11c0637e86bf046a157449386ed06d20d2c16382912eb208a2371c007089a157449396ff19822362226c0b1000e1b8c37e86a304f608cc2ab935d2dea1132372c86515cd1b8e00380b10aae4aa40c9944d1b9e088a315c41f2ced17662ae8d5d2dfe04a4c1345a38a7614f403144b58ada35a2242c55d0d7e2364389885887df36bc7de8fc508d60fba241ce2902a6357a23cd7111f990f2630085f308b64e142728556878f260c465897c8543185484e8bea8447155cb7f40b1800e102c9b68d71083a02c435e8223090a2fb413d4223800e102c6b8936d083a088c058862d07921af406882a1078e14342408c7b13b22fb416795fd00ba01843698228878f001c2058d7126da107411180b10c5a4aa406883c717c623b40f4908f00c21b4c29c8bb1032611721e3c05d05010a862b681788163001c2058d7109420c5c058951d078e099c150898c80c314f403043c7800e102c6b880b12a3a1bf4111856d02f24aa41e340b1800e102c9b68d71083a02c437e82fb04f502c6003840b1ae203440f190c10942099c23c94bf062e02c223cc539000e102c6b8856d04464db420e84790aae05cc242827b19822fb223cc007081635c417f80b6816302c423bc98d084f185484d8bea878f0344205804d00c5088e003840b26da35c428885150a2e0f1c35e8689271e234c28886bd0d1210741e4862d04f6088c1a28343298e44744d143c984f60d0c17d836c878f001c092804f17c603442058c051ae20f1ca8e9850878f001c205936d1ae2107413d82fb06e6001c2058d7126da107428a851704f60bec28881691a6226d217dc6bf297e1bb45f642a18c2a1b2c40987b10cc618e44c740b18c7218dc4c8400781623424003425797821ab2003c0b1000e095c5e4840b16a250eca114257800e103ca1a42519b3a094412b8d8284f30a4c1478346829b38346a4814d1ce5087e45d8dee823317dc3048458801f15bc9094007816214e408c8511043e09e4003821f001e0464058840f287652ac35486a3054205a425a84448543145c05894ab0a2a125c222859b04de280210fc0070d521a8c0078119078e057c25a80b10232001c35194ab0375047e06594c4823314e40588119023e087c286827981b209e210fc0b1023e04640078539043e05e417f82798102155c35e966e843f02c408f8119000e1aa4a81800f0d4614f4207804d28c2058c06381cb03da079c4748c4d06960a6425a8e391bde3be416880d705cd047e00386a901620464a8186a303761b941c281531a6d0466003840f01620f1ca1d853908ee003c35486a30aae046435e851320b21b8c222811f0792079c8f6411f82de) (q (ReplayFast.packedGroup 6 0x20e2439c4c3082e429230ec1571ab910de0aa8e2687430e844c94433819e4c8a1d0c96106c6259a195cbbf270506466998cef05a6345a011c0230bea1b74c144023804623e443993450dba18b40c8955d16522cfc57e8b35159a273413983a10656415c09796350c3a1f1c3d0843708650cae4e68b3514a20cac465419191f21b7431685fb268a557449c819120ae486c017802b099e48a20c8c903259a18e413986f1025e57bc0c849478d321a6c5394903964a2b245988af930364a7c93e487380464f749a28873167e27341398745066259b2439c02311f24f749a286bd10e6415c5ce84ef238a01a4054883490e7008c9ee934511f22464af7887304e6278a0c8c19112061d047d549038ac6240a0c8cb21148a2b040c8912312a121ce9ee93452bde2464564981b131602544398d58923327244e089bf219e26c2481c4c32f1a450c3a3881d2172153c2f78415158a28ec195918291f324649a286dd0c5a23e45578b29167e2bf456689cd063610d247cc939123a240c09788f8923b2a8454f8a8f10122aac48e8a96927327244e089bf1372289c4d8891d8c721a6485a4919a7ba4d1448e88f9155e2cfc4e68745063a256247cc8f912320cc449c894715562566139966c928f0cc409a8dcd164924e60498834923b04bcaf78919155e1d1418e8d3e923323e44818aa1153e2a3c8678aaa92070d6491690ef104a240c216883d24a9240e58a9747164923e64d489c1137e0d6418e814091d3598c54048738dba17ec9ee955d0ae623a482b8ff7173a0c4c0b784ed09de0a545b880ff1efe21ca474c139026e1b749ee857302ce0594aad94070062248487c84ef10e63dfc82148d3a0ae059caad48cb83223c048ce8ea2917760ec9ad410382062cfa073c2eb01cd221e0ff80308f53067c92d4023910e1bf40118f9507065bea011c6fd1f2a008c3d48577111a0e0c1c08f331ebe22ce95491ce8f533e547e690b7107a0e0c1c08f331ebe4aa439b81ef239e4db48d7907d0f46125c5b8930480473f2c21480231f9a15dc2b98461217e12042468fc51f7a0fdc25383750f5205843dd8ead1c9d008e31882011f2a1b0485b8383070241247998f5f0e6e4aa40f791af26c641f42578022911b58fc0b3963c910f5cac37e8f9490372204542480997362aba3ffd4c9014e5664042849a8fbb457caa686588f5b04649c296e68ecf02746a047639a32054c6ec4745959a02544e647218e4237140a48ce48e43054c0a38cfe8e2f298c2b28a788e1b18a4afa470195560d6459f45d9911a31acb5b40bf8e1a176405f91b50d4e1a8c29d85392a9e001c47c984d0e011c3605f853b0a72553c2ec86d30b86160c2c48007166250d435687e9168d1c0602180390b0632ec71e83f5309224742e7462b808600e45eb804701b646f22ecc0bf0c0e1a142c18585000e0c5c2ec8907167a2cdc598862b04aa2f3c4c58353192e0c52371c69b06ba0a1c3ff46c9809a014c24b4671898246522f5ca0d15fe575453640bf8bd602fc003862b0df6168c4c5462b800e14e457c8b250d72130459e898b0d1a0c5c2b78369219a287c3ad863515022cdc1ad869f036e1b242c08767102629343ab833f24be27222f5c0bf0a72001c5558af90bb21becbef8adf164a262c18b96fd143e0d4c0fe85df826a368a2ecc0070a722be45558317167a1a34364880b200a5c022d3c5571f99168e1b496fc8ad72a8c50b914714f5156e36590470d9114563478a3e89571a6c657444d86ba432c8618a1c86e305e417f817286431adc34b91e121c9064e5568a212a922a0a0a6c3572f3d039e1748074817f14e4003852b01ce1bf419080e70d4614e4003831715562be459f8b2506b2130409a9681103a430c59b9289017e386a073c0e7000e262a073c14d032614e4003852b01ce0c861a08af9164a293454084c10d2a03d41b840e78a72001c57c80070a721af419095b10a7a14ec18b8aab120e2c944e48a8106b204d426096812b7a07ec14580411b462f6c3ee877915922b7c2af87050a9a17ac61686911662039c3568dd5180216fc59b8075101212bc1df95ea81cf1aa40739270864314e4003831715562be4592832114990dc63b18b908327001c29c819315f1095e3e187ec8327001c0a68b3d15021a3434d92cb143d05360038b3e817f2cfc2b28ade816f5f8c54040b18ada12c2030c18d0b3d001e0588007016e02c42c180070b0a14ec8cd853900c2010c1ce984d017e249c2ae8cbb19522dacc248431158902fe021839d0c0a17d4be64061800e102c6b880612fbe001c068840b01621a0c6b880610ad65c6c6028043073a613434285f50a7214f42ab8bc704662a1c163835080c3001c058984d00c202de2e1827a80c3042c021839d0dfa2d1c08585830b0a095c030805316022462058c539017e02dcbef800706e2249c05b86bd0a7a373c0a6827b0686113429e8007016202dc35e80bf029a373c1b8892704f60d0c0c980bb072608a20c9c193089b04fc1144371889a053605b86d30a7614f400386bd04f60d0c2d38dcf095604fc1b88339029912ae00380b70a7a02c429d86d3095602fc13d834303270db425a40bf8a72001c05f8927016e064c2d186bd11b214542b7850d18f608a205fc007016e168c28a86bd016218b42ef98030df602fa28ac007016e064c2d186bd0ade) (ReplayFast.packedGroup 6 0x209c2e19345266e1dba18cc20f023e33ac80383190ffe469c41389af03751ffe675855519a90c664b68ceb20e2401c35386a3063218b43ff86dd104e32bc0a8482781020e4caa647ffa16e107431686bd0da6528499b876f047620e4604476f8d7a0204aa6844f0286477c857923b035e3384a0d431999d6155499194c5063117de8af86d30b4f31ac702420f8dfa047c2d3811f19d61bf42ab843730663ccc18b82ff19b1047e43e85f7041e047c3ff86590b961dbc41347ff8bee469410786bd0a82139c390950b02e63b84bb384c7004a170c053411f8bee21f48d2820f216e20f448f8e1309ce1b5c2f9862f18121ffc47d940f023e05ca48fc20f0bee25b443e91a50d7a247c29f8541216e2d4c263491f8ede32bc3a9487d8d4e17dc35e820f0a8221f43f28551123d1f963be87e50cb121f610785f70d7a42dc43e93dd0aa210745e78e13177e276422a85c3299230025e7c96d195e275a43ec20f0bee42dc35386bd0a7e150448f887d09be2d4c8e289d925aa503c6f14b538c0a17f443c88e7272921f6479887d0451247e35e84e70da62274a50887daa16131a3f2ccb913b117de37e820f090a17dc6298335223517de10784850b361bf42fb84dd041232fc70984df0fca1aa45a989d918c20e1462447e592da1bf48d8895d0fca0d4460482c111251f968d8895d047232bc44945f7841e12144b686fd09ce32bc22244858dfa39fc7e681470909166e37e8c0e8b2301342cd44339de20dc2107c20f086646942c886db251a540c3f24591841e10cc8d285912bde21f41a094010bee136c5e7487da34a1af41a387e52a06137c15b91b50d111f96af78483181206ea2c8c20f086618bc36b84db252a56c42e186bd223d10ce10784332e6216447838c091f2d1646219820f0a820d342fb84db09be1644b7f4433841e10cc43e891f086e500460790230fca218a607d0d1185a26be657896c923f080429f85412a0615642288631216e577c12388632afa027c0f582ed0d92039a43ec433041e0bfc2fb84db306517de17f95ff03e910ce10784330bee10dc06f81430102187630e8f94886f10dc7ca45f78866083ca81845110120c7466c8f0688a33e5c0aa8e288867083c29f834b0866037c26f82c1056e050c046808108e6091486885f30bee42dcae2883e88670d2c107853f08a25bfc04084332676050c252801f0d52039c04f89ae88a30d2c107853f0a821144241865d0ab242dc11e84af20e6017417481a5186e0b1a421c6ad05d2210a228c34b0a7e02042ac933b0286027c252801f01cd083e2a086a70d461bf4228813906de21f49ee95ef041e540ca0084df0dba17d4914420f8dfa1af435186a72c8e48ec11d86cf09b613942ce9523041d21f637e86d3068250045e78591a99254341b8436f8d7a42bc2e1862f06860804bdf933324764f7412384db09ca028c81f836e88a31bf43538c910b224f74af784512a062544604838288a31bf49ee95ef0cba1af435186a70a7e591c36784db09ca167443e82c505961144075905300d6050caa284bb010e125c85b838290fb51fc88f45918a7e1a8c64886fd0d7a1b4c1a38c0f01be137c16082b713b221f4ae285fd008609548a6891f107e164465d4c0f8d7a23cc99b9679179f0544604915e841f3024b77820e8b2342dc5e78591181d324637e86bd0b864cdc64883170da6276464a815122be33665ac8caf84de258a648c62f0b861af40a1975901025972635c15702aa3392629c8191c1231362738f9489e742549fe869914e5064e0c98b40886710cc2258b0729c613ca5f0c6cb10163f5480282f3155e2aac9fe8a5c96b32c5459f896d17c11a5e2c08801210a1a5c58c420f841e2722322d0b716b22c5459f8aab15be2c9434c86452cf926be8688559135e25b2616c5591e65309e18e8aaa91f31a2499f84db08b921de862880912c625740fe88f90d1621da604c96d12c609ac5134c018bfa239c24f4bed85a23c441af8a8497c70854a0d829a97c32aac5edcb251ffa287a4a9caad155e254c5504611955604d45924401892e100443c865d2a8a5f642da849b0bf218422cdc0530b36236a5e7cb3516222c84553976d136508461088efa8c3f187c59d4bc988d62b7a5e0d0c51ee12efe1978e131a0a27625d8c68b164122d6478890f11d6241c48b87c31019002645a80091d36075477b4b9b8c2a4b3a5cbcb29026a2aba4a9ca7520e9114e22989530151114e22982ce95a31cf456880a496ff2cdc34e83c30a0d0e0e1c18f41070a3c0a4abc68330de010a004c1dd0011250e021839d277925064ab894306aa25025a8cba106290906b4f8ed104812c0601a803319b52b9e342868320152676039806f13392b3e0f581aa93c701c4abf49cf85c238ea458ccdb1162341a4dad5fd139e26c60f886b0865f010c1ce832e934333dc75742119eca3a741088d38933b246caa2438387060e0477a49918dba1bf24bcc61524d91f8e3f18f0706ee3c42419cd1b070620ca4b8c9711cb20e0472b497187065b324b7c96f1ed20dec79e496f86ee0e047a44349876618a41a4496db0362cfa4b1d1b3144525665758afd0ac62bb249cc6992625240e4d890f113910be65938b17155a2a0c09a82f891f32ab45a08b3d150618e480148cb954e286caa48a7c8003558400086ff0e3a000c9784839acba)))) (q (q (ReplayFast.packedGroup 6 0x4bc031855f07de0c742418a9f161e0cb452184b711a5120e0978639063a120c18b93dd065a0cc448c888d2eba2912241c6392eba2a821f7c45300c6059c2af84830b422a7c1f784490b9512de2a88abf082a29cc2a584b72029172e0b3827b0b9628421f7ca1104de0d7c1f796d91e2116860978fff1421120e031855f08a6120c31c812f0b425d7422485dd154117c6aed8a788bbb059c13d8a150b9722341a1835f28023ec22d0c639025e5d740b38a1504de0d7c1f78f111df615445a244838d3218e409786e11ffe20743b980e088a7018c0978453162a2cfc59e8b25100e1c14241832906760cf42cdcaab149a22344e444839046205459e8b3f162a1a64031855f0dc21774365445380c604bc2af848308a62c645578b411652185426185490e0a20548f38a51111a273419e8bea88a7018c2298485ae4e5cc4446972a88a7018c2af812f08a612122c8d1531641131e1d98b8a8907120c58c8b4116520ca426185490e0a20545f544858c721212241c639090612165878b170c2a1f02241c6392eba114c1948b2688a71a6431c975d0dc22e6c59343ef84de0d7c78643c994465c1c1378f0c81c35a2c4f6406380c6006c58a845307920384803907105022c942ab82f515560da437b86a70bb1038600d8b150d7e150459282f515560da486680e102e90bd62298b3d066a287c1ab81fd026a0bd41f7901708a3158456f43c980c6006c58a8453167a0cd450f812f0792401c8388ceb15f20a04592855707de2b7c2b0901722be21f43ee8f912ee25a448cc8a4d20462aaa1e4c12f08a62cf419a8a1f08a22c9413d84c307920fbc5648adf0ac25edc80b87052d222054555915306d22cc49db86f688a7287c37d97d10dee484c56f8369166e2a041bf8aaa88a304bc50f8335164a0fbc56f8561202e5a4455583690dee1a9c4bf43ef943e4fac6c08aaa87930cd4b1787cb0e0a43bc40a96912b66454c5558a4d0f462cc208fc5550452249c378406380c6401c1e4811e865f2c9455587010281022e5dd815316d9018e031811f07de022c197845127ba09ec200c6bd0b8608cc20044518a7e2d4c13d86bd268a249c200c9d904510cbe045854100c6047c2a884e509ce100444e872104f60cbc4b64401819a120a197c83d0da6249c9a884008117018c08f844901160cbc8af9401296e09ea197c08b023e018c22484508117047c031844907de14fc2a086bd12da022c22991a527ba18b42cd841d065e1a8c18b80d111f246c44ec94ef050a0c044ae8d5b29ce20242e0861f162624e44b144538116018c08f8453268a09ea229c11f011625b4031827b107a04bc29f97bf068a08b4200865d01864e8c1db408b87de018c08f808b19ae047c0318551107a13944b6812f04f6100618b8617068608b4404896324665c1cb4881fd0c7a2574877857f104a17c458791a91651022e2a8883d09ca136ca8184490a7e150435e86a70d461b4c36791df0fce1004513808b0662025416588b1042910064b6895d0b822d4c344936d025e258c20094ef29ce187c591975f1625100603580c908020804146941b2c510fbe29f854100c61af408f90b708a60fbc06687e509071af42a880a92a16170c2634453a16e35c4097844908a6457c997845f13b62afc5608acd10e62ae2229d0b708a3540c2fb845288935f0c06693dd264510ce0948a8687df172c2738720848711644a1811901b24cdc60c4063823e168408f86fd04860dd42a0853f090a25b485b83ef2236112419a8c5308660824050801d00c510ce1338433084e12842cd44498c72245c03144338a7e150422586c900c50dd62ac8209124e0dd21f7c0d1019a08242cd85588487047c12185a0879341c41404243823e0fbc37e85410a7e090c1e4843304aa453403143ef8dfa114cbe183ef08a110ce08f853f04861bf41e48483083a15042c884332dfe4cbc22e8ea500c510ce08f853f04861bf41e484830b22166c2a09503089210cc3a5972729260a02219c5f90d820c0ca6384328bf304bc839834d034e21da2cdc23d04f5164629f82430a821bf4be180810b2210dca0080df09be48a40a14591ab3e5f0c37e95032afa1b2403a8c0529265c9c8a8821489071bf486894c52646120a1e4c0d1019a114c24183c9117d120e2ac883d2dfe4cbc98242438dfa35c485b859108a65f0cacf8081019a11441218c0505865002229c48307df540c7e6431999f205240a38cdc841f1ff40b941e190f63dc208fc20f023e0c642cd85f92372469c1f7840f0d52150ca13859b234e0fbc2078543024a05cc35e9071200e2364770862d0d7a42dc20e80bb135e1d4c2278453205a19340f043ef8b3618b4838900707de526470992d32a7627740ba92bf2de20d4c32243ef87de25b405a844b135e1d4a2fcd0070aaa196436b86db025217cc2fc89dd0a8643242e5459ba0e2401c2ab859b1f9a137485b8e1302520404a9d802516c90c6635386fd063252843698cb9135e310a3ffc55501522f4cc3943198dfa1af435186a7041e047c83888d90cb20c6437e86d3113a113c3ff8687058a0e0c4ac89af042a0cb497347ff8706477c35e896d135e258c5f192d510120db40cc46598aaa0c664eb89af0cb1083e1078319023e33ac80390710ffe21f48d38827090521f62aa932322bd1ffe35e8ceb0d4e1a8c2fb93232a9a) (q (ReplayFast.packedGroup 6 0x401c70981292a762a1cb784319869206641538063023e157c18c442d8896407c2e694de8633114c18c432fa0e2401c14186bd0aaa02a411482090d4e1ffc46c411fa0e2401c2af82810b22047c37889d7062e10b45ac411f8b221af42b9855f023e10746b78319062e469c44e86a7089e02741969729058a342c4ea8687091a0e6a18cd071200e0a045ac832f04de0c622c8c5c31acd0c6622281418d4e1b4c1b2411f8b861af42aa891d06322d6446c811f13ae0d6413781408693018c2b982a720e2401c0cc855706921bf420e84dd0412384c094953b150e0274b43454b955623a44e4448582524b4c080834101c64b5222ac88d25a64a541a186a306de4df4051907d005242bcb2f952486df08a4369889c86cb23fc0a3897086931bf42ae820909ba028c0949672854f0664031855f0ae60d94153831727ba0c642428353062e018c2af93dd06320c0c3738331103a246485c854a8633309c31c831d153e2a84bad8374854f0d9403185730a8206642af831906de154420e93dd2f7e234c1a4827b06060a9c41086e70dc20d7c34c8a10854f1d343d882a7143e29344e495d916610a9eb7782a70cc6275c2508e1308a90dbe18c836500c615cc0cc855f090a0d4c18180630abe14ac3738821103e20743a687b52172152c48c836f2e5a322c2c8869921a6130c8d089fb14c20b4c8104591957e5b2c508454b86061af4031855f2f7e18bc94a8343111a080427284e70d460c4c9be91df113a0a1414a9487170629d42c88b15164a130c2a545918a12152c2618a11148612dc539454ba3425c7c51d86931589142650a8a4514f212de137904e890b1004295891906060dbc2428abf142218947ef44858d32130c8a18821103e20743ab87b52172434c8d0810913f605c41af80ab21d50dbe587869906dd10061a192d086330d9403181990abe0c642a893dd0d7a2d6424985c3080227644eb842d84de0cbe4fa8a152382284218cc32f00c6157c18c8919085a0d4c92a8821103a1d3485c8773064a0dd2216c1990632246419783650d7a018c2af852b04f65bbc216810902e2542c3a984e70926254218cc36d06310dd654f8a8f23462a820a0c9f5142a0504508431986ca18bc197863900c606642af852b06ea1b5cad884e7063205c40848485161e2a7c83b8a108633542c8628318865f0cbc58a442d8c7212dc55f842d153d12de34c86e1103e20743da877321a6142455086792771124e5ac827b2dde275c62189d886eb066435186a706ca2d641818375296e0d14273889d12be59aa1bac54100c606642e186a70d7a157c29591c506ea2274a858171021212145878abf153e284430b841503fa4f02242c6990dc2207c3da90d3154228544528a4486eb1b4c20085d886cb018c24286fd00c615cc29f85410332157c29588b518a60d943608375096e2c5c59e8b270d3218e48a1881f0f6a434c084849306a62884541826f209e322c52782d3111a40844e544938dfa15cc249817106a2266413d80b91442039c5f644b78abe12dc1a983030dce20743e1870317d62c9225bc493014a0d443038ba12451124e360888d040218c4b6186852722124c0b843758ab232fc4ec84dc86cb066437e8c5300c6157c1a6834b06ea3fb41b28b17164e47045564483903a1f0c381859086cb2d6424186650d321d6454f83651421120e5ac83030c2a41d45d893ee86eb314c1a5855906ea137479982bd0c4d0f26347977e860718e4950424792f21b2a0ccc19919d641c48038063025e157c295824716322cfc57e8b2915e649fc3e287cb0e0a1e4c3af90ef102a206c557830316820f244e6954d050609cc11d83411ff629421e4c88d14a22e445424303a56618548f383c8848f018c0cc8ceb20e2401c0b382470606120caa682831a8e12dc0a84483af7e1bf4b7f843708935f0cc194303848e018c0cc8ceb200e059c181954d165e351a181c65d06061af42e194b7266e133c88f43038dfa43147d1424780c615cc0cc8ceb20e2401c6b781670aae155435e862d048e04dc64b8281089255342419071200e10741408d6f192e059c3f584590902183c181854a8907120c2a5c23b1f6212deb77936489071af493b444999d64a541a190bf0d4e1a8c3b7965c848f04bc2af82470892114e18e8331135111265ac863908922a84bae8a9e88930fbc33986790516152453c42478cba15542ab862d0d7a41c480385c305024cdcb738143099e180c04084730d12091cb9d88aa87df0d645fd86e686df2b044e08a152ffa5cdcb654271942a5c744e0419980c615cc2298199162a2cfc138831d065a0cc42cd4271920e11840b3812f0abe2f6c5558139192e0dbc13886bd27ba15442244271964a5e343cf87471392130c4808905159241bc952975d124617a413896488333114c031857307de2c6459484c303320c741968331155e0f26528888d139906660b3855f03322abc09c836f139a09cc1e481f914450f2659482550d7a04bc2af826707924f74224c62d083a0c04181860f267e1204b0f436f911a18bc10092952f7e0d0c35386a30aa213945d5940706de07a4a92419983322ca2133c26716510f262a882678a925b845664199825e0664133844914465c1c31e81fd2d2242043bb85e1082a1ec43318acd0942154461e419994465c1c1e4819904de1b4c78843ef88a6) (ReplayFast.packedGroup 6 0x382179c947162a29cc58790951fce2202070c303212620743b980e105e604d4bb142f3a6265e0c17942c99402451c531419383260b245a08b3f0c2a2abc1948353150a0a2c5cb8be08593064c1a982f915562a7c4618aad0c72185434c9093104220743d88703269228c45f59779244a0c5c97e868d154e4eac91a81a9152e07fc10183ad1aca0b2217cc19306a60be42298b1508aa2cdc31f89b31649115622980630925114e194819306a62e6c27941938326157c2298aaf16820ca45428b971652405c44044538906115455586392e56114a22ac48314ea064c2af8455167a2cdc194863f20ea2c9222ac4830326115453a855f0c721b8440e870306522faa241c1930abe018c2418aab153e2ab4406881d0e0612149128aa68907018c2418b3d09272a0419497e30d161214598448380c6121422a89470abe18e424186e0890b1744a1544838652120a22aca8306c60be20c9c19300c65cac37e845516322abc5a08a8506aa3dc47d28f9f069a0d2c27d84f91f36452487d868b1ea1115637e972b165e3e9417c894712da18e430a84f3240a207433587730e063fc4229c80912a510ce40e8703275910b6c1d85db1226103424b43998d1a14520c9d72b0dfa0e642c290c51ee232241a6834b05760bacc189391032604bc0ba43998dfa018c35743498d1e1a2c5244193a18a064c1a48aaf167e2cd454286150d160a2c17b81fd14450d264a383031196186c1a4437f9682392457143498d164812197cb270ac22b82193caa10ac22a4a18cca5d06b627d2123ca8316722194510423d942a29e44328b2282830dbc06240b5829605546e34089ae4e58fcb9840638a56018c2af8089003615c405a86fb02810666929888082832c5456f8b25143e105c261814106d243cc5bf41419556309c09a81fd06ae420208fc1350a921f2c87780e1ad22038205eca79142a2c8c1bf8ad8816b018c04485710036157c2958b1515be2c9459e84c32f6e105c19a87c50e0a1e4c40a9153166202d457c868d256619c426a89c901ea0e7491a8a4c816b0cd4bdb8705102a454c59887c70fc2091c8d892170b7e409c59b40898332047c12a80890d7a02f48039071047a273405a8b3f050609cc46c89d6816b066404480bd0632121408f823d139a41c480386bd00c62cfc14182730ea602a480f921d089e112c2b9862d0282009c82480b5257e1c34c1f4319823e08f405e80890332018c4e68aaf03f60cc457e9071200e157c59f828304e615cc2aa8b29172e18b493f84530f8e1d4c3a69636847b02f4044819900c608f48389007086615ca11ec0bd023e018c557831d15fa157c5948b9724fe288c3e590ef2d21056e142814c817b047c04486bd04aa0664031855f017a27340ad8b3f04e608f4469831927ba276413d89d68633273459f82730e8a099ebde827b1a4d08f658c8b290986273459f827306621af455781fb172e099c24993dc82b72c642a88b29159a130c8d087c70e9a5b2c51140bd823e022458c819900c6157c0ad97bf16522e5c05e84c3240e1de20adcb190abe139c2a88b29159a130c8d087cb21de02f444692950686294454286a7065a0b8445c40bd9652206c5574089823e2c640cc80630a562d040448afd0d1a12fc2ab80bd139a0cf495888110f26135c07886f106320d3205ec52b0aae2bf425f8b410d1a1ad405e8aaf111a294496980f5150a2edc3d784d6817b0ca454283552d5102260448541023e2d0412a8b190332018c2af8b3f02b6273419e8573165208f4193822909be02f2193cadb0986273430a891701260c9c20e84c7166a454c409880b0e9a436481d821a864f024c4e686b5159a499420a8667114e288a11ecb411652130c193415b823e2cfc0448b410332018c0ad888d0dfa2944b9384dd1d2e1a3c54280f110220b8414392c082b706640448063023e2c640ad822904aa20d45cb8bf513b1056e29f85411682157c197809316822abc1948b3f0a7e157c5669439047a03c45948b9702b6468a11ec6f11b3608cc4eb865b172e13743518e7a811306642738349113a047c11e89cd09ca136c5a082551632018c2af85591652130c19386c107323fac314940501121a221cccb1904aa2a1435084c3139a188c59a857f114648a45284349847a024c08f8b41139a188c19e80630abe2cfc5948a2315b607e410d87470e9a4364409855a864f2ca45578b97240e0c9a11ec11f1682018c11e888d14a21a3c542828716321a842af8b3f2692226c594423d823e2d0403183490ab22abc194853f0a822c6448b855f0ae62e5c594823d098612bc2a480750e0a069c40a915316690d2608f8b410a7e150458c80630abe1564197caaf0652245c04f8b97165201d426181a70a922cd4382881522a502f636080bc854f2f4c5f941ab9c12051c737411f854e047c0cc80630692121483890070ae610cc141972f13ae111403181990692401c838857308660cbc31684290506121436084610d4e1a8c369836f26fa48ec225844f299248740d58399085a0c44664848d02da3154b9795111e26583a219c485111a4a541a185c32f7e1154351836f26fa42fc2279525050255ea1a4c5570633401c18c86fd09ba10cc1044319911a1bf496984dc823f0d240318573054e41c48038199023e0a0c197862d08a60c6436e89d7062e5bbc5ac4453a0e2))) (q (ReplayFast.packedGroup 6 0x273413983310e8a2b3459484150d7208543698266842b2cfc4e68273144609ec61788a681e32ca42618255122e0d0c31786dd150a155435080f114a20a34b1f890b0272067c10a40f184022a145948acd167e185c48b86c1065a0b8407892d126fa0c4c1a98a23052a09bc1c387850f061ec43b496d72276040c0db8b83167503c61008a85050e1ae45668917025e04dc09c96292c5e06343e2875f184a0a9459a80f13032248401883ad09e1019e0448063015e2ca459f8acd1632156413189cd0e8a1bf4139806684c72d042618b3f0c2e1bf465e8fcb066a48fc7ca880b067e436452891a309fa228c542425f84f6347212bc41720f25eda0c9cb17164e58ec570417d89865edc8d08ab88267293c5418b9115f504c61d995f4811302bc044819304ae2c54c0d86990682287c18182990dc2208440e874d0eae42e41af8b250986468456493dd15f249fc8f4812f026604c42f785e1083258fc4e4972f066244ccaf2817d0431095e057808903260d04181806304ae09ecb97825f08524f741388a11137e0cc412593af128e06341314271851a0a6434c827106260c3c9be81f70c0660241a99095104220743a687570f6242e4179975d23d25edc09981310bc2106449f86630b7e0fe42dc82f92abe265c50e83310b823b040be888e85f33f8497942f3942a270485696bd1fb109c634c812f2eea5d7421a818d142a0cc4131c7652e6e5cca12fc257015e064c04483412e5e09ec4a58919066234743a080950d3220f44fd8f0306be3f6477d82df0292059c4b84257815e02240c9834106061b042e182010c5e58f43d1963f296e0d4c09781370272251c84a8821103a44bc85c825727ba5dd40c6819f2662097cbae95ab14222c4456b88a120922c4a12fc8f1142a2c8457680310c2622842ca8b230b7e16ec1cb922884af58fc09787a304021b042aa8bab033e095cbae95ab11d628445888ad711422e0c589425791e2085649092288327064c58a8a4314e618e4827826f1421064e05781933036022434c8a4d164a130c10a830313922a04b96904e842b1adc5408287042a2be434a85e5229508561a18a8127ba315c56441938d3218e40c9826304ae08544cf8a450dc20cc413988212eba47a43a685ef2d45095e31c825f04ae130c8a18821103e1d343d887930ebe09c419b95db04e642b453585bf24d647a41ce85ef24e2460c53e427193722e444d34263832618e434c806304e208544cf86e1066220843d88c6d0b7e098c51742718112064c12f93dd062e18e434c972f209e14244d389ed228618640fc835f104224fc3a685bf230646c453e425f8c722464aed8a611852095e2f889c0832718e434c8089015e1b041a182010c5e064c12b85630986450cbae91e9104204bc2f784170eae10049be831306a60a1414a971f04e21a5444c8a2f13c228f4137825f170606dc52542718c7228fc53584b71415095e31c8508832702bc04483430c724f7428491e9082a298451d84b713f5022612b8089162a2c5c575868d07f65de2044c25704e2018c057825703260be434c863908aa242448692ff13962bec88d8b270c3242d4907975d23d21d1c3f8812f082e0224510826b0eca2fbc33181d905e5115603180af03260be431c8485011204bc22a44858c722fac4058fd52286405453c42f9ac7a2234b1f833f06a6057c09786fd05f1064e0c98b171486095c5758b0f0dc629ca241c5bf0b2909c659e8af91fc62c9212bc25704e22c5458b89bf067a2fac1fdc80b1faa405453942718d32095c1388b3d30362724311833d164a130c907867484e3018c12b86390d325cc426886fd04f65cbc79782711212243454189cb06ba323c30c893f05c60fec38842718d3244341384455867a10d6bae89c087931f1c3e287e1184a2ccc8d892170b7e5d4212bc0af00c6095cb1e888d2c7e0cfc1a9812f02be1bf418189472126207438182f9162a4eb458b42f985120cd451088cf164d0a267c78e4709fe3e5a12bd72704ae064c58b8a7314860d741e44193ae4e251c0c94257967a606c59282571501064e18181930ac641d459e8a83149e12dc51041938606142459240e185c249ba057c0e1155e2a7c555863915425d740a58aa1153e202405740e185f2038457e8b3f063a2ca403181930512273421a861904e607ec5cb8b1915e624544888a8506aa2204b408da308aa1de43c08705070e153417185e7215a198c179c3f92c1d0a2657e831d16322bcc1448345150a1a84241428995fa2c645798a510d2a0a2451140e181c20d6417940e18d320d6418e80e088ab1fcc3b9874906490a2614486bb2b6a530422a82df0eea184c34b8b35277e2cea241ca8506aa0a2c35d8a2306da05341378cb118c61dd443282df10022cec34893bf16691156ada96bd30210dd630b884685f30be40c98aaf10122a7c5508699155618e4370881d21720dd49ee8317015d098eb118c8e815f2abc34c86390dc2207485c88210f621d5c26188bd118227d4862826f1916151c2f785e1082e106c13196d72dba51dc05742f9863a0be2229c0c30db50be60c986bb00c60be458c8b3f150a0a2c350835508a62e5c594968b09861ddc3ba877900821ec43828acd27ba15449d88345166a27342bf8709100205642c785e72159114e17c8a8505162cfc52882e11962288a17cc947165e) (q (ReplayFast.packedGroup 6 0x142c32b81d32b2a329438e807d04b202b2070c089015e04cc033855727d60da4031861504360a34b1e9731043e091c5f58271119a204c5318add136e1d5c9dd80e0848f18549f583690abe4334301972f04f603845f58271062a3c34405812f06b64364b91421f8d6a2c3c5768ad9164629e44e084bf0d1a4c4431d85810d3a4f9c409880b0cf616fc3f086b120fe0b7c16a90d68437185403393eb07325c9c363881110161d7c86c8263043618541388b9114e6212c531421b95da2e4453c413380ce155c9f583690b0a192c3ad855f04362c9c57d8ae10c76453c3e387c50f620dd43af8acb02660a34b1e92291396186413990ad0cc616fc25096df23f60e5cad284cf026e0c5210dc06706d21d6c2af85850aae4fac30a821f051a58f4914973117d609c4409880b0d1a1d3486c824724fe438c8a78fdb025e2ae44db85ef0822179c18a82732ad6086c2fd84a10126116a123c06706d2192cb988beb10261ec4346875b0abe16142ab93eb0d7e018c56c89c10c760dd4856956b158216fc25086b12dbe566c8fd83971f16569426781370149087e1cc97270d8a0984138881110161d7c86c8b9114f2453c53140af8112019c9f58369015e2c5459e8b2515be5edc0c9c705102a49644018a4d2c7a2722057c08900ce4fac1b480af164e2a0c57086b9082e064c59c821f149e58f44e586190e4a288210fc06727d62b8458b83c30d422c9c35c84c3042a0a1c8cb87c707921e942098aca8327019c9f58a83121e0da42c2864b043e0a34b1e922913962d4409781930f8e091c510421f80ce192c58b8a830d422c9c35c84c327d62b8410a8a4f050e465c3e383c906ea2b2a057c08900ce0da405797272c7a5cc2057c08900ce4fac03180af00ce0da410f963d051a18549f5864b2d421d6c818855f097a2d4409780e117d6204c40590d90a9229e44e0824786b6599a10fc06727d6018c12380af815e185410f80e0849f0b8493d421f84de18545f584271026205c3d887872dba16fc10f86b105be0e1c1ad825e848f019c9f580630c2a038412385bf0ba2093c1a48260848f1ac4b6f96610fb60794b52421f8b7e2b6459184a30b82087a11ecd0115ed02260448b3d155a2c9c09a806700c65cac541828b11020d543bb87790e0a064c3278a2103fa09bc658824705be4efc0acc8d10fa50226031972b01122aac30a86cb1026205c3d8878713ea0c64336408980ce5cac0ac8571050a1854044835701c10566033972b04ae08f41a980898c2a056414588ad115202244f641598d96202c86c900502b2099c3349452847b095c37b94b10eb608f212bc257162908f630a80e104de368411e4285943e3684592427195d62bb45448ad484c7290cb7b8a3e832708540c9415984ce04d413182f7142217bc0ac4267942a451c53c426383fa451c17b813514f109865218a45109628f212fca731512298a12bc2f51649087e59091b1158108561978b1681e30c9c54f40e1942228545448a00815f18f431b8a1c81130d5c3374067815e022448b8b1901e2038414683411652288c35c8b3f04de18f4033963f06264df44e6827b03ee180c1039809150a0cc430c8c2f0496095c760803115c606dc59d83d70b79019e04480af01c203c41a08a2300ce18b49f993dd167e18f41378b1915e62bf4594891700c604bc09b81392eea063410a89cd04f60cc479687650e8e1d3c86c87fb0a9242b427f85bf1c6630fc0af9407243508560c68a231652095448b87a3033e069459a92570062070454286130d221f3c59d864d216e48a42a483970f8e16ec897848281c30224057806701e2085458c80e116522734528832d167e09cc10f8afd01ea09ec54286a1050e0b849378ba3161630aa10fc9cd167e09cc5288a850d420a1c1708a2303f20d6c95e863d0ed62cd40db91b10ba22cea070ca51065a0d0c10093dd06262ca457e92cd150a0a1407a8ba90d42038210ac089015e2c6403380f1042a273459f827314a20cb410f8afd28da03d413d9718843f02240578b1900ce03c410a89cd167e09cc9ee855105fe288c13d8f0d06b62a1210acb2914a20cb41a193dd15fa51b454280f517521a8414380e081e3022403180f1042a097c4e68a2303f22d0419e8623167e2b6c5f588130e9a1ec410d92670126063410f425f81122c64057806701e2085409c8137025e2ca45a089cd067a188c2148917167e2fac1bf8a891026202c56d874d0eae1ec486c81590bde179c10d86630cbe0fe425385bf0f4e30fc511871b0c3e544c3268261036a16e210fc9cd144609a45a08b3f0dfa09ecab4886f043e16fc15e86b2842b02245a080f1139a188c0338b1914a22ca426191e710164364bdb8ae304be085459f425f8bda2a1435088a2842b10745a089cd0c46479c409874d067a2b6cafd918324ce024c59a818d0c523fac2ab8afd08ba0e7490040f181122d040338b19015e1b04100863101e229443d18b3514462ca430d868b066a1b1c409880b0f624364bdb8ae320922cfcae88b3a81e3019c31880af0402022458c86c116522a1435084c316820cec59f861506fe228c82493a680cf022458c80af00c62cfc03380f1139a1d14198827304be085459486b9159a10543a289cd06622cfc4e68273144609ec62388a684bf0a341a097bb04bd085603380af01122cfc0318b1901e2) (ReplayFast.packedGroup 6 0x250a12cc06302ea1bf436786d30d7a15b426293dd0a7221b41d3816d02ce149412c8413169e0a549f191cd01fe1ac403492a9069258b419d44279cc23b52209c17506d90d262d7865086770cec4b8425980c605d429c84c5074e05b4292816706a615b437e86d327ba1b3c35e855f25ba255c1b79459071e1ac416f834929be18d4196825887a3052c0aa8dc084b312c4b3d810319163d9c5408b2504b22b7a1d3c0630ada05d437e86d327ba21b429c84c509a213dc1e88a57280e3f741eb941909d6473407f85250d6201a4a95841302722e941ec8389284a162c19684b1139e25bc75583f70a661edc3dc87290e7e04441d38e40882760b418843d79fba4f7496e83d707df14e42628bb5030304e40c043d788024f6c1b743d180c605d429c86fd098a1af42b683c3283214941e886b1231e5fcc3448069223e22aca3243d18d4a4734209858520bd0f0e03184c50d7a44f429c86d327ba1b3c2b692dd12ae459488f88ab06921ac4a2c94d9214e5734053836e86931b3c3ed836f233e028c9c48fe48603054c69e425d865a0d220bac6fb02ea4fac180834904b90c0637d832d04bb018c0ba93eb069615bc35f825d0226155c1f786f084bb018c0ba93eb069654742b784c52f8e14e4a0c815f09e213bc44e844f0ab105d637d80630ade0f0c08986bf02ea109c12e83690e66591c040972707ad097621383c302ea018c2b781130602568437c83d1022a05742388113025e176480c825d2f86115212ec9e12e4e3b647b5825d1b2d11c64599247071a27821e1c6fb0785119eb9f8eaa86031bec180445b810226f221ad4192842148a1fdcdf529fa523c34443cd87ee4a621bcc2a906f208ea089c107020a4b4c089430180c615bc35f83c302ea04bca3683fb009e045c08a815f02ba568437c86030bfa109c21a8139079a0d4418084552f8608e42ec924710c111561a886030be6087422a845b2696176222dd15f26ba2164ba1846d15b22b54bf08ab888ab22cca2282ec879b0f0c0ba946d00c60fec08b842702be10d42b786f90c06568408a804f2c8e0c348458ba5079a607c351832d1c06331c07a8af6879b15bc37c8603061a1a1c09c86012b422ed483283cd26d65a1cb93806b1ed60bb460f44358696050c0409646884f0f0c2ab4413a27a1ac43ed83de87f70f0c0ba946d00c61afc2ab83d106d21ccc19683efac8e02041ebc14318ea4cda1e8c56f2b4205e4b8a948300da591c05f917082eb018c2b7855702ea506437882290696520c1b4817682eb018c2b7817502e60da4a41834b10690f0e031856f098a5f1c29c885b022e5064277895707864b7432595a12dea057c23c8c31113a113ca2c43c987fe12e21e1d2dd20ca216a14fce01053e3a821d8c2010c5e5974928860e875b03345a69380829f053c73743999a86344ca3e8d3a872f01ac7f2437fa78e07b43148944829f053c70443758256150a1a4c31d066a28da19dc1491065099e34f864304cd0cde70f81531aa90cbe1358426864f1f6c35843198bae0ec20d0c1ff034249d2181c0a72f7202a217bc027004a022408242f59cba052469342f39cca37da16acdf702a634d2164c14b02ae33ca154d5ad1a590a9611482ff1a8d0a16409874d2d4509c64058fd52029099e0db835b050e0b843b54263836e419a130c35b0c86497a12fd2d717d6270a12cc41705c20a1c3f6881f103a1d7c85c85470cd20aa40a395aa823f04d420b8565023d010609a804084af35140a48e6e8077125c01d8172848f19341e885d30b6d01061aa8040843f07f41ab883a84375874895421581ce1aba0bec4a1084d04c67a9983e823f0c7433997f507dd03c618e969281c30d643d8875703fa09bcb6b979908ce557a05ec1a9306101f61ab8d9e80cf2c8c53c91551429018e033807d017a0da435f80630df65f3c35592452ec24a5487986f70d5e5cbc13d86f50b7e157c0f985f30bfa1b5c60987db0bb6047c07880e1162629cc50887d9148503c62aa89a12d06113c3a98137099e0362070c4d1234a05f43e387a10fc203840789027043503c60788b3681c32a0453189a72146038208fcb2314f228543ec8a4481e32b7456390a3138d038653591a514c102f603e80672fa604c403e806700c602f45398a9f0df61abc18e82df01c102f6098807d00ce018c05e811f15522a4c0788214823f019c03e8131017a018c26186fb0d5e0b7c18e811f0ac24d0a05ec0bd1541086e8aa8a00842b105c26186fb0d56151c2df968c83271fd4b6e413180fa019c0988b15153e2c3cbe980670d76192c56b84170c7629cc44083550eee1d5c50881fd20da42ec0da9615162104c6033807d2fa6019c03e806302620d4c37d92130d56157c2df85d103261ae4261811f155629744fa8a93154e18ec13786a1082e15fc30985470f8e1f143d890fd0cc226a487095b1234a28c454b915711c5047e18e811e83272a845928a7915b2285459086bb0c7637e413781fd0c261ddc3ab87b121764b84099c4670cc104c6033807d0df643ca070ca9f16260b6450840af8eba59fa056c2c915250226314813080fb019c044836927d602bc03e8b15167a2c9457c8adf03265ac203ec067011202bc9f5813301c22c5c4848b2715f64bfc10a8ae1167218ec8a784170d3a0f0c3e387c50a0e11d43d287e10f6a14b4238907f204e))))) (q (q (q (ReplayFast.packedGroup 6 0x16425795eb27fe0f54a0a81a10061025e35e80b506da170c7d88839165e297c45982ad13f2575c4f9407980c6061c0ba86fd0d7a01e4220844f007602043699483012e02e42e1809f212e19440c183070d12078c351850f0b7601443fb829683c705d437e86bd0172170c0318187007601e40409483012e1b4c2278441212e19440c183070d1212f40af835301264f74089812f04b2078c18842978a7a14ec03a42598a4e16bc35841e3865a0b7c35383d7050e115457e8aed2fca2b520d9c201215e078c0c54183826e57fca038c3b14120f6469740b982ea00ec0c380790102018c37e86bd0d9e520c04b8137089e1b4c9ee81132a9a01ac1cb96d301720c249c0865103ca06cc0c1831083cb17442ce418384f60fea05cc13701025b4c02c9483089e501c52b8c3b14120c2c69785132701025e32e937106da30ea03cc175030e018c37e86d327ba044c01d86bd0d9e10a427b80b50b864cdc05c813907620804459873726964aa4a0181e503d24cc418891af05020cb402c8b0105520b841728079012e00bc0d083b9270a0de435185b8812f323498740798da60eb458081e50402170c10584290ca2425c92b843d125e461c0bd940703420cac1cc885702be1f9c9bb80970e5201e40888d6c81734cdc9b896e7223e050c1b686030ca25fec987851d23f902d613d972f047500ee214818702ea018c27b8297083a0f0c36993dd02262274227844b0d9248641cd80b526fa2d3c0e48295085e02ec04e809b02e6125c01d8183022a0f3c66480750396104a05ac44b00c64864364844f08460db43b68177022e045405c80bb299200c40ff81a104620a6c1b683650e6e0aac1568259063a02d451a8aa90b8228ca156cb2f14be279a14dc36d065a22e41d394e8852f05d4c3f8063030e05d41e186bd27ba044c44e844f060a1a9ca47829726fa520c0b982ad009e045c288981f169e34bc018809d2e5e060c14d4297852e0cb445c834988022974542811f9502298c53c8639023d0c16031818707864f74089889d08960e6c22786bd085205d427b83d126fa520c0b98177009e045c08a8b4f0d0a416c18293810ca20d242da83d307b21ac404e809b29f62b3c0e58cc908275bb41bc43d180c60f0c0c393dd022622740ba83d088030b8414b43d794d62a145318a790aca3de21e8d4832f2d0a6e14d8310878705d437e4379875a0de41fb83f11ee90eb602480451af10de6a98960f1f1a11b46ca4231a39e32dc8124181826e06020f2c23103c90c0679d8e431dfa109c6c940979602079415483f903be4dbc86d87190e5e025c0888cec83133cf47228d951cc23b5a0c1d12103061c320c3c0630ada05d437e86d3030e06240b3830128da410482193dd1efe119a180c18902c2018c0b3818702ea1bf436986bd0ada0de42aa973f0962131429c886d25ba0f5c2928957071e4dc499b803101025ca40f2c3011bfd06260c3806302ea1bf436786d30d7a15b40c4816d06f21554b9f84b1098a14e40f2852507360c0c2e1905f238a473403880690d62028cb1680290b5e0f7a1cdc3d12cf50de60c381750dfa1b4c9ee817500c615b4188ca51145e28f451f8a45098212aa14bca51147a2914518976d023d06260c3806302ea1bf436986bd0ada0624a0c81b127ba5cfc25881712a1607960f2814b02ae33ea0f2cd3d029239aa0c4c17500c61bf436981890aaa0f5c1e14189830e05d437e86cf0da606241b7844f2e520c44200820704f60e6c1b2418982ea1bf436986cf03ca113c22081750dfa0a5c1b281890622081c1cd429780c615b4a41806302e204548e788b906f6096673481471bf90626a47817500c61bf435e818906c907960ba836f0df9061e03181750dfa1b3c36986bd0ada09642aa81b1030e05bc0b6816706de113c225829727c60ab419681750dfa1af40d881e506c90ab69be827b20c241f411283ad2a9607c41898651052a0de20f2c1750dfa018c27b86a70d4a22cc0f291df055a0804aef94ed06250ab645981472e5e396214bc25902ea1bf435e81b10826061a0d8cb0b020e4b4c9568760830f0cb40ba80630dfa1b4c0c38fdd04b21554367856d055a058409c8297089e11040d8445581ea1cd444841b1a80e1bf40d8827b20fa170c82587f703e219441bcc3d90b7506c637e839b280e06c42e196e32bbe027c825868726620de43288dd10d4616ea0d8d5f503620feeb97829a87371a94459859d072e407cb7194ed2bbd0a5e7ee9407052e3ec21bcc6b1025a541c292429780c615b414b837904f64d2c100930f034e0a0402c8031124a4a02187c5c307610ab60ba80630dfa1b4c7ee94070ada0c44187860d040e1a1c1b7976b089e520c01891d70735061e0ba86fd0da6061c19681750dfa1af4156808102864cdc12a8b2f18c90ab67d882ad06f60aa2156c2971f610a7e34a80f524d644b4156429791660df411d418784b215540ba86fd0d9e1b4c1b7844f08961104196817500c61bf41b786bd0ada1154a4188b9291e018c27b89a302e2045c28f851b07f61a2414b94fd030e4bbc14f8d7b07ee0b94a984455a91e05d403186fd06de1af40c4c6a5031107960f28dfe874f03d452d81471cd107966de8db5243e38020c4c56d290622cc0b88117022a147c28d82ed03ca16ec32886890312354a19dc65d07be0ffc83287ad0e86) (q (ReplayFast.packedGroup 6 0x4b72047c2ed0076023c35e92950b8608da047c2ed02ce0b948208063007603ac1cb9323011e02fcbe181810aae60ca0c0c4c527e9023e1cb9323040204dc040816102ce41042b69407033608c402d812b22d24fd40c0855713c6023a075c2ed00c600ecb3c834b04ba03ac2668c7d18fe1a22176c0630ada15bc172803b05da4a543178365072e1b6422980bf0d5607cca1681c706f21554062809d28c90de626291a525ba51648b442ed80c60b9401d836505da031426e84c50a724fd42ac43659616049ca16982a861700ec0318209036203120a7c88b029d0b96172803b0616018a1a4c2ff068d0cb636c8327817e1aba185d1750d5e02fc88b43058296055c68143019cce052469b42e586020b941a8823300c600ec182830b2dfd0c1618082e506a208cc031803b064e0cb4104430180c600ec182830086574424186430580c60b9401d832706560c14196d17528d90cae01d825d1f290c9e031803b061745d42ab430584f6080418992a9052a03fa180d17505f7155c21b42f388da04b2176c55709b90b9601d806322ea155cb8442d5aafa0ab215ac69b1925006620b8018855b0ef43a542ab82a63882154c14b1b910a961d984f08537391c6cc8f451cc23b6a143cbc3028e2ff213cc3ed07e63eb211fc303234a041204bc04d0a4e148c8b8867f0d06025a116c1730a4e47fcac841b1836210d2115cbe7179631cc90f8c6e830b0614b684105820e0414034952c82275064be3811283d30e1477d41b3886231720d8c4c50225062e825836c82ef5f1c2ab4175898a1492081cba514ad0366115823f0c1d034629380531659025e05d848903fe2d5a047c45f124a332a046c0472f6500ee01d8063012e023404780d1106a6174067941901b2149c5ae817281b3033ca0c856d207a0362068c0bf283223dc06880cb16ba563c06cc9e301fe133429240d1a83205cc2b689e316aa4712047c08d0076018c37880bf012e00ec04682290de205d404794c900fe08fc5aa86fd0b860ea4abb408f812e00ec04682290de205d403186fd022e275c047856d02ee0db4bdf972e811f033c9b593a9064d023604b803b02ea1bf435e808d132206cc2fa862d2c8e3dfc8e2408d80c605d437e86bd012e02fc046941928da23dc26280d9223d02360318175017e1bf436886bd012e00ec08183470316170c046808f010255d40f481b126e212c444f845d01a20914ac483970d6107a60af90c51a8d040e03180bf068658244da8103054906c623e958e820758240a896ef26ca266a04bc03b02ea040c04b81e91069025e0818097007605d437e899103661af42fa862f2c8e3f4c8e2419b8d0e133422d4103812e00ec0ba80630dfa1af405f811702060dbca0c81b12f8e2b9c2b691c5024e3f4cbdf83492c65040e0318175017e1bf435e803b020606c4262886d15ce08b4805410382ea33c40318097033607bc0e38175007621d437e80bf022e21646a3825b0ada07bc35286fd0da21f6c1cb92430506423c1a182fb21c20d64081425baff605e41c992da838f0454176419b82ea33c401d809700c602fc08b8d4706f60b5208bc2330fa226c43d94097807605d4031819b012e591ca0c883528024104a369043098a5f1c8b4856d09da1ac4a2c93dd0df9025e03180bf012e00ec03181c7098a13b41ce8043022e47345aa905e822f071c01d8063098a13b41ce8043012e506429297c70ada4194436819b02ea1ac49df94590baa513482f8689266a045c37e82790da257e2116c1f52239071e04b8b550361025e03180bf033600ec031887502a2216427b81c70d4a356c32d8096838f33d416a419b82ea00ec0e3819b03d31bc437e81e9020a041c0128069268a407a0f4d3dd268a0c0a0e3c063017e00ec0ba806316aa1bf436881c7283206c426297c715ce13b4292856d238a0ff41c7906500d2049c9df86b1076e16bc21f82ce838f066c01d806310ea071c35289d700c613dc718809792022be44828a4d01ea387c04b8e24838f066c01d82f3070a275a0cdc03b02ea066c0d9c6fd13220686317862d2bdd066e040803b02ea1bf40c582ff104e0e5c2ec418b87260d1a0c3c7bb0e1e14bc02480451afd045e7c2863108e6096c9e48458818307240e3802700d6030204cd219018100ee03181870076062c2aa84c52f8e216c21a8117022a4b740cd86d3013257bc0549621072e0d920cdc03b0ab102661c78b71290e069cc0c9447013200c20c5c0630076061c0ba86fd0aaa1af426297c70a7210d408b92dd12ae0dbc1f7911e83131f6c48d4183845a23840c5412d87ee129c8828a9c8173062477f40b58102050c00f8078812f0774b624079a6e22cb408b8142807705d401d812f00c6061c37e86bd0da64f740898079012e024c040957d089e1b2490c8423016a4cdc0a18031174a501c102868902be058c9c084bd092e0ad431a83cf0172027c0d081b3033601d409682df0306293452889e1149222845254183865a060c35b81e303d20a1c226869b2972115440f8c9904de2bfa0f4ca7f1502228453e41e393da282c14384548307187cc3e40b98dfa09ecaa6806b072e071c1c196ed04f60c04b978ddf1c6600fc79640b58bfa170c45f954c812f061c03181750dfa1b4c9ee811300f21074367803b016a025c2e1841d27ba1af409b813907620804a0181e90502) (ReplayFast.packedGroup 6 0x1e6211fc5f50b8608fc15e86d88593030c303868503c609de18991910c0e1a14189896917c9078e35581f31825030e4ab80430d06030c0f18277283a32cc5c08523177232e45eb84d309fe2baa13bc95704ee51fc5a585830d56161435782c904ee255c021839d0c0a17d422c855484ef078c06189570d0616142c381bd1702148c031827707ca4e3405942778d062e042918957008617f43028583092a2e1c98b8b1111d62bac56b839f14a62c3406a8b8d17262e245bc91d5171d078e06189570d06277ca4783af037a155c2e186d329921aac059816d2fe62c34290806312e5030e4ab80430b0a030ca0e8cb3075e2e040f188f72b2e2ee45eb8c9d09a61404031897a81ef134c07b41e3818650741d781e31702010c65983f3073a1814665942901aa09dc27b8ad317ad09de061941d075e078c021839d01021814b43830519960334621806d2a16170c1058b8119660fcc01c86850cfa16142c4919328c661643588cbb0d86334413b86fd28221bbc1c64305b0b21aaa061c9570b06161406181bd28fe155c36986ab0d5e0b2688791d2837b06f42e1873a8187255c34285830b12030c16485570aaa170c36989432a9a01ac0349859035a40ac35842c98186255c5a5948e82db2dec0a38b76821f181c34286ef062a1292061c95700860e7434185f50d56030c2ab85c30db2043cc2c954c81871aac35786830b12277ca4782c9060a0c2c06180970ada15bc10697f30a4a05b48628c8681871aac35781f3060a0c2ca4786830d0a0c44bf985790a4a030c8ec87fc86231aac35783050616277c2e194c90b06440c904430b93be170ca6485850b0e018ca9392090ae90c164ab855685fb2fdc0a48b6c85db2c342b38b92830f010c1ce8c1116fa010c01c818725321c7465a8ca729ae2e3a172c049008e2f12164c2390fd10aae5b4815718e10aa6303985920490a7e67596410d5d06860d086dc84bb12bc256907284b7007c02d810084af04fc990905c84872d1c5b989c4846f005404e8558846b1a142ec8231094a56e411a91f12dd508d64a08c51179a307461a8e61170908c6021839d0c0a17d4320420f92c216142c481c9041e24a2110d33104420702116c937127908ae96493868447059c91c420f92c225344b3420189d6110c2ae41e380860e74af7960907c5041618193dd0209071e2158ed283570b24b08419b92b60d6c4a441898b8a2b9ca36941c830706ac40c82a8830354dc0a581551b7105e6389898a82ef037cba2414f8ab21d9c2ab4137800e006a07ac30504ad03465f8814916d1032649082a4818752f4817408f804a4734278407993a60c5201ed7c73056216c201803c8077018c01d8079011e02d605f8539222d023e03c808f0076018c08980bf086e018c3e48079811e018c17280f503de071c293803b016a032403c86bd0d56148c651868309961b649ba80c302c6096a061c22d25b501e605a808f00c60b9407a81ef038e149c02980970076044c09b852307c219fc343808702ee034403c9647040a0d4411a8182816b023c03182e501ea07bc0e38527012e00ec27b820f02f2410405a86bd026e431c35585230d06132c0cd8349046a0dc406196e70aaa55c42d7842922e2118417e812d0556355a07ac06300760b9404781370226025c07a804d029e1aac0f981c70a4e148c341819b0302058c04380d1072601e41cb820503120736b97815083131af436a84892e29060604780970615053e1f0815d02ee5bfa09bd7c7039a60aa07ac063011e044c04b82e50076053c05a86bd0d5607cc0e385272f8e148c0bc8683099613340cd82ff0692030c0a1862f0aaa11ccb7391c32ae24e1205ac03b00c60b9405a8115285a60ac0478113012e088a05ac14f00c6023c089809702ee18cc0bc4099888655c42ce4097811e0b940318097072e55349918631013202040ae85270a46034433f868326e2081424494828133018c01d809705ca023c1cb809901ea4c8c0c0812f01260b7c09b9727016a080439997c306e204540c4838d03c62782100c09705ca018c01d80f5086e04de1cb8099264606042ab4099aa9a209c9464097811e0b9401d8097299204da04bc2e500c6023c07a803b029e1374a85863100fe1f6c1cb844b01321aac04b81cd822a50b20a7c2e5011e00ec09bc20f03e61aaa07ac2e500760d94031408f85ca00ec031808f01ea410409b839701d655340a7819b017e023c172839700761aac0e681f30505073607a808f05ca0e5caa6803b2082059c100419ba22a591a0a7c0f5011e0b941cb954d208200ec1a882ac826f023c1a380f505ca410401d82ad072e5532087c6d50486155207ac0f500c600ec172810f0d8203145858127231e60aa087c0f5011e00ec0878347029d043e031808f05ca00ec58581273056463c35e834f111631fa07ac03b05ca023c1cb964301ea5cbc22240f5811e018c172803b09ee50648e68b0b024e08fc012901f019e14e4c15918f0d820d3c445822a811f00ec04782ed02ce0b94820908d00c604dc94a84530ade15b42e1862f0db202fc0cd85550d561af418b937102ca058416f911f303a12f428c82011b5a0bf43d6839d14b60c4407a829f1b6e376c70b8e211a1e0b5c0e6810e840342341be81ba83371af4262911e826f023c03182ed05ca410401d82ad0696088c075c13707de))) (q (ReplayFast.packedGroup 6 0x5404b86a7021e1bf204bc077002a17d404b982b017e1b6417d40978bfa023ca3f809713bd02ceb4388f3200d01de00a86a9081e1a8c03b81290166045e2a184e7197d02ce098801480ef005434285830b0a02cc00a86a30bfa01dc3798255022e51fc04580bf10f250fa08bc0150d4617f403b86f304aa103c35486830d0a030c05f971b0a7a523c1628bb30102514415440c390f250fc6624077802a1a8c20785fd00ee04a406181790a86045c27382a7031e059c2e686f50ae505e600a86a30d5204c62fa832d22ea02fc14f855718cd045e00a807702521a8c20786a900860e742a184e707c6521c5d99432818701dc00a86a30d52030c08b9175017e0a7c8854117802a01dc0618129081e150c27382a7031e17342bd80150036262a085c17919510416a1085c481870054094840f0d521a142c18585018603442a180bf058607b4c1f40d18186005407d8935182d030e00a8043073a508496997d707c6542c2e64077802a1a142c1858500ee02ce098803a80ef005435185fd00ee51fc4ef80bf012f088ca544077802a1a8c35485f5011e0cb48ba80770aae375a047c0150aea01fe9c685cc80ef0054a8585cd30b24c8c0bc8654802b030c021839d0bfa181c34285f50b0a16242c3809700ee005406f818f00fe1abc358808f118e1034085805d00d601bc9ac81ed178e09140189043107e0b0c47b9263192e2952047c68301665fcc29080630242062203fc0c3002a063c03b809700860e742fe86830b0616142c48127290a590482094e109a20ba4155865328222df403f808f17fe034402782a324c6503c64b86f90a42559c12a83ff04ba2cbc9b6821102ae2d82068c04307e61a0c291823111ce2e1a047c07f0b0a030c00a904105d2160c51c407f818600540c785850b1250445be804300ee538415583f3290a194cb2084d1012e00e4059807f17fe1c4203fc5fd0d0617d435297f30de61b6429082552e62018ca1f8c76802b01dc04b80c30c0a1a0c30382fd01a20a9c885807f0da615642ab894309a2023c35888c703964d640f38105002a024446b916d0a420482082c04307e61a0c2c285870a460b94a938b870461023e30385f5024e521415e831080ff030c2fe86f30d5e0af401d8113042501de04b80c30d0601dc8928b8100a65c6c5c388ea80ef025c061867d00ee1ac403f88c7059207b45739499020901fe341807f00c6148429197f3002a02ec059407f8d06023c00a812100fe148405997f2811f1a0c2c285870a46549c0c440778616165c08b808f0186521404b86830b0a16240f1806309ee148ca089499002a14dc268807700fe061a0f1c6070d0a0c4c021858323222f74a8b8bf8822f0c2c06181270d06025c2c185850b0e1a94182811700c61484201910307bd045e0619263022d023e1858683012e030c021839d0b0e3b9ca5982bd0a46023c01d8c33022e1aac369855906a2027c609899d03132e1c4c041178d06148c2fe86050b0a161c35295270de612545c38255262e0bb456b409781861a1404b811703c61ac411a818904ee15644a188c7284e07b412b42778d0a160c2c485c3300e509c12bc2c32085062606f86850cfa160c2c48ae70312096c08082c300e201bcc038b63293508d60f186b10186025c02185830b0a08d408588c730b2509c81e88bb03964c9c214822309a2220c61c837d190508d60f186b101861abc04b811701be010c1ce86050cfa17d422c8b4515ce509c08041e38186025c08b818f0cfa16142c48127290a590482094e109a22b9c174941116fa078c3558bff055609dc11a816111ee018a11ac04307e6037c12b86ef046909de0618097022e538415594850b0a16248209411024e19f4b208ae705d2078c5ff86ab031e2df42688043073a18142fa84591822156437d8235046208de27b8062846b15dc27b8231808600e494c41e38c0e1a142fa86a50db215644a19859221e1e64839832b22b5045e06f94692aa24b1444691f0812f078c3578097054e442c36986b10186181c34285f5022e042ca1386fd0dde2b4208bc1e3012e0a9c357910b0da608c204bc1e30d62030c33e809715ce52640828c0718cd041602185850b0e32cc5f98c0d18b22f5c1f981d72682036c397862b292e13dca938c9c812f078c35886af01861a142c18589012e170c36998070586041204bc1e30d5e1ac406186070d0a160c2c48117062608d404b82c3300e155c07d8935046e05c4b75836c846b181c3428276822f078c35882c9046a045a164c44b302508d60f186b10d5e030c3038589012e155c07d86fd0dde15c447e80a52fe6053a08bc1e30d621abc06186070d0a0b243778117062a616c93182348593078c37e86ae83c7030c30385f5024e52140f1830b0592442c15e86d306230d448e782448617030c33e830a8593078c303868505921b4c37d831304aa4f8c5978be902963192164c9e90186078c16480970aae03ec49a8311135a503a188d6eb0df90b260f186a500860e7460886070d0a030c1648313007216142c4855709a2498ca08853705ca25a43888c708593049c34282bd0e7a1bbcc3f41e381860b240f1910a8593030c33e82c906172b9ca598c668593030c11f86ab0c0e1a142c482c900c6025c52c85570ada0af407d85592fe60c4c3b392fd18f90b26061823f05910c1622580cf290e) (q (ReplayFast.packedGroup 6 0x4cc475b432f8406221a196c68d0d162bfa190c14f02790c465378a9b06aa1ae455e8a6f141e2a6c58284150c2e09bcbd5430b8d4a462a182c63d065d0bf6504818685db0d542ef42d585aa060a172cae904de281a01ed82b22ea07cc01e418b8b0207f487b40018002062a167c00106fd0b36000913e81b3000406c42c98002210a163c0011da10aae00087a8855300043d642a78002276214fc001059d0a760008c7a84ef000414e425d80025b2212bc0012721095600096e6848b0004999424380025cea120c001272508fe0008fe8846b00046664231800240ba111c00110a50846000871e841f000443341e3800223620e1c00124b506f6000966e8373000485f418f800255d20c4c0012b35061e000922882f30004a6f41778002531a0b6c0012389053e000933682630004a7c4123800253aa08ec001269d045e0009412821f0004a0b410b80024fc2083c00127a50416000938e81bf00049cb40d18002417a061c0010c1d02ce000868880f30a3403c409780021afc622408f8c9e5ba461181690935022e000812723d61a2201ec03d22e901de1ad925e801b18f400640438d0e515200ac4030b6500361ab906c801315d41b4857280030054021839d0c0a1a0c342867d0bea1624000840b0012003403b81052216540c22e808b0d4e1a8c89b82c3048254ccac9408b802a002400680772216540c30e4077801a0024000801500ee319c892808b10da33aa045c01500120004006807718ce4494031884080ef139c0de400d802a00240948001081602fc2a18077020a03ec08e80430b0a161c00a80bf2fb2002409480010816150c2738077193a0fa408282c1073a18142fa845d09a200e4a31800d0d4644dc65d882b01161c2c39f885c8117010c1ce984880ef005400480bf00ee5004aa8833f00c605da03bc009002a04a4000840b017e150c27384d10b0a161cbec80430bfa181403b885126d64e542308429193a2ebc3cb4077802a02fc00680770df601fe031857680ef005400680090002102c05f80770dfa15c49b54077802a1a9c3038685024215dc00d86ef062a083a006c009002a04a4000840b017e045a004c001001251fca47957d18ea05545dc4009802a000420580bf001223cc1ba941d019e1a141d79199058e00ec21d40098012003404589df002a02fc2fe806324721be4109400d8012277c00a80bf0bfa088c5d6800d0da61bd412a857700760d04597400d8012277c1118bad002a00042c28587017e5f6434285590aae003421484d10d4e1a8c03b803b058e06e476e848a80ef15dc00d969d12c100362c28223002a02fc2fe86f50aee00ec2c481c90ae6161cbec8043073a160c2ac8557095e150400686ad05760ba412e8281111a090a006c5fd0d0a160c44a40098b0a161c00a80bf2fb200042c48c330e76007401285c3029d000600a8001001214e405f8ceb18ce005400480bf000214e4675910b0252041c29d807700860e7434285f50b12003435382c32b0e01acac985c3013e1572006c015001202fc000853919d6442c03b86ad047e253a004c001002a0024006910b2a0631d40ab8b6a801b018c04b4009800201dc00a800d00fe00243538c6700860e7434285f50b12139ca10894f20e20b0c2e19592801301fc00480150002003443c80770bfa1ab4379823f216e253c3be407f80120054000800d0252010c1ce807f011e0f8c04b950b10a205ca04bc009002a000403f808f00860e741f188790215023e2738b4a80ff002400a8879000201dc2fe86ad0de624ac85b8cb88013018c004400d80860e7406f95030019002600a80090d4e00043038121011e041403f910b031e17342bd801b0dde4174107407f802a00040478043073a18142fa84590012025c153818f00fd025e27381228013018c00a80770d5a00042fa8043073a18140048459020a0af4885818f2a0601fe2e6810a8013000403b86ad002a04a4021839d0c0a08fc0688101200e348a000c077002a17f434186850cfa16142c48587000200ec03f8009017e5c6c29d947f291e0b140738b812822031c601847680ff000401d80150c0e1a142fa80090a7202fc2b6856f291e0cac162825527f21a9c36c8b2f0aae3212006c3e3285100260318001802a1a0c2c285870012000405f853b28fe523c5c0852900fe0f7a000c00900ee00542fe86850b0a161cbec8879000251fca0e89df01164a44a1f82550de6006c37c86a70da61ccc43582c7037206940e18ae512c2421c1c286768003005400488790b0a161cbec8077008617f430386850bea4c5c04b86a701662e0400082550df6006c37c88ef001a017403581cb20e22e9c991954d09a210a4826888312c230841698bd0801b1a1416285830b1206bc5384001a8c6010c1ce8c110afa160c2c2943f177632ac62d8c9f19862e4c5ec846b03be0004006850312ea25dc166858d064102ce00a800910f24c5c2c285872fb205b458680b30426006c56f40b3a8f22eea04bc009002a17f437980c304a9002600a80970166002405f948f0d0a04fc8ad8a57271a17345ea40b380860e7430285f528fe507422c8b4480130054021839d0c0a043c04080b3002a025c353810f289601dc3428583027e15d42bb85cd0df61bbc06394c92a16155c9159199046658f421484d1001233f2087c097021e1bec2bb410fa91e) (ReplayFast.packedGroup 6 0x3c6c01b81d709ee0fcc94c408d8076052c15e8f0680f704bc01d844502960b04783406faa063cca019c3a500de37bc03d8f2f0066397c0af81671c723cd4799803f807e3cacabe81ba80df01ec79780331cbe072c03783a502be059c71c8f351e6613fc99384eb09a23c6c1f9808c832b0a64115407b832a0b7c1cb8062806745e403d803308963cca019c033173245e403d812f039601ac7958063053e13dc80f8f33088a009422780a3263208e214fc033173245e403d812f0396018c27b8f330076111422780a32b62253c11cc7bd1e5e3c5429a4033832a45e403d803305be01ac62594c90c6208e4a418491053e218a11cc4411e65028e225844f1e5654f478d407b825e00cc0ca807306fe2e646c7807b287245ea03dc12f039601bc03580731e560e148bd80a300f6009423092f30e3a1c3c01a80391e6637bc7648f1a80f73cac03d80a9014600a41ee84f7047238e428f85171e6a3cbca6b91130a6908e606d810d0e5e0e049a08f0704723a4a1c2c3f107ee3c6c797952109ca3cca1bfd50b22f100ce019917b1e660dfc2ac837f00d602a4ad8803a80673ccc1c2837f1e4601ac9918d2b00663cd40b383a4806700cc71c81cb0a0a0e940b18d8f08de544c38e872d11aa203c79795031bdd0e960ca82df05e10e160ca82df08ad0dfe799837f1a5610a4791819505be072c03783851e56110c78d88830292134472f93272f8241c41cbc0bf10c50e160198f2300960fac0a48e5f2c1e3c8c975846907510dfe2148f230896113c7958f1b072e012c1f880390396583a0cac06f00d601cc77c891b03d607cc7658f3707620ef41c28f2b032a3c8c1bf84291e66113c78d889307160e943c5879529a20e5e230948325d50dfe79581f3077a07ac749806b00e601bc48d8ecb039601ac9918e5f006e012437f871b2a5e0e5a0cacef903e60ec41de81eb1d2600dc035807300de246c765804903961c2c39c8f3306fe4c8c72f81952a4213ac09d41959e6e3a4c78d8195041602a21bfcef903d607cc1d88f331e6e0dfc22797ee86ff3be40f983b1077a07ac749803700d601cc037891b1d9601240e5870b0e720dfca1b4385876201cc1c243bd9e6e0fe41fa8f2b160e3c6a1d8cef9075f34ac0dd917b02ae538478343ad89fe397c1d4c1651e6900f601e9498874f1c1c791439f90fe53dc6c784292a150e660a79678872f542c6c74393a4c64e340dd4385a8763cca1c1c1f312250de60e8929884d707e413587d286cf1c8491c85a686b302fc358431b831e04f2166c0bf19ad09fe32181b70b55094e9b6840d07fe5b7a115c22b101d092ebe3823d83121aba10cc623237e4e7c10c421f809e4602106c64f0c2a5bd44fa89ed2736202c802888083df018c4a440e186ae094c0a6407791be038454b807715fa062c4be819f86d200ec6208062831725f40cf89b901c22a5c0c5963d0075067e03b8afd033e25f42b78062833f01dc57e8afb141607e455d818b29861d6c56a8af715da5a1491f418b80ee2bf40708a9706d225f203bc97d0076038454b828d033e25f4505864711be018c0c58afb14d60d0434d83670dd22bb440e90b900ee2d3c0979775030e4cc425e90c10a9e105c56a407792fa018c0c58afb033e282c0708a9714d60d9c323869b0dd220843ab834111be2bdc2748077137258fcaf0813905f9067e46f80e1152e25f4031803b03162bec146834115da159456a819f1372157c505864704d20cc410f93af05865dd410680dd049607bcb47421f941609a40fc8a6b15760634998821921821d1c57b875100ed067e1a0963f0272067cbba418b92fa038454b8a6b0d3600ec505818b13721e8c57a868b2595062e5058a6b0d365c72099c8712436415a070c0e115fa29ac57c9015103a1dcc4408aec81c325f45358af90d762aec07085bf047a26e40fd87d7063609cc3bb87570f62062c57d86fb2f9e282c1ac8ad50c7a087c57a8133217508f61c18a3f252e2bec0c5c31f15f22374505835904fe2bd2070ca6b05162be41c18a3f059a2bd40c589b9252e2bec18f838501c1062e1668af5070628fc0c5828f14d62be43eb831b21de205c0708afb0df63ebc505966104790b365358af9070628fc93089b90e121f5c18d818d21de423c40b8beb15f5062e535828b070628fc0c582cd0d561bec57d831f070a454c57a926106f10b362df8a0b14d62be455d96dd0fe61dcc6fc418b8d7e2be400d8137046214341668aed14160e4c0c586a32425062e2df8af90c7a006c57682310a1a29ac35d8abb15ee062c20b86a322322b521c9caf9141618f45358383147e1aec55d96df15ee13a40db83930fde062c2a28eea87272be41c18a3f0b822bd493089b906360d621c6c50d00350e164059005029a282a1c1c97d06ff0a6401d4379937207ec18f8abb2b5e43bc40b939a86b3282c5358a2d0479066654b84c11541019e2b681990abe0de403340e18d166032033c199164a0d642af9255104215b40338b210afe2b6430980e11429019e1bc8b2506b24954410881d0ee600ec3f0874d164a0d6419289c1017a49842df806686f35db41ac86e7103a42e43b98135063a02ba0ccc56f0abe15b45428ae31652105c59482ef172e06621bacd850702361a1a3d04d068d0d9637d9294833f067c17e435185660d2e27180b286931a1c27182c4868f)))) (q (q (ReplayFast.packedGroup 6 0x80c0ff829716ad05be1ed91fc82cb0c2c94440e5840603941974147869a09ec2748ec082571a7c137915504fe1f7c2f181928253571c3d5889682434a2400d86b082371a7c0db82dc81cb03444ea408fa7d600ec072808f00ee15c44fa826f0c7a193c37c835314ba018c19a9311102e0a842ab87870b7e0e1c94482df15520d640db84e91db1023e2b889f504de18f446186bf00c60cd4be3810b02fa023a072d3eb1559038e19e830480cb47dc334806481b709ec01540d98f8e20847f9407b9306256c049855f01b601ec4b2828b06aa0364926898c80f7036c03d895b0126262c4a4863d04de00ac13d9295131a0cd412782a112aa16fc0c3838d0d55036e03d898312b6024c2af898b0df61bbc4c68335275a202c86c90051102259406d8955030e58f425e893b126e151c2a485ef0509036e4ad898b00f61bec4c6824f1291028e29c801a80f7256c4c5898f0c724f5c1ae881d0ee601ec4b2831d2322493a03dc9491316263c31c895b04de028c1b9904f00f5036617780930abe260c8c888810ef21c148bf896b234a49fc03b4093812624ec06c80db0686260c4ad898b06ca263c31c835d0d36405440f875f0ed2038c4aa8b9105b601dc08493dd2f8e25ac614898081c70dccb1e40db92b6036436080931276262c4c683350c2a48fc40988170f621e1c4a4819b04de55a412783870b7e255416f828d067e0b0c91d82450d6103664c58965063a03644c7833923223fbc4ad40d992ca256cbd486fb01b2202c8028881130503664c693ad1315024e4c58331012625940fd895b21ce43bc40b8825202a263cbd486fb275a2632051c98b04e6082c13d802b0dfa263c4a4835f0662576c1b9895506823bea049c98b0126263c198861904e6256c34d8c8f2bb60d7405182df12aa24fc1a081870b7e48ec11186b0814726344c584332029024e4c5820b04f6024c4c68273012b1bec01540938662262c30c827304161ad44a4827b03f218f401580a300ee1a3495980e930d2086498688130942024c04a818d0b7e1d5c4b580d929861d6c37c8973131217cc9c2968908c6167ca0a84651e4103664c5863d06a61bb43fc91332ee6256a051c98b066218649d688130e9a1ec43b295692f0e06344b58feb130e17044c4864b0eb60d4c135408da46a498420486a3279501ee49d963d12a901be20680690966278c9b38481018500fe4cc802a807b0a04015c03f1cbe00ac7978f332a0600f40dd403f80563cbc625812f1e66083c2224033a7164bca015c52b00560ebc357402b9e6614ac015803d1cbe11140a592631e0e38e401f8f2b243e13dc2808f230066038c27192a680ab16bc246935e807f30cca1d8025081a53943594033989600ac9318e39271a363c01983f7243e464427b85010aee15d479184610c9e121c0c382f901b210a4181403d80564b143c780ed1bde055414e8f06806700ac79a803309ee13fc71c81211bde11140dd815502363c1c3ea82f080673cd401589810a56312c0198e3904963ccc6f7803f088900ce799802b0726498c6c78def088a06ec0aa80e52afa5d147838f2b05fe071c788402b8056363c02a8f2b16ce01bc01e802b1b1e00cc72f81650a4e018a019c03322f10156019917b00de3cbc019803d1c720ebc09d807b1df100ce11b802b1b1e542c01987310f7e1cbc0378f2f007a38e40238f330146015429a40338056363c063803d1c7200cc04680db021a203c6b58f1105a20b5c06a8def1cbe3b2ca7290352a0a5e74a6440db80de3cbc01e8e390056363c97a83ad022102360378f2f007a38e40158d8f02c605bc72f8e0f1e6901be0158d8f006601bc7958789025204ac6f78ef90056363c1bd81471e22058c72f406f807a38e40158d8f006601bc6f7808d1e6a036c0b18f1106f63be40958237101e1cbc3cd81bb018e0e7c1d340db80de1112046c06f0056363c0b2844480df00ac6c7806f1e6a05940b78e5f1e220dec0468ef880df036c0378e5e81b704a48bc803d1c7200ac6c78033018e518438384071e463c6c2829379093a35aa01ec02b1b1e05748bd802b1b1e036c6f780c702d600f403140db8056363c0ae83aa805700ac72f8f3301b638e40af81611e223cd40de8f2f00c613dc0e38f2b2afa0ebc17841c788da0fdc29a87b70f761c54ab18568837b00ac72f80db1c72058479a815f1e22013c79980ab295637bc0dd81552afa3c1c795846d00c61444b7e84b503ea0f1a06dcf330056397c0558c4b0212036c77c83af0102071c79795031bde0554783822106e206f2110c03b02ce1aa416481bd09b65d842ab41c78056397c79980db1df20ebcabe8f2b18960fdc03184f70a6a1edc394880f1bde5904939810a81b700ec799802b1cbe011403d80db2a063cbc09d8f2b2afa34ac0ab8f0705823a4c47a81c70e5e08dc08841c7a682334c1f68f1b173e3c8a09dc3f700c613dc55b811081b700ac72f807b05be00ec14c8f331bde06ec01a94912afa1cac3978f2b0e464e1c268813b01b6071a09dc0451052028c4648f232a423c6a06dc03b0066088203dc2df021200ec01982d305a23b2c0b382211e66312ca81824b00c500ae019813b045638e406d803b05323ccc03d808d1d263be40eb82e705a63b2c0e0802b26321aba115c13b01ba0114799807b011a526498c84eb1d263be426880631e5e) (q (ReplayFast.packedGroup 6 0x16c02e884d109e20dc30a83290ee220ba028c03300f500f6c11805900be12e4250803d27d6193c424884d105e06e4071882c807b01640108051009a017437e80650dfa00ec01e4065ac7a09f4015825110aa2212010c05b00b2014c026805d00be019425c80a30076059c0c9958120e60bfc14080210dfa03fc080816f02fb138c0c3416f80b21874a8282bf10c5040616a843681ff096c17d402180b20174c11805f0972107402980650146059c02d907305020bfc026849f1d4a00ec00f802127e648bc9ee943b0886096c9d7965d24761a94ac940a3a2b6019600e8065186605bc051805900ba017c25c982302fa031407a910706020a048be406582de016402f80650452521c25c817d09b9019602d801f01fe04040b780a300b2007402e805f0972608c0be8209198261e4a4a923506da017c02d805900ba61e420e805300a25a843278065108a176c13b8969198d05f6029804d0dfa1bbcc12416f80b20134027805f02fa05bc0b984b90ada018a070c01d18661544070416f80b6016400f805f030a05bc0808551097506164248059003a0174a5b901f050620b413982f482fb028c01d836a82df05f400e8c330da60312051c0a302dd05f644e86f10896521a0b7c04d009e05cc250805b00b2007c02e805f02de03fc418818d030a05f414141858d82017c0c283432f7e50ec187418d909221349a4861510261ec4b6b882e830b212402c801d203e37cc416416f809a013c0b9884900b2014c00f801d00ba58fc80f882d050609cc3a982f52632149c08d40a380b2007402e816f030a00ec4468281203e02ac0d58341014506160b7835300b6016402e805f109e212431c855f0942016c00f805f24aa208440e87b10e064244416963f01fe20c49a4884d02fb4a54bdf943b06dd05be1b486ef007b212401e882e829b110413b414184220b12090c86d2e36096c34382c48237018c03d40e184b60502055c85510d209a444240a38dfa00aa01ec05900ba09bc01e401b8df6028c00d8137059a218a051c6fb0d5d023e13d899b00550236be9803380662a040198a1f27d600cc03280e1011e0234aea8aaa811f2a8c50b812115dd023607093eb0ae2023c5528065006602aca8e83530236193c37980a315322ac4548868d098228b431091e5082a2aa44088725256e26ac0468a3481470484051816f15fd0486346831f2df1046e4fb8a0d144a0a2c18f868d098228b4806869f145102ae070808f2a3a0d4c2b8864f00ca00cc9f588bf021202ac4fb8a0d14520a2c18f868d09824ba2055c64f0ae222fc20e80e127d6023c552951d06a6019401986bf0212064c08d832d15622bfc5a1828b03fa1304055411b917e042420e817d0c520c6413d80c303ee5e9c08d8aa9160656dc4e8411b8d3e04841998269023621940738267146904864d589bb05160c7c34684c12019046e0db869f066609a413f8ec10b7e0d62070c033167902ae321869f036e53c492e83bf0eaa0992047c033167a00cc9f58aab00ca023c51680330bd602ac5098a772baa2c6a055c065011e28b40198a81097e0cb48a4408f80ca00cc9f5808f14562acc498892d15162c7c5a48b09163a0c7425f81b70c86160414586bb228e0b643bb877505c61f8440091550b5a1a441e085ce811f019401993eb15560c7c051808f142629dcbd0928281470c7c5368b03141a57548a382d910ca2bfc3bb82e104d21f8452092f71375023e34684bf22922a02032c033167a4fac0198aab00660c7c0328357011e57548a390ef102e028c19180411656097c7f68a4681470c7c8a390ef102e4a4c0208ac2811f00cc53d8da100cb00cc4f88a1700830d54145831f110204d403240338ae2193c04780330c2a0c7c02080a30df20d4c4f68a1b142a0a2c345813523f1028e13780a2808301041378033142a08340f740a3863e185435d863d03fa0d5c05140418066023c18f86150d7615c432786f906a6010431e81fd0147028c36386670cd603840a680ab0eee1ec43e696d708224282051c1fd0c7a1aec409880b0eae1ec4802955f2dae5afc05584a12ca901060478033023615c432786f906a61854020812101461ac42df831f17d60a8440585e90c6e401487389ee824306140478033063e15c432786f906a6185402086bf0242154c0fb85e9054216fc3588137044e5a5a0c2c08f0066193c35f841d0c52030c0fb8121863e2fac405900521ce27b2020c31f0081046e2b8864f0df20d4c18f86150ba20484020c2df070e1e04381939a8067018c2b8864f008200cc45f81090235045660580b282135cd486083db048e06fc794811522c100ce2b8864f0de60104a8e84f708c2042410d8553031a046cb9a90c125121a8c293816902be54541ca8253302606144cc8e5d1e2e3c7c6c683e9071600ca0c6c04107b6046e5418a21167204a459941098ae2010405184c510b62dc42ac84ec808354741a985710c9e023c9f586bf031a2a0c145816f03260104085885b2f8e0efc1ea8109020a0cbc64d8c23167253f431b869f02364dec4f285bf05b643b42d44193809a014c36498253045010635f864f0ae24fac0c6819302de2a0c0478b3903362864260817d033601044fe419b84de34041c08360832705bc4728af1062205f620e88bf02fa326a0c6c08f133205bc5108b39063a2194541417d834e) (ReplayFast.packedGroup 6 0xf9c1fb943b1f1100f602896b4804b0afc8f740159f3205fc0f38c7f007a00540599039038900560bf8f9903ce00f40d7858b18fe041472380d1004a0e74343805b0d5200547c7970f0f223e0201ecc7f01a238240828e4701aa00940bf839d05320ac4098805b0d5200547c7970f1f0209e439380f6806746c401e83b300f219fc278840f0d0217fc36080330aa218a4a02841d0d524b742a080ad009a5bc406384992a4e5a0c1a682c480f300f401985510c523fac20e807f00e201a403c81a301ce150415280c90692022432780c3040e0d32044c07900fe01c403480e70066150435785510df901e603f8069007a00cc31483b3280a46c47f59221011201e4013901f25ba5bc40d3806f0076573c390407f807a18a41d9940523623fac05696f129920234b41807925ba549c03f8496811b0ecc31491b1280a02b47f581a3011a175c1d986292362501405696f1007a013404d86a9019102b620684af009902368d885d7076618a4b7894c91fd6068c01e80330aa250148d8804d30f6026c064804f25ba1a8c80e82570486061c97e829b005500f601985510c520ecca0291b1007a1034257844b009a03f4044808d0d820d3c9b8888b17ce05245af408d9fd646c4206862907665014257804d01fa164c1a54079883a1afc32782ce807b00cc2718629076650147f596f1007a345415c8231076600cc7f58629280a5bc401e8d152362154403c80cd0dfa0afc0a240798bae61e201ec06901fa0bdc80f40338c520ecca0291b1083a117486f80cf203e1034c3c80270a8257d407e84f4804313dc298401faf8e590200dc52f09ee046a00cc12504ad003e03d800d8076003450f800f13ea06140c3836927d6288426280791402285430a8335003201da007c03b13da0c741aa800f1442008450a400f93da15bc37d92972fa2003c4cb8a01143a07ec30c87d70eee329450a400d801a006c00f8aab00762a046fc87770fc200cc046826d120224145409297167a00f459b869f2baa45548358fd6807b4a5c59e8a81017a00f2046ca8110ca2cdc00786fb017a2cf401ed5d5166100ce5408df90eee1d5c3a6835713925cbc046826115be2cdc324800f210606d4b3085d10df62cc459e95e51009007e006803b06d258f4540972f06b600f200dc335063a007c0c28aaa801b00ec006801b00660cd437d801f862e00ec55692232e61006e2b7803b001a00cc00f801b14ba06140c383691506131403c8a790c2a062c00cc12f0031006e2b7803b001a00cc00f846104de0d6c01e80ad0c96006c4d4929704de18f45568615017a2a9c3459153228203a440982df049a1ec43e986312ad207dc2df85b906b20d1a00dc64b06b609bcb33878510260e1c16f801b17d62ab201ec03b030a0da4146963d007a09ec78640ad86b609bc554812b025206dc2df8aa70df649840a3403384de003c2d196fd00562aa452e835304f604ac09485bf24c22a9a006c00d063a00cc802877f06ae09bc1c382df003500ce8a380f114f10036019800d01e22c9a006c31d04de0d5c0fe87770eae00340da8a831a022ce4325961502b100ce01986150652605419482ef0d7e451c0ad810b03161a3405686cd14f1071e15986b083870a34085400588d20012072c60b01c9023e37e808e837f1304b6041bd89920a5405941bb8da600aa0dcc6bd06820a340e141a78076084a06dc27301b5067e01d807a83372a4c5578aa1033212ac52e41978406109406141938c061bb482e418d84de00aa08ac4c522ea022c43a401d803a0452072c01d01c9061600e819e82e3007417e4079803a01e20b7c01d0429032600e80c882070074081413d803a0a5a09bc01d0ecd039e00e80e6804700740114121803a57e207fc01d13a9038e00e95be81c300746a04043803a010a060c01d046902be00e88ec8157007462040a3803a30fa03ec01d181501d600e8ba080cb00745ce4061803a437202fc01d16ad017600e8b4e80b700745044059803a274a029c01d1265014600e8924809f00744904031803a00c2026c01d00e900f635f810b0aad008609a8615247e202c86c9005015d007e01e86fb007600841b4963d04f600ec1b4963d0066444414c8995009a007c5038a05066a0a842df85c10df2280c2f986030b3e417415d81370d61007e019835b003e29a44d28615066a48fc0fc82a1102616fc2e0874d0df2299493385f300c10136500899515ba298c09481b702563b0c2e485c701824cc40e48d891d1205ec02280370f1a065a010c6fb00662a4c37d8033004200f40268a0705ca1b94534404d8df600cc010803d009a27ac02089fe809b2b746808a62807b1bec019875b06d2192c5498ae100fa2802010c335063a2a5200fc08d14cd007608d804d009e21b412d801f108200ec010801d043e0dc409086a7222e03fa00ec03b111a02ac02c805d0506007480f802b02a261fc11d40219082007c026804f0079007e03d805110da0084029801f003a01340278395028605c446d835311e201dc48b82b5115d014600f801d009a013c0a1807b0ade05ca01ec56f2cad008608d805900be12e4010856d00f5008601e98230c5a046c010801f003a57fc10f8849000e1b7409e80e0807b016c02c805d00be00f4028884920e60192028c03d00a2007c00e814300cb0084bb5405180b2017c25c803d00a2))) (q (q (ReplayFast.packedGroup 6 0x3c249ec4017803a1af400b804301a202ea021c017035200741a294b7058a010c25885551a1a14e4033805fa1c203d2021c345058a1a1c00b81a90d7a52dc02f80af013a113c04f8011008604f469786b1284a244a057d4b70aa20d141628687002e06a435e805f003a56c4317965d01e611644f180af1b5a1ac2079d41501e6527432e889c81e72ed41b740bb83521af41a28027296e18bc98c82c70d620d24771805b000a15544f1809d08b1005e35e94b7068a017c00b907d2af5017e0d281072af60b2c0f893190d6100be35e8345004e18bcc0e802f0c0641340e0402f8d7a0d14013862f0186080cbd380e5005a3202013c02f004e004200ed5b10df60d14862836d003a0594274401d8ada56c41a294b70c5e1af400e926100e6154402f86b103c60b2c0d2813d013e12bcaf995ea80bf52dc2b686bd0c5e0d14ad8801d24c201cc2a895e10d4e062402f809d1f6101ce35e85551a1a14e40e3810a803b5784860856d0d4a1a8c02f80290176065c101801d0352569c9d29652803b007403980f281eb13145ef8b71176a0e6a079d19b0bb60694abd40f1855e1aba074c6fb2489008e02686bd06820a3406d802281c709ec0c640df8576423a06ec3412bba04ca06ac4d10d825efc0cf804d0682415caad80dd0266526499395cf1fa65cbc06a40dd8682415c0d0964681ab0bfc4a88081060e059c01d80db00c6042c29184cb023a00449764093a5fa024a066d62b06ee0df4776402585660d2cb20400bae5e033401d827b02c6057c09c828d0d7a046c27b97c702e201dc2aa977501aa068c0ce817f01b610a42939415004a48ec358932700d25094aa6810900160f24a8882f306e90096352802504765824789811b09ee037406f815501e638cc5698efe81bf358c1798de881bb3bf40aa8de681b71a9c0a040d59e06055c0aa8d291bda570caa640cd82be1b6c01a97c700c503068f98022817b404494681ac817301f405690a881630cac2bb40998c1a081c10280e281270d34001408d851a0164195408989c6022a03fc3b927ba0eda005c0b902ae06446928cef199e002c68b407da3620ecc31490a908ba10349b5407982160adc43a405786c60a2c34d88888067485c019403f84f600fa026c11b23721b6c8f186bd017e0c9c15782bd0166045445b970300ed012e20f93b2801b003403140378d8206f200fc5f301310076a12842c8037014406040158a7e1504026401180fa007408582ab00b50016262811c800700440018e09000a391c03d811b007613dc0ca401189a200da001c01f000631347c74003803e000c7bd84eb1f29000e001801f09a20014723839d07e6004478380cd002a006c7a2812700960e0c7c08501071630541d18e6f08524c8a025cf9903b2074c7548edb057e562a00dc003019a31fc0ef81d703a23e647548edb045e05fc2d8824120a5004600a81db00223d1200ac01f09a20014723804719a61ef41f9801a802307740ea81cf1d523b6c15f80152399000e00f8f9509d63dec6a28003002210a42188f8900f602c408d40119f2a007c2738f8f09d63dec1f984d1000a391c08d84f707460044a37401f803e31fc11e40379f2a00d688a85568007000c6268003003f31fc0f14003800a0a247c78e47008e024c03185271f2a000c7c483ff173e02347bd803907e614d43db87bd0e52436c00f81108007001472380931f1e0a240318047243e04ec1fb8e6f0a6a1edc3de8729021a000c86d801f85c6007c7a24005823631fc01a80051f02147401b804b09a25c3c06e81230d5d012e01a8f8f09ee00dc7bd83f30a6a1ef43cd80390112012c02b8f8918ba12a4214950b17320f340e5827520fa3c1a02bc04b000a3e041ff9439009600d403b8037089647ca025c0351f1e13dc01b8f7b07e614d43db871b000a3e040448d4503663e24025847f019646dc07a404b8112544c6cc4037806a3e3c27b8089009610a409680371f11012e0028f81071e0ff401a8f8f09ee0ed402b8f8907ee14d43db804b2a163e5427582ac80af00147c0838f16e2404401a8b5b00961edc080807f04021872025c0791f2e024c6cc84f701121c6c38a92f30ad239bc36f815f02062f02002c0351f1e01e427b8089077e0fb429a87b70f2a03e41e28f7b071200147c48405006e216c1da4037888e110c30e400589ee022401a8f8f07da01e47cb85350f6e1e541e583c5071203e47bd87bd0f360efc82d8c7f000a12a425385c908523e64204810b076900d629c80bd006a3e247ca95032afa1d2a01acc7f01be022427b85171f02144401a804b039604f425080792bd6298c05e803b001e057c0c38ae31ee20d8c549403598fe00d401b8e091d520b1c804404b87d6012cb07805708521e74aa0951b1ef60e24b2f408980f6022403c8f9701b63e2423680d481b7022408040d59b3205740c14089a832503c03c92631f2e31fc0448f8908d211b47c08d99022e05a415981e08113503ca4c8c7f0112043c7c04089a4c601e47cb8c7f08de36640b4815d01ea02243f140c78416036a03ccc7f018e498ca4c941902c205ac62980f517323e3c7ca84eb00f2138c7bd803901aa01fc3de82c70166436c75482b303ae3d1206ad40f018f060c156816119c502f6629949903050236a1d80f48113542ca648631044a05dca41407f9f2a13dc7c7853500f3) (ReplayFast.packedGroup 6 0xec2bc83a108f6123c8558992807313141d98feb00720b1c96e40399fda0ecc31492ab03ca3fac80e84f71fd60ecc268853925ba0afc1608c4f18d231cc60d803907e601241bc405f80be0034ba7405f80be1bda02ec0330ae5015e19a8002804f0ca402b4017804e005a018c03101f603fa02cc07100d214f40b740539fda00ca013c6c1067e009a026cb2508a22c52022ce4f0d5e330408a8189086e1374b7f82a30891010e0c384c500510006000808e807f00044a7403580021bf2017c001069900ae0008b3c805300042ab402580022d02011c0011559007e0008a20803b00042ac40118002028411980830149002e0008092800b000437e803e8003067c0088341051a001400090570626155403a818680030014008800100ee155406a4001803a067c008828d0d7a00040858022800300440cf8341003e0004012800b00f50096008801f003a067c14686bd02ce15dc08580050022067c000855501b9007e0cf80110682001414686bd2ab641742aa8075016500760cf80110682007418480e8803b0004008819f068209ec002894b0d7a41741b4801d003e064c0c786cf045a254200fc011033e0d0482e83692bba0014af8804d02fa067c008834124763fe40f580bc803b00440cf834106d2577400295f1009e025a002c19f00220d048d386fb033e00440c38011000a08140088005040e067c1a093dd03721af4146823f234e18b49178001035a007400f901f089e01a4ac9811d0d4a48ea00fc00104f600440cf83412e5e06aa00ec0010022001413d8207033e0d048d386bd029e0c2405186a5003900160cf8011051a0d04002862d245e4f74000905d062602c4005929c800b067c008828d0682469c02e93dd000218b491780252bba486c35e818701da0c6c2658059037208fc06d80290886007cac986a524765264002806f0a4d00a60cf8011051a0d048d3805d27ba0004316922f004a577490d83190d7a036c0c3805304f60c8404080870372116406984e101ce1ac2012c19f00220a341a0805d01560004046800a802300a4008800d027d0046014865d26e204fc00086bd00c60e6401580110c5a095404f80350da6009413d823a804b15443698029033e1af431682550732053c32e813f2632009499394990d6201c401782a900fe4ce49df82c30d0e4b8c5da856d067500d6316819f0d7a053c0008121006a1b744da807902a25384993949906b200be4f195712b1d004601486bd07320004008855500864c9c7e9802f2e5e2542017c0010052004402193271fa65264015813f00c61af40cf83990aaa00d401786a50cba1b4416082552ca6509412c972f218a059c7864043802200a435e83990aaa000413d81cc806b02fc0429646805f00a432e813f00c600bc2aa819f0d7a053c0a18087073213dc9b886b11a42062410e8d5b19be01140e083370ec6074cb62402f8aaa067cb2f83bb0d62037caae4011805204fc031819f0d7a14e408584c5176a004435882b3056245bc8478b70802300a409f80630a7219740cf86bd002201e48f9955d2785004601586a500021b4c13d972f218a0042015c029027e018c32e819f0d7a013405a86ab0d5e00ac8d2810b011203c45ef9011278500ae0cf8029027e018c05a86af05d61aac0f9804d0d7a053c0a18087073204bc2aa862d04aa18d4015856d015a5bc424b802f288d00ae0cf804d006a0c5c03b800100562b8c4e68b29155e2a140fd82ec805f0004257827b276900ae0cf804d006a0c5c01580010a9500ae0cf804d006a0c5c0638001013a26a2014c02f013e00ac01480950da6275c057819f057a000417a94c90176010ca4c807b023605cc2b686b100ce16fc4d48aaf15422a4c63687b101b1010e0cf86bd00f2046a014c09f012a1af40d581810052083c04f8001035600ac04a818100521cec02194c9017601b42a8949900f6046c0b9856d00ce066a036c6cf033e000435e80a91a220974271835109d6067c31a80012eaa1af435882c70b7e169432f983b0fe619343b98749218a093419289028053000436e955d0be618b403980a71a2201b4014807f018214e408d40438086052c72d4095813e025205dc0bb00024aaa05dc09f0176184472c40bb813e00ac3698aab164a04d472e40af8d7a0a9a04fc0012e5d027680989a6810b1af429c81e280e7000435e80a9203e18b40bc405f8ade01ea021cf2503763bf2017c27b0003000408d402d81a253f4059401d819a0e041bd81e880230db477d8381019900060cf807b068a52dc31786bd004e005c000860d003a004402d8391083e02cc2aa8bab05724b7200ec60d068a52dc31786bd0052021421082490aaa131429c810b02620b1c35894d917bd005eb1f813902e10006ad886fb296e0d1400e80170d4e1a9493080010c6a00b40338073296e154403b95b10df600bc5948a8515c622043bd96a6805f047c18e94b70aa201dc9ec88c50bde07f438281bf142900b635e8aaf14ba2a8454984ab097a066405993dd056612c402f4001ab62005c3529261003a00bc37d83450c5e1af412a80c3000216e40fb8043155e2aac4fa8aa911422a9a00bc01d005e1af41a280272b621bec317801704aa030c00081f704060394862802d18be010c5578aab14ba2a8454989f51552159434d826f04c5010e8628067063a39a47b68b970e2e)) (q (ReplayFast.packedGroup 5 0x21d471380451f9601dc06b8ad3101e5c0c1f683f70e6201847de8fc50f7e0012007c11b001e01ec0018017023600d4012831700762ca45f5880b200a04bc0098aaf2d162a12009c31717d6202c86c88130e9a001c27b812f01d6061c09c833f008612f402d8015008a389c2a6817b008e035c407841b0832004a00bc00329c2005c00680350d5d005e00180bf0235000e0068003002e00d402b831d0045005e03d803b002e0002005c0f101650016034806b071e002c2cc80ad278654842e884d100420012005c38f28b247ec83295712b1a110cb0a88752829000603d800d001600d400d80e30001006e07189f48017003417780350015005619a821709b2217a002d52721f61672001c03500050006006803b0002005401d8005002f005c0314005801a001200ac03500ad0006006833f000200244f68271275a007a006c00d00f50046be180108013046c007801500ee046c0cf8009098a061c0158aab004e2a02004c4c5030e00240158ab500822a32004c98500c62614004801500ee13140c3803a80132a8c004832900550026004880b200a2a8c01583290ad5002600a80770056454c9498b2b00122b0a00ac02b0d1a005403d811b001a00ec59f801715560ca405b4015943e00ac4e492b3101601ec0068fd52a722cfa004c19f00363fac7f68009005a4aac00a84e305820b1c35f803300ba013463c40159fda00cc00d91b1242e4d7c00a801b2362485c9af804d1fda002401b803929921afc650805d195a2f245ca4015801200dc01c8feb034646c40f683b3007a13c402581310486005404d8030807b0c640168fed00123fac0d1804f0136039c017834880733fac0d183b30c520aa401e81190522132408280ee806f00b47f68009003618a42258053009a00e40248255006d012635f805d177a054c5b74039a362103401680530972032c00d804d089610e40048fed25563fac2ff803909b61a8c12180028073180c7f581a31fda0324048813f007215cc0b386eb00bd00e601785a6806f00bc44e402d9fd6068c8d881ed076618a4016939d09ea132402890a908ba033c00a402d9fd6068c8d881ed01f603f402880b88013485c00d91b11fda00cc9af828d0d823fac0d183b30c5200dc0c38051013203840618009057601f426d86af006a1bb418a813900f500267f581a3242e006c8d88fed00664d7c01b80e1076602640288187051a18a4032830d010204e422e84e3009a00241b3401b805a1b040e1802d0d8213141d992dd021605b4089803701160a4c8dd801b0dd600d2016c039098a46c42df83b31fd614e496e921723e650640d8802d02ea17fc30486bf166e) (ReplayFast.packedGroup 3 0x900f6018c000800d00f600ec0018007098a00a401a832700b21aac15e82e900090006005800300f600ec15e8013000200fc3574001801a000c03d803b00160af4009800f04120044000833f06d9004600882f08017002c006800f006a0a1c0594013801a00d2005c07b0076000c15b800d001e00d426e807b0076000c157800d006a0c9c340800b00321ab4146802f051e0a4415b800f018a00a400e814d026e01546f1400f80f6018c01d800f0dbe00d400b8003000e016419386ab01e20ba4002801d0052131408593f51786054c5ba400589ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43287 : (runProg 6 (evenMask 217) (s43287,get4 s43287 0) p43287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s43287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z6354,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z7132,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4234 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2011,Z6570,Z2011,Z2011⟩,⟨(R u121 Z2941 121),(R Z7397 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4657 u48 48) u112 112) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1479,Z5778,Z1479,Z1479⟩,⟨Z2198,Z6777,Z2198,Z2198⟩,⟨Z3325,(R Z7648 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6058,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6967 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3615,(R Z7753 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1907 117),Z6422,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z7166 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4306,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1305,(R (R (R Z5559 u48 48) u109 109) u112 112),Z1305,Z1305⟩,⟨Z2030,Z6644,Z2030,Z2030⟩,⟨(R u57 Z3015 57),Z7526,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4690,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1506 14),(R (R (R Z5817 u48 48) u109 109) u112 112),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2236 u123 123),Z6822,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3390,Z7670,Z3390,Z3390⟩⟩,⟨⟨Z897,Z5086,Z897,Z897⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨Z2609,Z7010,Z2609,Z2609⟩,⟨Z3675,(R Z7792 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1123,(R Z5378 u120 120),Z1123,Z1123⟩,⟨Z1959,Z6474,Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z7249,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4395 u48 48) u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1331,(R (R (R Z5680 u48 48) u109 109) u112 112),Z1331,Z1331⟩,⟨(R u57 Z2089 57),(R (R Z6700 u46 46) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7568,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4922 u15 15) u87 87) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1533,(R (R Z5852 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u124 Z2284 124),Z6845,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3501,Z7694,Z3501,Z3501⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5165 u48 48) u109 109) u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1773,(R Z6166 u64 64),Z1773,Z1773⟩,⟨Z2667,Z7062,Z2667,Z2667⟩,⟨Z3733,(R Z7832 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4150,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1152,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1152,Z1152⟩,⟨Z1977,(R Z6532 u64 64),Z1977,Z1977⟩,⟨Z2882,Z7343,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z421 65),Z4566,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1395 32),(R (R Z5736 u48 48) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2167,Z6742,Z2167,Z2167⟩,⟨(R Z3232 u64 64),(R Z7604 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z744,(R (R (R Z4962 u15 15) u91 91) u120 120),Z744,Z744⟩,⟨Z1564,Z5994,Z1564,Z1564⟩,⟨Z2412,(R Z6883 u64 64),Z2412,Z2412⟩,⟨Z3568,(R Z7731 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z6246,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7109,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1070 u87 87),(R Z5267 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1860 68),Z6374,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z7136 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4250 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z5502 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,(R Z6600 u64 64),Z2016,Z2016⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7503,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z493,(R (R Z4665 u48 48) u112 112),Z493,Z493⟩,⟨Z1487,(R Z5784 u120 120),Z1487,Z1487⟩,⟨Z2212,Z6798,Z2212,Z2212⟩,⟨Z3341,Z7652,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6074,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6973,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,(R Z7758 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R Z5303 u87 87) u120 120),Z1108,Z1108⟩,⟨Z1924,(R Z6446 u64 64),Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R Z7171 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4341 u48 48) u91 91) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1311,(R (R Z5567 u48 48) u112 112),Z1311,Z1311⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z6658 u46 46),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u124 Z3098 124),(R Z7530 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4706,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1510 14),(R (R (R Z5822 u48 48) u109 109) u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2241 u123 123),Z6826,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3422,Z7676,Z3422,Z3422⟩⟩,⟨⟨Z908,(R (R Z5108 u48 48) u112 112),Z908,Z908⟩,⟨Z1743,Z6129,Z1743,Z1743⟩,⟨Z2634,(R Z7023 u46 46),Z2634,Z2634⟩,⟨Z3691,Z7800,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4108 u15 15) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,(R (R Z5397 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1964,(R Z6490 u64 64),Z1964,Z1964⟩,⟨(R u53 Z2822 53),Z7259,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4414,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1339 u122 122),(R (R (R Z5689 u48 48) u112 112) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2119 121),Z6719,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7576,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R Z1548 u96 96),(R Z5864 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2318 u46 46),(R Z6855 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3528,Z7700,Z3528,Z3528⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R (R Z5174 u48 48) u112 112) u120 120),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1789,Z6194,Z1789,Z1789⟩,⟨Z2673,(R Z7067 u64 64),Z2673,Z2673⟩,⟨Z3739,(R Z7842 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4176 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1184 32),(R Z5462 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1982,Z6540,Z1982,Z1982⟩,⟨(R u57 Z2917 57),Z7353,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4594 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 Z1435 124),(R Z5748 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2177,(R Z6747 u64 64),Z2177,Z2177⟩,⟨Z3237,(R Z7622 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z748,(R Z4977 u15 15),Z748,Z748⟩,⟨Z1595,Z6010,Z1595,Z1595⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6900 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3575,Z7736,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5208 u87 87) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z6258,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7113,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1088,Z1088⟩,⟨Z1871,Z6394,Z1871,Z1871⟩,⟨Z2753,(R Z7151 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z225,Z4266,Z225,Z225⟩,⟨(R u121 Z1271 121),(R Z5528 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2022,(R Z6614 u46 46),Z2022,Z2022⟩,⟨(R u57 Z2954 57),Z7510,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z4669 u48 48) u112 112),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1497,(R (R Z5796 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2219,Z6806,Z2219,Z2219⟩,⟨Z3355,(R Z7659 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z882,(R Z5050 u15 15),Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z6086 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6988 u46 46),Z2576,Z2576⟩,⟨Z3637,(R Z7763 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4060 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z5333 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1937,Z6454,Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z7221,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z304 u8 8),(R Z4346 u91 91),(R Z304 u8 8),(R Z304 u8 8)⟩,⟨Z1316,(R Z5573 u120 120),Z1316,Z1316⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6670 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7540,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4715 u120 120),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),Z6833,(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,⟨Z3430,(R Z7683 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z915,(R (R Z5131 u48 48) u112 112),Z915,Z915⟩,⟨Z1750,Z6142,Z1750,Z1750⟩,⟨Z2646,(R Z7035 u64 64),Z2646,Z2646⟩,⟨Z3710,Z7806,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4120 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R (R Z5402 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1969,Z6498,Z1969,Z1969⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7292 u64 64),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4498 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,Z5696,Z1347,Z1347⟩,⟨Z2136,(R Z6727 u46 46),Z2136,Z2136⟩,⟨Z3199,Z7586,Z3199,Z3199⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4937 u15 15) u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5958,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2391,(R Z6870 u46 46),Z2391,Z2391⟩,⟨Z3536,(R Z7704 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z978 4),(R Z5183 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1797,Z6206,Z1797,Z1797⟩,⟨(R u124 Z2694 124),(R Z7091 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3763,(R Z7852 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4194 u87 87) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1193 32),(R Z5472 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1998,Z6550,Z1998,Z1998⟩,⟨(R u57 Z2921 57),(R Z7366 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,(R (R (R Z4624 u48 48) u109 109) u112 112),Z440,Z440⟩,⟨Z1469,(R Z5766 u109 109),Z1469,Z1469⟩,⟨(R Z2186 u122 122),(R Z6763 u64 64),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3257,Z7637,Z3257,Z3257⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z5004 u15 15) u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R (R Z1603 u87 87) u96 96),Z6022,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2447,(R Z6916 u64 64),Z2447,Z2447⟩,⟨Z3589,(R Z7740 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z6274,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z7118,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,(R (R Z5290 u87 87) u109 109),Z1098,Z1098⟩,⟨(R u53 Z1888 53),Z6410,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),(R Z7159 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z257,(R (R Z4288 u48 48) u112 112),Z257,Z257⟩,⟨Z1288,(R Z5547 u120 120),Z1288,Z1288⟩,⟨Z2026,Z6630,Z2026,Z2026⟩,⟨(R u57 Z3011 57),(R Z7518 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4676,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1501 32),(R (R Z5801 u48 48) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2226,(R Z6814 u46 46),Z2226,Z2226⟩,⟨Z3375,Z7665,Z3375,Z3375⟩⟩,⟨⟨Z890,(R Z5071 u87 87),Z890,Z890⟩,⟨(R u65 Z1703 65),(R Z6098 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,(R Z7000 u64 64),Z2598,Z2598⟩,⟨Z3645,(R Z7768 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4080 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,Z5339,Z1119,Z1119⟩,⟨Z1952,Z6466,Z1952,Z1952⟩,⟨(R u53 Z2808 53),(R Z7237 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z316,(R Z4368 u91 91),Z316,Z316⟩,⟨Z1322,(R (R Z5656 u48 48) u112 112),Z1322,Z1322⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6690 u46 46),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7562 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z639,(R Z4907 u15 15),Z639,Z639⟩,⟨Z1518,(R (R Z5845 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u124 Z2271 124),Z6839,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3489,Z7688,Z3489,Z3489⟩⟩,⟨⟨Z938,(R (R Z5150 u48 48) u112 112),Z938,Z938⟩,⟨Z1762,(R Z6154 u46 46),Z1762,Z1762⟩,⟨(R Z2661 u123 123),Z7056,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3726,(R Z7817 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4130 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1141,Z5417,Z1141,Z1141⟩,⟨Z1973,(R Z6518 u46 46),Z1973,Z1973⟩,⟨Z2872,Z7333,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4526 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R (R (R Z5725 u48 48) u109 109) u112 112),Z1363,Z1363⟩,⟨(R Z2161 u46 46),Z6737,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3206 u122 122),(R Z7593 u46 46),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4955 u15 15) u91 91),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 Z1557 32),Z5982,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6878 u46 46),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3543,(R Z7722 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5193 u87 87) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,Z6222,Z1805,Z1805⟩,⟨(R u124 Z2707 124),(R Z7103 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4214 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2007,Z6560,Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z7392 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z470,(R (R Z4653 u48 48) u112 112),Z470,Z470⟩,⟨Z1473,(R (R (R Z5770 u48 48) u112 112) u120 120),Z1473,Z1473⟩,⟨Z2190,Z6770,Z2190,Z2190⟩,⟨(R Z3263 u123 123),(R Z7642 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z756 u80 80),(R Z5010 u15 15),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 Z1611 32),Z6034,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6961,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3595,Z7745,Z3595,Z3595⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5234 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z6286,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z7126,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1059 117),(R Z5262 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z6358,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z7133 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4238 u87 87) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5492 u48 48) u91 91) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2012,Z6574,Z2012,Z2012⟩,⟨(R u121 Z2942 121),Z7495,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z490,(R (R (R Z4658 u48 48) u112 112) u120 120),Z490,Z490⟩,⟨Z1481,(R Z5779 u120 120),Z1481,Z1481⟩,⟨Z2204,(R Z6778 u64 64),Z2204,Z2204⟩,⟨Z3331,Z7649,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5029 u15 15) u48 48) u109 109) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6062,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3616,(R Z7755 u46 46),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1104,Z1104⟩,⟨(R u117 Z1909 117),Z6425,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),(R Z7167 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4314 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1308,(R (R Z5562 u109 109) u120 120),Z1308,Z1308⟩,⟨Z2033,Z6646,Z2033,Z2033⟩,⟨(R u124 Z3095 124),(R Z7527 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4692,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R (R (R Z5818 u48 48) u109 109) u112 112),Z1507,Z1507⟩,⟨(R Z2238 u123 123),Z6823,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3413,(R Z7672 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z899,Z5087,Z899,Z899⟩,⟨Z1734,Z6121,Z1734,Z1734⟩,⟨(R Z2610 u122 122),Z7013,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3683,(R (R Z7793 u46 46) u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u15 15),Z88,Z88⟩,⟨Z1124,(R (R Z5383 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1961,(R Z6478 u46 46),Z1961,Z1961⟩,⟨(R u53 Z2819 53),Z7251,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z332 u87 87),(R (R Z4396 u48 48) u112 112),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R Z1336 u122 122),(R (R Z5683 u109 109) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2095 57),Z6702,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3158,Z7569,Z3158,Z3158⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4923 u15 15) u87 87),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1535,(R Z5853 u120 120),Z1535,Z1535⟩,⟨(R Z2290 u112 112),Z6846,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3503,Z7695,Z3503,Z3503⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5168 u109 109) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1782,(R Z6168 u64 64),Z1782,Z1782⟩,⟨Z2669,(R Z7064 u46 46),Z2669,Z2669⟩,⟨Z3735,(R Z7837 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4162 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1153,Z1153⟩,⟨Z1978,Z6533,Z1978,Z1978⟩,⟨(R Z2883 u64 64),Z7347,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4574 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1399 32),(R (R Z5737 u48 48) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2169,(R Z6744 u46 46),Z2169,Z2169⟩,⟨(R Z3233 u64 64),Z7606,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z745,(R Z4967 u15 15),Z745,Z745⟩,⟨Z1566,Z5998,Z1566,Z1566⟩,⟨Z2413,Z6889,Z2413,Z2413⟩,⟨Z3569,(R Z7732 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5202 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,Z6250,Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z7110,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R (R (R Z5270 u48 48) u87 87) u112 112),Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z6377,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R Z7141 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4252 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R (R Z5504 u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2018,Z6602,Z2018,Z2018⟩,⟨(R u57 Z2951 57),Z7506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4666 u48 48) u112 112),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1490,(R Z5785 u120 120),Z1490,Z1490⟩,⟨Z2215,Z6800,Z2215,Z2215⟩,⟨Z3351,Z7654,Z3351,Z3351⟩⟩,⟨⟨Z859,(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),Z859,Z859⟩,⟨(R u1 Z1663 1),Z6077,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,⟨Z3632,(R Z7759 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3958 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R (R Z5308 u87 87) u120 120),Z1110,Z1110⟩,⟨Z1925,Z6449,Z1925,Z1925⟩,⟨(R u117 Z2786 117),(R Z7172 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z281,(R (R (R Z4342 u48 48) u91 91) u112 112),Z281,Z281⟩,⟨Z1313,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1313,Z1313⟩,⟨(R (R Z2056 u8 8) u48 48),Z6662,(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),Z7531,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1511 32),(R (R Z5824 u109 109) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2242,(R Z6828 u64 64),Z2242,Z2242⟩,⟨Z3424,(R Z7677 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z911,(R Z5111 u120 120),Z911,Z911⟩,⟨Z1744,Z6130,Z1744,Z1744⟩,⟨Z2635,(R Z7026 u64 64),Z2635,Z2635⟩,⟨Z3692,Z7801,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4114 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,(R (R Z5398 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1965,(R Z6492 u64 64),Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z7279 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4474,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1340 u122 122),(R (R Z5691 u48 48) u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2123 121),Z6721,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7577 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R Z4932 u15 15) u87 87),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5865 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2319 u46 46),(R Z6862 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3530,(R Z7701 u46 46),Z3530,Z3530⟩⟩,⟨⟨Z970,(R (R Z5176 u48 48) u112 112),Z970,Z970⟩,⟨Z1790,Z6196,Z1790,Z1790⟩,⟨Z2678,Z7083,Z2678,Z2678⟩,⟨Z3741,(R (R Z7845 u46 46) u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4182,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1186,Z1186⟩,⟨Z1984,Z6542,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z7356,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4596 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1436 124),(R (R Z5754 u48 48) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2180,Z6752,Z2180,Z2180⟩,⟨Z3245,Z7630,Z3245,Z3245⟩⟩,⟨⟨Z749,(R (R (R Z4995 u15 15) u48 48) u112 112),Z749,Z749⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z6014 u46 46),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2444,Z6904,Z2444,Z2444⟩,⟨Z3577,(R Z7737 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5211 u87 87) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z6262,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z7114 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,(R (R Z5281 u87 87) u120 120),Z1090,Z1090⟩,⟨(R u53 Z1874 53),(R Z6398 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z7152,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z4274,Z228,Z228⟩,⟨(R u121 Z1279 121),(R (R Z5535 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2023,Z6618,Z2023,Z2023⟩,⟨(R u57 Z2955 57),(R Z7511 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z523,(R (R Z4670 u48 48) u112 112),Z523,Z523⟩,⟨Z1498,(R (R Z5797 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2220,Z6808,Z2220,Z2220⟩,⟨Z3357,Z7661,Z3357,Z3357⟩⟩,⟨⟨Z885,(R (R Z5053 u15 15) u120 120),Z885,Z885⟩,⟨(R u65 Z1694 65),Z6090,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6995,Z2581,Z2581⟩,⟨Z3641,(R Z7764 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4062 u15 15) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,Z5334,Z1116,Z1116⟩,⟨(R Z1945 u46 46),Z6456,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2805 u120 120),Z7228,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R Z4350 u91 91),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1317,(R Z5582 u120 120),Z1317,Z1317⟩,⟨(R Z2078 u112 112),(R Z6674 u46 46),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7546,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u14 Z608 14),(R Z4718 u120 120),(R u14 Z608 14),(R u14 Z608 14)⟩,⟨(R u32 Z1515 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6834,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3451,(R (R Z7684 u46 46) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z916,Z5133,Z916,Z916⟩,⟨Z1755,Z6146,Z1755,Z1755⟩,⟨Z2649,(R Z7036 u64 64),Z2649,Z2649⟩,⟨Z3713,(R Z7807 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4122 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z5407,Z1135,Z1135⟩,⟨Z1970,Z6502,Z1970,Z1970⟩,⟨Z2865,Z7326,Z2865,Z2865⟩⟩,⟨⟨(R Z384 u80 80),Z4506,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1349,Z5708,Z1349,Z1349⟩,⟨Z2151,Z6732,Z2151,Z2151⟩,⟨Z3200,(R Z7587 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4940 u15 15),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6873 u64 64),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3538,Z7706,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z980 4),Z5186,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,Z6210,Z1799,Z1799⟩,⟨(R u124 Z2700 124),(R Z7094 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4198 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1197 32),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2000,Z6552,Z2000,Z2000⟩,⟨(R u57 Z2922 57),(R Z7369 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4634 u109 109) u120 120),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1470,(R Z5767 u109 109),Z1470,Z1470⟩,⟨(R Z2187 u122 122),Z6767,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3258 u123 123),(R Z7639 u46 46),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z753 u80 80),(R (R (R Z5005 u15 15) u48 48) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z6026 u64 64),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6931 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3591,Z7742,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5221 u87 87) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R Z6278 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z7119,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1100,Z1100⟩,⟨(R u53 Z1891 53),Z6412,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),Z7160,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z258,Z4290,Z258,Z258⟩,⟨Z1299,Z5549,Z1299,Z1299⟩,⟨Z2027,Z6634,Z2027,Z2027⟩,⟨(R u57 Z3012 57),Z7520,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z541,(R Z4678 u120 120),Z541,Z541⟩,⟨(R u32 Z1502 32),(R Z5803 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2228,Z6818,Z2228,Z2228⟩,⟨Z3382,(R Z7666 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z891,(R Z5072 u87 87),Z891,Z891⟩,⟨Z1706,(R Z6100 u64 64),Z1706,Z1706⟩,⟨Z2602,(R Z7005 u46 46),Z2602,Z2602⟩,⟨Z3647,(R Z7781 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4088 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1120,(R (R Z5356 u48 48) u112 112),Z1120,Z1120⟩,⟨Z1954,Z6469,Z1954,Z1954⟩,⟨(R u53 Z2809 53),Z7238,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z322,Z4382,Z322,Z322⟩,⟨Z1325,(R (R Z5665 u48 48) u112 112),Z1325,Z1325⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6694 u46 46),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7565 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4914 u15 15) u48 48) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u14 Z1519 14),(R (R Z5846 u48 48) u112 112),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u124 Z2276 124),Z6841,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3491,Z7691,Z3491,Z3491⟩⟩,⟨⟨Z940,(R Z5153 u120 120),Z940,Z940⟩,⟨Z1763,Z6158,Z1763,Z1763⟩,⟨(R Z2663 u123 123),Z7057,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3727,(R Z7822 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4134,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1143,(R Z5421 u91 91),Z1143,Z1143⟩,⟨Z1974,Z6522,Z1974,Z1974⟩,⟨Z2878,Z7337,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4528 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R (R Z5732 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2163,Z6738,Z2163,Z2163⟩,⟨(R Z3207 u122 122),(R Z7596 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u32 Z1558 32),Z5986,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6879 u46 46),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3550,(R Z7727 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z987 4),(R Z5194 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,Z6226,Z1808,Z1808⟩,⟨(R Z2715 u120 120),(R Z7106 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4222 u87 87) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2008,Z6562,Z2008,Z2008⟩,⟨(R u57 Z2929 57),(R Z7393 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z476,(R (R Z4654 u48 48) u112 112),Z476,Z476⟩,⟨Z1474,(R (R Z5772 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2194,Z6773,Z2194,Z2194⟩,⟨(R u124 Z3291 124),Z7643,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z811,(R Z5012 u15 15),Z811,Z811⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6038,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R Z2452 u112 112),Z6964,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3596,(R Z7747 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z6290 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z7127 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),(R Z5263 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z6362,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z7134,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4240 u87 87) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1235,Z1235⟩,⟨Z2013,(R Z6586 u46 46),Z2013,Z2013⟩,⟨(R u121 Z2943 121),Z7501,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4659 u48 48) u112 112) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1484,Z5781,Z1484,Z1484⟩,⟨Z2207,Z6794,Z2207,Z2207⟩,⟨Z3337,Z7650,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6066,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6971,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3617,Z7756,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z5299 u87 87) u120 120),Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z6426,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R Z7168 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,(R Z4322 u91 91),Z277,Z277⟩,⟨Z1309,(R Z5564 u109 109),Z1309,Z1309⟩,⟨Z2036,(R Z6650 u64 64),Z2036,Z2036⟩,⟨(R u124 Z3096 124),Z7528,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4694 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1508 14),(R (R (R (R Z5819 u48 48) u109 109) u112 112) u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2239 u123 123),Z6824,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3417,(R Z7674 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z901,(R Z5091 u91 91),Z901,Z901⟩,⟨Z1735,Z6122,Z1735,Z1735⟩,⟨(R Z2611 u122 122),(R Z7015 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3684,(R Z7795 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4104 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,(R (R (R Z5390 u48 48) u109 109) u112 112),Z1125,Z1125⟩,⟨Z1962,Z6486,Z1962,Z1962⟩,⟨(R u53 Z2820 53),Z7252,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z333 u87 87),Z4398,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R Z1337 u122 122),(R (R Z5687 u48 48) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2112 121),(R Z6706 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7571,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4925 u15 15) u87 87),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1544,Z5856,Z1544,Z1544⟩,⟨Z2310,(R Z6847 u64 64),Z2310,Z2310⟩,⟨Z3505,(R Z7696 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5172 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,Z6182,Z1787,Z1787⟩,⟨Z2670,Z7065,Z2670,Z2670⟩,⟨Z3737,(R (R Z7839 u46 46) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4166,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,(R Z5458 u91 91),Z1155,Z1155⟩,⟨Z1979,Z6534,Z1979,Z1979⟩,⟨(R u57 Z2914 57),(R Z7349 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4584,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1405 32),(R Z5743 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2173,Z6745,Z2173,Z2173⟩,⟨(R Z3234 u64 64),(R Z7619 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z746,(R (R (R Z4972 u15 15) u48 48) u112 112),Z746,Z746⟩,⟨Z1568,Z6002,Z1568,Z1568⟩,⟨Z2415,Z6895,Z2415,Z2415⟩,⟨Z3570,Z7733,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5206 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,Z6254,Z1817,Z1817⟩,⟨(R u53 Z2726 53),Z7111,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R (R Z5273 u87 87) u120 120),Z1082,Z1082⟩,⟨(R u68 Z1863 68),(R Z6386 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R Z7144 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4254 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),(R (R Z5505 u91 91) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2020,Z6606,Z2020,Z2020⟩,⟨(R u57 Z2952 57),(R Z7508 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4667 u48 48) u112 112),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1495,Z5788,Z1495,Z1495⟩,⟨Z2216,Z6803,Z2216,Z2216⟩,⟨Z3352,(R Z7656 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z864,(R (R (R Z5040 u15 15) u48 48) u112 112),Z864,Z864⟩,⟨(R u1 Z1666 1),Z6078,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2574,(R Z6978 u46 46),Z2574,Z2574⟩,⟨Z3633,Z7760,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,(R (R Z5309 u87 87) u120 120),Z1113,Z1113⟩,⟨Z1928,Z6450,Z1928,Z1928⟩,⟨(R u117 Z2787 117),(R Z7187 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R (R (R Z4343 u48 48) u91 91) u112 112),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1314,(R (R Z5570 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2057,Z6664,Z2057,Z2057⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z7533,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4713 u120 120),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5831 u109 109),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2244,Z6829,Z2244,Z2244⟩,⟨Z3425,(R Z7678 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z913,Z5127,Z913,Z913⟩,⟨Z1746,Z6134,Z1746,Z1746⟩,⟨Z2639,(R Z7030 u64 64),Z2639,Z2639⟩,⟨Z3696,(R Z7802 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4116 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1130,Z1130⟩,⟨Z1966,Z6494,Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z7282 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4486 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1344,(R (R Z5692 u48 48) u112 112),Z1344,Z1344⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3183 u46 46),Z7578,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5868,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2320 u46 46),(R Z6865 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3531,Z7702,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5177 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1793,Z6198,Z1793,Z1793⟩,⟨Z2679,Z7087,Z2679,Z2679⟩,⟨Z3750,(R (R Z7850 u46 46) u64 64),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4186,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1187 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1986,Z6546,Z1986,Z1986⟩,⟨(R u57 Z2919 57),(R Z7358 u46 46),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4606 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5761 u48 48) u109 109) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2183 u122 122),Z6754,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3246,Z7633,Z3246,Z3246⟩⟩,⟨⟨Z750,(R Z5000 u15 15),Z750,Z750⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z6018,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2445,Z6907,Z2445,Z2445⟩,⟨Z3579,Z7738,Z3579,Z3579⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z6266,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z7115,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R (R (R (R Z5285 u48 48) u87 87) u109 109) u112 112),Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z6402,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z7154 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4282 u109 109),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2024,Z6622,Z2024,Z2024⟩,⟨(R u57 Z2956 57),Z7514,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z526,(R (R Z4671 u48 48) u112 112),Z526,Z526⟩,⟨Z1499,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1499,Z1499⟩,⟨Z2222,Z6812,Z2222,Z2222⟩,⟨Z3359,Z7662,Z3359,Z3359⟩⟩,⟨⟨Z887,(R Z5062 u87 87),Z887,Z887⟩,⟨(R u65 Z1698 65),Z6092,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6996,Z2582,Z2582⟩,⟨Z3642,(R (R Z7765 u46 46) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4064 u15 15) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1117,(R Z5336 u120 120),Z1117,Z1117⟩,⟨(R Z1948 u46 46),Z6458,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z7232,Z2806,Z2806⟩⟩,⟨⟨Z309,(R (R Z4354 u91 91) u120 120),Z309,Z309⟩,⟨Z1319,(R Z5583 u120 120),Z1319,Z1319⟩,⟨(R Z2079 u120 120),Z6678,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7553 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4732,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5842 u48 48) u112 112),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R Z6835 u46 46),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3456,(R Z7686 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z917,Z5136,Z917,Z917⟩,⟨Z1760,Z6150,Z1760,Z1760⟩,⟨Z2658,Z7043,Z2658,Z2658⟩,⟨Z3719,(R Z7812 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4124 u87 87),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1136,Z5411,Z1136,Z1136⟩,⟨Z1971,Z6506,Z1971,Z1971⟩,⟨Z2869,(R Z7331 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z387,Z4510,Z387,Z387⟩,⟨Z1352,(R (R Z5710 u48 48) u112 112),Z1352,Z1352⟩,⟨(R Z2157 u46 46),Z6734,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3204,Z7591,Z3204,Z3204⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u32 Z1554 32),Z5974,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6874 u46 46),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3539,(R Z7714 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z982 4),(R Z5188 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z6214,Z1802,Z1802⟩,⟨(R u124 Z2701 124),Z7095,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4206 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1200 32),(R Z5476 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2003,(R Z6554 u46 46),Z2003,Z2003⟩,⟨(R u57 Z2926 57),(R Z7384 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4650 u48 48) u112 112),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1471,(R (R Z5768 u48 48) u112 112),Z1471,Z1471⟩,⟨(R Z2188 u122 122),Z6768,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3259 u123 123),Z7640,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z754 u80 80),(R Z5006 u15 15),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1607 32),(R Z6028 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6953,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3593,Z7743,Z3593,Z3593⟩⟩,⟨⟨Z1018,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1018,Z1018⟩,⟨(R u4 Z1834 4),(R Z6280 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z7122,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1101,Z1101⟩,⟨(R u117 Z1900 117),Z6414,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z7162 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,Z4291,Z264,Z264⟩,⟨Z1300,Z5550,Z1300,Z1300⟩,⟨Z2028,(R Z6638 u46 46),Z2028,Z2028⟩,⟨(R u57 Z3013 57),Z7522,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4679 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5807 u120 120),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2230,Z6819,Z2230,Z2230⟩,⟨Z3385,Z7667,Z3385,Z3385⟩⟩,⟨⟨Z892,Z5074,Z892,Z892⟩,⟨Z1712,Z6106,Z1712,Z1712⟩,⟨(R Z2607 u122 122),(R Z7008 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3651,(R Z7783 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4092 u15 15) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,(R (R Z5366 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1955,Z6470,Z1955,Z1955⟩,⟨(R u53 Z2810 53),Z7242,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4393 u48 48) u112 112),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1326,Z5670,Z1326,Z1326⟩,⟨Z2083,(R (R Z6697 u46 46) u64 64),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7566 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4917 u15 15) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u14 Z1520 14),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u124 Z2278 124),Z6842,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3495,Z7692,Z3495,Z3495⟩⟩,⟨⟨Z941,Z5156,Z941,Z941⟩,⟨Z1764,Z6160,Z1764,Z1764⟩,⟨(R Z2665 u123 123),Z7058,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3729,(R (R Z7829 u46 46) u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4142,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1146,Z1146⟩,⟨Z1975,Z6526,Z1975,Z1975⟩,⟨(R Z2880 u64 64),(R Z7339 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4561 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,(R (R Z5733 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2164,Z6739,Z2164,Z2164⟩,⟨(R Z3209 u122 122),Z7599,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z742,(R (R Z4960 u15 15) u91 91),Z742,Z742⟩,⟨(R u32 Z1560 32),Z5990,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z6880 u46 46) u64 64),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3563,(R Z7728 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z989 4),(R Z5199 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,Z6238,Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z7107,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R (R Z5488 u48 48) u91 91) u112 112),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2009,(R Z6566 u64 64),Z2009,Z2009⟩,⟨(R u121 Z2939 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z482,(R (R Z4655 u48 48) u112 112),Z482,Z482⟩,⟨Z1475,(R (R Z5773 u48 48) u112 112),Z1475,Z1475⟩,⟨Z2195,(R Z6775 u46 46),Z2195,Z2195⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7646,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5014 u15 15) u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6050,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,⟨Z3613,Z7748,Z3613,Z3613⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5256 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R Z6292 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z7128,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),(R Z5266 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z6370,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7135,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4246 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z5498 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2014,(R Z6598 u64 64),Z2014,Z2014⟩,⟨(R u121 Z2944 121),Z7502,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4660 u48 48) u112 112) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1485,Z5782,Z1485,Z1485⟩,⟨Z2210,Z6796,Z2210,Z2210⟩,⟨Z3339,(R Z7651 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5036 u15 15) u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6070,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,Z7757,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3930,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5302 u87 87),Z1107,Z1107⟩,⟨(R Z1919 u109 109),Z6442,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2784 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4330 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1310,(R (R Z5566 u48 48) u112 112),Z1310,Z1310⟩,⟨(R (R Z2052 u8 8) u48 48),Z6654,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u124 Z3097 124),Z7529,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4702,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,(R (R (R Z5821 u48 48) u109 109) u112 112),Z1509,Z1509⟩,⟨(R Z2240 u123 123),(R Z6825 u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3420,Z7675,Z3420,Z3420⟩⟩,⟨⟨Z903,(R (R (R Z5095 u48 48) u91 91) u112 112),Z903,Z903⟩,⟨Z1736,Z6126,Z1736,Z1736⟩,⟨Z2623,(R Z7021 u64 64),Z2623,Z2623⟩,⟨Z3689,Z7797,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4106 u15 15) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,(R (R Z5393 u109 109) u120 120),Z1126,Z1126⟩,⟨Z1963,(R Z6489 u64 64),Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R Z7256 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4406 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1338 u122 122),(R (R Z5688 u48 48) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2117 121),(R Z6710 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3180 u64 64),(R Z7574 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z4926 u15 15) u87 87),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5859 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2316 u46 46),(R Z6852 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3527,Z7699,Z3527,Z3527⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5173 u48 48) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1788,Z6186,Z1788,Z1788⟩,⟨Z2672,Z7066,Z2672,Z2672⟩,⟨Z3738,(R Z7841 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4174 u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R Z5459 u91 91),Z1182,Z1182⟩,⟨Z1981,Z6538,Z1981,Z1981⟩,⟨(R u57 Z2916 57),(R Z7352 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4593 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1418 u12 12) u60 60),Z5745,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2175,Z6746,Z2175,Z2175⟩,⟨(R Z3235 u64 64),Z7620,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z747,(R (R Z4975 u15 15) u120 120),Z747,Z747⟩,⟨Z1571,Z6006,Z1571,Z1571⟩,⟨Z2418,(R Z6897 u46 46),Z2418,Z2418⟩,⟨Z3574,Z7735,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5207 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z6256,Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7112,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1087,(R Z5275 u87 87),Z1087,Z1087⟩,⟨(R u68 Z1864 68),Z6390,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z7146,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4258,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),(R (R Z5525 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2021,Z6610,Z2021,Z2021⟩,⟨(R u57 Z2953 57),Z7509,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4668 u48 48) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1496,(R (R (R Z5789 u48 48) u109 109) u112 112),Z1496,Z1496⟩,⟨Z2217,(R Z6805 u64 64),Z2217,Z2217⟩,⟨Z3353,Z7657,Z3353,Z3353⟩⟩,⟨⟨Z877,(R (R (R Z5041 u15 15) u48 48) u112 112),Z877,Z877⟩,⟨(R u65 Z1689 65),Z6082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2575,(R Z6981 u64 64),Z2575,Z2575⟩,⟨Z3635,(R Z7762 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4056 u15 15) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1114,Z1114⟩,⟨Z1931,Z6453,Z1931,Z1931⟩,⟨(R u117 Z2788 117),Z7220,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R (R (R Z4344 u48 48) u91 91) u112 112),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1315,(R (R Z5571 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2060,Z6666,Z2060,Z2060⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7535 u46 46),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z599,(R Z4714 u120 120),Z599,Z599⟩,⟨(R u32 Z1513 32),(R (R Z5838 u48 48) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6830,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3427,(R Z7681 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z914,Z5129,Z914,Z914⟩,⟨Z1749,Z6138,Z1749,Z1749⟩,⟨Z2645,(R (R Z7033 u46 46) u64 64),Z2645,Z2645⟩,⟨Z3707,Z7805,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4118 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,(R (R Z5401 u48 48) u112 112),Z1132,Z1132⟩,⟨Z1968,Z6496,Z1968,Z1968⟩,⟨(R u117 Z2846 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,Z5693,Z1346,Z1346⟩,⟨(R Z2131 u109 109),Z6726,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3198,Z7582,Z3198,Z3198⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4936 u15 15) u87 87),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1551 u78 78),Z5954,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2321,(R Z6868 u64 64),Z2321,Z2321⟩,⟨Z3534,Z7703,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z976 4),Z5182,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,Z6202,Z1796,Z1796⟩,⟨(R Z2692 u60 60),Z7089,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3756,(R (R Z7851 u46 46) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4190 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1191 32),(R Z5471 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1995,Z6548,Z1995,Z1995⟩,⟨(R u57 Z2920 57),(R Z7361 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z436,(R (R (R Z4622 u48 48) u109 109) u112 112),Z436,Z436⟩,⟨Z1447,(R (R Z5764 u109 109) u120 120),Z1447,Z1447⟩,⟨(R Z2185 u122 122),Z6759,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3247,Z7634,Z3247,Z3247⟩⟩,⟨⟨Z751,(R Z5002 u15 15),Z751,Z751⟩,⟨(R (R Z1602 u91 91) u96 96),Z6020,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2446,Z6910,Z2446,Z2446⟩,⟨Z3581,Z7739,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5217 u87 87) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z6270,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z7117 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1097,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1097,Z1097⟩,⟨(R u53 Z1885 53),Z6406,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R Z7157 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z251 u8 8),(R (R Z4286 u48 48) u112 112),(R Z251 u8 8),(R Z251 u8 8)⟩,⟨(R Z1282 u91 91),(R (R Z5544 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2025,(R Z6626 u64 64),Z2025,Z2025⟩,⟨(R u57 Z3010 57),Z7516,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z532,(R (R Z4672 u48 48) u112 112),Z532,Z532⟩,⟨Z1500,(R (R Z5800 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2224,Z6813,Z2224,Z2224⟩,⟨Z3373,(R Z7663 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z888,(R (R (R Z5066 u48 48) u87 87) u112 112),Z888,Z888⟩,⟨(R u65 Z1700 65),Z6094,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z6997 u46 46),Z2585,Z2585⟩,⟨Z3644,(R Z7767 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4068 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨(R Z1949 u46 46),Z6462,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),(R Z7234 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z311,(R Z4362 u91 91),Z311,Z311⟩,⟨Z1320,Z5586,Z1320,Z1320⟩,⟨(R (R Z2080 u112 112) u120 120),Z6682,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7554,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z637,(R (R Z4904 u15 15) u87 87),Z637,Z637⟩,⟨(R u14 Z1517 14),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z6838 u64 64),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3488,(R Z7687 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z935,(R (R Z5141 u48 48) u112 112),Z935,Z935⟩,⟨Z1761,(R Z6153 u46 46),Z1761,Z1761⟩,⟨(R Z2660 u123 123),(R Z7052 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3725,(R (R Z7814 u46 46) u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z4126,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1137,(R Z5414 u120 120),Z1137,Z1137⟩,⟨Z1972,Z6510,Z1972,Z1972⟩,⟨Z2871,Z7332,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z389 1),Z4520,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5718 u48 48) u112 112),Z1358,Z1358⟩,⟨(R Z2159 u46 46),Z6736,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3205 u122 122),Z7592,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R (R Z4952 u15 15) u91 91),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨(R u32 Z1555 32),Z5978,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6877 u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3540,(R Z7719 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z984 4),(R Z5189 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,(R Z6218 u46 46),Z1803,Z1803⟩,⟨(R u124 Z2706 124),Z7101,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3778⟩⟩,⟨⟨⟨Z175,(R Z4210 u87 87),Z175,Z175⟩,⟨(R Z1205 u8 8),(R (R Z5477 u91 91) u120 120),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2005,Z6558,Z2005,Z2005⟩,⟨(R u57 Z2927 57),(R Z7387 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4651 u48 48) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1472,(R (R Z5769 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2189,Z6769,Z2189,Z2189⟩,⟨(R Z3260 u123 123),Z7641,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z755 u80 80),(R Z5007 u15 15),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6030,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6959,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3594,(R Z7744 u46 46),Z3594,Z3594⟩⟩,⟨⟨Z1023,(R (R Z5231 u87 87) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z6282,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z7124 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z1102,Z1102⟩,⟨(R u117 Z1903 117),Z6418,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z7163 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z270,(R Z4298 u120 120),Z270,Z270⟩,⟨Z1302,(R (R Z5552 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2029,Z6642,Z2029,Z2029⟩,⟨(R u57 Z3014 57),Z7525,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4686,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1504 32),(R Z5812 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2233,Z6820,Z2233,Z2233⟩,⟨Z3386,(R Z7669 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z895,(R (R Z5081 u48 48) u112 112),Z895,Z895⟩,⟨Z1720,Z6114,Z1720,Z1720⟩,⟨(R Z2608 u122 122),Z7009,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3671,(R Z7790 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4094 u15 15) u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1122,(R (R Z5375 u48 48) u112 112),Z1122,Z1122⟩,⟨Z1957,Z6471,Z1957,Z1957⟩,⟨(R u53 Z2817 53),(R Z7244 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z329,(R (R Z4394 u48 48) u112 112),Z329,Z329⟩,⟨Z1328,(R (R Z5673 u48 48) u112 112),Z1328,Z1328⟩,⟨(R u57 Z2086 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7567,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4919 u15 15),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1531,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1531,Z1531⟩,⟨(R u124 Z2282 124),(R Z6844 u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3498,(R Z7693 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z947,(R (R Z5158 u48 48) u112 112),Z947,Z947⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨Z2666,Z7059,Z2666,Z2666⟩,⟨Z3732,(R Z7831 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4149,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z5430 u91 91),Z1151,Z1151⟩,⟨Z1976,(R Z6530 u64 64),Z1976,Z1976⟩,⟨(R Z2881 u64 64),(R Z7342 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4564 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1394,Z1394⟩,⟨Z2166,Z6740,Z2166,Z2166⟩,⟨Z3211,(R Z7601 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z743,(R (R Z4961 u15 15) u91 91),Z743,Z743⟩,⟨(R u32 Z1562 32),Z5992,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2401,(R Z6882 u64 64),Z2401,Z2401⟩,⟨Z3566,(R (R Z7729 u46 46) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5200 u87 87) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,Z6242,Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z7108,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4230 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z5489 u48 48) u91 91) u112 112),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2010,(R Z6568 u64 64),Z2010,Z2010⟩,⟨(R u121 Z2940 121),(R Z7396 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4656 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1476,(R Z5775 u120 120),Z1476,Z1476⟩,⟨Z2196,Z6776,Z2196,Z2196⟩,⟨Z3323,Z7647,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5021 u15 15) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),Z6054,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6966,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3614,(R Z7750 u46 46),Z3614,Z3614⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5260 u87 87) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z6350,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z7131,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43287 ok43287)
