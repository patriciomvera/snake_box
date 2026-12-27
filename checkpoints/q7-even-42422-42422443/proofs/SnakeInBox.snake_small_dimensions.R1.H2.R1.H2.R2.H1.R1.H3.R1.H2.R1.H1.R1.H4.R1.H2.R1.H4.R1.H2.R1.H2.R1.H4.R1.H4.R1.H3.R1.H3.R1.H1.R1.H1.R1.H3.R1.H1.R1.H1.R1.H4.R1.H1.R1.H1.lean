import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31993 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408249) (lf 1153022670817132582) (lf 90119)) (node (lf 15637815465) (lf 139646433181724) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 983152) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 140753059471464) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 95666437832750) (lf 140752253845564) (lf 1812045835)) (node (lf 7583703057) (lf 116558836662356) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369429) (lf 9371981929517390020684) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 7674593210272011567118) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1135020364721520718) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 9298122879135705120814) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311374549144) (lf 138546787385434) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211529) (lf 828750302433181718) (lf 3211529) (lf 3211529))) (node (node (lf 105014166282391) (lf 98962086723612) (lf 105014166282391) (lf 105014166282391)) (node (lf 112713432342723) (lf 8486529193584326639668) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 124806382223408) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 792724804620124198) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 3383707) (lf 7674692308155511570480) (lf 1204363)) (node (lf 12684976293) (lf 1144052852273938460) (lf 12684976293) (lf 12684976293)) (node (lf 8707854109071898132620) (lf 8412643141396086767674) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488242360368) (lf 846764700271607820) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9887797105876965343236) (lf 98964099989511) (lf 140752254009424) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 1035953269224816740) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 113256140849230) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072827) (lf 1153029266276384782) (lf 2072827) (lf 2072827))) (node (node (lf 1252013892092182534) (lf 117655797940231) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4094074909) (lf 117659824472116) (lf 4094074909) (lf 4094074909)) (node (lf 17114456223) (lf 138546787582048) (lf 17114456223) (lf 17114456223)) (node (lf 3227925) (lf 1153024868766679062) (lf 3227925) (lf 3227925))) (node (node (lf 10805772432) (lf 917532) (lf 10805772432) (lf 10805772432)) (node (lf 127008023060679) (lf 12483166266) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 124809335046180) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539285) (lf 120958628397112) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 138547391594524) (lf 140752253747248) (lf 188423)) (node (lf 1062952877965000844) (lf 14228373588) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 13893165199) (lf 102261024571450) (lf 13893165199) (lf 13893165199)) (node (lf 2007219) (lf 7010609501709550452748) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574514024582) (lf 16912539772) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996881045) (lf 117659421818926) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577667287) (lf 1135020364117508174) (lf 16577667287) (lf 16577667287)) (node (lf 9445872513900345131228) (lf 936836693356052500) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893333) (lf 125352379449351) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866527) (lf 9371783757939645825076) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1022435872064864268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 140748227035162) (lf 3309861) (lf 3309861))) (node (node (lf 12148088997) (lf 1026932871938015260) (lf 12148088997) (lf 12148088997)) (node (lf 7047028805) (lf 138552290541646) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 1022420481854636088) (lf 1941707) (lf 1941707)) (node (lf 3408225) (lf 972885282389688388) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253511) (lf 125354929856612) (lf 1153040264211398712) (lf 1253511)) (node (lf 105015240155303) (lf 102265185566778) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912791199944) (lf 7896134317226884448332) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566565) (lf 1153002877996924942) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 927853682350473292) (lf 14027071633) (lf 14027071633)) (node (lf 12416614568) (lf 837765195719196718) (lf 12416614568) (lf 12416614568)) (node (lf 66526963769431) (lf 117655797973078) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783983) (lf 8560117993903508357140) (lf 17114783983) (lf 17114783983))) (node (node (lf 837756402512576650) (lf 113260301500444) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 9371900851529957670964) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 140754333843470) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7674701303260138422298) (lf 3473723) (lf 3473723))) (node (node (lf 3825541159) (lf 963886874261880860) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 786522) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029)) (node (lf 3359083) (lf 140753058922600) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 990896382766727206) (lf 548875)) (node (lf 1433771) (lf 139646433230876) (lf 1433771) (lf 1433771)) (node (lf 121510062301381) (lf 17046683768) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 990869992742436876) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 95666438078510) (lf 990910678028714046) (lf 10403029131)) (node (lf 97318457376912) (lf 117658348290134) (lf 97318457376912) (lf 97318457376912)) (node (lf 12544308434414017740820) (lf 1144026463994839116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 7674638246268285353998) (lf 17114783959) (lf 17114783959))) (node (node (lf 46731190542357) (lf 116557158809684) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 1135002771931217966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558312547386998810) (lf 138546787516506) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326217) (lf 120957017702422) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 98963563118620) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 1035926878395613236) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 124807724400708) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375437) (lf 855780696961564720) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1153024870511509552) (lf 1597587)) (node (lf 11879620749) (lf 95668115554350) (lf 11879620749) (lf 11879620749)) (node (lf 44535523106831) (lf 7896161328929044070458) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 1044923083876270092) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 13691297868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593222676) (lf 1144040759793533030) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 1135020364117262414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065756268) (lf 1153035863346249742) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118208171532435) (lf 7516930053) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107381) (lf 12080578612) (lf 12685107381) (lf 12685107381)) (node (lf 17047339166) (lf 9371981942711529554020) (lf 17047339166) (lf 17047339166)) (node (lf 3162391) (lf 990906277297782806) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 927843783054671900) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 116561923440716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 1022413883576811558) (lf 893003) (lf 893003)) (node (lf 3211609) (lf 882808891795603516) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1237127) (lf 98966650806324) (lf 7969840217733447778360) (lf 1237127)) (node (lf 26941189349415) (lf 15302115428) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 1135009369000984634) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056419) (lf 1153024868095590412) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 954865384644313146) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 11677859886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 116556286345300) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 140748226986004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780629) (lf 1135033558861054054) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044446) (lf 918833286473154612) (lf 139650796044446) (lf 139650796044446)) (node (lf 130307766132933) (lf 1022399588314824718) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 990888685379911706) (lf 3309863) (lf 3309863))) (node (node (lf 10846892702916925472774) (lf 1135019264605519900) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 14227865684) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 140752723574840) (lf 1958091) (lf 1958091)) (node (lf 3514795) (lf 120959567921222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 138549069389948) (lf 7969849227131725791292) (lf 1253509)) (node (lf 131404458762415) (lf 963882481047224396) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912791167120) (lf 9298086866831360507980) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852564533) (lf 1153003977508569102) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 112159112495180) (lf 1543675923) (lf 1543675923)) (node (lf 101716906541208) (lf 7600977388355065577518) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332377) (lf 1144031961552781398) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249059068) (lf 7969840197942238478356) (lf 17249059068) (lf 17249059068))) (node (node (lf 102264984453258) (lf 10603986972) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 963869284357554228) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1022420479438716948) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375425) (lf 990906277566218266) (lf 3375425) (lf 3375425))) (node (node (lf 7046766629) (lf 117653784674332) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 16912449626) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 140751447810128) (lf 15906676941) (lf 15906676941)) (node (lf 3375473) (lf 1153018272636338212) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1153049059096592422) (lf 1138821)) (node (lf 11745452195) (lf 1144039658134208540) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 918836585008037946) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 6789068428839538032652) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 918833288956182580) (lf 1153049060707205182) (lf 11476787339)) (node (lf 12148170915) (lf 125354929586266) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785941) (lf 9371900865823608832078) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872496543863466164312) (lf 990893082621181966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840614172431630340) (lf 116557159006292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 1144009971320225838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297895628) (lf 1144052852273938522) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326221) (lf 1153012774138593302) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 13690830876) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1144013269855305780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227497) (lf 15235514528) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440975) (lf 1044931881311469616) (lf 3440975) (lf 3440975)))) (node (node (node (lf 172037) (lf 95666437472284) (lf 7969876242132420296752) (lf 172037)) (node (lf 15906250893) (lf 12080889908) (lf 15906250893) (lf 15906250893)) (node (lf 14027448523) (lf 954865383637680186) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 7010555458514021908492) (lf 811091) (lf 811091))) (node (node (lf 81605370723237347941498886) (lf 1089626) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996995749) (lf 139648580960376) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002017000365523092) (lf 1144027563506270286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050675347516) (lf 720658413683654676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191877664902) (lf 8926462042) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 138551150198964) (lf 7600896326860307644468) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556769360) (lf 1135033558256975974) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293463) (lf 792721505682587674) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 102261024309276) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 13691191372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 1044959919260631078) (lf 909355) (lf 909355)) (node (lf 3359067) (lf 1044938478381236284) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335879) (lf 102265185689658) (lf 1153025970560024632) (lf 335879)) (node (lf 26941189316623) (lf 16912728188) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 1135009369001033786) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 990900779068473356) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 1026922978682372154) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 7527109347266800336942) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 8486529211176512684116) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884832141374) (lf 7010555462912068419604) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14563942553) (lf 138547391594616) (lf 14563942553) (lf 14563942553)) (node (lf 4228358193) (lf 927840485727911988) (lf 4228358193) (lf 4228358193)) (node (lf 128108474179749) (lf 1022413881966198798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391797) (lf 7231952423892539605018) (lf 3391797) (lf 3391797))) (node (node (lf 783718705347707014) (lf 113255738097692) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 138552693194836) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 1044959920737026108) (lf 2056395) (lf 2056395)) (node (lf 3424613) (lf 120960239009872) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384593) (lf 139648581034110) (lf 1153029269363392572) (lf 1384593)) (node (lf 8781505959783715651750) (lf 1135019266887614540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 963882477960216652) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 792721504877281294) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 963883579015348302) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 927837188803641390) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048106303450790821912) (lf 1135024762163953750) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2105598) (lf 990896381558767636) (lf 2105598) (lf 2105598))) (node (node (lf 33537051025421) (lf 10604183580) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 98963563429940) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 124805308399638) (lf 135805324288167) (lf 135805324288167)) (node (lf 3547567) (lf 1153049058291286042) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 117655261069340) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 917600) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 120960775381080) (lf 1941709) (lf 1941709)) (node (lf 3482023) (lf 1153040262869221412) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1153022671488221232) (lf 1138823)) (node (lf 12550758539) (lf 138546787516444) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 7822347331036307374138) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 6789095450437302304780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 1026919680013271092) (lf 140752253927494) (lf 7453250302387237781643)) (node (lf 837768498751226002) (lf 139648580960346) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510599237781) (lf 8486466157483194499150) (lf 121510599237781) (lf 121510599237781)) (node (lf 1024123) (lf 990895281644470286) (lf 1024123) (lf 1024123))) (node (node (lf 954846693886673028) (lf 117656670437462) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389107771) (lf 102266661453876) (lf 8389107771) (lf 8389107771)) (node (lf 138553297895628) (lf 1144039658134208608) (lf 138553297895628) (lf 138553297895628)) (node (lf 3260687) (lf 990893083158052886) (lf 3260687) (lf 3260687))) (node (node (lf 88521290481808) (lf 737308) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 117660227125306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 1022418281489170468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375445) (lf 882806692772347960) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 102263507337244) (lf 990906279042613296) (lf 1220741)) (node (lf 15906349197) (lf 1135006072748081204) (lf 15906349197) (lf 15906349197)) (node (lf 14027448463) (lf 8412679170193105797178) (lf 14027448463) (lf 14027448463)) (node (lf 2023669) (lf 7010591487311040937996) (lf 2023669) (lf 2023669))) (node (node (lf 6420178585566483398790) (lf 15436128358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 810743596881182766) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 1035941172046774350) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304224653501) (lf 738678309751390228) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972893719) (lf 8053850119) (lf 5972893719) (lf 5972893719)) (node (lf 8523341871) (lf 837768493180338228) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 138546787582064) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 936836693758705690) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414891845003001860) (lf 1144016568389681180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 13825163342) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 936845486160740400) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490139) (lf 120959031050302) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598041) (lf 117658348478550) (lf 7969930289725995352120) (lf 598041)) (node (lf 91277957943850287122169894) (lf 963872585442574394) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 1144016568390123578) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389599349) (lf 1153049057351761932) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 102263642062906) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119913) (lf 837765194242801710) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 1144030862041284692) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 6936804515414115024916) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 50031738724379) (lf 98966650126364) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926021685304) (lf 7896161325630509187124) (lf 175926021685304) (lf 175926021685304)) (node (lf 9003074085041039229092) (lf 1022431474152505358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309881) (lf 7674692296060883664922) (lf 3309881) (lf 3309881))) (node (node (lf 1035923583015338118) (lf 113257214492700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 14362214486) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1044959920871243838) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 1044953871544025176) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646761) (lf 918829990421299246) (lf 1153035866433257532) (lf 1646761)) (node (lf 8781505959233624260750) (lf 113260301844558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 1026932871938179148) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 120957017636878) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 113258624057422) (lf 10403111059) (lf 10403111059)) (node (lf 94905178115550791936065562) (lf 963865983809404974) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374647496) (lf 125351037239386) (lf 119311374647496) (lf 119311374647496)) (node (lf 3514795) (lf 1153035863748902932) (lf 3514795) (lf 3514795))) (node (node (lf 88521357615255) (lf 927837185984806940) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926090784102505085681668) (lf 1026919677798645812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 124809334964250) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260741) (lf 882795697656070180) (lf 3260741) (lf 3260741))) (node (node (lf 11879653541) (lf 125351037190172) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 15301804132) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 140752723837016) (lf 7584211023) (lf 7584211023)) (node (lf 3473779) (lf 990888686185218086) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 548871) (lf 3424633) (lf 7010609516003201613862) (lf 548871)) (node (lf 15637881001) (lf 125351037239324) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 16912449648) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735119) (lf 140754334580840) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 1026916381478387758) (lf 1153049060572987452) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 116558836727892) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 1135019264605814860) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 990883187016384526) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1135020364855738446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 95663954804782) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311240331416) (lf 139646433230938) (lf 119311240331416) (lf 119311240331416)) (node (lf 3227913) (lf 891800697216483350) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 98962489376796) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 1026919678603984948) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 124806919094328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227975) (lf 140748629737510) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 3408255) (lf 7969840213335401267248) (lf 1335435)) (node (lf 11476967565) (lf 810743601041932334) (lf 11476967565) (lf 11476967565)) (node (lf 8707854107422429315212) (lf 927843785336537146) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 936836692819181580) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9887797112474236461060) (lf 1144013270325116980) (lf 1153049061915164752) (lf 9887797112474236461060)) (node (lf 33538661720085) (lf 125354929684580) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 1026933971449757774) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 990900779202691086) (lf 2089211) (lf 2089211))) (node (node (lf 10256777027746147745798) (lf 1135024762902249558) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107765) (lf 12080332852) (lf 8389107765) (lf 8389107765)) (node (lf 17047404750) (lf 1144052852273938528) (lf 17047404750) (lf 17047404750)) (node (lf 3277077) (lf 990896381692985366) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 983068) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 12483231802) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541313192) (lf 1044959919126413348) (lf 128108541313192) (lf 128108541313192)) (node (lf 3359063) (lf 1044936279357980728) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 139646903238684) (lf 1153049059767681072) (lf 319495)) (node (lf 1062952877562298508) (lf 14362591318) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16040714383) (lf 1026922976333479994) (lf 16040714383) (lf 16040714383)) (node (lf 2023651) (lf 7674692288364302270476) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 17046741118) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 11677679662) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384919) (lf 963886874530332756) (lf 14564384919) (lf 14564384919)) (node (lf 9445872513900345131196) (lf 972865490375082004) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805780631) (lf 1135032459349426276) (lf 10805780631) (lf 10805780631)) (node (lf 140200551768223) (lf 7600977391653600460852) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280644) (lf 124809334849548) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 6936768489915630878746) (lf 3162407) (lf 3162407))) (node (node (lf 15369412773) (lf 1035940071326973980) (lf 15369412773) (lf 15369412773)) (node (lf 5973352521) (lf 139651802185806) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 1022424879901212728) (lf 1941675) (lf 1941675)) (node (lf 3440993) (lf 140750643003460) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384583) (lf 10604290160) (lf 140752253812792) (lf 1384583)) (node (lf 97318524477583) (lf 1135009371282964538) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 927853679867445324) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566549) (lf 720658413281001486) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027202705) (lf 112159112298572) (lf 14027202705) (lf 14027202705)) (node (lf 12416614552) (lf 837765196256067630) (lf 12416614552) (lf 12416614552)) (node (lf 53332287348761) (lf 1026938369496318038) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783935) (lf 1153022669609173012) (lf 17114783935) (lf 17114783935))) (node (node (lf 86871821664394) (lf 116558836432924) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 963869282344288308) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 124805308383252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 990896381961420826) (lf 3506491) (lf 3506491))) (node (node (lf 7046766631) (lf 1026937269984591900) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 15301640282) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 120960238510160) (lf 7315693645) (lf 7315693645)) (node (lf 3391851) (lf 7674593222366639472676) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 1153025969352065062) (lf 286739)) (node (lf 1400995) (lf 1035953265466703900) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 139654889193596) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 1152999579327774732) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 1135002772535476270) (lf 8560262132181328658494) (lf 11476770955)) (node (lf 1466419) (lf 117658348355670) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 9372081008709192351820) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781975) (lf 990888684574605326) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 1026937269984591879) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 1144009971320176686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 139646433362010) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 1044923084547358742) (lf 3195149) (lf 3195149))) (node (node (lf 10671579279) (lf 98964099989532) (lf 10671579279) (lf 10671579279)) (node (lf 7822338331541218279556) (lf 98964100481076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243881) (lf 124807858618438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457357) (lf 936845490254381104) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 3539327) (lf 7969849220534656024624) (lf 1597603)) (node (lf 15906250917) (lf 95668115734574) (lf 15906250917) (lf 15906250917)) (node (lf 12322920481182758551622) (lf 954865381624414266) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974947) (lf 140748226920460) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 13825515598) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 138549069316208) (lf 103916265447603) (lf 103916265447603)) (node (lf 8117540287063797563540) (lf 1026933971449806926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347516) (lf 1153040261392826382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 711652314142883974) (lf 8926396506) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139100906021045) (lf 138550545711156) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 1144039658134306916) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211543) (lf 1153035863883120662) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 954865381221548060) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 117661435084876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1022425978204897318) (lf 892971) (lf 892971)) (node (lf 3227993) (lf 936852087324147772) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1368199) (lf 1294469) (lf 990895284463042616) (lf 1368199)) (node (lf 34637904994347) (lf 15436333158) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434573) (lf 1144016568389943354) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 7674701295563557027852) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 963872583899070522) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 11677925422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134471) (lf 1144030862041104468) (lf 14430134471) (lf 14430134471)) (node (lf 2089087) (lf 7231862348601457147924) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 138547391594608) (lf 12416393365) (lf 12416393365)) (node (lf 1144019321196232862) (lf 918833287546896436) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307766132901) (lf 1022401787338113038) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457327) (lf 1153018271965249562) (lf 3457327) (lf 3457327))) (node (node (lf 10847144904496058220550) (lf 1144026463994478620) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 125358553464916) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 1022431477239513148) (lf 1958059) (lf 1958059)) (node (lf 3539297) (lf 1044943975939375174) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1384581) (lf 138549069406332) (lf 990896384243122236) (lf 1384581)) (node (lf 131403519221903) (lf 112160789971020) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912656949392) (lf 9371873843126332932172) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852433461) (lf 720660612304289806) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 918829987938271278) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 8486529212276024311894) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249059068) (lf 990895282047123476) (lf 17249059068) (lf 17249059068))) (node (node (lf 837756402512576650) (lf 125354929586204) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161600707) (lf 9298122882434240004148) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 124809334915092) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 1153035864151556122) (lf 3408193) (lf 3408193))) (node (node (lf 3825606697) (lf 117654187327516) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 17046683738) (lf 13893198019) (lf 13893198019)) (node (lf 1941733) (lf 140752723771472) (lf 1941733) (lf 1941733)) (node (lf 3408241) (lf 1153024869706203172) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 6936804530807277813808) (lf 1204357)) (node (lf 12550791339) (lf 126451354222620) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629957) (lf 918836586081779770) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040714415) (lf 7231790286609372577804) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 927840488210939956) (lf 1153035866970128452) (lf 13624270987)) (node (lf 12148170899) (lf 10604118106) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 963883575995449422) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164280) (lf 1153022669206519822) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117110136283283) (lf 116556286296071) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 1035923579323858990) (lf 1548349) (lf 1548349)) (node (lf 14832795852) (lf 1035953265466703968) (lf 14832795852) (lf 14832795852)) (node (lf 3162383) (lf 6936768487716607623190) (lf 3162383) (lf 3162383))) (node (node (lf 12819095695) (lf 13825064988) (lf 12819095695) (lf 12819095695)) (node (lf 8412670172896167501956) (lf 112162668904506) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 127558583844968) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457359) (lf 140749300826160) (lf 3457359) (lf 3457359)))) (node (node (node (lf 303109) (lf 95666571690012) (lf 1153029268558086192) (lf 303109)) (node (lf 12684927117) (lf 98966650486836) (lf 12684927117) (lf 12684927117)) (node (lf 14027448519) (lf 9371900854828492554298) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 990888684440387596) (lf 811059) (lf 811059))) (node (node (lf 9961593105863934074886) (lf 1106010) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103915996995733) (lf 1144052854421438588) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834291348) (lf 8486529207877977800782) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224719069) (lf 1153003977911222292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253401) (lf 138547525812314) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 7822257255745224917044) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1144040757645934694) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 828750302701617178) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 102262098051100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 139651667968076) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 1022420481317765168) (lf 811083) (lf 811083)) (node (lf 3391835) (lf 140750106132540) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598023) (lf 113260301951054) (lf 990899682509619256) (lf 598023)) (node (lf 34637904994319) (lf 17046945918) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1144016568389992506) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 990906276626694156) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 102263507779642) (lf 10805715087) (lf 10805715087)) (node (lf 3825639465) (lf 7600896323561772761134) (lf 3825639465) (lf 3825639465)) (node (lf 16577650839) (lf 1026937271326900308) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884832075838) (lf 7674638249566820237332) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14564139161) (lf 139646903238776) (lf 14564139161) (lf 14564139161)) (node (lf 4228325425) (lf 927840486801653812) (lf 4228325425) (lf 4228325425)) (node (lf 130307497435301) (lf 1022421578547707918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424565) (lf 990893083426488346) (lf 3424565) (lf 3424565))) (node (node (lf 8486285992611741450374) (lf 113256140750876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 139652204838996) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 140752723607612) (lf 2056363) (lf 2056363)) (node (lf 3457381) (lf 1044949473497514064) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646737) (lf 11678031918) (lf 1153030368875036732) (lf 1646737)) (node (lf 8781442908838841073806) (lf 1144026466142371916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 9298122895628379537484) (lf 6107619411) (lf 6107619411)) (node (lf 16443547861) (lf 828750301896310798) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403094675) (lf 113258623877198) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 9298086850338686091310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 1144031961552912470) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2105596) (lf 1153025968144105492) (lf 2105596) (lf 2105596))) (node (node (lf 33537050976269) (lf 138549069316124) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042021443) (lf 98964100300852) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 124809334931478) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178821) (lf 792723705108496420) (lf 3178821) (lf 3178821))) (node (node (lf 11879653543) (lf 117655797940252) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 983136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 124809335472216) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 1153049058962374692) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 7010609521500759752752) (lf 1204359)) (node (lf 11879669925) (lf 139646433361948) (lf 11879669925) (lf 11879669925)) (node (lf 8707854109071898132676) (lf 7896134307331279798330) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 7674539165976971395084) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 1026919677798285319) (lf 1153049061244076102) (lf 1155085)) (node (lf 1482805) (lf 10604118112) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 963883577471844430) (lf 134704738771141) (lf 134704738771141)) (node (lf 1040507) (lf 1153024868229808142) (lf 1040507) (lf 1040507))) (node (node (lf 954862087049461892) (lf 1026938371710943318) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33539064504349) (lf 112162266251316) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114521807) (lf 126451891093600) (lf 17114521807) (lf 17114521807)) (node (lf 3326223) (lf 1153022669743390742) (lf 3326223) (lf 3326223))) (node (node (lf 10805821592) (lf 786460) (lf 10805821592) (lf 10805821592)) (node (lf 98531217785703672605851654) (lf 12482986042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 1022420480512458788) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391829) (lf 891813892027105336) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 113258757996572) (lf 1153035865627951152) (lf 1351813)) (node (lf 846773498378748044) (lf 12483543098) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 13893198023) (lf 963872582355566650) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 7674674273965792755724) (lf 2056437) (lf 2056437))) (node (node (lf 7600770206283894702214) (lf 1089648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973625493) (lf 102266258800686) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 113257751642190) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224522429) (lf 792721505279934484) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825410069) (lf 1035953267547095140) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 837768494254080052) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 1144052852273938552) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 972865490777735194) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927599102173188) (lf 927853678659469340) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7047028807) (lf 13825212494) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 124809335144496) (lf 1958125) (lf 1958125)) (node (lf 3539291) (lf 1044939577892864062) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598057) (lf 10604290138) (lf 990906279579484216) (lf 598057)) (node (lf 97318524510375) (lf 102265185321018) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901283135817486237712) (lf 1135009369001230394) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131109) (lf 720657313769357326) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1135009369605242938) (lf 11879456909) (lf 11879456909)) (node (lf 8120639529) (lf 837765194645454894) (lf 8120639529) (lf 8120639529)) (node (lf 53332287348821) (lf 1135023662652391508) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067247) (lf 7010591491709087449108) (lf 17249067247) (lf 17249067247))) (node (node (lf 10404224881745549475850) (lf 1294364) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 175926021685296) (lf 954862083089530932) (lf 175926021685296) (lf 175926021685296)) (node (lf 8707908163813707907236) (lf 124809334865934) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359035) (lf 7969840201240773361690) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 113257751363612) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 14362280022) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 140752723673156) (lf 7584194661) (lf 7584194661)) (node (lf 3457383) (lf 140751985180760) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7379454317793767374980) (lf 927837189676056622) (lf 990910677894496316) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1135020366399242318) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 112157703012428) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 140748226936846) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 113258758275150) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 963865984212058158) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 977398781112287384) (lf 126450683084890) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3547567) (lf 140752253517844) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282395) (lf 12080021532) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 98963563479092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 1044959918455324698) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293509) (lf 936838893184614436) (lf 3293509) (lf 3293509))) (node (node (lf 12416524453) (lf 7516930076) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 138553766936676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 127558584336488) (lf 7584210991) (lf 7584210991)) (node (lf 3539315) (lf 8560081975002093977638) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 155659) (lf 3449251) (lf 990895283255083046) (lf 155659)) (node (lf 1400875) (lf 7516979228) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 17046683760) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 720654015100207116) (lf 8523735087) (lf 8523735087))) (node (node (lf 5033385995) (lf 1035923580733145134) (lf 990906279982137406) (lf 5033385995)) (node (lf 11879702697) (lf 117658348109910) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623812) (lf 1144026463994773580) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 1153012773601722382) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1144027564110495822) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 95665028546606) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558312547387064394) (lf 1035953265466703962) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260681) (lf 936836693490270230) (lf 3260681) (lf 3260681))) (node (node (lf 10805829775) (lf 1026919677798285340) (lf 10805829775) (lf 10805829775)) (node (lf 125907840311491) (lf 1026919679140855860) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 124807187529788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 828759099197292592) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 3441023) (lf 990895283926171696) (lf 1597579)) (node (lf 12684976269) (lf 11678236718) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898083468) (lf 927843785873408058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 972865489838211084) (lf 974965) (lf 974965))) (node (node (lf 13758472331) (lf 12483338298) (lf 1044956074325377112) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 125354929750116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 1035941170838716494) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056379) (lf 1153030365788028942) (lf 2056379) (lf 2056379))) (node (node (lf 1252047977019793414) (lf 8926265434) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 8389107741) (lf 12080382004) (lf 8389107741) (lf 8389107741)) (node (lf 14362984606) (lf 1035953266674679908) (lf 14362984606) (lf 14362984606)) (node (lf 3293461) (lf 1153025968278323222) (lf 3293461) (lf 3293461))) (node (node (lf 2617548835) (lf 16912449564) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 138550948364346) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108407095464) (lf 140752723410980) (lf 128108407095464) (lf 128108407095464)) (node (lf 3424599) (lf 140749837697080) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 95668115922990) (lf 7010609525898806263864) (lf 581639)) (node (lf 1062952877964951692) (lf 1294426) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8781587041621250719886) (lf 102262098313274) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 7969840193544191967244) (lf 2023635) (lf 2023635))) (node (node (lf 1140973581) (lf 17046683655) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 11677728814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 963886876006727764) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 120957017686036) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416393367) (lf 126452763590758) (lf 12416393367) (lf 12416393367)) (node (lf 105015844126878) (lf 7896125296833490157620) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280612) (lf 140754333827084) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 7010555466210603302938) (lf 3227943) (lf 3227943))) (node (node (lf 8412526037914533249156) (lf 112157702848540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 117661971955796) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 124809335210040) (lf 1958115) (lf 1958115)) (node (lf 3473761) (lf 936857584882286662) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646727) (lf 10604306544) (lf 1153049060304551992) (lf 1646727)) (node (lf 131403519221927) (lf 1144016570537721914) (lf 131403519221927) (lf 131403519221927)) (node (lf 941365585509941392) (lf 8412643151291691417676) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 6124994650483552600078) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 1026932874152804428) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716906541208) (lf 9297996778346138517550) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332425) (lf 117655261151318) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114718399) (lf 7010609506107596963860) (lf 17114718399) (lf 17114718399))) (node (node (lf 102265185853586) (lf 117658348077084) (lf 102265185853586) (lf 102265185853586)) (node (lf 13356277955) (lf 963869282746941492) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022407285298987028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 1153025968546758682) (lf 3522875) (lf 3522875))) (node (node (lf 3288670245) (lf 116555749425180) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 917594) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 124809335406672) (lf 8389501005) (lf 8389501005)) (node (lf 3457387) (lf 6936768495413189017636) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 1153035864956862502) (lf 548899)) (node (lf 1532075) (lf 125351842578460) (lf 1532075) (lf 1532075)) (node (lf 130306960662733) (lf 7600977394952135344186) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 720657313635139596) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 12080685108) (lf 1153040264614051902) (lf 13624254603)) (node (lf 3959857203) (lf 1135024764445753430) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 7896161339924160348238) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654554501334) (lf 1153018271159943182) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 83417800140907063963435012) (lf 1035944471454072916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150619963546) (lf 95665028595758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388194831515674) (lf 138546787582042) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 140748227002390) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1135006070465789980) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 1144013269855240244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 124808529707088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359055) (lf 972874287273410608) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 8926461959) (lf 990896383437815856) (lf 7158066364012550996100)) (node (lf 12685025421) (lf 95668115800110) (lf 12685025421) (lf 12685025421)) (node (lf 100949364581849158054887438) (lf 954865382027067450) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974931) (lf 7010510422517748121612) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 14228168788) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 139648580960368) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 113257214640206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065756220) (lf 140752253468686) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7895918115861830975622) (lf 7516930055) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091067) (lf 139650057355316) (lf 16980091067) (lf 16980091067)) (node (lf 23623114840) (lf 1135032458745413732) (lf 23623114840) (lf 23623114840)) (node (lf 3227927) (lf 140752253534230) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 963872580610506780) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 13690945612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 936839988602601510) (lf 909411) (lf 909411)) (node (lf 3277145) (lf 972880884343177276) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 1294471) (lf 1153024871048380472) (lf 1630343)) (node (lf 26941189349391) (lf 1294448) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434569) (lf 1026922976333529146) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 990896381021896716) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 102263641866298) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 138550143057966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 116555749523540) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141422) (lf 990882087907393556) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563877013) (lf 138547525812336) (lf 14563877013) (lf 14563877013)) (node (lf 139650795946142) (lf 918833288083767348) (lf 139650795946142) (lf 139650795946142)) (node (lf 134705812644037) (lf 124805308334094) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309873) (lf 6936804518712649908250) (lf 3309873) (lf 3309873))) (node (node (lf 10847144907794660253702) (lf 954876376337989660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 14227996756) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 972880880249536572) (lf 1859787) (lf 1859787)) (node (lf 3375461) (lf 140750777221190) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 139648581017726) (lf 1153025970828460092) (lf 1646725)) (node (lf 105015105904783) (lf 112160790020172) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 9298113888429124780108) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 990876589946519566) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 954876379626373198) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399003) (lf 927837187193028654) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865689) (lf 1035945570093285462) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249059068) (lf 1153024868632461332) (lf 17249059068) (lf 17249059068))) (node (node (lf 15944730714125) (lf 126454441230364) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 9371909858729212428340) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1044959918052671508) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 1153040262198132762) (lf 3440961) (lf 3440961))) (node (node (lf 7046832169) (lf 1026938369496236060) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 15301640288) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 140751448006736) (lf 16980484301) (lf 16980484301)) (node (lf 3441009) (lf 7674701308757696561188) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 7674674293757002055728) (lf 1335429)) (node (lf 11745452171) (lf 126451891093532) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 9298077849736501100602) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712428351662) (lf 7010438364923710062604) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11476885643) (lf 927840488345157684) (lf 1153049061109858372) (lf 11476885643)) (node (lf 12550824099) (lf 10604183642) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 963883576398102606) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872496543863466033208) (lf 7010609502809062080526) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117110136316053) (lf 117653784674309) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 1144009971320356910) (lf 4094124085) (lf 4094124085)) (node (lf 16913244372) (lf 125351842578528) (lf 16913244372) (lf 16913244372)) (node (lf 3211535) (lf 1153018271696814102) (lf 3211535) (lf 3211535))) (node (node (lf 7010483411371519295630) (lf 14227767324) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 113262180548666) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 17181728928) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490127) (lf 846777895753318456) (lf 3490127) (lf 3490127)))) (node (node (node (lf 565253) (lf 1089564) (lf 1153030368069730352) (lf 565253)) (node (lf 15906349221) (lf 98966650617908) (lf 15906349221) (lf 15906349221)) (node (lf 114912858267791) (lf 963872580879171642) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 1153018271025725452) (lf 679987) (lf 679987))) (node (node (lf 9961593105863866925062) (lf 1089632) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1026933972255146062) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 720660612706942996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910037) (lf 125353251864672) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 7896044232040197341236) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 1135033558257041510) (lf 843875) (lf 843875)) (node (lf 3195163) (lf 846764701211131930) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 102262634922012) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 116562057658446) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 1130506872374657072) (lf 811051) (lf 811051)) (node (lf 3440987) (lf 936853186835775550) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335889) (lf 116558836834388) (lf 990900782021263416) (lf 335889)) (node (lf 34637770743823) (lf 918836589168787514) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192777) (lf 1026922977138868282) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056518695862450) (lf 1153035863212032012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 102263641997370) (lf 11879456911) (lf 11879456911)) (node (lf 3825639449) (lf 7822257252446690033710) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1035944470581657684) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 990888684977258516) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7969822190145161576596) (lf 1144052852877934716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094107697) (lf 927840487338524724) (lf 4094107697) (lf 4094107697)) (node (lf 134705543946405) (lf 1022425976594284558) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522869) (lf 1153022670011826202) (lf 3522869) (lf 3522869))) (node (node (lf 1035920284480454790) (lf 1026933971449659420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 14362034262) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 140754334220348) (lf 1663147) (lf 1663147)) (node (lf 3506533) (lf 140751448309840) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384601) (lf 11678048302) (lf 7969930291925018607676) (lf 1384601)) (node (lf 8781505959783715651726) (lf 113260301647950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 112156629221452) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 846764700405825550) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 113258623926350) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 954858786567913518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764553) (lf 1135024762164019286) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195139) (lf 990900779605344276) (lf 3195139) (lf 3195139))) (node (node (lf 1279055281468424204) (lf 139648580960284) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 55531042054213) (lf 1135006070466101300) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 124805308432410) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 828752502127525924) (lf 3195205) (lf 3195205))) (node (node (lf 12416524455) (lf 1135024762163740700) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 16912449632) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 1044953869060997208) (lf 7584211047) (lf 7584211047)) (node (lf 3391859) (lf 6789194543922755797030) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 7231970450385677025328) (lf 1335431)) (node (lf 12685025451) (lf 138546787581980) (lf 12685025451) (lf 12685025451)) (node (lf 8117504253868195217548) (lf 927843783860142138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 792721504743063564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887580933094851559428) (lf 98964972896308) (lf 990910679236673616) (lf 9887580933094851559428)) (node (lf 33538930286629) (lf 10604183648) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307415701) (lf 963883578008715342) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 990896381156114446) (lf 1007707) (lf 1007707))) (node (node (lf 954862087250813060) (lf 117656670568534) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723570860085) (lf 113261777895476) (lf 68723570860085) (lf 68723570860085)) (node (lf 14430101663) (lf 138546787516512) (lf 14430101663) (lf 14430101663)) (node (lf 3178773) (lf 7010609507207108591638) (lf 3178773) (lf 3178773))) (node (node (lf 10805821584) (lf 15301640220) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821732469624815622) (lf 12483035194) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 936838889090973732) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424597) (lf 936849888300892216) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 8926396444) (lf 990910677089189936) (lf 1613957)) (node (lf 1062952877965000868) (lf 13691502668) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 13893197967) (lf 963872582892437562) (lf 13893197967) (lf 13893197967)) (node (lf 2007267) (lf 990893082486964236) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 1089656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 112161863598126) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384979) (lf 1135020364117442638) (lf 14564384979) (lf 14564384979)) (node (lf 139104664395965) (lf 828750302298963988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5972893717) (lf 125353251962980) (lf 5972893717) (lf 5972893717)) (node (lf 105015911243935) (lf 837768494790950964) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 1022395190134030348) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 120957017735194) (lf 3227941) (lf 3227941))) (node (node (lf 12148056227) (lf 112156226453532) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 13825343566) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 1044959919931719728) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 140750240350270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 10604306522) (lf 1153035866164822072) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 102265185370170) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858317001) (lf 1144016568390189114) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131093) (lf 7674512145478718750734) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 1135009369739460666) (lf 14026940557) (lf 14026940557)) (node (lf 11511308765289616048152) (lf 8412553062806469427246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882133) (lf 117654187360342) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304358887615) (lf 7674674278363839266836) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 102265185058844) (lf 102815008776339) (lf 102815008776339)) (node (lf 175925887434800) (lf 8412670159695316156468) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003056068993060733092) (lf 1044959917650018318) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 990895282449776666) (lf 3391803) (lf 3391803))) (node (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 140754334285892) (lf 8389533805) (lf 8389533805)) (node (lf 3506535) (lf 127558114082920) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1138699) (lf 927837189810274350) (lf 8560262131081817030716) (lf 1138699)) (node (lf 7583703087) (lf 963886879093735508) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 1135019264605683788) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7674584203072756809742) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 113258624122958) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559987) (lf 8486466139891008454702) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311374647448) (lf 7516979290) (lf 119311374647448) (lf 119311374647448)) (node (lf 3383707) (lf 1153049057888632852) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 837768490630152220) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 1135006070466150452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 124805576917028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 1044925284241702948) (lf 3342661) (lf 3342661))) (node (node (lf 15637749925) (lf 8053800988) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 15435956326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 17181728988) (lf 8523735143) (lf 8523735143)) (node (lf 3252619) (lf 1153018272770555942) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286731) (lf 3473785) (lf 1153024869840420902) (lf 286731)) (node (lf 3959808043) (lf 138546787385372) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 16912449656) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 7010402336126691033100) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 95666438012974) (lf 1153035866567475262) (lf 9597722763)) (node (lf 11879702673) (lf 117658348159062) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623764) (lf 1135019264605880396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 6936768483318561112078) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190509587) (lf 963886877416013908) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911211163) (lf 95665565417518) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558312547387064346) (lf 8053981274) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293449) (lf 972865490509299734) (lf 3293449) (lf 3293449))) (node (node (lf 12819112095) (lf 1035926877187244060) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 1035926877858742324) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 124807321747518) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342663) (lf 846773497706807344) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3473791) (lf 8560136023695180660784) (lf 1335443)) (node (lf 12685025445) (lf 837765198806204462) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 120957017620492) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 12483354682) (lf 140753059414120) (lf 13758505101)) (node (lf 93091568025198314593337364) (lf 126454441377894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 113257751461966) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 990906276760911886) (lf 2072701) (lf 2072701))) (node (node (lf 1252047976952643590) (lf 125353251864666) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 68723570810909) (lf 12080513076) (lf 68723570810909) (lf 68723570810909)) (node (lf 17047404702) (lf 9298194966416557129828) (lf 17047404702) (lf 17047404702)) (node (lf 3326229) (lf 1153029266813255702) (lf 3326229) (lf 3326229))) (node (node (lf 2885984291) (lf 17046683676) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 139650460008506) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 140754334023716) (lf 909421) (lf 909421)) (node (lf 3178841) (lf 855787294031331388) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1171591) (lf 98966650789940) (lf 7674692312553558081592) (lf 1171591)) (node (lf 1433647) (lf 1294432) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 102262635184186) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 990895281510252556) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 954865384510095418) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 125356003328046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 116554675732564) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513899808129212) (lf 1044923084413141012) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14563877015) (lf 126452763656294) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044462) (lf 918833286070501428) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 1022398488803180558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260711) (lf 7674638252865355120666) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 112158239719452) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 14227816532) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 1044959920468590648) (lf 2056431) (lf 2056431)) (node (lf 3490145) (lf 972886381901316166) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187973) (lf 10604290168) (lf 7674701321951836094524) (lf 1187973)) (node (lf 105015240155279) (lf 927853684028194892) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912791199888) (lf 927853681478058060) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852564565) (lf 7305586271203111387150) (lf 7852564565) (lf 7852564565))) (node (node (lf 1204243) (lf 112159112429644) (lf 1204243) (lf 1204243)) (node (lf 12416516248) (lf 9371783754641110941742) (lf 12416516248) (lf 12416516248)) (node (lf 66526963769429) (lf 1135024762163822678) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445881521099734106302) (lf 7674692292762348781588) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102265185853578) (lf 10603937820) (lf 102265185853578) (lf 102265185853578)) (node (lf 13624713411) (lf 963869283820683316) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1022418280415428628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 990900780007997466) (lf 3350935) (lf 3350935))) (node (node (lf 3825541157) (lf 116556286296092) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 983130) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 1044959922079203408) (lf 16980484325) (lf 16980484325)) (node (lf 3285391) (lf 7674638258362913259556) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 140752253665318) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 125352379449372) (lf 1400971) (lf 1400971)) (node (lf 121510062301325) (lf 918836584605384762) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 6051198665889813790732) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 837768495663366196) (lf 140752253861950) (lf 10403045515)) (node (lf 12550840499) (lf 10603987034) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 954876378753957966) (lf 119311307530389) (lf 119311307530389)) (node (lf 66527500640313) (lf 7674674275065304383502) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980732527781374738436) (lf 116557158940756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224218816401005428890) (lf 1135002771931267118) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103053717709) (lf 139646433427546) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260685) (lf 1153011674626949142) (lf 3260685) (lf 3260685))) (node (node (lf 10671546511) (lf 12482723868) (lf 10671546511) (lf 10671546511)) (node (lf 8412670170696942895236) (lf 1135006070466347060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 124809066578008) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408207) (lf 120958091526192) (lf 3408207) (lf 3408207)))) (node (node (node (lf 106501) (lf 10604290076) (lf 1153025970023153712) (lf 106501)) (node (lf 15906349233) (lf 1135002774213197870) (lf 15906349233) (lf 15906349233)) (node (lf 12322920481182758551566) (lf 954865383100809274) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974899) (lf 6936768482219049484300) (lf 974899) (lf 974899))) (node (node (lf 9961593089371192508422) (lf 14362386518) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740181) (lf 138549069316216) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 113257751511118) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065690684) (lf 1153049057485979662) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 963853893275631750) (lf 9060614234) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091061) (lf 7527109350565335220276) (lf 16980091061) (lf 16980091061)) (node (lf 23623114832) (lf 1144039658134372452) (lf 23623114832) (lf 23623114832)) (node (lf 3277079) (lf 1153049058022850582) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 102260621656092) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 13690994764) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 124809335062566) (lf 909387) (lf 909387)) (node (lf 3342681) (lf 120958896832572) (lf 3342681) (lf 3342681)))) (node (node (node (lf 204807) (lf 102265185673274) (lf 990896383974686776) (lf 204807)) (node (lf 34637904994343) (lf 1294456) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 102262098362426) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 1153025967607234572) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1026922978548154426) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 139649654702126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650887) (lf 116556286394452) (lf 16577650887) (lf 16577650887)) (node (lf 14093884496544902529086) (lf 6936768486617095995412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 139647037456496) (lf 12416458905) (lf 12416458905)) (node (lf 4228358201) (lf 9371864822732938641460) (lf 4228358201) (lf 4228358201)) (node (lf 134705812644005) (lf 1022408384407977998) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375413) (lf 7010591495007622332442) (lf 3375413) (lf 3375413))) (node (node (lf 127005338427555) (lf 963883575726948380) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 14228062292) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755)) (node (lf 3391845) (lf 972891879459455056) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 139648580960263) (lf 990899682778054716) (lf 1253521)) (node (lf 7010555477762724118670) (lf 112160790151244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 963882476483821644) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 1153006176531857422) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812127763) (lf 963883578881130574) (lf 1812127763) (lf 1812127763)) (node (lf 33539064487963) (lf 8486430111093989425198) (lf 33539064487963) (lf 33539064487963)) (node (lf 103971162662587912732344344) (lf 117655798153302) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249059068) (lf 7674701299961603538964) (lf 17249059068) (lf 17249059068))) (node (node (lf 33537051025429) (lf 10604118044) (lf 33537051025429) (lf 33537051025429)) (node (lf 8338874188302428700867) (lf 98962489688116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 140752723279892) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522881) (lf 140752253567002) (lf 3522881) (lf 3522881))) (node (node (lf 7046897705) (lf 1035945568885194780) (lf 7046897705) (lf 7046897705)) (node (lf 927853687049044106) (lf 15435874400) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2072813) (lf 140754334384208) (lf 2072813) (lf 2072813)) (node (lf 3457393) (lf 1153035864822644772) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 8560118009296671146032) (lf 1597573)) (node (lf 12550758563) (lf 8053981212) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 9371864826031473524794) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722499121) (lf 720660612170072076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624369291) (lf 954862085975212084) (lf 1153040265150922822) (lf 13624369291)) (node (lf 12550824083) (lf 138549069316186) (lf 12550824083) (lf 12550824083)) (node (lf 134705007239381) (lf 8412679181188222074958) (lf 134705007239381) (lf 134705007239381)) (node (lf 13872496542763149099064) (lf 7674692289463813898254) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 810731505810817156) (lf 117653784674311) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124061) (lf 1135002771931463726) (lf 4094124061) (lf 4094124061)) (node (lf 16913244364) (lf 1135032458745249888) (lf 16913244364) (lf 16913244364)) (node (lf 3244303) (lf 7674674279463350894614) (lf 3244303) (lf 3244303))) (node (node (lf 88521290481808) (lf 14362001436) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 116560715481146) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 17181925536) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244369) (lf 855785095008075832) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155205) (lf 1105948) (lf 7969930285327948841008) (lf 1155205)) (node (lf 15906152589) (lf 98966650683444) (lf 15906152589) (lf 15906152589)) (node (lf 16040730831) (lf 963872581281824826) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 6936804511016068513804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198828687) (lf 15301910628) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916265447589) (lf 810743596478529582) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1026933972792016974) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224653533) (lf 6789095454835348815892) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825410071) (lf 8926396512) (lf 3825410071) (lf 3825410071)) (node (lf 8523341883) (lf 837768492777685044) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 1144040757646000230) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 855771900465889306) (lf 3522845) (lf 3522845))) (node (node (lf 10773132748219717271556) (lf 1135009369000722460) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416071) (lf 117661569302606) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1022425978875985968) (lf 614443) (lf 614443)) (node (lf 3473755) (lf 972881983854805054) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335897) (lf 117658348462166) (lf 1153030368606601272) (lf 335897)) (node (lf 34637770711055) (lf 927843788423544890) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 1135009369001164858) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 140752253452300) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 102263507845178) (lf 14026940559) (lf 14026940559)) (node (lf 8120639541) (lf 7896044228741662457902) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 116556286525524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067255) (lf 1153018271562596372) (lf 17249067255) (lf 17249067255))) (node (node (lf 1269787) (lf 95668115193884) (lf 1269787) (lf 1269787)) (node (lf 1441185969646010416) (lf 9298086853637220974644) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074085041039229124) (lf 936826794463068174) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277113) (lf 7010609509406131847194) (lf 3277113) (lf 3277113))) (node (node (lf 1035923583082487942) (lf 1035941170838618140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 14362083414) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 124809335259198) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359079) (lf 120960775880792) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646745) (lf 837765197128482862) (lf 990906279847919676) (lf 1646745)) (node (lf 8781505959783715618958) (lf 113260301779022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 1135019264605634636) (lf 14295916739) (lf 14295916739)) (node (lf 16443416757) (lf 936836692953399310) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161191059) (lf 1026933973664432206) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 9371900848231422787630) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441764505) (lf 1144031961552978006) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 990906277163565076) (lf 3416479) (lf 3416479))) (node (node (lf 1279055281468375052) (lf 11677319196) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 55531042086981) (lf 1144013269855060020) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 828747000475746330) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227973) (lf 846766900637040676) (lf 3227973) (lf 3227973))) (node (node (lf 15637749927) (lf 6443188252) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 17046683744) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 140751984681048) (lf 8523751535) (lf 8523751535)) (node (lf 3424627) (lf 6936768496512700645414) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 7305757426680649449520) (lf 1597575)) (node (lf 11879669901) (lf 139646433427484) (lf 11879669901) (lf 11879669901)) (node (lf 8707800064226900869260) (lf 927843784262795322) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 828750301762093068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000833945388945089052676) (lf 98964972961844) (lf 1153040265822011472) (lf 81000833945388945089052676)) (node (lf 33538930286613) (lf 139648580960352) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771093) (lf 9298122896727891165262) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007675) (lf 1153025967741452302) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 117656670634070) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 116560312827956) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114521759) (lf 139646433362016) (lf 17114521759) (lf 17114521759)) (node (lf 3195157) (lf 990895282181341206) (lf 3195157) (lf 3195157))) (node (node (lf 88521290481808) (lf 15435874332) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768226848774) (lf 126456320278586) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 936838890701586468) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490133) (lf 972878685319921720) (lf 3490133) (lf 3490133)))) (node (node (node (lf 122887) (lf 8926461980) (lf 1153040263674527792) (lf 122887)) (node (lf 1062946280492531852) (lf 13825720398) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16040714439) (lf 9298122885732774887482) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 1153022669072302092) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581174406) (lf 16912523388) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702591025301) (lf 116559910174766) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384967) (lf 1144027563506401358) (lf 14564384967) (lf 14564384967)) (node (lf 139104127525053) (lf 846764700808478740) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5973155865) (lf 125353252028516) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866543) (lf 9297996781644673400884) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 124805308317708) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1044923084815794202) (lf 3260709) (lf 3260709))) (node (node (lf 15369281699) (lf 112156629106716) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 13825409102) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 140752723509296) (lf 2056429) (lf 2056429)) (node (lf 3375457) (lf 936856485370658884) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187975) (lf 10604290144) (lf 990910677626060856) (lf 1187975)) (node (lf 97318524510351) (lf 102265185501242) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 9372080998813587701818) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131061) (lf 990873291411587086) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 1144016568994218042) (lf 11879587985) (lf 11879587985)) (node (lf 101716906541208) (lf 8486340039101441851438) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348809) (lf 117655261102166) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067199) (lf 990893083023835156) (lf 17249067199) (lf 17249067199))) (node (node (lf 102815008776331) (lf 112160789856284) (lf 102815008776331) (lf 102815008776331)) (node (lf 1597507) (lf 954862085102796852) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 140752723230734) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 1153024869035114522) (lf 3440955) (lf 3440955))) (node (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 139652339056726) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 124809335324742) (lf 7584194637) (lf 7584194637)) (node (lf 3260777) (lf 17181671584) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1006739467) (lf 954858787440328750) (lf 1153040264479834172) (lf 1006739467)) (node (lf 7583703081) (lf 116558836531284) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 1144026463994642508) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 1153011674090078222) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 113258758340686) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 963865985822670894) (lf 105016045559963) (lf 105016045559963)) (node (lf 977398781112287384) (lf 8053850202) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178761) (lf 792721505414152214) (lf 3178761) (lf 3178761))) (node (node (lf 88521357582479) (lf 927840484519739420) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943860034904068) (lf 1144013269855109172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 124805711134758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 140748495519780) (lf 3162439) (lf 3162439))) (node (node (lf 12416589993) (lf 138546787336220) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301387) (lf 15436021862) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 17181925596) (lf 7449927759) (lf 7449927759)) (node (lf 3375481) (lf 8560118003799113007142) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p31993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b240b68e2aa3e308742eb51ef9d9238ac0b68f40a26311cc283481f8d5644c440f47938fe21e4a3adce2102da3cd2358c6b10eb5477e8ef805ca3db01748ef80a2a3d743643b451e9807200f425784d90a551ec63d888210f7e14aa89ad13507f11f4e3f887d2815f00fc05751e78bfa1592381c7fd0e0601728e5d1cb00b9473e02e91cf036d47963e88805102d098613081d2a3c71e9c394c80d0e5147863ed87b68feb20543fa863691e310a425b88f08f531ea438fc80f0e3d477e3858700a3bb03a409151db828e04aa8eacba523aa302a3fbc8050fee18da3a8c8150ea11eae3fe87aa8e27203438951d9866e2e92385c80f0e15475e06f807aa3ab0cec56651d381c201ea8e8c70b101e1caa8e7c73b0e01473615c8330a3971c0c3fe87968f73011c13c473d8ffa1cf236ac15300f5059e34184730a0e1ee43e4876310520bdc2d886d482cb059c0108164a1a3181434190d08a1b42b433185a90d5112ce17b87650a1912ae255863f0965472603b8468a38f0a5c14a9168a2fb1a8c308917c8ecb1d943b887baa38b1a8c34386090dcd470e29790d5a1aa1ec2369c69d066e1b4a8e0c0df033d466e8cd86e68f4b20143d247e3a12615047f745b98bf2112c2dc87e308551e563e48794a37f1dc43b247db8fe21f6a40fc81f0eb61b3e34d86cf0c5e0bca8dec7c10a5946ee86c8810a3731efc29751b782fa066a8dac6a50d86190418451b38b0637ea8d8c8150f8146be408878d90421e322b4c5350ad146b634085fd0d9946ae06a80baa2bb0e5c2b247c78f8e45728d4c1ff05d1469e1f2841aa34b0f5403d51a388e61412382c70500b946860fe85a28fc71f8c40a878e8eb31ef43ac519f88e612ea8cec5730b411bf637e86cca337191c184513b8bee1b323f2c7e50b711bde37b88128f67112c30f46fd8d3a207c41186fd0dee20443d9913b0b521aba8a7c69d07c217948a751998426175a8cbc389083545d634e87c722ea45728cac76906b545d63d886cd0dfa18948ba519390421ec28aec69d0a12141c2d7915ca3231a6c369518f80ee06628c6c7c10a5d462e40988150ed51f1e34c881f10461bf437b88110f66462a37cc6f90f8d462e28485070b52189c35451898cde12b227ec4db097513e627c807709f9461e23b8479005946163d886fd0fd2187a1f5c3ed07d600b28c1c2010b41460629c860b074e1a2c2bf517f87ca454a8bec33f0dcd45ee29c853d03a51f8637e87e10b7145e62dc881110421f828bbc6f90f7145d640886a8a2e717948b8c69b22da1aa48b7c8110dfa1ec440f90caa2db0f8c301869b0c4a189c36684670a0945ae40a87b2a2a317742fb91510d9945a61f483e70059459e366846788ce1eca8b2c02902c5458e32a836d812e0db4080802ca2c30cb42f7823ca2bf160c2b3515d8c5a1b328adc53b0a7a00b28acc6830d991e2e3f8878aa2af18748aac813102a1faa8a9c5f1221145461f0869b229f208c37b87b3103e1bf440886a90c4e14128a6c5f722971a6c36751498a6e19b42f38558a28f20448a2c6fd103e1b328a1c0b704260cf413a5141842609d289fd131103d1f6640287d885c70b8c2dc4569872e15a289ec5b90f6e1fc43f250d18d3a081c19d815921a21b5289dc69d0a0a189c35651398b5616dc30f824d085d1b3634d86cca26f14141fd91358f6220843c451338f6244c641088108e971fc43a5512f83a218340ea512d8096074430690e28e0b1f9c382512b86ca0eaa894c04b0ada09940e942cf807607c40d481c4858b0b1432082cea24f037c0d0512581ee03d432a5123851e0c22890c4bd098219527e3d11d1f8e0edc7e74fa39f463e140f78f909f4707ac0f68fa29fb3447c7ec83c51f9d447e1e383c31fa544761dc83c31f89446e01c814b00f544662b983cf21f515d629c85750bad445e16486770a9a0e3a88ac04d06d20f941d451138096082410581d2a22314dc29d838ca21f07cc0f8823ca21b10ec1b483a8a15310ec854510b83da07a47c282291ee94426352820d0bad441e305910587ca175a87ac20921e943ee02590faa20707b40f48f72a20303cc08b50ff868a18441a450fd81e6052c08b50fb83aa00ac1d650f9899e132c32a50f7879610cc23450f58c1a09ca879c04d079e01ea878cfe10c323f52877c6df1f2543b629c86a30d0e1952875c0a90be208f2874c0d9032d439e1ec85a28e77203c39d50e383e2438a872c14f033d438e02581a903a9438602581f303ad1dfe406877e8d631bf440886b0a1bf1a643ad87630dfa1be440887b90a0e142431385a90d61437635085e70cda1b0a86dc3d900f54366410875aa1af431c29550d590421efa233c6f710451186230807308cd434e224852ea1a3430417b50cf8d4a0cb42f786c28aaf14dc2ab50cd8e5a1ff438b50cb8d36180c1f186cd0c5a1412864c82b0edf0d6c37dc6fb0edd431e85587bea18b070c861c5370712157a85dc2f50c5242ea860c8230ebb20543ae50bf851a0bca85ec4490a5542ee17b85ab0d5542e61ea85a2a16f1a6c3d887b30dfa1bdc40888230d52169c36650b58d4a083418442e3902a1f8a170c2e300ea0b82859c29503a942c6270867f215f197c16b8694a15b1a742388504a157208440f419d8cde1b220cdc19b00de0672854c369076116761ef83970855166e2cd80790b39) (ReplayFast.packedGroup 6 0x12b2955c67705914aa60a782e6a54f0e0c25452a5864a1aba951c06f08d54a8617f8164a53f08d42eb529d828604aa94dc71f0de94a660e192978bd6157a94ac06f0a054a4e30985d6a5231a0c26d86d1218e14b2947c28f0ca9472e35386f288b7472c22d527d8cf649f2946c5e10cc21aa2945c09101814a261069122a50f085c10c9186a50b06f411e450d88e21432940d2810a5949f632c9147a16e14142d485af228e1aa2286c6630a1a42dc282882324f94a0e270852ca5031f043df86f721561aa42d386cca4ff42ac282927d8b5e1b3293dc581072a15e293cd1770a0d49de82b84b71e3549d689f86aaa4e70d941d451b1a45a11248d852718c121a1c1e683db0af149be30486870afe15e40fb85a4a4db11d4254526b9faa3f342148e7aa4d307dc0e85267a2d61412932c3270d55498e1bc876700b949862f3866d0d81497e40284448f931f243ff525d9fb63f3425b8f0ca46b179c91a525b8dee200292cc1530a05495e32d85850d25495626d91bd8a1a46f2929c7af0f69494613a827704220752927c4b9249b1e943da524b84260c2291fd23f0a11492604780c0a48f14dc1c484af248b449408b52439fc23f6c3478fa4a273178c89c524183860b1a91fd1330d5548f61c484a88a1b45ac37b850c801f003c38a523b824648e63948546a46f19cc2ab52358cda155a8cbc5e9232d48ce04780baa4634354296522f890a1f563cf87d4a45b1794354522b8bd219cc1c48556a45344cc356459d88921672913c659244b17948f69223a2661aa2910c7930f6d487e2f686c2a43b17b428786c0a437139c295521781c20662903c4bf0a0147b623991e787c214128eec50f071d468e1f18504a33719742738690a2bb034c03d513986ee150a89bc4e10d2144c610085a2a22f1e443d284b8a217035405f50eb86ca0eb285fc4dd0d2142b61f090aca17706340b14821805e47b2259c69f096516e61ef85b8902b181c89c480f8d3a44da406c03d222d20160239216900714dc90341678d3e059a286c6990a191ff601b90ea8ff71a6485d47f98d0a45723f9c6a323351fc60f7910a8b3b17fc2ce47ef8d3e42fa3f3c04123b91f9629a91e684c3012c13047df8d3644c23ebc69d23450bde34f82f68a8714cc2a1410d806204322b2c5350ac906e601981b8836f00cc0db437b806a0dea1bcc03506f10df601a837c814300bc050409d805e027204fc02f013d028e01780a28247010409141278082049a092c041024904860208120822300c408840ad807e02b2058c03f016102d601f80b4816700fc05941cb8086072a0e4c04303910dfe01a837e837700cc0dd41cd80860732087c031021d0e6e022839a873b01141ce4399808a0e621cfc045073d1b4634d86d08acf14d42b3479b902a1e6a3e7c8150f9d1c0641087008f9320843eb47a390421e8a3bcc7e70ef11d1e3f387468e7f1f9c39f470f8fce1c3a3c2c7e70fbd1c663f387188f071f9c3c247778ffa1dda3a2c7fd0e891cb63fe872c8e431ff439047718ffa1e0a3aac7710ea91cde3b887368f3f1f243cf47d18fe21f923dec7f10fdd1ebe40288028ea720143a9479d900a1e723bec8050fa11d9e3b3877c8f0f1d9c3d747758ece1e1a3a6c7bd0e991d263de87488e831ef43a0400f901e003a3a1c80f0ee91cd640787348e1320343a146378ff618da383c7f90c6d1c063f9863680bb1c2402e46ff8e0e017237ac70100b9151e37f805c801f1bd400743fd86ee178c33383fd0136090c0da8546a2bf17d429a915e85e71a7c17942fb8d3e0bea17ac69f05e90be634f82f88d531a6435446af8d321aba284c69d0a11141634e85048a0f1a74283450b8d3a142a2a2c5330a89151e2998546a413011c90451db8092476a8d5c047235544a60f99128a25b07c4896512f809644ba0cec6a1033944ae026912aa2c308348b051438c26450a90cc60322b1448e3529122a1530134854510d809a443287ec03921f944660fb9118a20300e488041d1809607420e9c04b03a5075602581d483b3012c0ec43ad809a0eb21d8c04d07610eae02683aa875301341d443af809a0eba373c6a30dcd075e02581d6a167012c85943118d4a0c42362c6a10d8902a601b80a8836714f40d9436f8a760dba08dc0390235046601c8118822f00e408b40bd808e02f2060c047018115fe29c857e825b0124096412f809204ba098c049026102fe02380be8173011c05c40bb808e02ea095c0490255047601c811c8ab314dc2ac455d8a6e15722bec5390af915ee29c857a8af314e42bc41c5807607121c6c03d07190e2e01e838a872300f41c8438f807a0e3a1c9c03d07250c26352830886171a94185430d8d4a0c32187c6a5061d156e29b855a8abf14dc2af46c98d421b22363c6a10d8d1b0e35086c28d831a84360517b809645ea888c03d2221485e05c8091242b024c2eb5213962e09f469c52118caa040c906520f88f611f4016520d8b9e173404c915aa41700a401083eea413024c05d52078a7a173c0e2823ea40b0f7c224842ea4073a7c128900aa40311d425751ff82a20682735c15305bd396e7358e0502da396a8fec0190036058a358c6990d6146c62988813a362204a40fc699103d47ee33085e10d571a6435551f99fd63bb4150904ca3ef0f8c85651f582da35d2356c6990d5942fe10390bea3e7)) (q (ReplayFast.packedGroup 6 0x195287dc07700ea43eaa31c1f503a951860788141025d517e0a081451cc20a84749521d8cde4872a2ec1f3040215f29a1c4732685516e0e282cf03fa15eaa2cc295042e0c22a2bc149022d49a62bf92690af151562af81fd0aad2ba6229844f15d1514e2f88242a8a3053488054058cb65012a27c0db01c6107a95bc0e1256d513606c8420a18f139c33d90c70a59512e06f91fea89311cc2855447829e0ba28a2d1450ffd51160c68528a88714e434592e8a88312bc20a84aca37b139c8de543f86564aca974c47525d150f693a86cca87711cc90d514788e61a0c8a347f98a6a1fe290dc6a92266468a86ad0d5243550e633f84e10d52496c3485437804e0742a1acf8b1f6a0d4c7ce543390321ef430d54318b1e1a42a17c50f0339441e29c9106a85b20943d78690a85746fc415914aa18719cc8615403a8061512a14c20d069a0c22a13c7e92156503a3e4d4030d21159634887c90ac9509614991250599508e8a585b105e512063a987af0fee0a9c2408694a8431a4ca0fc7af0fd950763458578a8371a3c24247078fa21c1aa0cc7d30f6d505e8d19415a2ee206c3575413a266141a1abd1eb06ad50462fb85df08a6186aa07c5f7281b19ec36650c58be24312a05d3fb104d4a962ee92a4a813070c2f5823c8f9f1f3c3f55345a68a2092a03c4750a0150162c78542a8071f3c40052e78fa64b9aa00c151242d4ffe1228241037a083c01653fd863e1aba9fdc7bd0c394fe6332831d0d55431e86386cca7ef0e2425853f586321aba965c5eb25954fce33186a8a7e344949ed530b875a0ea488a930aa7df04bc9f6c0fd01f619529f5c08701a202a436780b927d30f9430993b48e371dd438d47718192027c386877108520e629f3d3d70a8d4f9624193e381d20442212c5bb0b92107a20ec4250b8210729f0c419080e175a9efc295042e0c3a9eec3b506c2043c9d98378a7b7052408c477b8e821dea9ecc14503ea0b929ebc72902414f5601780cd0a8d4f4e2b784c507594f462e185d508414f3e33a855ea79b1dd4399474d89060d841bc42838dfe1d341414ba786720cd45d3471186f21d9c38853c5a78a168a9e5c0e308d54f26207846aa78f01e49e2c0750a014f0e200846aa5f301d497c53c18242002c0e4536781064d9c99b53bf829e06829dec3cf075d4eee0a893b1277301cc0d053b78b76172421053b58be24b629d9c7670e4d4ec60a88500a75f01dc0d053ad8ed20d629d5c15305cd4ea639487e6a74f01e40388468a74b03e48ed53a381be0a249d0c07503414e7e06c91fea73b126428151578bba455a9cdc3bb0e054e660718469272f01e414453958bba4e4e33283230d554e462f786710d91100620084110bad4e3e0f38033008204dc382538d84064b8a9c5c13d01d24e2625b8122891b123424d8654a70304d4074810f270202ba9c3c43501794e1607f8089060205a29c1c29305c94e063908716a6ff15441c7537d81fe19529bdc0e9021d4de60d681c4858707f4013912505864dde2a781c483e307c40e853758aa216929b9c49d02314dc6086800501394dbe263812ea6db15bc2d0536b81e604629b4c0eb02da043a9b3d35901414d9621984d107514d8e04480a8a6c315342d2535f812a058a9aec1a503954d6e03f80af013e4d663858714a6af01fc0585355893204629a9c46926a301bc280534f8a9a126c1c746cf810e034405d46338d3e18ac3e88761104e1b3a315c62b0c664d368a590c1a1820bca9a5c1f90389455e8ab86a8a6930fac98553478e2e1cb409151a5807a46929a2c7af0d254d0e33f84e109714d0633b9187095d4cfe38087fea67b47942a1462f8c5e0bca99dc0c71f154ce60a582b905d14cde04180aea66b0324738503187860ef48185333806200d40198ecaa663052c166532f80ee01e4173532980e24ca2996c07100de0ba2995c14505cd4ca603782e6a64f01dc17350eb879243aa992c7af10494c8e0d281b6a11b42348308353207d4c868c8931fa18e14ba98ec20d262e433a98dc14d02394c66106830ca62f19041875315a27e1aba989c4db02164c462378486a2bb457413a530f828604c205fc0d3017d4c3638f872aa617182c2eb53098112058a983c08f02c54c16302914aa607042c1534c71889231c2980c1e90e094bfe19f821322fa191c18852fd8cb21ab2185c30b061a191c2e586e6a5f71c3c39152f980de0a2297bc21306214bbe38292eea5eb181458652f38cf61b42978c157061d4bbe3d684f099df1f0c2964cc5a5de33142738ceea5df138426d8cd6a5db18b42d785049827308c2248c12a5d717bc36152e98cee1952973c1b50a894b96305868b074e15e2971c3db0b494b8618e87eea5bf198c35652b38ce21b0a958d2b125661b0a96ec5ab05f14b6e1048274a5b308242eb52d788e2141a5a9c1c305992d2e5a5844916a54b561808654a5a70c947d952418cea4902968c5b30a092c4e3028b1282cf05640b352658cca4992967c665216e1f1a966c14102554b2e0e18558a5930a3c18552c78b0215ea862c67321894b1619386650d594b0e3808810a5831c0c38b44fd88de13f295fc65924594af62ea8240a57711cc2388cc4a573051c09852b781b2107a95ac3e50a494ace2dd85c30fe54ac631c86410dce172c18451638dba1b648b19108a55f01cc0cf52ad88ea) (ReplayFast.packedGroup 6 0x52ac207946d27920f5c419532fa8be0aec6d0932f045252ae6c28d931ac634fc0b99474a65f07ec6d485390a7a075429c8d931b1a362c6bf8d810ac618645fe510f8032017c0544da98bde18f46d086c90b9e443c6d4932f292b08f4a3dc2bb28bd4cbe2f78da10c7a1b248878da9029607fc173510f809a173c29c853b07960eb49e48243048200ec0fd80e328ca525403d4fd9810e02f26d4c5390a7636a499783aa9b5317bc6d085cf0a7214f46d4910f03a936a66d08da90ca218f46c28d931ac651d40b98d3f04520b341704da9888251fc6d48fd91b1e364c6b18d8d1b0235fc6a6813d0062033c30c804328f536a66d48dbd03be36c26d4c1ed03c636a2a3fc3cd28fd52a6a3a8e00a94b01dca5254a79bca18646dd54758a6e14e4a3a54a580f20ba2490c0671241528e0a4811c99a7334c2c18cd4a943048c8f184eea92703cc08d5475a8ea524c505c5890b1e282aa3ccb89170a2e2e2c18b8a9273050449c54778a6e14e429e94771242068403b8075029207142d094791649517e29b853d28bd527e2c285891a29527601080a8a9371de439754998152008408b5495828a4b2e321864f0a7214ec26b8433075536866d0832f0a6e14e42f79495259651dc49091ff034201dc03a85a129321aec6fc54999bf637cc3478dc49bf338046fc868f1b915256a4a8d94a92f0f6c2d054958d763642a49c5370a72284c2c28a0ca92314e429e81d4a91f14dc29c859aa91b1b7c378548b85f216dc285548983fa08faa43cd890906363aa42c4730a0d520e29b853b092a0e3aa40c5630c32284aa3fc5390a7612fc1d6547b84a20a0a419c4af0a2520c6418883300f5519e20483d1071936866d086bb065e14dc29e85ef1b2a4b2ca3b89211b92068403a8149038a35bc6d282a1165146ce0c681649abf00e46af4da18c7a17bc197864f0a6e14e429e853b0b36364496594771242519c0d0807700ea05240e284ad071e36845c48b8523662e2a6d0c5390a6e166ca3c947528f63682a3ec5390a6e166c66b8cd316be33542c19478a8f735ac29b810b0542370c66954799b4635b41508dc6a8ef019c03481a0a8eb14dc29c8a17941e285c2c18a14a6a7148428f83d726a551ce0a5811ca8e301743b3837ea8df14dc29c8989130e160c4c2546d87a20374205846aa8d7208c3ae82f4a8d30cdc5ce4dc39b3215046e15467924247fa965d2cb029e019c0d053c981ba4f22a32c15300f607fc0fd823ea8bf07ec0e253d99b0635f41508d62a59724849df519d84060b7a6afc0f30112456a4a0c5370a7201dc03a859e924301c406f80d91005228603881a09137126498d482d8f7646fc17a47ad87c614223c2c0e308d1166633686c88aef17dc33d914a89ab19d496543a1879e2482027c041009e39a2029c5bb0b8609d2028c3b906c2120c1ce84f10f061eb2027cd5f1ac2010c74280451d4a25042bb84d527da013c8ce8eaa809f226c29f83a100863a149ec8e931abe35840228ea5128215dc26a93ed0ae63abc2b0805300a21a3c2cc87850f5a013c416812e91370e840218e8527b23a4c6af8d61008a3a944a0857709aa4fb42b98eaf059e39fc44d8eab0d1e2284a2f936f8542475e08b8e60922706c414c489b80863a146af8d61008a3a944a0857709aa4fb48ce44d5808a3a940218e85128215cc7578577074213546b08d5f0c8219cc9ec82cf1d2639fc4898eab091a127c750889b1cc143ee2f585569283010c74280451d4a35846af894103aa009c0d891d7099a43ec09751d7808a3a940218e8512820754013919d1d56438c73f83a109aa19cc9ec8e9312263abc1e785a0922719cc489868f1d42228425382a11cc146760a3936e9283010c74290e31cfe0114752807900ea250475584c7075a00a4097494180863a140fa8e9303ee3abc03a83a10d1e22841508e61127303c408b43a1808a3a94268882d0742135433b80431d0a01147528d611abe475a416c1431cf5013e26a847f008a3a940278053096a131c2788eaa87430e840228ea5079a0f2403b84d50cee12bc23a8479025d0e8603b84d50cee01147528d611abe03c41d08e93055e20b21d0c4d5008a3a941e6807900ee01cc33b83a0924307dc8ce49138d1e15044a0490b86ca0e3a26ac0451d4a134426a45558ef21eb226ac0431d0a011475291191d5e519475584d500ee01e41e4812f1d4203c4730848312261a3c1738e9289ab519475580451d4a010c74291191d5e135409781451d261a3c489892109b624e226ac4d5005203c473085550cea0e3c75084831226242c34785411d260af473f455589aa010c74293d91d261a3c48988a109060a847508e7f0aaa0e3aa32c0451d4a051c1e684fe91370a842a0889a89ab010c74280451d4a35846af84d5028e131c1e691d7825e00a49f6857707590e860218e85008a3a946b08d5f0742075401381b1105b133409743a19d56010c74280451d4a01246b08d5f0ae615dc75793ed0d1e04bc41683a100f5135673d81431d56010c74280451d4a01246b08d5f28ca15cc2bb8eaf27da04bc09583a103023a7c26a92a91d260d4c3478e8d105a475aa32c0431d0a01147528d611abe5194014802701f607542668079075951960a180431d0a01147528d611abe04bc09584cd030206c474f81d509ab07cc0fa8e8d06a63a4a266c4cd09aa))) (q (q (ReplayFast.packedGroup 6 0x444441954e580fe03140574871810e0344054486d90e221b403d54e387ae1402a70c0f326a94e6e022939aa9bf004c00d807aa9bb06b414c54db8022006403d54d9a24a0462156c2bd055a19529d2c18927494cbe385932ea3b74fb48ed54d786ce0e32a6ac3d7086612fc1d454d3808a0d8493154d187b211aaa67c20925f1533615681c4a997182c2bd54c9820205a2a63c08b011a175aa62c55107194dfe1ea937ea987095c05654c1885202baa5fc25101591ce60188738a97b00c409e83c30e7105fe0bf93eaa9770d842b1839aa6e703cc9b954b980fe0fdc05054b7806e036403d54b587ae11aaa58c3b506c20e641bc87430f0152be18a83350fdd52461a181d0a7231964355426b865e4e4212fc25f04d6175aa3ec3b300e61dcc3a683f10151472603791c8a6eb0f549ba54798a9e0b3aa3bc1a50e8206da8e7c1a50086473a980c033027201041e39300a41310f490453a1875e0ec4039802501794d560a69354a73b11041d4537182a24abc9d8534b83ba06940dc51dd840607ec2ac5183888248ca888d30d021d436e037807309fd3766048825f017937061e4844124e536c607190da9b53098c0e980230179368601a83bf0e09366604180ac9b130afc25294729b0f08f412180db015135ee047915a99a3173c6684d67808e017c13c82889acb0cdc51d4d1b9aca36646e082a31acd33b66d493a1059133461218cd504812e0e30c8d8c970316246684b5d826a20ce07481208fe30f5c9e5477b8f7a1eda3abc5370a722e045c2858917051ce63828723021d09860688087017106ee01d80370485041e040809c814714dc29c8757295e460c41985ef0c7a368405186c9295e173c328875713860b2466a824301b647fc6c18d6302764f646be853b0a6e09846c48d930fe21dec2a0850f28de06ec5ae84f90a061ce408384b5028e1ca40918d7099ab14dc29e934a938705349ce47578a7614dc2f7863d1b421b2405182611066173c328853d00e601dc03c87571386090411e80a9038a00849aa82c893870f5c1e683db076601dc0398b891b0636146c48d931b1a362c0f780450ef608a44e18d3f093203341fb8d6d023235c407981371aea05c4410477b9b0a360c2e786510c7a090c1638d7d26c6226c14e8d751ac605bca37475781460f5c1e683db076601e429d85370bde18f46d086c904c220cc2e686510a7a0fc420f8757059207145c48d891b164f646be83611b261fc42a081bb0ef60dea5c4c07727711d5e29d85370bde18f46d086c9014609842e683d7083e1b0c28784f907b601e403b80731066194444d9371058e08a42e285cf0a7214f4a4681d504e235ec0d086f11b02363428f8619149909861e98dbc814720cc2f7863d1b421b24321864f0a6e14e429e853b0eae36c46de807300ee01e41d983d107aa0f246c3826117120e441f884150342360c6c78d931afe362c051868f0ac635b466a8d1b09ae136c6764b898a7614dc6de83c907aa01e403b80730ca214e429e863d094606841648d831b1e364c6bf8d8b038a359434785631711361e29d85370bde18f46d086c90eae36f403b80731066361c0d08d829b7b47741c64d878bde368431e86c910661d5c6d885cf0ca214dc29e8dbd0486361c0fc82c90389361e29b853b09460e3c0398d869b7b36842f7863d0d9220cc3ab8db101b610548888d8780ee06846c2834f1b0d36c62e786510a6e14f429d863d048208f420a948722220b2403c81c49af719442e783091ba236f46ec8db11af6093c1768aba9adb050407881188eaf20cc2f7863d1b421b0c6b68756a74352d40a49127048135b6327863d095e173c9d08d6d296a09029d0c5390a6e166c6c98d831b1e1a3c29c85370b36364c5fc8bff1243160c6004757906617bc31e8da10d8652bc6b68d8f1b12194431e8035077e248414d82c7059200ec11487571b87037c6cdc14903411d5e29c85370b36360c6c28d931a7e04fc0f7868f28ea05c46ba80f3023201840a0915b1ae2023c0208d4d018a1d5a490c5370a7a24846b68d831b0a0a7c14e8d631afa52c40e24d6d8b8a173c9d1819b0de20a141a194911ad3061413c49219ada35a449093a09ad335b4a5185370a7a07146b44d6d8a7214dc2cd8d831b86364a6b4c5390a6e166c6cd8dc31b2635b42418d6928f9370e29b85390d1e51e25c5cb8b1711366e29b8d671b8e120c6e18b5c9ad31a3ca3b84e7163d35966cd8d69053a35926cdc29f0542366a3abc7050eae0b72a57c8330bde36842e78241295e4c9ca5ac149296703640d054b180ea070408e54af8bde173c6d0823d106618f432885370a7a0b240e2807100ea0684993cd831b0a0d546c04833906614e429b8203264e1682a56c40f01514cc6170933105cd52ae0d291cea6e303cc9b1850f023120ce2f78da10b9e36a441940a39b0a364c69f8d631b1a35fc6c7802f02e60334051804303c604f48ef532f8e3e4dc24e1c5370a7236146c98d3f1ac636346c4817307ee271c4e18585138136a60a781a101be036412048338bde18f46d086c90b9e36a4419823d048607fc997814b05cd521e251841507214cbe32885370a7618f416694a505d2054c0a2932f082a0e32997c64f0c7a12bc32184d70ca20b346c28d631b1635f46b894871b1e12dc1518b58906717bc31e8da10d92193ca2f82bb265e) (ReplayFast.packedGroup 6 0x1c9a818c0210036036405484c52046120c80e854f882a4092262c3db26ed09167c38ecf0a9e15c4789813500ae3f9401880511b6636d48188f43020203fc8798e2f204a0914a6f80c301c24084a3e90230a06140424b9111092a195480e84c5077a534c80f547d81c240840618135008200c402880e707861c143918111288f0a6c15094472025091676780570a9e15c478981351fca0144073802702a2053c811901305420444391873f26463fdc7359517203d08ee11d85c3048943ce09a8fe500a2039c010801b004e52dc06c814f0ffa404c10482a102221c8c39f93232a2540c62b88f13026a0144010801b02da38bc81294b701b202a4207950502a2053c1f89021203a408c809903105424f94391873f0ef206dc00683788ae3006c07c8f4302da3e1c7178143296d153e03983b3079e0f641ed83d5203e4084811901d027a0b0c789854f1f0d0b0e1ed9023027a0f3c80f83b301ce15c4161454f806201440108db31b6a03e47a1816d1c5e05fc0548e8707e2535202bcecf00620144010801b1b6636d402b8f1301f23d0c2a78f87028651f4a6890f302da38bc81294b701b205fc054840f2a0a0f3c74383f12042407480f94d58192534aa68c143005211fc9bf901d0906408c8d2c3db0a0543ce76780571e2651f49b68f870286153c02880e70042006c00991a50e724074061807b21e60f6480f902127ba03341f894faa8fb36cc6da813d0276408c80994f9270f1324a85536d804e4e1a8d2c0571e263e1c0a1854f1d9e0144073801b1b6636d49b691a5203e030c0228738a70f0114021901f2a2e3fda2a7c0571e2636cc6da83b30a9e407c9b6901d077e408c0a3854b898e140202bc0291b6636d402b901f26da40742a583bf077a408ca6a9020a617054407094de8a9736d46d98057203e4db480e83cf1d9e04d4020803100a2006c2a5930b00de030c381870d1f0e52dc07080d31c5e4084a5c8e86a617004c40690f28a9736d46d98057203e4db480e83cf1d9e408ca3e853f2a2a152c29f8483079e04d4020803100a2039c01080291b6636d4a68837f0ee61d0c39486f5270e088c054930b096a048a9c3ce2f04820334062820920424e1c74354d180420fc40548e2f07ee53448105515890604d4020803100a2006c061805d0ece0dfc7c3949b80de52dc0708e2f07ee4082a3ecdb51b66015c80f936d203a3b3c09a80e7004e071414d93e527af4f5c38e53418042006c009802726814db61e780210036004c013802926fe15448c381c5052619dc9b68654a707033481052ab826a039c0138361090639ac9f2829b038a14fc1be85710ee539ae073871d0ae31ca49c4405780ae153e1dc83b52046153c80e40579d9e04d4020803100a2015c81183db0a9e40741b092ab1cd601743b385710a7e0df423f84f89cd7006c0098e6aa5570f6c020805101ce006c00984b502461cbc3828e6b818601ec406c1511f0d15c6767805725c6408a2a7c3db004e00a49bf8551038a0a4c735880c80af04d4073802700524e2c395871f00ae40749bf855108fe0714277c29b0221015e9c5872b0e3e04d402b93e50a7e0a6c0e242c3826a0104028802107b20f54810901d27aa51f47174051804e076c02d854f1e26545480981e703de3f948138051079e0f6c1ea901f204640741618ecf09de0a6c0e2853f00ad0b0ea8a901303de409c0f38fe503c23fdc0ed80271b6636d41614051aa2a404c0f7902703ce3f940f08ff703b6009c6d98db500a20b0e2b882c280a3545480981e11fee076c013805103a90b66866812080af120c1b0938b29360df2028c0292a2a404c0f38fe503de409c955937f203a3b3c0f08ff70a9e3c4c02b85610ae6407c9c1902309de12dc16c8050a70700a4a8a901303ce3f940f7902725564dfc80e81e11fee15cc80f83610ac213e42a78f1300b6015c07384b5073a1dd43998122a6ef0544a5b52abaa2a4ddc14992aaa6ef006c00980270042461ca8a901303de409c0f38fe503c23fdc0ed81c526ee154425781d52a2a404c0f38fe503de409c2a8901d0a7e11fc0f08ff700b615842b9901f06c20df43b9877f073a12d49d88f869cd70f540148db502a6542c9a78e6b27060b34a2185510b4113be1b0805b00ae13bc9f284830a7e1c8c3bc837caa2315840ea47279fee15c62b881d489df12dc02d805727ca120c38e87230e4e1dfc3bc87872a2213baa8bc57303a954560ed92a91f0d544e0e88ff6aa23016c0ed836107320e741bc8561089216841ec9020aa1f05b4a76550d87aa0e3aa85c1532a130f6c2805507a1f60712a82c16d1c5e0364a81c415015153fea808e2e8a9f153ca7f51d38036004c1e891d2aa030fc4a3cc0d90151153e2a7856d82863e1a2a7c1ef204e076c01381e11fee07542b9901f0052079c7f28db31b6a15c49f694790cee4dfc80e8361053615840e880f10ada3b3c02d805701ce153c811848302221c743bf839d096a04c40c8818f25b5153e0f38fe503de409c6d98db503b6009c0f08ff703aa15c49f6854f25c553fe809814503b60b9aa7ec3f107ee53ee0548e2ea9f303f401393ed055a4ddaa7bc1d51fed53d623f848307164072a79c36507920e2aa78c3d309f553be06683f7013d53b6040809ea9d70edc1cc54e9840601eaa73c15101a6067a888c3f7204a125480e4833826a)) (q (ReplayFast.packedGroup 6 0xb9622081850d9d0ab60c78f13001a409c02b9023078e016476782e5055a3e1a1bdc10f27521c72172c041006201440738029096a12dc80f83c90752072c21384330e061ce4810879709b653d41f88458855b00841568e2f01b20b92156c37b203e0f240c78f1300820034813805720460f1c02c8ecf006201440738029098a404c0a794df0186034c37a87391d0e1c2c15644c5a03e0f241e3805101ce00a434783a129ea131481084092049131602093d50e52048a1d0c10f0f5213c21bdc18f1e260104006902700ae408c1e380591d9e0144073802100520dec9c5872b0e521c7c08790252a0638bc9ea902107a21024a7a439f873e0e2e3ba805c86ff15842b194f686f70f1c018805101ce00a403980c301b2034c9cd87391c5e3a1c38682ada9ea01fc1f8809e831f3c4c020800d204e015c81183c700b23b3c0188051004e063c80f84b71f0e0dec80e82ad0186036406980e12736151c7178e8720421c5c3bf842926ae0e7c12385632a250dee02b9023001a409c1e380591d9e4aac7358fe5288e4f92156c2ad20420f44812840908d50ab6006902700ae408c02c82ad1d9d0b96a819024855b01041e3805100424094a818e2f27524f520c7cf130042063c03983cb0792408480e94fd05ca0ab47c342e580ae408c76784830082003481383c700b200c402880270e0a1bd4391874327ca0b0e1bf829b0a7e15040e28fe4855b36cc6da80cd019238bc743818527d5063e7c3818f096a3c4c020800d204e015c81183c700b23b3c018805101ce008400d801302461cbc39987050f0e030c03d814f20261a3c2788483203a4094a8282ac831f3c4c0c7802900820034813805720460f1c02c8ecf00620144397870503970ea4219939d20420324743418f9e260164073812080af015c7c340fd81ba52b202bc059001a409c767803100a2006c0098151057a40841e280571e26010407e901f031e072ca5b807b1c5e030c06993d51d0e1c4c2149337055b46dc7a141cb82a24aba0c7c17d030a3d0c74380c9010610a49cd8717015d03f61e68151240d015e0a88057055a407a02bc0f91e86003481382bd20420f140a880591d9e00c402880e70036004c014804500ae40741e98571296e01ec71780c301024e6c07dc7390e1a11fc04f83f10715015e02280f91e860f14018805100ae38bc0b68081019a477ca77405781f23d0c0188051004236cc6da80d900ae05fc74380c927361c5c99b4059801a409c76780270266016409a813d02763e1c7899023202603e407e8f43031e38bc0b6808101f64074156901f06c2072c81082bd87ae4c2a156c3cd0a9503ee07d80291b6636d41e982ad27da12341c7867505c90ab62648500839736cc6da83f729de1c343bb837b06f214fc2a0847f1fca071415684c909f1063e76781351e2603ec09d9013027a408c7c380590266003481380210036009c06c94b7079a0f4c1eb901f203a40841b080572a02063c3c0874306f614fc2a08fe5204a0714a3c8419057a088c676418f86c252ec1cd95111fed015e21384291d0e063c05d400d9d9e006c02b800d027a3e1c2629022801b015c0069023003613147c34109a7ae0432006c05702123b3c02880e700520b0c087871d0e461c243bc84c707e2153c80e83bf0e9a0dfc1bc901f0a7e00341e783a10b423fdc2b081ca898f3b3c084936d00ae00a4161949d00a2039c06180dd297a4082161c47f0906407481283d5082a0e2a02bcecf02124db471782c300ae131c811813d0e76039c087872300a215bc2a694df204604f406680c51f0e40842668e868e77014407383b307b24e0c39c456f81ce04f4087872326da0144061854d9b424d8480e44c7a6da0144073801b002600a41ed934f203a131c7898135101a01ec061873b0e71131e1ed936d00a2039c00d8013028e01ec06184c70e720ed42a5901e898f03e47a1808100260f6c00d814700f6016409d8f8720264c2ca4d80d32a16408474384b5098e407c1b0877080af3b3c6d98db500ae04d409e813b1e26408c809938727d9015e71782c302123b3c073801b0026043c02b80c3019a03147c390211d0e0f64985807b204613360a1854d099a407a2a6ce6b1e2513360108435030a02ea02bce2f058604240738ecf021e1c8c387936d00ae3f9402880210036004c01380291b6636d439c83b30a9a0fc439f94bd077e0ee4810901d203e0e2c8c384cd0caa03fc0838f42899b36cc6da86470ade0eb41d584cd084e10d47898e8700fe4e0239fcecf00ae3f940848e2f058615341f8936d01ce014439c83b30052408c39f901d07161254812473f87661cee1de902126163e1a2a6d36d01ce014439c83b3021e1c8c39f870f0036004c0148db31b6a027c003808100fe3d0c74380f9020203fc78986550a9a408c9e9901f076e408406b807b02a6404c15081b90a7e16922a6c0e700a21ce41d9810f005252f47359021203e10d42b783aa85874db40848ecf00a200a423f82c3204604f4241901d204a0f541c583f10812408406683c310410b0e23f83db0e4e3e1a122c1532339042602b8fe51d9e091423f810902163e1c8188e2f02da3d0c81280f9020203fc78982c30a9a408c393c1510a051536161804108fe00c40288027005236cc6da848329ea4074204838f204214fc2a680cd0786195437a873b2696) (q (ReplayFast.packedGroup 6 0x417c76f848320a553de120887104dd53d616b8b2ca9db090443892daa9ab0f3ca2a51ab84e246ac13c54d380961ee2a2ad4550b46155aa68c2d7165553362ac90b90abd53162f582270ab2157c1ea9130a9830b9c16554bf84260cf418854bda2b211cc9338822a5cf163c32d85db281615dc13d882725ce08f2a5dc09702c552e61e785a4a50b082c94254af8426448aa56c27d281504b6078812ca93f163c384549b8cf62f3aa41c5e10cc21512384c5fb0e1151f62f88422a8ef00ec035803900d20b9c1625331a6620b1aa23c1bd036550bea0293dea68b4d142bb542b84061692a05c5f70bb615dc2c7940aa55720442d892aaa8430f3c1d446018c02160c38454058046009c0b150c98c0a09f48649190a47f0f8491f42fb8d361814103833b0fa21d843db82fb27f318d428553e5a8421872970c0230416361a8dac5ef041a46d293ad275229546ee9fc91bb25c12e062c78b80a3bf0c5c8ef4da1877236829e1c0dd27854d2629c9348a48f19cc9234f1384023c4a9ebc1e728ed0b0e1e482c2874304f41d053d5876a534a6b3c0631acd35966b28a528b73177c2dc480f87c2203a9a7c675269d15561dc85548e13177438444cd8cf613329e9c083297d4f160c3819aa6cf03149b352cd81e24b32315c3db278916b62d6862a900716f440153518c124d42001c0c900054ea606580a0a73b0324a60538982724e229c5c0c929714e1e0be81989b5303546d4535b818a4d6a3a6c3b90e994e0e09c93e4a4af19f492b4ff783fa3fda2a7c32b0a9d13261f484c8a683044c9a0538183f653329b9c14d26e54dd60fe9374a6fb0f54a62532383ba4c8a9bdc5db280933462de8cd0a307062c8c147f98bfe1fe29b6c3db27a54c76196931ca677032499d5335819e4cd23f3c1350fcd1f9634087e4a6cb05249b54dd981aa3762027c03f009d242e1e4890a9fb303447ec536187a6520a94cc67525314d5e2f6942ea4e70f24939512d835244b2895c3c922554d46343926886af0c5413e8356901b0a4c406534f83864a6420a9452a6971bc4867530b8d961bc21abc33506ae52ba959d1bf103a1ab2955d0d905e54a3e0ac8508a4670cbc95952158b5214228efc33702b250ac17b51d38b4e16ac9a646d583fe1b522aac13906c212dc1be855509e10afe0a5811d057e53628cec3c3019e151a2aec6730ab944461eb84fea1e70f2c21983aea187124c25386549b4300d40228139204e368438b872f015a00149c4457d8d1615f2818c027025d409e02081390e05407e06a80bd1bb24852058c0090161407606b8439031648ca809c61308893fde2a881c49fcb04fc3814f13a79606942d24e8781c20682735c70b013d36d606e840f26c536ce937859a9b6303848ff4c95829a140a577c2011b61025604b80950bad2286070846a9067025c1f7480d852200b23d4c2010b4907c60d481f08f031a9494747798c220d0c373477185220a4c1f5473f87be0fe239dd1550c3d1c2613e861c8b3305240cb42d9a66e03bc16c427780e64d42137c2770b9609ba2b8c60f0c221824577456f94ea147c64a456d8bce16622a7d1230ce2170c364454d8be2106a2a5c53b0a6e0e3a266c6592879132605284c7841e0262262c0e910650dee09a937a858743e493942bd89a204b2156c4c30a010406080937c813f01fc04f400180023e1a111c59b034b17a486140018002063e03a88a0813f031404f417f8446175a07bc1a50391016620080a880a300d41de8704800300047c3400d879a01ea001c0832981000600080f701ea006c0148db31b6a05240019021001a537ca5b8e2f00a20f141de83c3076e409c80e9023203e4d3c9e9865480a303cc7a180f11e26034c7438081005e030c020805100b2407ca608717204a1c0c09c89c3204501660798f4301e23c4c017804100a2039c0148059204604e42a387130e524cdc0918427096a0ea202cc9c32049015ea4f8bfc801b01cc6cd8000800700040a480f11e26039c00d8013004e0af407091d3204601ec80e813907660f641e59027203e12dc1b093890e5e1e0c1bd400180a2039c010801b00263b3c018800d204e016402b9023078e063c07c8f43055a3e1c0a18001204203848e9807b203a0f2c241901f008a534c39c83f102da53ea000c18f1f0e050c02b90231d9e0004241901d0006011401f901f1d0e0f2406994de80070084767818f01f23d0c7c3805720460004241901d204a5414156800d204e0f1c02c803100a200a437a870b000601cc06c94f51c5e0fc4a7640039d9e00840c780f91e863e1c02b90230002120c80e90252a0a01640069027078e014415680310dea1c2ca8181071c5d00067c382ad031e03e47a1800d204e015c81183c700b23b3c018805101ce00840138db31b6a00042b8816d00e638bc812947902fe540c1f88e87203a00fc38286f50e461d0c16181108003063c7c38143055a0034813805720460f1c02c8ecf00a2039c010801b00261ce40878045007e00040018723203e3a1c387877901a601ec1e4901d29de53fc1bc437f87964d92156c0c3031e006c00982ad0ada01ea156c07705590dee1bf839c855b063c0618f870397060c0cc418f801a409c02b9023078e0164767805101ce00a47898041031e0ab480e84830e720dec25a84b7203e072c1e59021019a03247c38e2f1d0e) (ReplayFast.packedGroup 6 0x55cac746dd8dba26624bfc9670a3e27a236ec9a10de6028c35190d50dba18449f492d912fe0f7416b89610a3e273c3eb92532a011f56351861125b20cb43ea46dda1aa1bcc4bd8b9b131e0cb436e4b9b85ae0d5c4bb46dd931e1bcc05185ed041a1b741868309052e2e6c290899297371a8c0b180950c1e258236ec5ed01461b741a0910907ca25823b6c4890de611fc3b689f716de1d5416b810b06423104459c32d041a547417088b28edb122440586f30eda1a8c051874f8e9e266a5cac31702b211c432e828d29164c0a3a7c65d08e20c5c592952f26064fa43a78bbb232654d23b6c4890de6266c3b68b9d2af20b8423f820d164a042c190951d11673b64a49830e91634bc49969259277e3f5a3ead1c724951db61968b9c8ed73b64a518f948913202caca8b9517ca2e543798b9b09ce266418b88b1116619c42f686a301460cbc1358489158618449f4820925b22ee41f383e907fe113c4068ced1f55122632e8335040e09f41ad876d0ed61e743ae82f30c6a0a2c3ea848917c54a2636f819497372e5437985ed065e4a245cd4b9589ce2e54ab595a1134155ae3798b952ad5566e40486f9250548c691891f6aad717b4197928917412e56acd8b94a32b0c5c19a827d2ad64652084c0e9026a0422acdc4e72b424354acd55a182b2563a1aec35d0c321a5a933c5b324cd2e565ca86f299df1e74677559f90121be42964b958bda0cbc94490d5172a148451d559d8a422572a57c32b295d566e4c995998a42256aacac80b2b2a2f845f8899b08e21bcc351952f0c2217b4051832f04d64fa41048bbb269e4f842fc953517da09043db858f0bb609ec9fd552faa5e2b12acbc0952a8d5656379880b0bda56445ce86f30d764a2270bc1731c2d564ea7e9268a51319c435180a32512548c36c86dd068253ee04a94faaa7b0ccca68480b88fe144cac9880b2a7a11fc28984e708fe0b8459182d725e155a63e1852aaa7b54f4273847f05c255a4978557f92de14844ec553d89ce11fcabf82e125e20b5c58d52f1a0be3e84501d1ff02a201cc281480b94063b7c3aac65d13ee2dbc18b82d726061d54405950119ba147c5474edf88fe144c1709579133611fc0ac8edf02162c92501cbf108fe144c3798a03137e2d2460882d725e1280e50186f2a8330cb485a4a0388fe144cabc8a0313ee2dbc62092f182160c84196953c94072e742f7957905c20cb410686c9140619049789418940715b48258b790642280aac9c47f0a26564613586f2ab1f48c496b557f89ce114cabf55678eaa147c4059566a1ab113c86a91f6ab1b05440cf558ba83e5442aa1d1a507b6550a925c33f249515e63048578a5b317bc05192d8aa2309f4a8855898b5214123eac65d0b1e176cac4869705a20b1c3ea82c8ab13201c40087d30f36151424381b5020a0b32ac3d0750d764272ac2c3d30725560e3de87c4aafb179c2af554d84fa55f2917c4e70cba55342c7922f0fa618b44038690ab030b5c1ab557f8f6242b2abec5fb0c3d55ee01e803b0abd1f5608281b5090e1f542a254af867e52ba917c65d06ee48bcaa6557985ae2c92abbc2d716314966a529258a30b09f42fd9184aaeb017c016553788de54da7d4ce211f560fdc7d4541ba2720ddca0d53cf89ba42fc2abc557090912260e193cf09122d4aab9c16d1c4d155e2c083710aad55c6109833d061955be09d8486aadb0f7c3e8553582b254d2ab5d0d9232611c40ac95528e8f012c026857e8e6b175411f41c983921d1c397415b8e561cd40ad556985ae2c9aab3cb7119be0b5ca8052f7851e4bda610cb3109aa3082ab2c5dd27e5558e1a98fb8aac317a42ad4adf95a62b5c9728adeaabf464c856555d9022464c96b552f82b20c5c17b92790ec50966a978258aab7449408d555982b20bdaaabc105090d16be2d7850a85ef0cd410382f6a6070b5c981554982b255243b282f6a17f197485f5555a2d61d74aa9c50b2aa316dc17b55018cba5402a45d48b0e9d553e04983eea6070a34981554d86ee4deaaa5c08902d155260ac951ea917464c86c948a89130dc40828488a17f19fc85f5547820205a2aa2c0772a8701d42d255418bb6163c30d553f8bf2163c2ed837708961f3e9bd87cf0c3554f682594731dd53b7e7a994931dbd54ee0ac8a98847b44b411e54b98af652e42bf52c78e961ef412c861d038e4b1aa23c291288d54e630486870af554de26e848689031974240553588e23d22a23c20b288d54ce2e085d5048554c601d8037047554be0e3857aaa5b0f94210552b820205aa5a9c67516a5545e1bb9516aa5306f4121552782e63ebaa92c36707dd28be555827d145d052e0a5936a94730c8451c5523841a0a3c194830ea9a30ca49444f4987c6142a3d9c5f90f65301ea688c069dab163c69a4e339daa3d240b68e32aa43101420b85d6a5ef0cfc97b551f88e2546aa8ec29702360b8476c551b87c2142a8ced4c701511c4e389919c9b0f361c0448242aa330c3c0c68308aa2f176c2c7937b0f9e1872a8ac5bb0b92106aa89c3d3071d506633385db0b1e11c41bb83e10a86506428555118bf61872a85c8010ea20a9a8b2c02522c9541679881711c39540633f84dd0d2953fe76f8f5302da38f2a7ad4f5181153f602683a50059497e2e585cf0baa497a7c6cf9f06a63e32694c5891a5153ee0808162a9f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1c841bd4d69830e35a2318c63123cd55de227861eaadb114c2ef861e9907113c64154a18272528208ac677095212b41c38114aad706a47fb55678bca55b2970c1bd25c150c632d94308b6b1ebc2da4c65889e114c6324b4388a62d0aa85c6a12a15045608a807aa9db0824a76555586e212c2919c5ef246533361778cccaa93184c96d553d89c214aa2d7d1bf10561d8c8bb84730b5e452aa9bd29b02211fe62c487f8aa6b139c177552f841209caa95d2090bad086e10d822b0bad547e0b88e2a8fcb16243f2518b8cba462aa8ed1d324e9542e30992d8aa03070c94c8415047553ae86c87eea83b1834a0e4a8f82b22a3aa45d13f25191f3e2c787cea87f1974a9b541b8b76506a983c18b260d508e2ee86a8a8374edc21183d108d14b0e29992c325194f3e024804703294b4628184d687170e2ca75527b87be186c93d842a828b205c40887f723264b42097c145025d4d361ec8462a617081c76f47c98b1e1f249bd53058656448c2e1943ea5cf1f7c2339158a5af17dc8ac5259812a05a2925c69d0d9a209492c8822a44714e42cd8e00a31711bc9e7516786761814103934ca0df175413a4edf8c0e0f7c3f04da98dce183c2924d138b9609025cad0ab21b2508a5bfc9b10f692df640d92c496f3488c8fb4b498b1e344a55cc6f3238926c633f84dd08de1e943d784b924f642fa459c5db0fa122560f98da89127034c05d47078e0e2d223d0c1ad0ca91db635d90468eab41fc841868f20991c1e5bd844b16a118ce344865487fb00f401c94f886bb0ac432a41418e3202b2096c14102590bee378931c85df0bec365835d08fe0bbc28986f10f410e4e19c930485df0e4c17d86cb05de0d7423f832b0ce2224a1c9d24b05f72fdc17d82ef06ba11fc1c9832b0eda144c3d0439385f618cc17095790eda4b5a17dc75505f61c1c1ae847f0a262dfc16b835d16fa0e4a17dc70705f60bbc3b690dd17c20f8410685ef263a055ca8f87b70fa61e2c1fe8bec8eab1c1c1ae847f0ce21d54449c5130d8b1bc436247558e0e19c4a45470786ba11fc28887070eaa0b84abc876d20c51d563768d2316fe0c8c840470785de54f417d82ef0cba2f843838d230bca1aa440895232326055ca8f470797c20bbc23f835d0a220bec383880b211e418c1a0932921ca3f7a383c471051e19741688bf50bca1aa440c88170fa61e74a0d924117d918ce19482ee85f70d745d742ef85de0d74620875505f617dc62742fb982219ec8b390ac85df1d5433d8337090222545ca82ef062618cc5b7847105f622ca319c2ef065e225217dc1592a9255542d889b085df1d5444a8b9509020cdc33d865d112611c41f08edf21ba17bc361867116f214cc2f182ef157208249738b7a85df1a6c103860505f618cc17787069dbf4c2c3aa48938902224c5b74b9589020d745a4832f06ba12045a488938ce24c2c9754755a3161d546818c5311260cbc5ca489386ba31fc23f86f121ba34641bb85ef0d8619c45bf82d7062a542a1c9cc7f08fe15b48258d19294a0ddc1c9906e8eab2e74449875506ba3b7a449c893065e462a449d18b2a022e74338876d06ba11fc28988932101542e8269071294a0e4aa80d18b29171db41ae847f0a261b128c5cb9d112b22545fa4b39a3162ce41918c50a72f07fc9545303864a0c5c62845ad81b24efa1aec5ad06ba2c94190899aa5e3224c59c4b7d864228221aecb7d25e20cb41ae5199a0a21aec827435d8b5a55e4170835d26052df65be9198a6071bc48264b7d8b5a2c942408b9c8f3f1e7c5be8321140d4bc62d682e12af20d7437692d788fe145483152678de21b0a92cd2670fed16b68cc85ad249518de34d8636a49719ec5f0850d17e946661ae8bf69363208c8a54983902242ac2bb48b3936212044c1475f864a1ab22d6c35d0de222ca240c3370cf61a6c16b828d062a16b424085b58ebe16d231bc5ad0c6e1fdc8df85b5904a508a2d6c5b50b59465619c8ada972b2dfc5ca8a08a3170c6418a8b7c99db41fc83884831dd9028603f80c501412f8e1e9850296230cd45884bb98d4618448cc4b9b812a54aa543c66d0abd22c613e91568e9f01cc9cb435d86ba22c4543874f1736266c1709579173a0cb4826832116492e6e23f8b7d0a2a281c16b810b20c651cc77d474f950e0d74351875505c255e46e4874e950f22c41ae8bf5116717b491948b1916211fc353851506ba22545ce899b064a0ca4840489586322254408919313362f840ac92d6916355e432e8bf10bba1aa440b87af2a022f5c28f8a46912b19743564893862a0c5c4c147d5a3160d623d0c2e12af2418a3cfc3250646260a3b5c20d06211b7618185d68adf15bc53a851b150d15be290856e8a630f9420f448987a20e4a1aec80b09121db436e86f30cba11fc298835d16e20b5c085832111663114549956726050d7659184e70cba0b5c085832106ba18b431a950b0d2914c63798531164e11fc16b810b06422e544598ba08a63139c91884710de6028c351835d0ed64fa444a88930faa5684598435d89ce197416b810b0642121c3d0879d0f3e1bec3e1880906ba14c23b5c4e70de611fc1708b9b05ae042c19088b10d761daa5cdc4e724621bcc05185ed0d462ee45cd9577163a083430791049737139c379847f11622c6435d8b9a9773465455a4b9b89ce08345188341061a) (ReplayFast.packedGroup 6 0x205c3d790bf0f3a2ea458386750ce218e40d385f30bf213b437482ef2a6a1a5c6458bd108b22aa40db83a725ca15fc0fb85a508ba0f6c84f909708ae0e7a22cc5f9160e2f0a0dbcb0717bd069e12c88190f7a29c45e585e108b2187430d80cf0fa6520c0f28c770c5a195c2a183750066205c3d788110f3a1a645d48b070a660a6c276886f0dfe1d040d387e107c633020d3c1e5034e06da22cc25918ee18b453888170f5e206c37c879d10321ef43e98b071796195c27688c50bc2187430d80cf290607942a1837500662c5c381879708b2139c64044ed89da55bc34b4cc1960e2faa645cb07118932062f0861d0c36033ca4181e50a860dd40198b170e061e5c296845898ef29c432b8259102e1ebca9a86908acf2ea458385670bea2ab22b3c6571796096440b87af14e220643e985e10cfa150c34884ed06ea1ef45d48b070ace186c556456784b219f453888190fb6159c40b87af0cae2f2c3e9925717a2520c583829b239e033c8ab8c0494d32f2c2f08a710cae20643e9854306ea520c40b87af0f7a1f6c58b8b0704b20a6c6428a69190219f42fa915f0d22187430d81dd09da033c8e74c6f8cfa56c2636c5e1267a4a3258bcb1722712ea65838c0517522f2c63685e114e22c1c12c82ef27e620643de95b50a3a2f0a5d4cb0717522f7a636c671160e302a5d4cb070ce2302c5e5825914e242fcaf3880094e32f2c12c858f14d72c1c6024a698cee19c412c8a69160e322c636953505de31dc5388521246231a2534cb07176629a433b8ba894d32f2c2f082590cae18e4304928d102e20444d8919314d2148428f8c6123ee31ba534ca6914d6146c5bc8a6699770ddc33d85f70b1e4deca8b87cd0fa642ac403914b06a61a4a657c319066e49d22b2c5850ac9321e2f0858f251a2f362fb867b1032205c40887bd0f5e42ac30e869306a615da58bd1e52b852c1e12c8b0717962c5ca45940e962f2c5c33b8bcc97a316540f39482962f0964583928105dd2c1e57a8259179619c4a9a8aa718052bd6338867717a12ac68c9927e88cf119c6694aaf8c0618145694aa78cf6503c9929430953b44fc8c84815863226d23a5c5e127e518ee26d931087271a0c1c9462fa3221b442d8862e84b309645f346018b062a9a286c33717450966600850d0c0209645e58677251a2044855949b22751436300825917962a7412c86010a1a2f6c28e8a4e84b3180434d8bcb0a6619c433b8cdb1a7234842ed85f70c76321c12c8cc107c6113c8fb94bd0f6e45dc67a87930f7a1f44414842b2b6a20548d683950b022c5ca0e8d348c77176c1bb83e1215a114c89a42598c0219c469c8bcb0cee1b2c374867504b2166c69a85830a2a429a12cc60b0c0219c469c8bcb0bb619dc66d84710c7a18ec31c93e91a7217dc58b92130672464441388230e961ef48b595110a0a16042db82588a1b1a0c2864a9d8bc245c45df4a798bee4642300cab115ea180453c867715062abc28d8a9d1516495454a4af58c022a54300867715062abc5e585e10cae2de2557c6010ce22aba558cab10c031804604476f8ede2072300cbcb0ce219dc32b86390de61de458385210c0232ec66b8d3908e22bc62f0921a8c0314845e586710cee195c2ed8601199e34845bc8cae8c032f2c2ed86390ef219c433b85210a3e13e43008cdb162e3304227918523ed180628f85211796176c31c87790cee195c9468819102e20443de879d23262bd423891f715e23274300951109b632e42c084850c1215ec2a081f11fe12bd657a8c8f089e5532583cd0d1a0e33fc2f0928d10321ef4583954d0a42113c6534bfb874649a25e5c67517962fe23afd1330ebd2f2e33b867517962fec17755f7902e1aa2a5cc6710de52fee2738bfb0cea195c29687c10dee1d7c4ce41c183e20704a5c4bfb8cea19c45fd4cd38c061b325c0cb8119a51c2640c87bd0e1134b62c485831a594a0633184e70cf64a02afac3cd07594bee97d837aa9d30f64a7455f387c252f2af8c2d70cbe1a4aaf7c4e1215d57b619c90c8abd71efc29655e9889e177429588130d51579e37b928cabcb20a437c90d2abc709f41ad55e18dee1abaaefc4950849577622280b70a4d52ae0ee94aaa7831cb43a293c0abb701fc05655d981aa0a2236ac3d3007a011c06a86d4abaf40fc76b848320655756196819caa6f052488040eb827a03aca9b55d38e4604423eac7d523f5567e26e959eaba301bc08b529384264a4aae7c473234557360ac87acab973e94ae4cf950d763e82ae3c6f1246557160748738a44714dc91154ad867252b29e9c0c727a5570e331922ca5b31a8496c51398cce44e28dac32d23694e060d69380a7cf010c9f351638d4a458a8e7c033239d06762f7819ca8b706b4a2d55c18b0a34aaadbc5e32b6d56fe04995248af31a1c2bc55bda2d61f5a8c5c79d0f5e462aad8d5b1251955ee2f3957aab77163cada55b786ee56daadcc06f08c556c62c295b0a52b01cc94a55b788921cfaa0fc58f2862507cadac5f9089e186aad9c5f50c3556c692d919a8aaf179c33684e70cba1e743d78556ab5f0dc42c092348aaf155c8cd533f8a664cfca1855ad840e0bca3d9c5df0f6555062fc844f2a81288618b8319144156ae37890dc9987331c2708cc2a4cf19bc93355a984160742ad3c317062a2632ad2c3650719568e33990faab2b)) (q (ReplayFast.packedGroup 6 0x1e41ea8021022e548c6bc8ca50c86193c6d7815909ae060c52b4daf9be632940ac8c1b14ae12dc0c18d72994b37ec29c853d1b5e329264bc5370a76377c64b8c81082a37926efc539084e44ac2148c99993210546ef4c998a6e14ec64bc38d00ee52ca640c5370a760f446404c6d8cc231b2478cd2f1b2112168358ddb0c9e18f424283d11a5e152c2568d9102fa5002242d1b71bb612149b08d90890b3634064906b1ac602ac6ed85c50b9a193c29b85390a7618f46c7813d090a109c22283c921d6242c1c684b509a251046b88d3f01d201fc9a380ae890b36346c7906b11e2376c321864f0a6e14e48958d8b0852432424280f909ae35c425b8c97193233fc6c98585193933fe32785370a7618f41ea8cff2a1943266ed906b1ac614dc29d8d3f02e636146c890c91b7a43a63798d9488b714dc29c8cb9196e160c2c3845aa19343241c38d950d761452864cd95217f1aec28b506b9bb603cc85f84a3219243a46c848f19b1a363c05585c50b9a0124026906b1ae211144788d8aa1d303cc85f84a30b9a14dc2de853b029205f489b838d21d2108289bc14902fa4aba89ad2cd09ad432607990bf09463644860c14902fa485a85fc54b00ee04626d7c56303aa36ba856d359013941ae321864f207b012402684d69fe30534a714ddb9bb63d2605186f29ba3106c43884449b9306140cd4dc7893214526dfc29b127136960a48e869a63011c69844858a7a14ec01b84849b4707cc6bdc26322f535be2e785bd047d065e07081969a73010c0f186f49a43194431e8227059233525e8cdc71b460a746e849218b0a2482375c0a30dd614dc29c859b17a11ee6690804b0b8a173c19e87b91a4134d69608d989a4319446904d3387764a6a698c0390a7a14ec04780f3005925d6a9d89749a5334a46c54bd19c022f4429b8539180257046994d2f8a6e14eca334d299afe158c6c94d219a1252fa686c2b928e534260ae815f22b5341e100874a99b714dc29c820319b533fea20838c99b70f542d04cd78a7a14ec0339574999f07dc0e94cc1a3ea358a645c371095d3206205838c97d312745f441978286065a068c0d100f531de6d28dc9054235ba637c1f722f5312e321864f0ca2192431e818102f648422cfc5370a7201cc2cf45f58bea19848ab4bd18a722f425f4c3d30a952f465e8858f0b0634da5e8c5370a7234a46974bcd8c3236fa5e5d4a71bf52e0e6c98b831b012f0e07c8d7a975317142e7915d22f5167e038859e96ff4a5458bc3d708d12c1e2ee917095eb0bbc5f94ac9878248e234ad5350d292b0e7dc86bb1f4d2ace239927c9553179432c8589286648b254bce551ed605b477c4a8da43a140a53dc603281929c603080650a0129ae30486870e8d29a632c85dd0bee19ec5348a6b069e0d449f24a6b94d219642ee85f70cf615dc9a2882706aa4fea534c5dd0cb22f349c84a2186424322193c3270ced06e68f68c4525ae312a005c111001606e2462c8fb11f200b23b6c76d20b522ce35d86f2801b0134006412b82564b42458c5ef0d9121be8358e4d02e63bc240fd1930f8d1dd699693be87370f8c3eb91e10ad102c602e87030eea1c5c058839a8d23181434847e1a5ba49923eac5ef065a083498b86c88f7711cc7a4479784f609ba2b4c6850ad118de23786830c6d16be19b868308e60c5c0ac850b0b5e5542299c53311651dee29985e122f247ea358c6b105f11d2e29c85370b411a4640f86910c524302348d14b0c4a207a33bc5dd0d5519d68bb88290f7646fc317c3370c5d19c62bf857b06d2508210bc295042e0c422b8c6f1243915a62ff85688acf17bc276c6f109731b0c363866f0a25052e1949523051e2d4c92090c502951216044802c88b318d4316862706320cdc8e9951d25561aaa1baca2113720c9462f437381da01ac01d803900d2530212cc0ed058e0afc16641a7a0461aec81e40ed8cae2f2c12c84590ace19fc23784dd09da1a740d385e1251a4b0c40c881710221f4c3ce87a50f5e464c1ba8485090e1a5434891f706e603b409d85850972467c1cd93cd0241069e0d3867114a113b65e582590ace116427686570bc2069cafb84dd0cfe1ebca188a9289db069c3388a96834f069c22c856704b22f2c177874b10361be426e852c834f09642b382ef04b2116433f856709ba069c5e586710cae18e437985210ef219d427685710c122dfa33ac5db0b1e507ca18958b15e515c665e91f71a1113b669884ed197911665e582590ace19d43a588190f7a15c422c949f1499116622c851f034d19d633881a708b2147c528445997b22f2c12c86750ae217ec22c46758ce22f722b8d4b90ae2069c31c8ac90ef229322b8c57104b22f2c2b381a70ce218e43798acd05de163c2ed87790cea146c5f4847114f6468c3bd95b48ceb1de454645718ce2159c379867504b22f2c2ed81a70c720bbc3a58c6f10321ef4add85710dce2b0c1a18a448ceb159c12c91bd05dd164e02194aa86eb0dd42c985428acf2bd45e582590cea4a3440d86f92506159c0d386770a3e2f1233ac6771791159e33b8a408acb4554ada44ed8cfe0e5c2ff856488bb0c943ea44598b1e195c45841a7834e19dc5838bd2873f19fc89b41b78d3e4c2a0d3cba9160e19c45598bcb251a29ac12c8c770c5a159c5348bcb0bc229c432b88190fa6150c1ba94830066) (ReplayFast.packedGroup 6 0x60425182ad1b3506066ed809f01a207fc1c883d51a0e354429b853b2a1a160401e85c50c9e173c31e8cff095a36f40bd8d5304ea31bc6a7824f159a31b4563417b833606040bd8c4b107641aa1c8d3611ab507fe06880d312820682068c09f1bb6353406883d51a0e336c4788ddb013e35340ff80d107aa1d2c6c18d8d1ac604ec29d85372a1a11fc1ea838d008e00f42e685bd0a7a07dc0fe8d7f1afa4f641c88d8f26c21084043802d01ce04449eb87248723010c6c080cf1ac600c41e194aa83ff14ec29b80d10d1e5432068c8f11b2603446be81e9006614e429e8d8d078a12145f48d8f03fe360422d80cf07221cf48138d7128c635fc6df9322872334c46ba870d1b2214dc29d84a3290e0e4469f83f101024ea20ffc4851b1a14dc29d81ff019a34fca438d9083ff03446be8da31afe03542428be91b1e364c6c683c503d200cc023803d0a7a14ec0ff8d3f010e00b407380f11ae204e49f341ff9afe010c6c98d8d078a35f40f480330a6e14ec0ff86ff0e921b5404d8d7f1b2607a42e685370b7a1084251890b1a524d720ffcbe91b1e04fc09c8d831ae207fc88d87cf070e35b23e7c5370a761b561c8868f89463642242cd931b1a0f146b184851a7e03343e7868f027604f46c186d51b1d1a3e0688d7d1b4635fc0218d9303d200cc01e85370a761bd4385871f104235d4a87868f26d120866d18d7f008e14f429d808f178600b46b880e727cd1f3e24280d11add1a3e23f83f1072112164ee887081a303446c8445b9b06364c347845a81a3364c0688d8303de23c46c683c50a6e14ec9b08d8f027e1a3c22d8d210452089c2518d311a7e36141c8890b1aea03341f88d8b02e20114410445b97063002068cd9311e236340fd945f28f60a6c15b8d6301a2363c09e8d9108b61054438445b806236141e285cf0b7a34fc12080cd02e64cbc69c8d7b1afd0346023803d0b9a14dc2de853b07a64d840a9838d01a21082156c5cd0b7a0384a2640ab8a722e2c3ab409f9bb614dc29c853b08b61214213912b013e02ac2a5950d07a20ab23d5c5db0f9d02ae6ed80ab0a72109c89585370f5520ee321864f0ca2192431e805f01b248423d5c59b055b51d46f384291bc102ae6ed8da51a5e0384327863d23fe12b204fc539084e44ac01e86430c9e14dc29d8d8b085236341e88d2f1902152c1c68d3f08fe0fc401780c5013e1c3439087ab055a2fa46c783b9015635c426b84b7204e04e44f781db09e216343a58d92815702ac02480f1241a062496642ad88fe193c31e8d63095a0dec6b881470559121622d8ddb107612146c589790a6e14ec1e4838d121614e487584d11ae2275c4eec4151b21275e1f8847f0b9a16f469f8421013e128c38695951ac525e629b853b1b160f244ee44859bb632d40558ddb007a190c32786510c9214e431e848512f2013487589d728fe134467f8ca492f317342e280ab088a14dc6ed848507aa14e42d080ab0b8a173c10081f71b6e36ac139825112f1121605585c50b9a14dc29c8d0d13ae11142428de09a1b02ac2e285cd197211146f085370a72121265cc03d0c86193c32886490a6e14e429d863d009a0f24875890b071a51fc2689441194b46dc90849d78b9a14e489590eb0a3a14dc29d83c9071a242c2de84a3289a329241dc45b0156376c2e285cd0a6e14e41ca883b291e32d42228de7090b275c24289d4996f32e44908cb6996b14dc29d83d1071a0fc49ad8cb499af04d4ae24cb5990234bc6a14ca5822a066264cc3b91fc92776640838d1a7e0fc49ad483b872a116c05585c50b9a111c222883b1bb6364429b853b13aa32642c083d51b7a31b44ee4c998a72275c29b89d5090a364a41dcddb1076036464c81150341326629b853b192f10545c4838c9077116c8db8ddb072a17342e280ab088e111441d803d241a325c321864f0c7a19443248daf2421325e1ca86430c9e14dc29d8be901e2135c4e78c9709460e444e689d307e2136c9ad8d40992f37cc25b8d7293b70e341e984ac890b16144ed445d8dbe14a222dcddb090a325c6ba845b1b2232046c680c9007e02ac2e285cd0a6e14ec9b09487082a363c67f8d6307220e3488f813d1b263654018816f08fe0f246c284451b161aec119822d085235f46c09103170603ac65a8cbd05060a84129845c88b735d401f80ab0b8a173429b853b1a7e00bc66080c502e22fa46c88d851b1e34bc65284a31a1a44746c684451b160e44a868d8308520fc46c9813f0d1e116a64bc4851bb6325c64c8cd70946152c0398d9a979b38045e68dea99af376c05585cd0b9e026401e86430c9e1944324863d1bbe040c9088cd720d701840d04ddf815632646ef8183261d377e65293610c86193c26b8daf8306066a652c03d0c9e194429b8539009a43ac485920d094613440814c99822a4ee42e685370b7a14ec1c6842101c247fc327854b0c7a12b42de85cd0a6e14ec1c68da50841045601e864f0a6e14ec03b807500c201bc0a8854b022a0e3264bcddb0a6e14e429d80d9192e44ac1e490eb071a1474a3f84151b5e066264bcddb193212146ed80d90a6e14ec64b8415275e0e3264bc0d923fe173464085c50156111464b80d9194a06846d7c03d0c9e01dc03a80610a96045608a864f0c7a0e1c256814929be045a652c64f01b214dc29d863d07220e3405484ad00ee))) (q (q (ReplayFast.packedGroup 6 0x335a0ddc6612459004e45d8209002611b445e8659006e00ec01e85f70bba120411f81bb04f60c4c33b88190f7a18742c0858f0ab622da240c01308da22f432c85eb190e22da236c46d002600dc01d8565117e120448888e90412514c41d893106260cbc41f88d708e2227c0ac8337051a20b2240c8bf107611b445f87250aca199c37f848105ae01ac03482e9007201b446788c711a6169441c858f02163b82240c013090222b237fc725002600dc01d8899112208242f8823f1076227413d85d9111d199e45f8657865e51da2ecc337281515964bc88bd0aca004c3338cbb11751596456846d8aca11b445445658fc6159429f85d90cae1bfa40fc04124751bfe2b2853f08da004c365806700d601b42d2846b0de200dc01e8e59212a0fdc85145e3851e0dca2ecc8b5002615943f185d9103e1bfa2ecc5e30bee163c2ec46ff84121f8c0348067006e00ec4a5866f0dfe17bc0b5832f047e068435d91a9113a20be16b8fa4903f004c2b287e30cb619ec29f806b00da45cc912914f22a246b447c85a5103d1f8e2b2846d00261b2c5f9882f11d214fc033803b007a01ac0368c010b4a11ac37484530fc6428a417c46d11d2004c5f9866f12620f8460085f708a652f448f847523d21f043df916b2156479c316913a8acb00ec01e8565105e24fa2b2c03b007a159441789348acb00ec01e8565105f19cc94b45658aca11b400988e5127a17dc2ef85d988a6509c30d4565807600f42c0855d116d11b600986cb08da1bb423688bf002615942ec803b034a20bc423803b034a195a423c013108e17848b888aa908f004c47b91710bba24f2417c5d90b0200ec0d28657156620bc48d893d25ca21062c4893a905f16042c78585103f24749728bfc8caf24ac2c789268bb31604236803b034a24fc4a886610bb224844a392e5123e451c49845d988da254401d81a5127e23f42f0917112611596035806d007606942d28013007200dc72c8efd0aca24fc60085db0bee11b44a88931107e05b48ba4565807601ac03681a50b4a00e477e80371cb211b40098565129624f432c85e10d5224ac41e881102da207a2b2c46d0aca00e477e80371cb201a4033884102da3dc49c38fe08acb29a4009416b80d200e401e806d02d511b60348039007a01b4337850f02d5004e42a8013118505ae25594070961005e45c84228027005c2908867002e148442f806900ce004c008846d0aca11d442d885709c2241c0cf816b105e213c79d4565807200f423680170a42217c257865701da19cc337884710c221a42f086a9102e1ebc28d90b110ad11b600b806900da146c280401780d200e401d803d00da005c45f885308ea1404255846d123e23f449895cf22ee206c946893f034a145a236c017117e19644298475007611b447a88ef11e6489c47081a516f111b600b88bf0cb2214c23a803b08da24644928ba9244e0694471446d802e22fc425885308da00f432c803b16f215742af85810bb21aa490d85651255214e4258017117e01a401c803d00da12bc26c85010a3e219c429885f0cb257a4431484b802e22fc32b86731096147c5d48b79123e23f449f8af112612ea648c892511ea24d4578c47315e12de6425851f16f223dc48d84e12bd224f25bcd28d10361be45bc928311dd2de694688190f7a1784add8b791255212e433885310be21842f0928d10321ef4add8862802f212c30880690072004400b803d00da147c28084ab0a1e0fbc96c4b8ba38647b25c1d1c32b9d2de6a1d891c958f11cca0b49ef8bba1aba4eec5e5247d0a8e7ba82a31f29275e45e82d71119243632984b092170c64ad349098c7219142584907867e00e401e89070c82242432984ae9213191c8be833f04261844034801100d601b4280851b097e46ac85985790de61c942d249078426004c0088163062120b6416850691e3198c2ee8b78909f056442748ed9d8a55cc79e48b987ca11a242ac855118522be16b94f890ab01a400b806d11e222bc48885031212215428f8343120e471429084e1121a0eb44eb88ec915f22bc5f982ef115f01a400b806d0a0622f448588af096a0ea445589dd11721a1c3bc884a93bb139c4ebc397212d242e290884a91e322f445d88ad05de22b4035806d11e2205cab289d7121616924ebc8ad11e2205cab2806900da140c27389790b1e429437986bb0dfd23c645687af11e2163c8e5897891b7233c39288da92f322dc485c725117d23c632e839f115f22bc28f884a8cfb19f42c4919a90770cb437f48218cb250e23e7c3dd2a151d5e03f80c5215a576a34bd25b0d2d1c96336957a8dff08242f781ba8dab012c02385d50b9209e2347c3c92b49152e89792db03a1014606480508a774c6c07694d8895b1a843528330890b123c24f865488b7006c08b439186120592156c6430c9e135c1e592ca83ff030c0d041c986c20e620c0c1c9024105ee1dd870481a32ffc2c18bf8813f03446e4809e815714e43ab80ab1242163c5c3409f9bb6027c068818102f6356c29b853b0336325c04f8ddb01a207fc6a38d3d02da05f46a5417b9ab634bc9b081ff1a8e00f432785370a7618f45c48cb90a960e346aa847f288205ec1568143098a3522156cd591aba14e40d0807100be037c5d48d512902353a0ffc1491ab6128c0d080730a9506060688ddb0a6e14ec1ea950d071a) (ReplayFast.packedGroup 6 0xba2338c6a52525014601f80508397050c0e543278b9219c20eec665064d043609a810c83930ed40e440f783ba03da429c0c52bb51e060768780858f03b416342cd81da0b32164c0ed0591213e10494f69097025485d48478b92506a0a2c69d0289210e2e1925e908354d466147c98cb61f2241fd5631f1d20f61ec8f12907700d49ea48398096359a41ac0ed28490436074810c906319ac98947e3862657b23d9c68b0e8d1c96030804d0092019431c863f0cde4b42384c5bb0b821112353c6390c7e135a0cfc06100be067a2ced1ed24421672333c25f2bb108d611082350caf110c21e85d6859703b4165460789864ae22f1c5e32a6a2fcc26d8a8a8bc729fc53e84e115051756211842107a2168606b8468890b0044a744399829a121429d40098e321e0c05780090731160e1b083b506f9157624e814d17c513a60548231298d0e2e02284e909b60e2a216c39726850ff603980710b450fd6018802f1c190de62ed867f09c2507a1b9c67f09c250c21abc5f90f7a1e4c225927a85d30f7c2fc842a85bf094c128900884ab3a2c741824f1d39074e22991ed23261efca9e41bb804a00a40b441b79f7a0d4c7d241ab877e0de2036c5f1041e029411f406b8272048a034c4530896307a033c763237e45dc40e850b0b521aba01bc5ef047609040d581c4802b3e7473984291f35004e0648429016500460098873002200dc4524011802a004418c8335117a19641b9828b256656b201ed5e10fd500de2f18010802b00dc45f4011806e004c00a806b037600440338581007a252c47586671286160c1ab8948807b004c00883fd111a00f443c88e711c24e542ee88190f7a553422788e280cf0044033803d11cd019e0348011111a00dc03688eb007b004c033806b051200dc1fa803c80db1c249ca4069802600441fe888d006e222c443887b10f219942fc83f50662157201cc0391d5d00ee2dd86e68073424412b901080230ff4009801110f623e42fd803712021794446939504fa20643de861f08a623d2008c1bb0072004c0088887089617e401b888b0bca223400a806b007620643de861b0b020d5a01dc5e5272500e60098011110e112c2fc8885006e004c4458aa9111100460e98011089224da008c1d3111a019c03683fd07e211940088013017a01a401c806b007606dc72e82a105be3a3a0dbc1d3006e252c2f2888d0cca1a64033806d07fa0fc42328863036e094c12a82e91dbe204491642e98026019c03582891b7106de01b894b0bca019c03683fd07e211940dd888d00d246ec469834103423ed201dc0371296179444686650d32181c033806d07fa0fc423281bb0022004c05e803b1b3a39f4431922d10322044ab381b704aa234c1a08fec83a7019c03683fd07e211940dd8011002602f401b8015007601ac22581d305d236746cf8e7d10d210b47f694911fc60a241288fe6885b177c12982550f663b7c3f442e985d2004c033803900d60a2413e8ed285d32234009806700d60a84174828904fa4052174c06900d60ba20e9c5df111a1a6433286a90896177c30383df00ce01b41fe83f108ca06ec0088013017a0054035881910221e4c3de861f0c3616042d0842d1aae0e5476f85790492074c74045a18896177c009801500d609341288edf03a236b22bdc5d5083d0ff61fe81bb8376230a1fec57b07fa004c13e88728af7148443143fd80d601a4174801300ce0a2401b89d70de6406201ec3312a6100de01e801300ce00dc01d806b051208ea01ec32f00790d5e0e8953882d717bc360403d8cae1c94009801500d601b40e8857b065a01ac03482e9007a22ec4eb806d0e4a01ac2d0835702d641921abc0131112235c1ab889e82d71a9c420403d802601ac196806905d201b435d86b502d6140c01e89d707fa21fc48888972b02243a2bdc6090d0e16942bd465783761f8c32b88a28fc706ec4218321053601a403381a10fc601ac4a982e9105b0b5cae447e3837601a4033806b12a648cc45182e905ae06847d246a78b1e16144a242058bb61504a8841bb8d4e22f40dd82050cae1f8a102c01300ce01ac14486a7007645820ddc8bd0026019c03582890d4e08140dd803b295a20b48b088da905b081445e94ad0d4e1c94ac0865711311f8e33d820511a62274348831b10791bfe0b68f4a8d4f06ec45f4691851a459a01ec06b00d20ba401c803d11ae223c45788c6840b004c443801300ce01ac14480130376222c44086ff0bee01a40338037007601ac03685ef22c220c411f8877040a477a333c03b007a55822aec5f10bba00dc01d803d047654cc13d841f088e1ceca1141bb802621cc0dd88bb0bba2294125831f106906ee0dd83f58026019c01b803b00d617c41068289047d06ee1fa8339117606ec45488bd1306570a0ddc1bb11590fd6009887284970cec34841bb8376204485588bb281e22f20ddc1bb1176508c9468659007623a40d2893e837700f41258819257e48b40dd8667253224fa125c06700da22ec1f8846b006e22d422986a70d961ba472a803d21260fd401d8fef1bd217dc3f185dd0d36004c3de87d10c36187c2c085410aba24fc441824b0aed1f8e22985dd104e208c3de86f70c3e1abc13d83132a611bfe009867b11111a4610386908ccf1964332889e8c3b44ec2b2d13f2845156e33a91e6890319d4ae6446d8082)) (q (ReplayFast.packedGroup 6 0x3c147608c131fa507960f281eb1ee92fa630c8be898db033c6364cff9d8212647e84be997d20edc7e54cdb8a7a195266bc36907510f060198541078251c2021c043007e39923d0c1e703de3df20fcccd503f21e84a83446d808211b2661c04b03e601ea151c2a3053e0a847bb4cbb8312135a65cc02d196b2034081446d807e398a0f1cebb1f023e440f1846c9693033471546238c461c3e5a48bf28b2f04ec09a8f008b231c8c387950e8b17165c2c8858b1a4924ae023892a994b012c03d4c999c3a03347c54c979ce2031470e4c87992e321a533c453089e299a64bc0cd01923812643ce23018a39da236cf8b1f223bfc1e2846c99034cec99a8e88969316245a4462394ca163c63246218c46169c3104c6f866a2e8a00bc01708d52ff62df85d10841027676e8e3b1d1e027478b4aeb9f660d547d24ae997fa3b7248ccae912322baa636c0c71ced102e205937c879301341e4807a98cf00fc7334c4b818e032c7024c13877611b21b5d27307520dac258409d80fe027209ec13d026a3c1a606cefd17c63cba0bdc04502f52ff61a98eee97f303742354be99d8e11b47854be38a02140c25a847f17871f9c986837a80a301443974ba98ba216fc35085150a2e125495b4b798d46149a388c3bd06c21c42589c6df0dd92c462de85cd083d1c6e21480030e360722577ce2502e23cea554c0ed056a195254eca9d155207b40ef8ffe95532a747fa81e3202d2a760f081ef03d63fea547d00103be4062545d3b30b0502c601f8429076e02c2541c40d11ad29f633685e729aa48d2368c4710da129966008453089e319a4cec68b09ad1d1e30586a50612222432387468d2f196419182d70d2e4e423adc16f02e23832128c75b1d7d00161288004813b4bec04e48f7830e1b9a3f6ce8d085240d23d8d03b1caa3aa48438a9711ed1bfe37f8e3485c7177c171477d89c21ec4ae74545836a20dc4d081c3133a268c4cd865b0b1e176c2a2877d0fda5504a88899312ee1dc4a854a5d8f6e27f48f68a2192e2147c4f942e3840e17ec13e82e293af0a3c4c749d3ab3a26e24dfc3830059260e22785f907c610ac8d79422879f166c1e7912b28a917fe4c9899b1342265c4cc899f089e17fa4bcc3d108d525d6239924f2b9d0a06af28a7a84ff0a0413f4953802219c24a8c5df0f7a1e2c1fc95af0c35252e43d9152890b053c070848486bb03b41ae49498c1a4b623f5c15902ca3cca318c47509ea12ba171c69d08a60f8430f87eb22d618c417144f3aa6a13ca254c6410ca612a24a3c13d027e3af22e3c5c70ba211124a2c5cd0b8a11124a1c4910a29002e09d82a10015154620a936287ab06a4894804b07aa154410d887b29ad13ee0a884fa83030c945588811030116be33a85ae8fdf0cd418a87ee927f136c86b92d6923b184caee47df8c2624723b2c15905f21d943ef49218046248249ec1b103a924ee2de86c0926f056452f493592ea2992498c28d173924ae06a807a924f25a45478a5c924b0f9430584449243008414c491f809607dc03d491d816e4942244d071091241e248dd21f0a252466586844b15d92446229844913b1243e50289bf0896274a483c0691826313a034c0691822113c60649019e963dac30c8f7091fb170c2dd94d291f323e45888c5291f3465419d8ac491ef094c3ab48f5a1c206ca479c15925cd23be014802b053123aea6d94df02d1227e3ae916b02b24a3c28385b7113d23a62d486270a09239e229931e8d230c6c348442f89c217fa13fc7bd0f26113cada827f085e10ac1dd8d3485e70a3418a82f2902714bc40986ae91cb19542548371013d238e2278b8283f70964076807503f6536416446958cba1a52470d5352b1d236e9cd870c8c6f19ac146863691af01dc951420383fa080c16548d38bbe114cad948cf8bca50548f645658aca4b5a463c4330a4517f62fe85f71625230e10495a880b3531c02c48bf805e032c38248b9877248e22dcc0d3230513ce09c84f323c601aa29ac535072e16e2431c5c10b92101ca6394788e2353bc1fb87108da349e445c462d8c4a18b443141818d5e1ab42d386250df9001e45c86d1232245dc976400583be4f0438b80ad000a001c0c048bd829a1274a78412d830604b245dc187238122e64148a7925e6300245bc4bf0a450bd631a82f48edf0cd418c876e916b145c6f148afa19a53923f7c35b23d61fba456c66f095d1dbe2ee827d0ede1aba455c3e706dd22a6014802b06de21e408c48a5805e00cc01a80311d9a383c20a8eca9147177498a92d6913f18d417c414b8bd6083419495230386052c6c3416181e6062c0b047b983ae076403c802b075517fe34283970bfe0f8c23991170855004600887b8913b0044684400d8022003244cc0112b25225e00894fc8ee300443b8480d80222032448c01115dd223e0089464911b00449ff488b80224a1a444c0112691221e008920e910b00448b148038022200a441c01124212206008920c86db00441b6487f8022471a1f5c01107d521ee008916890f300448c348778022456a016c011005901ee008807a90e71a940b2486995960cec5d148678c9e555404f46338d4618ca431d2290a0d218613b94b490bf2a7433b485b826e048242bc339144114ee0a6853a90ab011464c477b8d321dea2c9c0330b25210e1778bc88ba7174c42142e98896) (q (ReplayFast.packedGroup 6 0x1a5e00582ed0016174c24c81f924e24ec41288687092e14e435181010dbe17ac28081530c12218428b86b71ab6533c89194590e8e1a5c7d58ec102e6388a34bcd0516860b5c1908f948bd71b7c2e9800b03f249c42808153276218243438539092e126440a86f30d6e143c8848d5b10c20944a1a890f0a423572128c2510eb6385c75a41f98c56002c0fc82ed8a1e1bca0fcc00b092a568c2f5944b0db61b5c36f85d30916125c24c86a30fe207e4a6886f31a9a028c35b820925b21b5432a8d5b04861dc42a282510eb60bb479c41f980161b6c36b84950916125c35181f92a661bcc96c8d4c8bd71b6c36b86df0ba6002c24a848b092e12643518d39102a08ec32a8d352b464e0413b86f323fe1adc28791091ab634949e38c990a8a0944a82875b286a186479f45d39166002a2acccc11a7d11b6198880322a5114640682e390fe0cc216fc7711a9d0b3e167839885b717aca2a42cf8566353a0f1c27d0d2d02f67d78e2702e23cf2059c0b3149d002e05e860f0016078c31e85bd0b9a027ca3f886706e23fc46e841e384ee183c35186f30cde17bc36494c7044a441405441bf85be0952005c0bd0a421b5c9dd86a30de619bc051826b0bde02746a7800b07ca352421183d71a520e246d985791a4d02760a994a50a01002e43080bd0a421bcc33786a30dae028c8ed95d50bde1b2436f93bb084e11fc04e83db1a4214fc0df81e31a9a08741238657149e002c059c95f12ce25a40e98964801705946438d0d1cb60b3c059805b08a21c5c7bd8ec11f3a1c8439e800a859f165c2368e5b01661c5c38182db1f41078eaea87352a16078c4af895712ce25a4171895c83c73ee47c7827d06a6289c3f58a28837f19bc2f786c90146183c35193751aaa0fb466d409d90c202f429086f30cde1a8c36b80a323b657540b285ef0d9209ac9dd860f08fe06fc6a68227043a4b648a486570876321c2bc8a4f0c02285c4ac8d5d013906fe43080bd0a421bcc33786d70bde09ac13b93bb037e078c39a823f2a16083c10585d3009a1a3c43c84b083c70b3ca658d26837f02f49dd85210cde1a8c36b80a323b617bc36495d502ca1b7c307847f1966156403a8061037e08d46aa83eb25b610eca1b81e2928b51fc4a24d6387ca51f26aec95f08a625a26acced302de3d1a6a8cf9d1f6a0d3c7d54d278c023f7265bce2302e23ce205ec0bd033a1bca659d5090a020f4cad14b859a4e32cc5c28d2719661c3caf48cb69a7b54e41d4802b03a132ae10f82310bad034665980d098cb31946558c65089631e269cc5bd0b9e0902689c34102c52a7604480f302d125b69ab86f2918725b42c489708a9b153405448158b824af22bac5bb1a2511de40a8a1c86d73b14a938e26817b1a8c36b80bd093e0534ac881171e92449205ec277162e1b6c36f86a3145e02f411682390466531c05481a51a421bcc13591ff05c23e3c7ee8619286908869388574817b28bc13b8b170db61b5c379866f2baa17bc8ff8d511ab60884938850106d601d42bc926f0afe11dc05e9375118511de11086d70db61bcc337927106d615fc937850102a628bcaea85ef1ab6354413b91ff04d62c5c23f82271a9a098c0d28c872512293c23b8959121e027616b809c88ef08dc54e42218dae1b6c51786f30cde57542f78d5b1aa209dc8ff86a30c5634e491a9149245608842eb85252b7e4a2205ec5ef0cde28bc36d86a3083a12c423b8525251235642f78735047e4b6410780bc9a731bcc33795d50bde18ac36b86db145e356c13b91ff162e136469c8a170bfd34e65058a9d1a7234f26adc6a32b2d35463378a2f0dae1a8c0a393ee921f243c488844f1375285e7638e2902da3cfa505ca0b142d2a766a88ec0918717ac461823e83c72a740f18f8f1f72396c1298a249ab30884aa785d69aaf0f341d74d5584424a7a6a9c48d0839354679c816d1c45353e0a692449a9b4be43a785008b270a842c94d4b84124a2a66bc0892991304e1129521182515d635195390af2335c2ba4d498be2108201ec03d0c3d2e1633086651709351e2ed865b280650c26a0c3eb088934f65f9844f177d2f065fa844f178108de5338a4682ff08dc0bf47cda4160a6239ac5c10e6919a613e89188a8719a42a194eb0f9934165328bf28fdf09f43f74ceb805a21e41b74cb39a4e163c2c485dd0cb233ac682943b196534e6387858f0b12113c6594d2dab06187a151d5070ce60712126c24d0ead0a761518eb91d7a0a7475f4d279a5a3b546934a2394463f4269ac3db234134c691a83db03f934be0188035005e384a66dc67328aa06fc2588a6b10f13266a83937919b5078e64c81e298cf01146334d29897e09dc87b4d2590c2146c23045978b2e3ac409b8ebc8adf146c28f84b514ce3494225856e9a4b299c5364b438e0e113c5a14d2187b616946d980751a11326664c80cf0196388a686c031006600bc7074aa587ae005a550d57917e518063008aa50b122a82684c3cd240d28be31e8866945b09842908fd88c03163c300490d8c822432228c45508a229b243bc10310ed0bb62cd862300d23ec479f82ed1f75288e7c786191fb9010e02080428d2f28bc5118697145907f62d1859b03fa55f2683cf8b19033e741aa8faa98db18449284be998da32020f1cbe903c5304e1b8809f046608e4112855929ae175a5f4cbe91f8a) (ReplayFast.packedGroup 6 0x127424f84991a120b7c20d93eb0839078e53880b102fe14941f2860f0d46078c1eb8d290a02051c22a840f28da1044517890d0e7a11e4081445583c60f5c058817f0a4a10e49b886a318ce1b8c5388501028e185c2368d2904ee0f943078455001648748628d1288ab03b42ac845511da0a4c1488409099233aa30bc63d0ca2193c441446d816205fc29286a30c2e02c40bf852526e24f1c1f2860f00164874236825112b225cc1918fb283c74f1c63380b102fe149400586a31b16150c4a281e30c2e02c40bf852507ca183c0058c67278e150c4a286e30c3205fc058852500163302689cd1312d617844b946198d46122c3c093b50689150e35193eb145a099c2a141e3816205fc292894526e2319c00586a303c6185e9f48d4c83c748747ea894507ca183c35184d921de185c30c93b503c533066608d529b1705fc0588d818a4a0f946bd473da786531c1058cea8ab315642eb840d11d911562e185cf091a19542458454810f011c9f580870e7935ee2f88d49092a107a6b9c1731c3535c60b6816f1c91319e058817f00164714315922b0c564dc4514c6011fc115fea8a89090dcd05fe0bf857f068635322bfc17f1ae64d4c9e385210162002c90e84d9238a18ac915857f029a127424c9515083a1b9c32393bb04520b9c1638b848aff02c400591c50c5648ac6b993c704ee148490e84d923fe35c43238c67170905fe00593c726a6150c29080b10d4635ec37186e5030e0d0c6bf9271145215fc69081a50bd207c4193817f083d35fe3158d269afb282c7f04d7b801647146bd4d73a6a602c46b9849d093210741168d7c9ae74f1c058800b243a35cc3238d7d1a9a4bfc198822727560b2a5c2cb851fc135f66b986871af7002c315935304ee35d68ff8d269ae74d4c53893c70a42002c058921d0d461de46b88193068235341988543099203b48628d210afe355c0eb944710f21fc414986549ae34eec6b84847abbe211a6b8c00b238a18ac3bc93531a9a349a6aecf2f1e2a18647954d2f8be22bae105823e937f018c3f8495f89921fc2299c5c90b76038406c8532900740ec806905d1e563aa43e6c0c7196514ce40192b68a2314443ad40d18dca175a058c4f901a2125c058800b0a6517fe5758f9281a3002c06893711fbd0346058800b04ee47fc0688d4d0ef218e47ef8533a5d6145a068c27723fe2184058800b1fbe145c86e8d211a4d02c627c80b101a2053428092712a12126424f849d001643ec0d6c601214d03460d680b10a42053428092712a1209dc24c849f093a002c11790fb0d8247fc0688fe087e7127c167426da52e166a0d6c00b10c202c40a6950909f212643ad41339c6a396430c8e548167190c6d440b18266002c058944b045a47bc059413381620fcc005944b0a4206b409981930016471411684d923de17fa0d6d48f045e1f32099d3c71a9a08bc10e8611068609e4110819503aa051c81840b187e613e424a848b278e09dc430800b0d46150c29986bf12be4ae4292860f0162011c32b920908822014048821106de09b40168da90c8e040a058c3f309f21254351827700164f1c43085430a661afc4af85250c1e467469784972776122c05989bf1a4e348431595090abe15848e290ed0266054c0d68d55087602c4123935092cb25ac6ae89710b1e428a4afd3bb07e614cc35f800b278e21842a18d270f9b148427c84950916125c3518d210c56157c8e286090d0e43b41ae81ad06821f346aa491992be3b5a299c51707e713e40058d6d00160fcc116853312ca23b448c453380160fcc4b288610a4214ca6b6c66f02d514ce11688ed0a6525964b286111a99359e971875a87e70fcc005926110c2354e690875a92cb4ec413b83d3121223dcac6495f9dfa186477c491992e2259c4af8965244e25ca1f9c00b1232354c00583f29aa7061c7ef4d3f815208e4a63491984ee52d400591c50c561d6e85090410c32429a2edc61125b1150e29c8537292e2f32299c90f21410fce0cd83638a2e3f7a058c19b266a43bc73d8fa51f9a07ac0584255923201a41038362837f06fc12a875b20590d8e48c806916863194ad6869f0bb61d842a18533077a0fcc1b192629a7b3bdc729816d1ed1349e8788f929a4b349424b848b092a2c4432a4d25945e354a689c96b1a26163c4b84d1392e225a44b2882112e50b7e4a2844505be0e6267fc08f128a025266dc41f0a2d33061f29196996704dc002457b8b8615ea04cc3e90131088e69a822298cf4eac1644aa5a1c624f41654a759fba188c7e84a29a4e60e249374a1792e625a44b0897112be19648d849bf9e72388c0b68cfe883716f42e6841a90ef0d4c7c348678b7a17342114803892a4eda3f8c87b137e33aa3f5d08520ee0d3c82d475b84ae3fe23a3c6a30202344cacb473d8ca2193c43b472182de3cf2381c80d05911a5e16482c50ca205fa2f5c04118cd174e02280411e05002e00584f88aff49c469e857888ab2a9420e444d845e47c2176ce530eae3a9a0fcc44d08aa29d2005c00b05da3d240fc82770152023410786a30db6175c2f786f283f3174c00581f924e214040a993b10c121a1c29c84970d461b7c2f5869705da21842bf81010a2e1adc6ad94cf28b21d1c4878d508aff002c17686970bd6002c0fc92710a02051c9d886090d0e145c97c92d9221a15fc13192890165)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43543d545c386e2170c3d5c51b12c1170e4b489710de617e422787ab12d6170c36f943490d30534339819b144519ce4348d4d08ea1bc45c286a30d120b3c28d93a708c219cc9714869829a353423a819b0de22e1435186890c662f2c167890d1aa60dc44b8886925ca230c7ee4869888e11844b0922b0bf21eac4b5439990d20e626a9c4b128da23b26a6cabd16fd34d64438bca90bf17dc42f48698c8221a24b9c15d12e5025e04b816882c3023c0b04d218bba56d2658c13527c515fe06c857e90c717444314c958bf64b1a442c305110907060e181c081d700c40754c6d8cb64cfa44cc68b1131112e658844b18fd304e11b8fd4979729d40b249db866a28ea101c07b101a080a450cfcd29623f0a3add09b296242520a6c14d273e31b201fc045007e3a8a288c3831019053645089db029a127c2888dff1bfa3482288c6f30d42127424f84f518260b3c29c81fd1795053664a89db114205343ad8d35234a144269ac6f30eb7276c69a88a1029a1d6a69ac8a1029a46944ed8c13179634d249dc63d127534d6350853a992b276c450814d083a0f4c24e850293b7276c28e846093b7325445089db093a1bcc6d88867093e365c690c4c1059d325645083d7192932662df85d10845276e1eb86a1192a127c24e921d10ce304c16748a198da28bc4ed8c991a6a13d4450851d1a4134d66368a2f13b611d43398d3523fe01c46b34d359b6231b2606ca0b181934a64878ef717c63ca24edc51d13b51d6e8d2875a93b7276c5178c991a4210747ef83d30e4d348685080b3121d344e77a8f6702da394267fc0e108d133062618194993328bc0be8fde992f47fc7ef484390862fca636ca2f1fbd22be72b8efb1d5a3cb445787e6989706340dbc1b71f251ee62b987b891e31a8419688f098271a2437848f191e205a25c2c6b50de52af628d86f094eb1a9496a4a2f8a3e1bc24edc51d16fd26fe2f887350845255e3f3872b0e160282484cf931cf6031c6334591819a1642434c64d0ca20b3a425d26107a61564ac248478c2641bc809483b834a247c97181b3137d1ff6847906306a64102339c67327ed07960f28f7303ce3e123a5c8691811179e19c8abc8b8719bc0a985e723ba0b9a130c6cf04c221c41f2950a84e316ec2e182708e771cec4ab40e5a5b609bc30681f7217207f2058c0e501611d1e143828500f51cee4b889592b022572390cec50e423eba384c2c50a8a0b221f6c3ed098d1c0e02581b10fe1188e72f8e0902da39b22c5c023035e1ff22bfd49d27b515361ed94550b35150e0708b1689ff0f6c898448f8662115e11982ca872303240678e8c856b42541fb8e58844317742ef89c8835b177439d867682ff312c64b40b39ede3bec0b68e568163522403d400b8d4602c4059800b02fe4dcc0a680f3022e0224a70827714e23fc42a68d5f2a2a170422b94d124b105fe00580b1016653840a6817f09fe44443a5400b8162002c13b9362801702c4059814d26d6218405880b301e605340058d09260e148430780f30d461c2467f8162801702c400581ad0a6e1714321947f12121b9c0c685370a72180470041ad8166127c24e81ad0d0e0884136cd3504d908860d686e30dc2191c05980b101e6088415a935f07210ad605880b30d0e05f4a70849d10c2568c53a4221816202cc0a680f3022e2184a70800b0d46534492c822f0eb506b6059848f0d46127c32a82cf0166123c24f849d0162053400586a3278e5424292818d0dce16ec2e5923704860ad464c40b38162002c3518747035a062c80e93c727d6150c05941ad81621d1c00581ad0442149413b936302ca523c307917e88af17c44254221831a471431541ad81621d1c044800b035a03f413b8cc12a064d8c1f884070832115c693821f0441115e3078521128a15fa110c0b109f2568c23f8cc1274a002c1108d5708ad123640682cc88af3b247f08f0d1faa3f347e1870f0b1604d422b883a835b06b4372848d0c464ad427c8a2f016215fe2f8910902c906b627c86232456002c24691c50359126e34794d708891236058800b0a4206340be935309f2188c2bf921d24560e0c00580b10e8e0f4c280815309f228bc53891c50112136424687031709123624d83d30d464e1460986e109191d1e0588747203a188c0c58d8109f11d2e1e9841c8e8f188c058800b0d4613e49e388471a420f6c315874b0bd219cc8e286090d0e02543a34847801602c431184f9108e4ad44ed816522ca31b41eb922b1a5249bc6608a2898db183c35184452bea471434383051a49276e2928847801602c4311852102fa4d4c0c691c509f24874315922b04ee211c37389db0c8e4f1c9d582c90596089c69349db8c5613645c2490987b636ca311c0b118da46cc0588c6d02ca002c058886118da33041b191c50c5613e429081bb1212125491a8fe10c463f52484c66f24c21b042dd86e70c8a276c4844cc182fa4dc2636c00b09f231b4660937100163f7a660c00b016205f427c8fdf18db145c24b90ce98cf3e4c73d8f0d000a3e0a4b9c15f052a00b2478c0a302011cf6332943a8c3347146364559883a17b4930842107ce0e3a236c97312ce258c4788960816302c427c44558be208942eb4411826a04ec78d42df87ca404a0f1c22527c105fe7f8849d083902c6058817f0a4a183c3518c670dc629c40f1814d1fe2) (ReplayFast.packedGroup 6 0x2ea142c0d50a361bbc021842700a212d426184c1097e171c28a822d0a7622ba122cd970899080e28e80d58086035427a84f704060a1c10184c10086512c06a847500a20a141b183e70a2e09121f3c87307e608b4692864117950d8e37984d906c614a4373822d02990a1610192a10406130402180d50de6014426c828506c708b411b8a171bde0fcc54b428581aa1bcc26180432896080c2608051096a0fc429486a3045a1142101c4bf0982010ca2580d50de613dc27a851f040624ac142945d045e0ff2101c4bf0982130c021944b01aa1bcc02884b506c608b466083e70a2e37fc1f9820287cf11d40a683e701da1e041178d7b0ba2565a1b1c04328961bcc116836307e2063426084c30086512c06a86f300a212d42258bfd08a30fcc134444b990e0fc425a849910d10a1e023828687fb365c30a901e87cf13dc256833122020c042608d2486bb0b5c51940d58de60352143c7472215093e11693b681ab145402180d504da01442608529045a1a8c29d82870dce4edc12742878a2a4a84476846c84db05448e04269990e21a206ac2690a3e1bbc06a851900860a1c64b41fd83fa112c2278c6a81ab010c13680d523fe147c28a82e38dde3f7a136c6f300a2010c25a8515045a2ff425f84c10a76130c10142698086097697c874f0a0509562ee824a849f1464122c2371fa1080e7569099214210a4457414d8b9216ec2108425092a1452028c04307ae1e149e583e500a2146c07286f107ae2a32099c25d04d2175a072d50b25f1014602183d70f0a111c189851b01ca09ec26c805114a1039602183d70a3a1e1205dcdff089900f62ee803c80a31774357881910361ef437c861f0a5617dc54f4043829a22cc0218051179a36c46ca4051808625042cf81a11b29010e0a688b3008646dc0a680bb0932125423a84970086054409983db096a36c49cf81a1033601c40698ba907fa4b8c34586550406145c35f855f06ba091498e851d049e01440c387b101ca19a2127c1291231080e24b8ba90caa017c6d884950a1e14cc2bd85e9034a175c1ae82e283fb114c22541f9a406093c1298e8483ef1cb43f34051a03240ec78a8ed71d1a40cc5a181350fce0b4c02840bb808604cc0a891a481633bcc727816d1ec9023e37f8ed68087053445980430266053404780b1092e12540fb80bb0d1607f205dc14d0266010c04780b108ea02ea0fbd36300e208e4119855f25c502ee24b8a750112365caa340b1a52a550c9b1855112c1023e0a681330176125c24a826d0176053424b813309ee11d402183db0d1629d40fb85170d421afc080959702d2172c3058019011e118405841f7829a12541ed89c30a1e080c19892990b8502ee021814d017604cc1ed91a500ea168c34585150d7a12f45e540bb829a144c09983db234a051c0a68043138612d41f8818b0e4d029e2df85d1083d010e0a688b3029a04cc48082550086125424b83db279207dc05380bb0d7e243205dc5170299029e1118c128087053412a849509ee125c09983db12024f240fb89c3096a10642618233014e02940d288a5123e19cc05d85a5271a200c0218be903b6165c0fc85930a8e1ca43f38ec884ab05342898133029a2404aa184150832255c4b14203892a13dc24b83db0a1e15ec21281fd0f661a2c6bd85f10162174404983e708a234920fec59b0bd215320fbc13307b605344e18581062624049e4896708fe125c23a84950986080c4388517032a2fa4260851d009e1a8435f81fd06661954145823305fa157c99985a500e2076c0fb919d21ea48cc2f982e11006165c12a4203892a13dc23a83db0a1e101c11980a7014a06942d28063097e0dbc41d820302060a5c198483b892a0f6c287840706de08cc0538225014a20ec10187f1052a0cc24b3d5430a2610544b0c4190a2a255e35e890d8466157a480c13307b605344e184c3120213dc7a08ec91e1a47cc5f14901920204cc1ed84c3029a270c1f8890c873b0d841da839c92330d74a6e45939d663c6c7938f0f1e220ef42c9490d896a3e4c71580cb10d33b247158f4110d23c32393cec91c563c344ab8e7a826704cc6d884c302660f5c0a693c9138625843938495096a2432393c13316fe1474393490d921a3c32393c13307ae05343938961252a2dfc235840925ca145491a8a289203144c0a6413389862584099939f1a4d04ce4b08d5d029a04cc4b3896909ea13dc24c89191a4e2f8c0be816d120125a64b092951ae9259e0a689610266130425e8d5d12ce125c27a84f709322f2c48c890102da2f8a4b3d2952b1a349a4b1c51502992586459814c80131f9c004872e921b0fd40208e2b1d923f847c98fc3026a1f9c0f680cb159121a63f391d12a1d1d6e21383f108fe12d491592e50c021d6a425d21d10961072111d2e30446166a339c54d123e46022e1c59b25c64e9c111c1f7230105360a682230adf066c7ef42238446053429c85370b3618046fd4223829a19cc43486f1121a170c23a86890d46066c5c282cf179612c44768fd10ade1a8c11184050c1211522e1c90d08ea1bc434486a3029a066c3398b85059e170c258490d8de221a41ed814d234a550c03a80610f56168a461cbf305de29fa3d5c6090d461a2429d929503362e1437986b90f56230c4769405012a34d2461d19d08aa08cc202855e8f5725c44b3896912c6)) (q (ReplayFast.packedGroup 6 0xb3a14cc14727761bc4291818d03163f7c13b84f90de248749b1886102ae19bc35084951faa3ecc7de86bf05320ad491b855f044e0cea15ac6f1278e2fcc26c92e3084231fc68c858f0569108655385d10cea313219dc945037618ac305959726da211c47c414797e6051c50489eb140e2acc4fb41478676051c236879e86774eec3748fdf27762fcc13b84f90dd2051c29186a5278e145c24c87c707ca47cc207841912a60a2410691071afe2fc20a3c6e927763f7c5f986e90886148c27c827714e24eec26c85170916125424c87c702ae259c7d985f1218a0cec05b8209099222941eb93c90866140444788ab028e250421048a58a46184c28b83e509f2126413b8d7b128a24744528d090c9a054c247433b915e247c19d8aa71a2d22be45789da8f8f276c3e38ce711ca34723e3c67b0cb24bf485b88110f8e42aca078cfc93b733a46918d0325fa11cca09444397e62fd432c831f088525c65598bd692d73b240b98e2a85ef0bdc56249699bb206524b3cb3912cb0cc47d9496391da1aec128485f8c8e4fba387c32d2631189661b8c1123da310219dc91f0e1e1894341885f186e0cec57d470f923e25842ee86fd0e1e50f24b0c5f725e922c619688b092af0cdca35919091cb1a0c2fb92e70d9a239468040a7883e212c0538a750202025a4a0c331052206f41654089811223c2498c4992101247e5028ce5123e347a402c653100924ae18b8c4e924b393c81780cb1221247e6278cfd21a22c3248ccf571dca05b47204911a05e3c9474f90511966402a486c35320991b0e33786c2920339340b88f6291d338dc76c816d1e990e6634988bd19320e62387c66119f1015e5f9870f00ad23962ee9314915f340c0ac8c52914b115469f488b991a139c64e487f818a0b6243bc13d1d8521ce0f081eb1ff921a60628e7a90cf27bc96f8a808c7b18f43278c8b013d212e04f8371162120fe43c91889077276c512483985ae293a402c88b06211fde810906706a6411a3d9cd39155208ea3d8c63d0ca2193c47247ab991e1384646475b96e613845b1473b9862138461447278e4e139c26d8b688e4f2d642708b5e8dff3eb47db834f1f3d014653380508d27027c1b88866861b4b6440242158102020c7054099842a026210cd3df061a08643f84673a5f2184c97c93b511ad17a67c68fb6892f125c7d388771f2917466718cf90ba231e22ecc879254e00b22e8c4732a35171eaf98c7c863b2fc45f6858f1fb9095618e82548b87139c26d89f28b7f16fc4f345a38272168a2dfc4e113c116d64208cc88b4704fc7804035806a00cc7bc43db896e00221b3c90f07b507f60fe836684cf099c556459f96c2136c5b64279835209e22c9c5fd232109ce0e7827287470e8c675457b8cf64514349455b8d062f5a2a8cf091f9212dc7eb454d862a11cc2ad44ff83fa347a27ac0772b7112f6105802c892f125c1a8834f1f09125e7cb83551f1109660de825888db548c0c694d088a324c43fb444b8dda4202221cc3718a6451c620443d984e112460a4421996a1fc2167cd1f16f60b3c62743fd814a1fc21f9cef11ec605b472643e787e64c6a1edc91113890d9e6428449197d0d8e41f8fa0859f19ec19b828d0b6a42ba14ccc4f066e347a143c3e5086e1132142c29912322baa136c735047e083c675426985ae2c72133ca5f067628aa12ec3351455093e35788e90d5909168b6916f0d59088e85590ca8177227c19b80ba81ab0cdc19c8ae08177208c003405194de112453b404380860144a258069014614dc29c86f30a3e180491140698de23652028c04301761a84028806909ea11d427b866f289603541229261045a088c26184c10a3a4b941678bcb23de3032122cabd00a10356021944b017601a4337847509ea014435f86bb093212541168245246a4b94260851d179647bc6be406980a2146c021944b00d21bc47ef406980a202ec350804304ba4fa4289405181761a840288043097a130c26080690a3e035413384f509ee19bc1f984b122422f2ca25824f045a23b4694424f870617b490e824f0dbe08b49e8842111da20e41f4887f101a1d1c39d426781aa01a428f84c101761a8402880430a76512c133822d252a0974117821d065a091c30885d702ca4824476890f05d9099e02180bb00d2035428f80510bda093c116884b27a2108420e8b850dbe0d9c41c95130f56531206ac0690a3e130425e80bb0d420144021944b0d7a1afc35d8bcb059e035427a850f092a08b4122923523de259206ac0bb0d42130435e82cf00d2147c25e8bcb0d76010ca2584c300a212d428983f1252a09741168611089a4824134406981aa02ec028804304f608b419682670de2498403490a084cf1bc442540d58176014402184d928961af435f86bb01aa13d42878495048a48d47ea8d0503fa2a9c63240d581761a8426086bd059e1aec35f80432896130c02884b50a2614a41f8822d065a089c94a825d01aa45247ea8b4904ce09b4212959710d1099ea22826704d109b61e98403071e097c0dd8cc0848b1ea4113855e84071834acb40699a0a07f403485d918c9035610083db09fe1ea4144855f0806252205dc04301aa080c13686f30176110c21e82448177035405d86f30086080c1368051097e3f7c37984950a2e249427f875a81770354021851b0dde0a14221843d0a2a) (ReplayFast.packedGroup 6 0x17dc4ab919102b2209c411882b122e2454649875d0df60bcc1ac827306b509fe46b8e8684e716ac2db82d504fd06e613982d303722e345a08b4f16ee0c5c229889f231906e613982d3037209cc602827305a60c845d984530a5e1f0444f8bea85a709cc37886a1243a0b4c5a08b610b3e56845bb42d38dd618dc3cc42738de20c6c3cf83210d0609cc169847315621efc2978769120d09ce378831b04e61e7a18dd21d0f621a84051831a8f9f566caf741b998b2305c0dc845323711da65d085f72bda1d94a5e87cf15a10b4e6228765181d09ce1908683051a09cc19b8691172a1da43df835b06b20b54169852f0a5a1f7406784df125224b414147dd8eca2eb23e3cd2d0a5d18de31b93e90f8e1fbc3ca8cd88f8f1e5457b46378f2a332c66c88e319210c6e19086370f8e4fa418d95ed0f2a2b523e3c7c724324b5c61147c7904a208c3ce916b106230acae78c188c6f0c8413983370c6e2f1a3d8c6830f622cdc599847309b61eee55895ea8f6309cc19b87aba5222d6a3cfc79f04e62cec3b28b2e8f3f2dc43b28b468f3330cc3cac83109b633ba3b2c8e725ad1d8eac3909e8ec31d84630845319351d862278c708ebf002c84f4753889e54f235fc4db0f551ac62c4942322aa3482355c44f0ef919d6600842d170d0e7e1cf8821100216a4ade466b8b020e542bc8b9e8c57112464146258cf6196430e448b9b9a122c6f8432798ba0a3419345d19912343c4678d3a89171aec6fb43279a1e34ec193847302b21ab4316814486371a0c245847315620c6c3cc8831185d122e62286911609095612a865f0cf6187461f869116010c6e341831b051a1a442458b0484ab300461e8cf504aa2bfa0dcd0ab232606e460b45af8c5a4b3a285c389034a08cc6b144b382ae55c2233d0250f9a401222cd1b5031a4c72228c2e1036d0db61b68b2288871a1433f8d3687272c2c1c98bea8843119c3d6436d85ae2f9a1b4c60d04e90c9e5c886651a750bde2c78d4685eb180c154c15907c60aa2139c3170b5d0846108827285d3395c84081731df50b3e19c8aba83031a0c239818085530c5c33a93f912ad073e0ac8459066e019c3fd913305e9059e5f395cf177d051e8a688230dee4a92082c99b00af051c2908147059e073c1a091b517e60bbc5e48057059e073caea850f17ae2fc45f98be102ce17443db405797e60bbc5e48147059e073c17494af05c22f84535853917e6015caea8213295e0d0435b86bb0a1e2ee4a2c957108c20f741b6815702be05f428495250f6a22b43a981051b0e06d4abc8d510e0e197c19082a885d3051c16781cf06822fcc1778bc92baa182429c86b70d76143ca2c93510e1e44241b48832839f051c2908bd7173a0b3c0e782e917e62fbc5f8815908e62eec1f182f685d32fcc33f82ef19fa33ec6508cc7088616241cb87dd0fb61e5440382e92be231d45b7850f04d50bde28591e10ff1073e5eb81470a42051c1678a6b0d0e1824351805717e60bbc33f82f717c211cc2108c4f185a307c31587b706ae30444a4850f0cde14e419383e9039e21ec892883e88431a745f982ef0a7205645dd83e30a161edc3da8bf106ae2ebc5e485ed17e619bc287959704d60b84abc8b251aee197c22842f785de18945f08473173a0bdc259876322ee1082312c31312560c5c6168c1f26ae189460883570f6d12ce0ac8335040e556425987610b520f8c656827d192918ae8d18c1e8b8f1d7c2e342f585ea554a17bcbe102b20bda2e3c159242a18d2167c2cf17e116c623985b123450b3e5fa866b17e6051c16783410a42177432c862b29a2171a315c62b03b919ae0a382cf06822ae2167c843059e2fd231ac6ab1022464c0ac85090a0e16dc31a86b08c5720642e8c7db0ba10b3e0a3930317e60b3c5f986590bba1aac408919317c22f5cae78521177517465eb8bbb0ff22fba2e3cb6516de50ec5a841479336051c5fb45b1a2ee2df214cc3e3227a573a0b3c4732b9e479c6314147828e059c14c80ed26950a665eb829917e1156e1f28952853317dc3418167028e0cb4106829917c211cc9738157061e0a2c9258bc90cd62c9214cc1470532059a280c5ef24cd059e0a3846d17ae1e7c5f8855b028e1a9428080110ab61e7c2fb81670abf4fa4291416782ce2f82280c96117c21bf45fa41678dfa171a0a3c14702ce2bd461643578bbe0d5a0a3c167028e314c61b8683189e17dc366882322d615c4312416797ee0c5c5f08bd728d2059a24ad29909462d4a245c1590eca16c4973444399ba33ec3fc8ca088432c0c57d8aed02b21eea19dc6430f61051e5fb814717e50c7693984ae859f313c67e8159059d015e02b800b17e10b3e6728d1d189e33f433f8659063e11cc1678b7b13ba141c63d9177103647ec8628d14859f11cc18f828d21be05143f042b592c647ba0a3cbf512e22f8202bc99b00ae13e40a382998cde4d2a02bc4f9028e19bc14c83130d8a051c27c829906260ad49ab866f0d4209dc53893bb092a126412880a90046008410785ef0a4622243158d3100ae3cfc0b78ec6856b051c14c8313278e4eec15a8bf30ada4b8c18e42b584ee051c27c829906264d5c9b193bb09321bc44b5429989f2051c33793bb0532148c378816b09f23ecc24c91ef0d7e13e490e88610d4209dc5388bf309b202a411680230042083c91988891afe))) (q (q (ReplayFast.packedGroup 6 0x440400a85ed0a1e19bc04491c90d26565c53a8493083900560088321013a015c000810b083614840c5818905c21b5c36d831d2202018403b945112da11fc1f886a306620c0444e9153016a430c88a8f011f3e3e647cd84b729623e841ff8014863b25b418e80a187e21a8c198820d016a360c05093e11f4102d616b80b506da301c2d88bbe81433c0470f8ebd1ce60284386872d16b9042e36f83410215106e000801100ae1484170841b053b0a747d2441b85c200049e7801100ae148404e86db12da0bcc18ec50f06390e6e1168362863b3e8414ec2d7180202d41b688e3177d071e24b829d04520942085d21d12c9000600880570a4202749dd877502fa06140c181870002042c8e281c701b2068403b83af239206048308e9320ae417493b84291115071ea518775030204567718f5502da38fa085d4a306b21dd49dd86db0302042c17986bb29fe03640d080772392071c08a841a838f0fc43518455080a4434a7c905520b63c6482f8e9120a612dc21494b08217528c3ba93bb06423d3476c9049021616d498c81590e75060616b80b50f2a2f3a000c01106b2061c0be87752776027419081c70c72191436b86e1243a0bcc0c081490342045c06f8001121a41b20c0d44103023d7a0e3c01106b2061c0c2817d2776148404e86a30886071c47b921d0b8a0cc43b582170992190432982970fe20c9c18e41c78886004404e852102fa06140c383590eea4eec35186db05e617b4287866f06760c9c0f19189095611e41c3838924e613243f8926f0416112c6b481c729fe0b5c05a836d177e0e6c5ff444b8eea4e8c71994ff06a60fca221c011030e1dd419084430ef24e8c836904d06a640a2221c96d0139078ea2094c703c50e4e824835320d10c9e0a4924486373b3c717816d1e85078e43c820b03c6175a179c3310ed6085c32882971295078e31e84072a4212aa0c0cd711dd9051635186e5031a078c8f7409d813a015a093c2d7179d0276093809d028a11843b081810eea02d482e4145813a049c0a2832108c21d8412a8775016a1db212acfd10d763eaa04ec12705e6118404e87750636299412a905c813b11847ea8a6505ae13847d2809d1fb50bce09381450642004423082f30eea0c6c1938a650d76095482343278eea118418d8a6504aa416a179c46106420e4c19386bb1f560bcc7d643938642002c04e882d18010c9e2308fd11fae0bce2708a6484ab0b5c1b68a6517062efa0c0c4610ec23f520a2c127020a11841908517028a060419890770ec218ac12a4181820a049c0a2851708c200441a0818118e633c43b08c9f0bbe17e48508fd10f8e1b6c0c2827b04fa45045804181828a041428b812708c20954315818084ab32a465e827318d105160828517024e11840a2876103031bcc850416789ea3a1a0a2c105258a20448c988170f5e049c8588166824f148400840b585ae2f6a008c0b5165a02d45ef8011020a02d41908181258a206c37c92830ba209542f88127041a02d40c092c5102242ac8c986a50642148c883814502ae52141c94145903a1bec40890ab0cca110c1c98473028a0a2c1888acf180a0cccaf14255816a1bac09386a50abd060605a80111815049e0088331020a02d41908127258a206c37c9283064d049e6888c5f02b21bbc7d9817d1ebd02d600880b50302049c5954181816a2c82093c3250302228c5b840bb862e0c9459f40b58022041405d85170dde3f7c2918187030a060c8db8427211e3ab47968f6f0672020c07780b50e2e1cb4093812104aa138c29640bb8022041419085f101760834352844b05e6156c8838571258a20448558593235a0ce457e4571960257b467842f385e62f62225c011064217c405d820d0d4a1a0c225855b220e17f436688230dee4b1460195ed1599112e008810506420954297844b0302228c5f2444b9782300a12ac7c10f7e1bdc85592c525ae300a05dc32100220cc405d8517089502ee008832106621bb42918dd31baa4fa400886ed06620c842b88255017515c67d9818720da0ce419b80d511462b92008c01100ad0d6e0be81870e1d0d6602f906a863719fc3e742d389f23eb20dcc67b05ae0a3419b8b95275900460088b2d002230140088bdf002206e45f58bb304e7114c5c541b9802206e43ca832d26ae2f4a008c011164209cc00885f705a60c6caf98b1b25ae20a437c852d09b62c7c55a87e326ad0c6e96b88270f7a17dc55b83392bda09f4189956d168e4d5c3d542d3a5ae20a437c88270f7a17dc00881b905a6238caf99283169a17b42ad8b5485a717dc291914304f655b45a382238bda156a008c01117b206e4008885705a62b042fb8bd51756088c2ef8453176e450c13d87c685e72f541118bb685ab114c3e342d38bda00440dc885717aa088c560855b176d004600882738d062f942398ab10f7e4a0c60040118d064b5c41287af2bde00443b28bb0802317b496b88290df2215c3ca81b90a5e113c2b885f7178e52f41ee8abf002219c45da41b983722f7c0dc80bb0bee09cc1698b35168a2d8c47386d285a72e6419085f7051a0b4c5ea40bb96ce30ec66f8321017509ce0dc85f704e62cd45b18317113e208c3694273837209cc5cc4223889e14bc3e087bf22d6088a139c3210bee06e414687ef04e60f94169950b15f10b4e0ac895684e71fbc19b828d0642) (ReplayFast.packedGroup 6 0x147c28e91b7030a060c0c38cff019e0c4c2568331042e1dac2c5854b0c82191c32890191e363a4c8008327018e3b8c2088004819f069c3758f5f1e423a6c826902920da033c077825310b61cde8668d988e3702ec2c5904c8e27069c000851f0bfe1c1e0008313034e14742c58fa48df7069c7d246eba63202ea36ec1a70bfd1b4e6da84fe8d27145439040aba44631dc055468182de3d0227fc96b1f6500d67868e7b006a13fa33ac4a301e6025c20f464b9df63dbc0b790808bfb04dc40f45b18bfa40ea24fc6a12636127c44d893b0b6118e623091c9243a0472315c939034e3d047e68f0d1f4a38ac315813701de07ac0178fdb11724e2231bc63f0c96191432784752ab518ae0d3889b1fbd07e60fc902f1ffa095c7464623a4861d2a2fed0351d1a40cc38d8f4a8aa31cdc3e5881d0a5e15441c889108bab3cb4807906320821f3475645d1899e43e489282848b2f2fa42cb8c668a1b1a8405180b581b602d2093c84329ea09a40938603218e14322dbc2cf29e905ce2db817102e63ada2dbce1102de386205ac0b5233916d62b98cce896311d42584405880a54922d8c4c11a9d016606e80588b3f412c7a981711c79112ea7a84210cf6112a2c9c36d29ea09a42108159059e2abc5ce932108922e4a2afc55f1c3d162e1b694f504d209146034393872615c61678ba7159d156e2ad831706422abc5a0455f82e23cca2adc321062e2ca45a090c7166512ae47c84ab0a5d0e4e8228393203515468ea92fd0e9513fe064881e895712ac3a5865923a9033e06380cf1d2d138e35286dc89571f0437b86ad23a91286190810a89270c849784467844a08e42eb4213a97e084c13783691279022672380891eb9049e0938b1e8837082420d823e88971a045ff442186da53d4210826883fb40b474e904f1e461f34804403f920e0cdc0fe40139fa200fc73c82531f923b147eb801300621c4a134c269177d028606b80a08887103c5fc80fd28da144c46b8021022e18c209ec13d10ee04e4758431b86363cc221ac2d31f550ef61de8fcf077e3efa1dec3c3077a3f0220dd2db225a09ba09dc9470275105e0158027075601dc08b40a1886a02821f9cf6102e2392a09dc13b1f3d0f2e47a823e827704ec76142038a72080a1cdc321062e2c621ccc31d1ab22ba40b78d7287273a5478e87cd20050c767ac8ee702da390a18dc16f1d750c2e65b8254834f069c37842f38352162a167c337059d08f61378209047a4b6a003c8e7000d07f60fe84fe85a73ce40b78ec081770c8405d429d9d32119c78f41a78a3e00020c0c4a10849042e0d3870681430f2c2344095a5e20c5c5988b3b167a2ccc86a8b368003000402b401185c23d047d2836d02b22c62000c0110a42028404a800105c23e94590836d02160bca050c05705a600440c08095000214840be877506264eec14e832d01410a7614e875b0e4e227c90e87c1034e14ba14ecf6d053a4182169c0110eea0254000852102fa061c18580a1062e3d7c826829d82b20db20c0c29d020a06040008095002214841988341238a0b847d28b2106da0bcc47195cf249a19d214ec181012a4b4c0008b7516d60414008852116ae573c8c987bf25062e3a0c0c1050002025400881810a2e14840b381a72141060614e833100220d041ac80950d4605f40c2818125fe085c3b584c90b8a1b843ba86410ca60a5c01693a3064e1ff428a8383277612ba14ec10500020254008852102fa061c18580bb01423d7c0ac8b22838f09cc600409580ae000400885210dbe1bcc04a8313062e02841ad82e1038e4d5c23081a71aa1071e39384f90dfd028659d8b351662238c59b409580221bcc29080570002025423081a704aa05f4379800100ae0044290809508c2069c12a93bb0ec61c9c33787750eda1b7c36b86a3014242fc8428de506a60c9c81c822d1a790286379800100ae0044290809508c2069c12a93bb0ec61c9c33787750dbe1b6c36b86a3038e372c35b83270141069e5a18b4a81431fdc7738f5901be05b48ce8e42812b1bcc02b8001014246dc0d380950a7214dc055859b1b25025637986b50bda004436d86d70d46025447841a7a6ae1c9c16940a18de6028c37980110d46000402b86db0dbe0a7435a86bb0bda1b5c29080a105c20d8c1168963073224e4922928900ee175488a85511641028637980110d46000402b86db0dbe0a7435a86d70a42061419386bb06360d649dd87750d6a1aec11680a10e4e422482f8353034d0c6e3ba862307e653fc1a98e33171211343c291151a7a344c21482f384d22d5214ed3570e4e13e46e78f5b1f5a41ec3ba94a307263ba4811816d016a39120e3c0011f5e4eec0e3418185e60d640c041e38946107a0e3d07b164213845944181a79e0bca085c8e3164d02d610f93e08143078c20c841709550276474831b06a62462044c16d1dd500564178c0080030044290805700020b8414e82e1002a0224a4981890316004400080570a42027419086db016a02840c095c8816b0c840c08f948113004402b800101120b84290829c81130b8400a80010022015c04e83210d461b5c36d86df279e02240c08d831f2a556c35a82f28113071c17989630d760e6a00ac0010022148404e82e1002a487405a8fa4802b0b840088321013a015c000810b083606240c585210d461b5c36d896d063a)) (q (ReplayFast.packedGroup 6 0x127c198850f004e0b84000819b1f4a00447ea40278262127c198850f0d7a028c2568001033600e430782e1034e08b4013910f08ce0fac1569124834f12b419880a3093e1af4098803905c2128c2f780010336069c11a84410cae082c10e825d055b1b8c0db41a7893e04c41708427113624e4000819b055900e6098849f09220cc428784a3113624e42f780010336149c0d3803904660ff4543933905e6166c9218c008073127c098889b092224e40008527034e0cc435e85ef014612b40cd80390412195c1a4841b149a5314179403980020d2c24f81311136124449c8527034e128c19886bd0336059ca62848105b5005e24f8131113624e419886bd0bde028c25680010c72037421b8439086610c496c8d55089a0d74287840908be005c08e811b150e191403a954502ce50dc2bc86e300710d7631c889b127200040cd88d70a2649142518491150e059c371845082cf00040cd81670a4e069c17942678002066c4938bf306ba29b470c8f9d07ee3d4212ed245224a01841364131893e0cc42f780a3095a00040cd84a7045a08cc112826101ba04c420a93e1150e097430886090dca166c6938f931f7a39ec1298a2a84bb066c29493e9220e0d2c2cd8fbd1a4e099a098c49f0262144a06ec40f01b904c60008331094e0984116849f0bde028c256819b0a1e03745f4825d0b924674037932d09ee3f547d280110876146c13b8131022b497408a44f78002066c259c349036d097625684a7093e0cc405185ef0a1e0374000822d0336119c25986110c1e1b947c98fd51f7a19a412e89068967129c25683310146127c2f7850f01ba00040cd85292a163f541a58fbd04ce23e422985e714e500460088d04894f124c000819b23dd127e000856e892700040b24481a94a06da231c34b036d112e7d986811d91037606e844b086e467222cc3d108c5112e2078460888730046628ccc884310dc67f441d8dd247ba18dc31b1f0d104603792448747045c03083a30059059e0008c01155a19ec0b340278046009cae880a8846f08dc54d43fd80e201d4a4c43bd8a2e0ff428a4327864e298201cca250072180452642a98c1e146c15443a78086002a1cdc0df0b310db65778fac855b05947ed85a31c563d0473d887f1e19033e0678fb2802f1a840008599127217b490e811b023a4c6c0148077055a556c33686bd071e005c2ac42ad90960ab42f18d8e86b705948f7433b894614c2193c15915290bf652f8a93155628ac53b8aa3040e0f8c3bd42f38b3628a2154c23101b62de48ce92b5195509a611c8b7908ce4ad48ce423d85e6152a10cc575102a11120e2c17311d1069e1d3899c82cf00045568a2b146a1a4452f4129867604a49d391c9022e491c9228027094e07144df41299a92107439a83892256516c861412780da05a208acfc71d9239ec786926b00123f32085c1012a9500061708000815b3d3c76d816f208900d60f381ef1fe5004616b810a800b03942ff4001800a00441ad80010a3e00d45928bf309262fdc0dc8b9c806b069c00280010a3e14740088187236e00d48938149015a0e6c094822d022a049c0584129a0da049c82640ada24e05242f7921d0d86059c1168a97007e02c201ac1a7000a000428f8011030e060c0c291b7096a00d4a7a90191eaa3c6c8288e9301de2e9c0638083015a1c5c39687e700d63b8c24f908c806b00142f781a70002147c28e8011030e061401a8a03211a04a4189821917462f9c2408bbe843354d45cb81b9163d04a611e82cf0ab641b201ac005014617bc0d380010a3e147400883591712063c0c38183030a46dc3508475243a19bc3618035040603640548129124219e432a4203811e04541a980b08253028c2f7818f0d420364054919d004644bc13782cf0b26466201ac14928ae52dc013841b03a20b3c49240159e823c347ea83bd01de00d2008c005034e116400a81a7000a000428f851d002206340ab86a10bde06447d28fdf1f7a04a422586bd0b6e19e4101419189fe1b0ca494015834e064400a40119f4a09a41b694f50c060aa400882d717450646116839b1f65033ea8f8f40802b033c36e8001000a1a840d380151b2a06dc0c9818d05fa013c0bf8fdf23de1af487c862b1f2504a62108fa4802b001436e80a30bde033c000851d0a3e1a840d381b70322064c0c683471fbe47bc10486bd0c6e127c11f85d1133a438c31c86fb002a200a067c1a7000a11640d38c4b0dba000428e8005034e3f7c7d286bd08863f5400ac2691542113c00a8010815700940148117023601bc90e80a8800b0014000851f03061c1c000800509a206440c181890a3e24e409480490e421a4c28b8219019d001600281a70002147c28e80ab062608b419380df236e06840a4858b02290c9e05580010a3e1c1a055c0010a3a00140d384b501564e8c06f8b89236e06140c3824703421e1437581491dda3c8474d90791ebe1f9c06487368157000428f851d000a069c1938fa51fbe13fc28a85170452036c20a8407083211d405581a5019e1a9410685d72a321904a208631116e13dc66187a90afa1854259844a864f069c7ef80010a3e147400281a70a2a145c193841102ae063488080f302be516403087f1112e112c7d24411841a55c418792f9052e045a193c0010a3e033e000851d034e0cc438d40058e262e240c781a70002) (q (ReplayFast.packedGroup 6 0x1b416080f3024d01b600291b7065204740b2818b02fe0cbc0278189031a145428b8fbd1b2e040403b8fd51f2643142f8873500da08fc686841f1af605a41048387027a0a4c165942b1fc2349c0f683c501aa0a0c094c33518b10406002832f0a2a145c19480ed07fe10240808d55056210dc29191212401040600280ed00da05a49a0829302021304a7181530595047600291b7065e0b8a08dd127029202ca05dc64d01fe496204ac32f06520c4c22384aa80ef0adc0db4005800a028c010c6f3017500160088021000a01dc04a80bda6321b7c98e40958022008417d800480ef00141968010800b02f403b80950042001400886a52632083437280e5a7c2145a068c873151d01de002822d0002066c05e8095002201dc20391530db61b9422840bd8dda02ee00080ab83360b8401b8fa480ef145c04a4021800a00443528001004201dc984832d017602ac35986d7020102ae2f792b10972101c05540bb80020044002802100ee0cb498482970bde14a427684070ce250a203bc0210bde004419686c90d8e1904a469418804300040028011012a4c2428b8419080e0a5c0108077216a02ae352830701a101de0108001000a02549848011052e145c2038419216a14a4338834c80431bcc002822d00220bfc000819b08a10016002800103360b8401b8fa1004222cc0cd8fa480eb0474252924480d31bc48f74037907228c2013ca4f09c2290a010c55f1f29004e09b813f1e0d00160088001033600142e286431b2201a466882ff11661b9a002c0110d4a000403b8021000a1acc35b86f10dae1b6ca7d40058042004c000819b0022009c958852909fe064488090fd0b820012013c0210026000403b819b00221a9418280270dc601d4000819b0cde195424884fe804f004418280210026000403b940523fa066c35285290a4e13fc0c880f32202524c25285bb15064c1c87c8d4080431bcc03b85150a2e004c000819b0022008427f893901e64404a2884a309224d7c01387f30c1e472421240278612191c294852709ae10fc8bf402180ee1454009800103360044352830509fe03cc88084a5092252ec98386550dc600dc1a6401380220cb400882ff060201dc00085170a2a1bcc05580270042000400880770a2e02ac28a8227034a1bcc2f883030626066c0ab86a522fe441c307859b1452004a013c027086e14a4308939881571bcc03b85170be2145400882ff06020c0c1898001280a08fc05580bb004314a4010852481771bcc03b85170be200040cd8157002245fc298860f26ea349c00940ab85fe102401384370a524e9c8e290e7054501de000819b002202ac1b594932baa01da055c01106020bfca0c80958002066c03bc6f31fbd01d6a4984fe8073038487b40378d4a149c29490f90ce2184c5418444804f10341ff84e280431a2423a863303021b9a009c001146a2a4c55585af15590046000819b0022009c00980110002066c05d86a10bde008401b86f10db61b5ca638039023a046caad807700de00a433686b301520e3c03a8faf234e0c8404a4075802600dc37886df002202ec2f780210db61b5c01c86a1298e047403780a92ab61acc336807500ee000413091c9086610c4200867327d249bc88981bf144900e635093570cde10448ce4037804202ec2f7801312720044000819b0d8e4bac36180ab1136362408e8077006e00e429286a70756182428685fe807300040cd8011017617bc363802100264bac6c48037055217fa01bc001017617bc00886c709724bac31f80131136437435089390a524fa40b3402181761a840098011092600040cd80bd00721acc01080bb09260044000819b017a00e435980130d424d5c25186f10dbe1b6c36b82e1224a491403a806100de235c1858131025212841f6803701ca533c97c953304f20faa01bc5ef0482205410c803704160e8c53e41318bde1a84904830c825300040cd826700a23cd42138e211cea3ea49b340bb8de6000400880bb002f066c7d94013802200040cd80270022124c000819b0e42094400986a10bde005c09486df0db602d417080010336125a094c6f1002d004e008849300021bcc009403989260044000819b019d009e05180bb1b09005e00884930002004e0cd844a802312b419880a3002e1ad400880130043556c36b86f080270cc400b86bb092600040cd88ed045a1bc436f800103360b841b140118662005c35a86bb0bde028c256849300021bc436f86d70db6004c49c83e705c24914892806f004211d428d863324da135c01380111a9654aa013c467298e1012008c001239201840088129099217649e892f9036246aa008c00103363e840088fd080430cc405184ad002e1bc436b86b500264914037912505c21b6c35d85ef092600042928269004254b4000819b1f422a845268fd108a628f2010c06111ae10e42198431050e13243f88d551a5d004e00b86f10db60cc435a86bb0bde028c25684930002066c4768467298e004c28d84050961004e2568331014617bc00b86db0002066c24986bb11da089402c822d1f1e119c13082330dbe1494134843b265a09dc09d81e500263ee200bc331014612b4000819b093e1af40988017004e556c08e811b28e6144c0148021007214a405cc6890a4900e6037807701460f949f480e50172118c307851b0d0e0eb42224027802e) (ReplayFast.packedGroup 6 0x38e06880e5224e066c8db8149045a038a072d0e90d763652068c0a30de603440728da5291e03440728dc7179a30046fc947b0b5a35ba04acd5f0129039607280d1264e173c2de949481cb004c29b85390b360392068c0a301d60344874815128fe193c328853d1a7203640e5938702060ef2075d48f002622cca5440e58de652a2068c0a301a1038e3218649030a060c30b40dd80c2116a06ac5370a7226144c3898d28de17d44c440d18c7a1452059c001033502c6032805f08d5029e00d80610231027e0b2935f22450266a9a873a802702646d7809901620524a59801301324f1400280b1013e0dc42e685bd236e066c1ac8da5030a107c44081130a26029a058c0130132194400280b10b5a115a058c6430c9e194432480ed236e066c1ac81851105029e6a18d791bae05b46b582b9029237141a991271b7502660098097814643a204ac09f06e217342de8cda80ff1ca40354077a7064ecc3a6405180a208da036c6590d6101a6076885e8027001419786f3002500d635f888a802b04bc9444013800a0ca41978035045a004c00a819b01b216b41ac8b89031e060c0c281870a3e14840d091c502920ebc2478941154a0a4c1de85d4802b004c3518035044a001419780ed1fbe005415989430caa1b840724015806a08e4116822500261a8c7ef8005065e0ca418980ed002a147c28b814527c21b843088a2d021606549f6812f036d005635180dd000a145c28a93e1218a17cc30486110c1e166c69382fc802700d41128239045a026c0028329065e0c4c14d806d00264e7c0cd80d90b5a063c4318183030a061c0d0804f0292123c4a0864d0a96175c068826f002a200c1c8891111f20b3c6048551211a139c0ba8177078603aa00ac40f086e13d2009c06d000a0cbc01a8225047208cc116832900ee01fc04a91cd0566250c28b8515082a103c24c90c500d2365c25a800501da1954a2184d30b3606dc7d281931f46004c00a40699b2e145c291800501da01a432a409580da00141978035045a03b428b8515082a101c052840f1b2e025490084c3224212fc148829305561c0c67580470b2d0256002832f1b2e01b428a8517006a148c116840f218a089411c832927d2441c2cd8d27068e3ef406a8129162901fe002832f006a08b4194807f239a12ca03fc06d000a0cbc01a80ed0a2e1454293852907e2105423f8475288212d421384bf114101de0368005065e00d419480ed0a2e145454e9385082a335c24784af00ee365c890407782a64f1c173406d806a08b47ef819b0b5a061c3fe4069a20e1a3201ac00506520cbc01a806d00d2089c03b91b70336449c1ac8b89272e06140c3851f0a4205244a082cb238a145c28a8293075e257a03bc069045e01b401a86a3000a0ca419780ed00ee0acc4a1865521da18cc37186e128c2113485485170a2a0f9495a83ff07d2044c33a8195279e407c13194470fe101de034822700da00d40028329065e01dc8f7851508fe001428b90c50a3e1484686829b031a062c0c481bb238a0ec42f5859b1fc23c347158ec91efe3f3409a8869196207a46994077800a0ca41ad406980da00d4002832f00d246dc0cd83591712060c0c281870a3e14848e285170a2a0ebc26480b119fe049c0de82b110f2040c3f8406980da00d4351800506520cbc0768077239a0acc4a1806880ef01b401a800506520cbc7c991ef02ca145c28a818d031606240dd851f0a420fc486291c502fe0ec42cd8fe103da3c341fa8e2b1d9239ec7e6813500fe236c9d4406d806a001403682271fbe066c893939702920b2c3238779274501b601a80051fbe46dc0cd818f030606140c38619238a02cc15c81d70ba901a61568654806b001419780ed00da089c03b8035236e4e8c0cd912728960d649cb818502920b2c32985170a2a026428884ae806b01dc036821d045e089c002832f065203b403491cd056602546cb8fa5012e029c28b83f10a2a047423f90c50932124425183e50caa148c87c944309a6166c7f080351efe3f0c0098fd50ba62d241e040a781c643dc28b83ff0812175c21b939908d2472412f8133013209940328195036622a4078802c812f025c28b8515067614a204bcd970a2e0ffc2eb84370a51025603b800506520cbc03491cd00da08bc11381650a2e14540b080f329c206242518675012e513c87b883d1b2e496421b9399048e38ac73d8fa51fb63c347e687a11f8621a46d0406980ee01b410e822f000a0cbc19480ed00d2365c0b285170a2a06340c48fbd012a029c15580ff0b92025c1f284032b2e4d04260852281ff01a40c58c87000a06246cb80ed0bae35ec20f80ff0586045207fc43f0229029e8628069045e089c197832901da0b2c323865301fe02ec0538169029a0e1c00c81550f521d1c311409581c60ffc20485d7086e148c58b920080ef01b47ef91b7023501b6002832f00da01dc080809501630b046d2873502390256002832f033606140c3818306b201dc05885170a2a132404a8127056e080a093c5f10e6a34bc20f8879070632e204acb89012a552467f4101800a0cbc0368077065210748e682b305821cd4080841d023b145c28a85f103c504066cb841d000a03b428b85f11a5e102411f82090a2a044c2318347279e09b487c88c680ef3f7c0cd818701660ae43fe406d800a0ca4197811d0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c00740558536037201fc0491cd2013475284b71d5612d45384033830e067a007c06100364dba006c28900073e4c001819a801315ac21f93bc80073e4c6d78f1502fa06140c38f4b1d1a40bc07780031ffa09bc12b80090e2e1cb43a2885b16ba03dc80c8ed71fd20aec0008976801336bc78a818502fa3d2c0c3902f0012000c7fe800d207e05447468257096a36641c894e3207500367468257096a04e425b8121206a1cc439787490e32366402a8391039a40ec2b090f28007002425a8daf1e2a05f47a580ef030e40bc0c28e8d008208dc025800d0c32003c01581a3042e03540d781a904ea1f7c7f483b1006640d425b903f02a2150c001807b207613ec299803e801f08dc0c381850a95003611b81d102fa061c10b800c8007020c1eb83d3207640cc0018361001d00360c3902f046e075c8e28570801305f47a581851d1a020c6d78f1501de061c8178009207e01ac3978719001a40ec1c880032986366405790351ffa091c21387b902fa3d2c6d78f1501de002481f806b0e5e1c640c28e8d001a40ec1c88187205e020ca618ffd1b32091c821930103e23fa2006c17d1e960024047903e801305f40c3902f030a3a3411b8151047a00240708238801305f40c2823d02a23d2c6d78f15046e40ec004804d001a12fc9bb90db221a38d40fb903307ee35ec5d541f7897e086445e871703ee3b5a004c18520760e446d78f1502fa3a3481a85b104620edc00481fc847b0f5c1e983cd0b6108e6652807b1ffa09bc12b8874811f36bc78a80ef00d61cac38f80e102ae13645c48da5011e3b5c1bd90412bae10244bc4237831e3e4a118c1850fd907f62ae8ed682f310e42d0408f83fa023a07cc0f902f24a7210ccdc124e63a341c88427266d07f69e49040838b03a49c782a12ba506460ac9484815b0ccc056412181de04820b9c6130c1a44aa05ac2310169056e23a866f0311042628f81048183147428f8be117ee2eec17a899a811314ac3e287c10f7a45acac4954c810b19fc27e869d0cba11bc8b5879b010a1414044828d0b661fd2042c46f22d61e6c2838505287e0214077815b16b902b60ab86d0813b2b0c7de4097a51608dc060408ba64a466a044c47309fa136c084848680a70224000818702fa4b2413f8359031e2e240c1818500a6025c04581732a9202b40a794b7047615d41f68219038606f415d849b032215c404e419181da21e468484ae82e348cc28b40adaa924b2405694b7047607c40b840adaa924b240a48571015905ce1ac81910001025e13f8097272e449c0a482c504520fcc1a78172812f0d640c78b892592025c0e280d9296e05246ac823d15d204f40b78f60838b4b2411d83f3037a152c09e409786b2063c5c492c9029e52dc2ba83f325b615c2029c0890002061c0be92c904fe0d640c78b89030606140fe825f00a6053ca5b823b057608e2029c1c50412025c0298369250a075212fc27f25924e5c8938149058a08a411cc919007e0c720fec0890002061c0be8359030606140fe8191a72e449c9d181490c260b14164864d0ee206420fec359031e2e249649549038a053ca5b823b0576098a0e2c261052208e209ec26f0ae102762898900811300040c3817d030606142908088811b194c24882c881170c5c48340898d460d640c78b8901da071404480d9273e02a4a5b93bf004a0234045814928120b2434b838d0ca61b6c25785130c9502260e286a304fe0d640c792c9102a08ec2ba84c7037a4b6c044887903a24aa409e851724661b5c3d98399120e0c5c04e413d8b3e07f41a7829c81131a8c0c780ed0a2602240a482bb027a046436b94370ba90226719886f06a202220e2c6a3171203b4a259397224e4e8c0a48611058a0b240e182290322194c0e294d7095e144c437834f011102b612f83550159098e2b8891884c307441c9425f9da205bc7a241718ae2097c0b88e311c2a381c3e68e2c82e305c41aa8f4484bf38e40b88f4e84bb083c25e41e983d23faa12cc39712e908fe0769330847306f41634237812604a211ac6d3089502560a589f880b3025402c40bb812a02ea03ac09500e901a604a8068816b025405a422f812a2aa210ec09504b1086e04a82848423025453a4203812a46720fdc09508a9079604a844c83c70254acb41bf812a356a0ddc095129506e604a83d4836f025492c41b3812a07ea0d8c0950ccd069e04a84e8832702543384191812a086a0c4c0950c65060604a853a82ff02545cd4177812a45fa0bac095177105a604a93e882cf025415f4161812a1e020aac095298d054e04a94d8829b02549744145812a20d209ec09527e104ee04a93b4826702542004131812a2212097c09521f104a604a85d6824f025432a411d863e18d208dd13323ed045604a86a529a24fa41a6410b867225da081c5dd0bca2712080c67b134503fe19b898e81e317dc30189d881d70c9451c40e5812a119a071c315037102f619680bc81ab183410840d1876e0e2a04bc271109d02567a48dfd012e0d6404a40a397e60bbc0828a7e812b028c0688095000a025c071948f272e035204ac09501a2025c9cb80e30ca23694164409581a2025c0718095000a33544bd93971b86346a06accd501a9025605180d10ca2038c04b9397058e08a442582c90736061404a88810226146206ac27b0ca20b1ca3a8bd101a9) (ReplayFast.packedGroup 6 0x1374237867f00322944523800f147a48bc2298a490aae55a2007ca47003a006452885ed0d0e293c30786a302d205dc512800f147656040728a30803b293c00d8a410a36290c26e800b0c1e1a8c52585890cfa201c3de88d3147a05a40bb8a2510760d1413e908b01ee40aa00dca4f148e006c00c8a51148a183c351867f09c2074c51e83e50bda143c9ab850b14921f241b881fb0845006600c801b8a36290a00cca4f0cb21774354881b0df24a0c523400f801a0f9488380d517f60972006c359109a003c2908049031a0084006801b0032007400f8033033a2312007c00f009200f41a3400f909a012401088370002003c006804d008e0d0c025852305be05c2025c0211fbd012601e8175109900f642681af106d0086378806100be068436f884d106e0004030805f008e0124031806525125344475400f801e147c426400f8de220dc00983590096008402c851d106e018402f806300ca029c007803d11d6112a007c047106e003c006804d129a235447d831f20f210a483940a786b2012c01080c100b100f602588c100c2006c41b8119004200f44539355063e420201ec475009a0d64025802100b2147441b8049028a26747d9831f007a2e7c03688d880b320dc4358851063e3eca010c04b004211b44264021804220da025c72525d500f600d8019003a007c48188c5120a189447f400d80c2017c0d0800d016200f402f806508d20f9435088370036006421b851d02c6001c05381c1034607ec476403d80c2017c025800d003600640588199007a058c0d1403d809602c402f806508d20f9400685ed039a064c422886500c2018c01e886d106e01642a7885710910736025885910ca0184031805f00ca00f4436883725ae208c8b5885103222172025c05900c2017c02581a102eb018402f80470092018c03288eb0329012e41b8059001a000401e86f1260900f601e805f00ca1484234403d803220dc00d8163001a018402f80b10332004c0e093570231003641b805f00ca11a40068175007a253c46a894d10ca0c7c497804b02b218b42d386fc807b017c0328469001a05d40e689550bee237401e88370a3a248c4798932839b20dc01e800100be0194234800d02ea02c422381cd11be233428e88cb127e15944648661218a23420e6c837063e00f42ee804b80be01942348447106e14744098056807b017c0328469001a05d402c8447106e0184025804700c621ac43688510bba17dc18f824b007a1e5c4224175906e148428d886510d6214442e88590bba064489993fc801b02c402f806508d2003408bc60f02ed003602c94d100be019423486ef106e1a94058800110ca05a400640cf846a3f7a02cc05923fa063402cc359003220dc08b80fd00b205d402f804b0036011c024806300ca11a40588b1323de365c0679355239a3f6c0b485a30512242208bc05916263f7a02cc11700b1068e41b801901fa143c0d1411780c2017c00d806504d6073408c850f08d501663508175106e018400d8117000207042f781cd11da089487f8058839b070441b801901fa1aec8f741c1906e0944390840f221d05d641b8175035f11b4000417582ea0ccc030805f00c601944368865106e018400d806514f2208c37b9523022e21240ee886b263a1f549e4896282eb0d040ba86df10ca0036006884480af015c52341a3814e0ad20cfc32d061d05d619f8174828b1a240a2419d808e0124290819506860672019c047009a00cc935419d801a21f20bac6d511fa05d20bdc44f2145051623a903c81830304466408ba81e19ec04541378d0a138412c400d80be018c123827d001904c62fc9576824b1a1c4d841218cf650b42bb410d88ee0c9418b8c5a81ef1d3c89840f580022682072c1c1065e051206ec0ed101a049a06ac5f1041604a205ec9d7029902be2ef85fb04fa0b52055c79d0c75027651b80011315014625184150afd001e4ad8a47015600ec0cd850f015e001c28d815b08c2014404e8313062e0b4c52a8a5714be0abc2ef85f919021f1a04ec0131f55001e1a48d651e6e24d404e831714b629540038a5e815700ec28780af01561aec37880050a3611840cd805112ba256418a8faa807700ec009895a807719bc362819d00761b7c6b6403b8cde1a2401d80130db61ae428d80af0cde056c23a86a1017a0acc4d083a7231102f605e80d5074e25ba06ac9210d1211d493692ad207a0e2407a9135022e176448984172a8a54e205ec92111de1a2423a8a4d07de0e9c07281e5255a03d410d403b80761b02057c0bd065a1f542878566811f04245234055865650bc2f794d12a4647f4098403f9516043a007c00f1d26018403182e6801f0124734806100be00fc00780551cc21f9c395871f021a023c705816d1cf64e1c737408f801e015473080491cd200fc02587e71d0a1cc43a093231cfe08cc114808e80ab00fc0248e69026e0154398812480ab037402a800f00963a143a093231cfe08a4160808f80060d5474d4055809a3a9470580a700aa0d64017803f0096012474281e11cd204dc02788690e0a1cbc0924055876a0ee4750849d1d55003e030801b0536003c73f805504663a6c14f91d680ab0a6c00e800f1cfe00fc02580491d0a07847348137009a3a940278e0b005e015473087e7053e1cbc74d82270006032c45f817b076a3abc7fb8ea0801f)) (q (ReplayFast.packedGroup 6 0x19ec534819d195e163c4c08095135d029e0538007143a264c0cc813112ee05144f980e50f1e45ac0eb40e58c220f7c2fc842b072e285434380e48263288434c83df0bf2177c0988a150a6a0e5c21587910f1a1f643f485690492187a098c6870c1203961ab87b703ad029e1f88461000e264c0cc80a701ca04244ad40e58d320fc495f8819116a068a053c00712b6042428f89f503a627fa003c99303320fc40b581c1014e11844cd80e5245e26540538993033205ac0e0899b07e211840728379000e265a072c99b07e204c40e681d301ca144c2b689e281cb03944f6800788ea056c344851f0086066c0038161060a0b846a840e593360f7c2fc80e50f6e14240ab856d07e2256c09081ba839b266c1ef85f913f225443e2875312fd04c64cd847f21aa144c2b689f8814f07040b5899307be17e40cc83f108c2029c507895114b9029e4cd86a10bf2177c29f8a5d0f161ef4adb81310c3655340e689e704f6282c4bb819b0c1217bc10480a71a0d075e8f689fc839b17e42ef83f10262186caa6827b141625dc30483430bde53b20e0c16b132606640e08a1f133614044f381cd141e56dc3c587c521a507361ef85f912a2209c08041c182d656ac4c9899b0382264c4cd95410fd242ac53d89a683830a04508416b82d619bc33689930332177c0e08a0f13ce27f41bb873f2abe1e220e0c16b0d7a1ad433680ed13260704337953f132907060cc83f1130a0b5c83190a126525294232416b839a05ac35d899303320fc4230899b03ae37b46f4851303ba070402141dd93fa264c0cc89f323da068c3db41d7943e1a6c6f481d6839b05ac35d899303320fc4230899b1bda37a40e689a703af04040d18826839b266c35d831307e20e9c3b184e1219e06ea0e0c6890a3e001c23a82108377265c0d7c0430a2505ae4cd81af02d60e9c1f88461033242744ad84e10a3e265a0d7c1af02d71bc40b541af87e211843508199035e0bac0dd820712ee18442ed85ef241606dc4ad8f6906860bc484241bb8d3e0fc423089930bf206642ef89fd1bc60a6451041af916226d20d1c3df0bf2177c3c587930f7a1f441fd9205049a04c20d0c157024106760c9939483330fc44874193902242ac080c95b0bee45644cb810119a605fe28e8992810b200404287fe82f71c043ff869482c7268c16b897a824302f407bc32d0e1e0d0428040bd82c601b602a95c680230044036851f14bd01b6008806d0a42297a036c0111846004461d80bd0f8245ac03640bd8022300404784e1217901b68f68c44802300440478c4714c209cc28f8c3c8023048403686f30dbe1b5c04786110d460fc42f780bd096a13840e9800b002203b4197826b037e53b405a89af01ee0db2008c01112f902f603686f30bb617bc090808f08a61b7c36b86110d460fc440580bd00260014a76826b0a5e09ec05a85130f8a54cc02187bd038618842c78c38817b25f44d680bd1355048603686f307e20a6c0088121135a010c40589aa82430a6c008808f03a626ba045c105148d01b61f8806d0242022c1a18521238a2e7c08484e1096a241c230875f189e241c611842f1889022e045895b24660012090c121184a14845304121884e05ea045c06d011605fc6248121183a310432c84e12361022e0bf812100da489c0458c5082ff04840bdcc25188e01b425a8bf30b3a2e7c34387790a4904862908a610a42298c090922700d904862908a5a80db01b4090851f14c6066c02183f10a263f7a090c9ad186e30f40368c3f07e230ec52c83430a42004c8e28c1b08c243745cf859b187216140bd406d80da30f428f8a6080db01b428f851b148e4afc40d86f921a6295a036cc3714b20d0c29091c518362e7c0368c3a81170fc421e877d184d00ee56c803b15ae2b6c2398ae309c219fc29687bb144e1f04573916b23461484569403b8076066457340438a3e0594003403b95c62b840218b9f0b1200ec0c98ae515b629ec413808b0f7a2b54469954108ea19bc0bf8ad0808700ec57085f715c61a2c53d882715b2064c5728ae315b61ef4aa08add0cda1a8486a80e515aa2b4423a850f26ae0e240938043095100ee5718ae115b600ec2c4819d15aa197427382cf02410676571819d104e503a0cec19315ca19bc23a847f15c6162456d84b50fa61f6c3de87e5282252c4568937b02ff143c9ab8add008648f201dcadb15a62b8c570819315ca1a8425a8b9f15be1a2c3058581281e209c04587bd15aa50443378ad10bda143c28e817f0075066628f8a2683272b6c57085dd15c6196456c86a9103220443de90ab281e2b9c0c9851b15a5064e32c898300da19ac6904177935e47dc4d440a38146170c2df4175841654a2019c0332a1505c65e384f919c2136c3b140858f4602120b1c0051329051628f895a8233113c8e195cc81ef014c0cd40e587c2114c4a8405581da5344919834100a90376016813a81ab19641cf40c18f5e0dca058d1ed24a642c2053c2e1265209ac197850f04060902006c00d01b901ee006848480cb00344024063801a1d1a030c00d0919017e006897280b300343f8404d801a06ea025c00d101901260068890808f0034446403d801a221a019c00d07d500b6006887a8043003443c401f801a00b200ec00d00f5006e3518689029a145200cd4850a120f845d5400f949e006c520851b1486) (q (ReplayFast.packedGroup 6 0xb4402785fc80133ecc0148f21005e3bb407481350072012483f80291e4200fc25b9073096a007483c83c3005e3bb409a8031008237543918705008a41340e281e103d607bc7f590072052420c0d485730b6a002411590a904b604a2022c0291e4201040178eed006204d4024907f003a41e41e187230e0a00fc25b9073096a3ecc9cb800303da077c066403f809241fc0148f21005e3bb4074803f00fe1c7201fc0291e4200bc776813501d23ecc01cc10f02220a6c059401d9f66007401c9072803b0114024907f00523c840178eed01d204d402083b9096e0144038805d01c20074838803f08c20fc40988076807f012483f80291e4212dc1dc802f1dda03a409a83a127ba00fc1f88595269a420a02ec02f1dda00a479080cf17850146223804920fe00bc776847f19da120c840840901961222022c0251d36012483f80291e4200bc7768427008a10cc1ed9072808b016c024907f005e3bb40148f2109be13940288bc2803b0f4400e4025809241fc01283b3078605e483c4025808a41cc02e90791f6606148db80d3005200bc6ea8f5f004a109c0438e4900ea01cc02d804920fe00bc77680291e4200740748135006201040b680810e7201ec1af80d0804b034c024907f00523c840178eed11261b3c012807d1c9235c40b5807500f600760ed804f029e007203dc0e9026a00c4020902701f501d6069918e80bb012483f80291e4212dc01780d7087201d40c286cf02f239241e883d919da017203ac049005e3bb40148f21019e42045e18ced08121162022cfb3008a110406982e5030a16e444992091c9202fc7af8091014200a4790802f1dda03a409a80411baa41e4840807302e604a420994f30d1e11fc2a48553012a1ce2039c04900523c840178eed026a41c467683f7014d01167d9802f1dda0b942dc804480b7016c25a808a80b7266c024907f00523c840178eed01d20144a50899b00a2012483f80291e4200bc77680e909e50146024907f00523c840178eed01d204d402d83c3077e0f1c072907920e2420c067807b209a048c398872b0eb21c7c02891f9196213ac16e4051a6fa102c20482e880930144024907900523c840178eed026a3ecc0a88d0920e601cc74d8429033605f416c8f5e80e70614a73405180a23eca038c0310e721c14002872309dd0146024907901860324ac681851d3501266d88fb2805f3ecc0178da520f100be0248fb300a23d7c03a80c301be034c06c80031d363924017809f20fe0f0c0738427085241cc939907100e21cac385938a80e301240288f5f00ea030c7d980df0006034c74d80d91c9200bc04f907f0786039c2138073085241cc1d4802b00523c8403880ef00d603cc6cc93d3048e074480340f39f6601d406c8e49009201447af80c301be000c0698e9b005e027c83f83c301ce109c214907324e641c41fb807307520d7c10a87170e2a1ddc38581ab29de136c02b40e780523c8407793370e2e1cb4813938903da077c83980cda1064464803409f80ea01cc4e19080812b07a484140759b363eca028cfb302fa3ecc0799537278a027a024cfb303363ecc0be8f5f012a41cc84084cf099600a479080ef00a241c4024907f077e12d47d981491baa01d4076822f00d604bc7f5872f055e41340ff938e812b00a47af8049072a1a9c04a847f01cd0256028907106c200a479080ef009241fc1df8139096a3ecc03594a1012a1cac39787330e861e0c3c381ab06fa072427883f10b0a109c224908320f203849a6404992620122028cfb300a212741e981490a0501460288e4920fe12d47d980cd01f243047af40f99f6600a4790814901de0204035872f0e3203e490b40cda0fe41e484083c30946033207ccfb3029206140c38e9b20da031442994c304a6401c81480df03e632941e483d120e64e7483c40cd80523c847d993651ebe03bc017907f027212d40a4804120f20334035872f0e0a076c173804e80a33ecc028908081cf420448d8514809337542608180808b35c47af40299f66060c3038fb3030600a40228e49019a065c83c402980523924022c19d1f6500a60cc904d20fe04fc07c81a31ebe3ecc0a18183009241cc2688113057a04b401480e71dda0dfc83c8107014e0fdc8388045009e1ce2083c02f209a41fc09f847f19da01146e0804f29e63a6c37a83f11cd5012607c8f5f005e0664826907f0346012442a870d020d012607c8f5f0102068c0cc904d1f66050c0c181eb03de4b340279029210605ac024907881f303e47d941a39f66060c9668eed1ebe35c40cec0d9039506667d98183265601c4872416ba0e233b4388404fa09a079c0278fea82630a6c0024113878603941bf90788197437428c405d827212dc8389083077600bc02080cb205204c42c185550ee61d9c3bf839d039215842b1858d084e401c089805c826301048419071096e04e4065902909b20eec098877f0f4e13c43aa93971f6504c60659029077600bc1ce81c90ac2158c2c28587084e401c9778113912a031474d40cb877600bc06581ed0dea151c97787430efe160c2c2839c809f41346ea81e103d607bc8039029210606e40148112808b01140278dc120e5044eab5937f03720a4c08982c881cb0ee41df907306ca41c2053c59126d102569c493cd096e0e72003c993000e029c4d289a70bf2177c8b989fd0cb2) (ReplayFast.packedGroup 6 0x308460d8c250106306201ad23111c630a200fc03d005a066c000805517124d5c421800d0886012c00f8035084e113c67f817111c6046461e404b9082026408c80358a4200d2016d35710860034016804b09c254d45e2404ba6ae00b400e804b007a018400684f91f5a48cc13580ed0bde1a84a46846d2b8e1bfc7db86d70db60d440b381bf063602d41284061801a4d5c27c8fad007a00b400e804b246617bc350948d0a4e4ad403686ff1f6e1b5c36d816506a2059c094836d043e0c6a016c02d001a4d5c27c803d0bde1a8400280ed04d648ccae3806d291a1b5c36d81e306da3edc20385db18de2b2a016d357007a0184000846d007a4d5c0308001246603b400f8843001a17bc35095c718021b5c36d852103c600d42278255005a47240a94061801a178a00fc84306420c5c04e801f09b602f4618401f801a338461e8055051e007c67b40438086001401e404b80d6066c0069357118613e4393804785c200dc7cf403d801a268c00e897b04d6143c051899b0d42571c4cb867f007a26640218047139a27944f1816906e61f2417b8977100e1ef41024047801a265c239869d0cfe00744bd832f1336011c043957e808f56644ea4043ab8e09ac287832f01da17bc350929909aa070c9a79501070a0804a668209041e4be4343815300c100f600e897b01da266c00685ef007a2f1c4fd83790ea602444fc403d8cfe1aac95d91a304b227943da8a130c120492016c0810e41008e1a090b4801b008c006897b003a268a011c00d0009007e19690b5017a02b4106819e801b571c0218023065e09ac07685ef0d420154344818902b60594006847d08f6007c01e85130366011c264802d0361010e135864705260a4414795c7014e008c28d81650ca6066c91985ef0d42010c36d8513012e00b4264804b014a0dbc20a8381010a4be409540a5ab8e48cc36d8291052609ac14780a5014e010c289802302ca17bc350851b012e132444c804b033603b425f8365079e4a6441d8a4f1f6e54d47dd8b81018d029e350861101ba06ba052c0232b8e146c22e9232803f0cbc13586a10c8a11f423a847b001a007c0528512810b48cc19786a10f6608ec4b18544804728bc919400d8056008c006407b814e3002031c3430c2253b202fc32f17124e8c031939702921c2200ec0c3003a148414d800100f6274428f89cf003a030c084829b000242c4042801d01860424858880122d6017c0908157290901ee00e80c30212017c28f80b1216220048b5807b003a030c084829b0002147c05890b110121be43a989fa8163030c14d8001132d01ee1f191f70342512202fc05f0536030c00080c9136601ec4cb90b110121be40588753135102c60618521003901ee061851f0039017e14d80c30002266c02f807b01860074a9a831505ae0a3434f829b0002197c28f800b132e19fc237848b02f501ee061829b01e9017e14d80c30002268400e80c30a420c5432f828d05ae0a6c0618001003a147c4cb90b110021d4415281b5054e1ffc3d184e10cfe002c03d805f08e602cc0d28bc680f7118448782e120b1017e26284ba803b0a6c0618001019619ec00e95f10ffe42ac03d82eb14f6058c32f857b02fe017a03dc07b25e5007606580e30536030c00080cb003a017c28e80f080bf0a6c0618001131e0a6c0618001019618144bb8603133626644cb89930162088c4c8401d8536030c000899b0196033400e84e1132d007614d80c30002032c06695350b02007402f8b9f0b1226ca02fc05f0a3a030a066c67b215e1ffc855940c80bf032c33d86cd104645ac14d80c3000204840ab89990f5a264a00ec29b018600040b180cb0cf61a8434586cd104a1ebc857869509b2007409080bd0cde11d40938cbb074a017a00ed2e50536030c00089ab0de2487400e40cb8536030c00089a681930a6c06180011335030e061895a818f54d454040c385360b840cd82d70642572a059c0b3018626bc0008a5a8187030c00089988187030c365895b065a0c84062c6f10011030e061808f1a05030e0028a01000a27e44fe80c500e102ce0598a91000227e2059c0c3016601c40848001018b14844fd89d10a3e0de44f440c393fa000454a40b381c628040008a98814f001c4e340678d0a096201dc6ad0d5e189c31485ab00ce0be2008c011007502861489447037a0b1c0fa823e813f178450640958002058a048d18b0f85021e2c7865b233631b417b8801051606d43cd95570599020eacf837281030944207843480ff0d9c4cd407d937a001c4fd401d803a2682028c33100a101ee07f89a680ef042c4d34075889e14ba039c475031101c6002895a80d700044bd40698a3a265a02ec68308e62ac440886af0b4e16a4a5e405b820244fc9fa405192160022027c9c9000e2862024c5211b51011618c862e808317bc286400f8a42003a01fc00101d500e632680688063082c1e5402f867a084a014c3250b8d00967b2816f1de500760038990801b012c006814d043a00f200bc937152500267d98009018637546e48e9b0192031406390791c9240a400b8b890841005e0d3821f0265002600e904d00b6012483f800909b63ecc0128e9b00523c840178eed01d24e5c001801702fa061c0358f5f20da1cbc0418253028100760178049001233b402d907f09b6007483c83c300523c8477680e90062)))) (q (q (ReplayFast.packedGroup 6 0x11c48d189d88147027c549847f005a2bd423888671022464c8d18a3f24aa146c544409f80c6002400989a0813b2f9423891a31779026e5f2802d0cc65574356405b805a016c4bd89f113b219944fd943b00590266284948507c6326a04bd0c5000a2682049c051009501e60c59248805747149d083b1075e00ac03c874f03aa07e2044c185017d021602892fc80eb01440044073822e28fa013c33f0c22009a034c0130189019e00b801522f901460288323064a0c64034897b13ae0074189952329a2019c031818d0add019e011806680d30144192831300d201cc23681150a5101ce147802312b501a6191832512f501461928040807744cc01d404180a2010202dc5dd013d01464cd803d934201a4039803d00c6014418c80090bba016c4f7881b0ede1be4042807513bd02164bb895b02d2184c05b83e51bfe358401c8757218a35145088233045a10542078da72a5e377428e891d0a824464701406980e600f42ee831900b62fac4e58007119e01a44ad407392b601cc01e831913de204440d91930df202143b78976810b148435186110a3e04ec4cb83dd0fae27443a989fc80e700f418c801d13de206c37c80670a4201d400840678336021a02fc19b1f5d00f64ad89b5007a01cc03389b91366148402f40739366256c0398085021226e2042c03d136a19640c9867680e701cc03389d280e726d44d489af12b6019c4dc803d0112265c033851f1371019e4da867b007a196430e89b280bf266402f897b13361964a11881123260c6407689d7135202240bb899700e626aa02fc29b0109011e8b586f7049d009e00a80b90dcd005e344808b0d12017c013805f002e066c7ed801700be066c36c94d1008d017e02f86870a4202444cc8993133e04dc4d1401780be1a1c26c80170a4202444cc899300ce267a00bc689002d02461a094d10001017e344899700261a2402f8325011b0054004408988e6468c3da87a501aa4d0c216866a810f00547ef4085810a0c8c01e40218042308c61d8c450cc22bc2021c325062e010a006c00d157101460068050809f0034027401b801a006a042c00d1215020e006810c807f003401f4081801a088203dc00d159901be0068bf480db00341ba406b801a4762031c00d0ddd01860068ba480bf00345ee4055801a2c22029c00d1601012e0068a508087003461f4041801a269201ec00d136d00e60068514806b00345874033801a2bca016c00d180500860068c56803f0034198401d801a145a00cca3502962a8a00ac00d0de500464dd800713b1003600685ef003e00444cd801503362e249d88033003227f44f489bd003a25ec270832f00be09fc4fd806308a625dc13e9036803300cc00a819b0022007c00685ef003225ec197899700be018c4bb852100410066008899b003e003400e89f3038e271a00ac019002a026c008899b003e0034ae3897b003a00d44cb4019802a026c008899b003e00342f786a1007a09ac9198997006a138400c89c5137a002c35589bb0c1e080c0209329291a17a200cc03d002a00444cd801f003227ec03e84530c1e00b200cc0111336003401e8055132e007c00a809b006a138433f8019246621c423991ed0f6a1e944ad84bb023e4a2201ac9fd138e300423985df08a6203a00ac0111336007c0068033002a01544bd801d180227cc4fe8273138d00560198015002200d44d14019803e055c008899b006a00344fe80190f6e1e2c4e383e10bde1a841358513180201ec00585df08a6183c1fc81b706e24d0201ac00d0022265c4cd801f0bde00744bd826b065e144c01a816502ae010c0e986ab007226ec24a860f0175010e290807c807300640e987b50182270201ac011134100ce0088033003a571c4bd40338022268a00ac011003e003400a8527006a265cae3897b003a27f44e389b50a9a287a00ac00d0022265c00f803d04d6144c00a89772b32008601c899a802b48cc36b85ef065e05d413580ed001a1a842ed95330a8a049c23c808d004200cc04980150a4900f6008801f12f600744ad852100f500e603d807f00fa13843be84730112276201ac7d501ee144a008c00d00ae007c0258871007a010c00880050bde0cbc970826b0a2648cc076800d0d4200d4ae381950dae1b6c0aa8203004201bc01c8126809700f400292330096258c01ac035000a48cc07685ef2b8e1b5c36d81be809700f402180350022007c002826b0a2648cc19780ed001a17bc35084912b8e1b5c36d852103c608bc3d9946112d2090a021c005291a48ca01ec01f000a0cbc0298010806b01b40024011800a01b400280112b8e003400bc00b149900460b2819b000a0cbc0068011149e3cec00b8f34802300340088526802f138418b8a5880230c9c0b2819b003e00142f7832f246600343508017002213841b6948d0db6080c99486fe80232eac057801102b22a12016c01f0bde0cbc13586a102aa03f4054932901b6341a00fc03d002600f4016819b0002571c01e802d033600040c78b89001a4d5c27c8843008601542d2801f006a30045f2804b062e30bc61d852d11c219743e1816f0155012e0258c2f246214846114035800200d45e38061062e311c61a8c430cfe11bc2c78df5010d018683e8061084e113c67f907480c31484653858f194500d601a8317009705640be8f5a806b000414d80350a42) (ReplayFast.packedGroup 5 0x63c98c90511d2601dc123802f0eae08b471f4017801e01c2008c20d0652448ca9186a508da00741a681692889003e236800d803200340018a530bee012c2ee8051099a293a006c015009600340078a3b00960144194808c801f291402580510041003600f8074800f025401b4003802e0044007852106820034189800325ee001a007c01b001e006200dc0270005004600882ff0682005c00e809300bd005e03381170007000c4bb8017011e0064028801b012228fa00dc5dd089e204a00bc003006a000c02a80330032238c029851f0095004603394d1000600144bb400780321484000851f00fa013c0088081000e2b1c5d5400da9a20234049808d007e516429084610036005c3089571001a01fc3f5401b8a421184046803f28b2000c99680170c2255c40c5800d26c601fc1764017800625da006c15d009a0072001c0150076008c123802d00020d040068003042e0b840b181d920a2400412b8e9301123e92001c017005a0d0437385bb0036091c01d802b001a057c03c815d02fa3f7c73d8fbd003a00e4129805900060a54a2c822d044e00c2016c03d007600b201ec01b011500ee01180190036091c00b8049000a09f400192f911760b840b18fa480470a3c19480090046024a016c0190bf6012c5278a3f0cb2113c13e802c80370514002851f051e006c2b7402d80a206b2014c3330279006600c8a4d0a3e00645268c010076000450d8001005a021440890ab281a169c014403b807600b402880630652002201dc019149a26840168c05064a14745f2802d048a073c611402997ca00b48b8851d13b10086014895a80330084544801912b6297c0168be5126e0c7c04d4019805a2f940108a8900762ab48a386650cc2006201dc021151200b45f2803d1502024c4678a6f012e2a8c2f08ac700e500860168021008a0d0400b8be50a420144048803b008e1abc40891930132055c032816117ca00b44bd89f10e7a2762023c0450682148401694d100b6025c081403b807a2792010cbe5008a14840168105007a010419280470f8214bc0148021185e0174483402980520564313803b0a0d026e01d819080bb025c62a404597ca00b402e8a1b19e600040318051119e002402285e10cc204741948c5880bb2f940168bd900a20172022c03d19b2321404b8d2a807b293404d802d0cc6027401e8d0b00a21ab440890ab21b2011201ec02d15ea026c1758663005200f204ec521005a014496f88112326027204dc02d00a2027c01686630136297c62285210d5a046c611409b813e026c0ab80a30682005c052828f0622172c00a86e6814b000401686630d5a20448c9852113f6)) (q (ReplayFast.packedGroup 2 0x94312806a800f066c002c00d000e004c00a8009000a000c28f80830016010c2708fda800b004c00a8009000a021c008806d0106189400bc31700c1001e003808f00de005c6298c41001a015c00c8b070a3a307a00bc06f063e01a2007c041000f003c0028015002e003c170800700063e940be8187030a) (q (ReplayFast.packedGroup 1 0x5f40c38013259203140c286f1031e0284041806d0a9619ec13781f90052051c03d4009800e0004002817d030e004c96480c50de2449c041806d0292) (ReplayFast.packedGroup 0 0x1e0064009808d00a200040018016800300240038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31993 : (runProg 6 (evenMask 217) (s31993,get4 s31993 0) p31993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h86 h91 h96 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31993 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R Z7587 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6710 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4222 u109 109),(R (R Z7765 u46 46) u64 64),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),(R (R Z5017 u15 15) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2140,Z5701,Z2140,Z2140⟩,⟨(R u57 Z3010 57),Z6965,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4546,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z5283,Z1479,Z1479⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5821 u109 109) u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3352,(R Z7191 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z737,(R (R Z4791 u78 78) u109 109),Z737,Z737⟩,⟨Z1739,Z5403,Z1739,Z1739⟩,⟨Z2666,(R Z6302 u16 16),Z2666,Z2666⟩,⟨Z3644,(R Z7411 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7646,(R u65 Z28 65)⟩,⟨(R u86 Z1107 86),(R Z4903 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨(R Z2884 u64 64),(R Z6783 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4303 u124 124),(R (R Z7839 u46 46) u64 64),(R Z251 u22 22)⟩,⟨Z1302,(R Z5042 u15 15),Z1302,Z1302⟩,⟨Z2179,(R (R Z5725 u109 109) u112 112),Z2179,Z2179⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7015 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4611 u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1512 32),(R (R Z5318 u27 27) u91 91),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 Z2447 111),(R (R Z5850 u112 112) u124 124),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3415,(R Z7256 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1799,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1799,Z1799⟩,⟨(R Z2716 u124 124),(R Z6386 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3715,(R (R Z7440 u16 16) u46 46),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4042 u78 78),(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1126 86),(R (R (R Z4956 u15 15) u27 27) u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u111 Z2021 111),(R (R Z5559 u109 109) u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2934 121),Z6839,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z333,(R (R Z4364 u27 27) u91 91),Z333,Z333⟩,⟨Z1331,(R (R Z5213 u27 27) u91 91),Z1331,Z1331⟩,⟨(R u111 Z2221 111),(R Z5750 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3205,(R Z7076 u16 16),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z574 68),(R Z4683 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1595,Z5339,Z1595,Z1595⟩,⟨Z2576,Z6010,Z2576,Z2576⟩,⟨Z3495,(R (R Z7306 u16 16) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u86 Z901 86),(R Z4843 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1834 4),(R (R Z5462 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6494,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3759,(R Z7463 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4098 u15 15),(R Z7726 u64 64),(R u68 Z161 68)⟩,⟨Z1160,(R (R Z4976 u15 15) u124 124),Z1160,Z1160⟩,⟨(R (R Z2077 u112 112) u120 120),Z5654,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2951 57),(R Z6900 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4470,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5231 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2248,(R (R Z5793 u109 109) u124 124),Z2248,Z2248⟩,⟨(R u111 Z3254 111),Z7126,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4740 u15 15) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),Z5381,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6100 u64 64),Z2613,Z2613⟩,⟨Z3594,Z7364,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z978 4),(R Z4859 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R (R (R (R Z5481 u27 27) u91 91) u109 109) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3801,(R (R Z7488 u16 16) u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R Z7601 u46 46),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4888 u78 78) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1961,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1961,Z1961⟩,⟨(R u117 Z2843 117),(R Z6727 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4242 u124 124),(R Z7787 u46 46),(R u65 Z206 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5025 u15 15) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2161 u46 46),(R Z5706 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3037 121),Z6976,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z453,(R Z4562 u112 112),Z453,Z453⟩,⟨Z1495,(R Z5290 u109 109),Z1495,Z1495⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5833 u109 109) u120 120),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3359,(R (R Z7198 u16 16) u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4795 u78 78) u120 120),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1755,(R Z5409 u124 124),Z1755,Z1755⟩,⟨Z2671,(R Z6318 u16 16),Z2671,Z2671⟩,⟨Z3671,(R Z7425 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7651 u64 64),(R u65 Z32 65)⟩,⟨(R u86 Z1114 86),(R (R Z4929 u15 15) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1984,Z5542,Z1984,Z1984⟩,⟨(R u57 Z2918 57),(R Z6791 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4322 u27 27) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1314,(R Z5050 u15 15),Z1314,Z1314⟩,⟨Z2183,(R Z5730 u109 109),Z2183,Z2183⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7026 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z532,(R (R Z4633 u109 109) u120 120),Z532,Z532⟩,⟨(R u86 Z1531 86),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),Z5856,(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,⟨Z3422,(R Z7279 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R Z4815 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R (R Z5444 u27 27) u91 91),Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z6402,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3726,(R Z7445 u16 16),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4060 u15 15),Z7692,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R (R (R Z4960 u15 15) u27 27) u91 91),Z1130,Z1130⟩,⟨Z2032,(R Z5564 u109 109),Z2032,Z2032⟩,⟨(R u121 Z2939 121),(R Z6847 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4384,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,(R (R (R Z5218 u27 27) u91 91) u120 120),Z1337,Z1337⟩,⟨Z2225,(R (R Z5765 u109 109) u124 124),Z2225,Z2225⟩,⟨Z3209,(R (R Z7081 u16 16) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z583 68),Z4702,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5356 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2598,Z6034,Z2598,Z2598⟩,⟨Z3505,(R Z7339 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R Z938 u27 27),(R Z4847 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),(R (R (R Z5466 u27 27) u91 91) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z6530 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3763,(R (R Z7470 u16 16) u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4114 u15 15),Z7736,(R u68 Z165 68)⟩,⟨Z1164,(R Z4993 u15 15),Z1164,Z1164⟩,⟨(R (R Z2081 u112 112) u120 120),Z5661,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),(R Z6916 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5247,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2255,(R Z5801 u112 112),Z2255,Z2255⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7132,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4744 u15 15) u78 78) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),(R Z5387 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6130,Z2639,Z2639⟩,⟨Z3614,(R Z7384 u46 46),Z3614,Z3614⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4868 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z6669 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3826,(R Z7511 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7632 u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R Z4893 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,(R Z5525 u112 112),Z1966,Z1966⟩,⟨(R u117 Z2847 117),Z6737,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4266,(R Z7796 u64 64),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R Z5030 u15 15) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2169,Z5716,Z2169,Z2169⟩,⟨(R Z3073 u64 64),(R Z6988 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z464,(R Z4578 u124 124),Z464,Z464⟩,⟨Z1499,(R Z5297 u112 112),Z1499,Z1499⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z5837 u109 109),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3380,(R Z7226 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u111 Z750 111),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1763,(R Z5416 u124 124),Z1763,Z1763⟩,⟨Z2679,(R (R Z6334 u16 16) u46 46),Z2679,Z2679⟩,⟨Z3683,(R Z7432 u16 16),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3982 u78 78),Z7662,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1118 86),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u111 Z2005 111),(R Z5548 u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2926 57),Z6820,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z304,(R (R (R Z4338 u27 27) u91 91) u109 109),Z304,Z304⟩,⟨Z1319,(R (R Z5055 u15 15) u124 124),Z1319,Z1319⟩,⟨Z2187,(R Z5737 u112 112),Z2187,Z2187⟩,⟨(R Z3183 u46 46),(R Z7038 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4638 u109 109) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5329,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5864 u120 120),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3428,(R Z7295 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4819 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z6442,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3733,(R Z7451 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4068 u15 15),(R Z7704 u64 64),(R u4 Z146 4)⟩,⟨Z1135,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1135,Z1135⟩,⟨Z2042,(R Z5570 u112 112),Z2042,Z2042⟩,⟨(R u121 Z2943 121),(R Z6865 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4400,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,Z5223,Z1394,Z1394⟩,⟨(R u111 Z2233 111),Z5774,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7109,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4722 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1608 32),(R Z5366 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2602,Z6054,Z2602,Z2602⟩,⟨Z3564,Z7345,Z3564,Z3564⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4851 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z5471 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),Z6562,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3778,(R (R Z7475 u16 16) u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4120 u15 15),(R Z7747 u64 64),(R u68 Z169 68)⟩,⟨Z1177,(R Z5000 u15 15),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z5676 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),(R Z6934 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4520,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5265 u124 124),Z1461,Z1461⟩,⟨Z2266,(R Z5812 u120 120),Z2266,Z2266⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7141 u46 46),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z660,(R (R (R Z4748 u15 15) u78 78) u124 124),Z660,Z660⟩,⟨Z1712,(R (R Z5393 u109 109) u120 120),Z1712,Z1712⟩,⟨Z2648,(R Z6174 u16 16),Z2648,Z2648⟩,⟨Z3620,(R Z7397 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4872 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u120 120),Z1924,Z1924⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6673 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3830,(R Z7560 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R Z7642 u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R (R Z4899 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,Z5532,Z1970,Z1970⟩,⟨Z2878,Z6768,Z2878,Z2878⟩⟩,⟨⟨Z225,Z4290,(R (R Z7829 u46 46) u64 64),Z225⟩,⟨(R Z1282 u91 91),(R (R Z5035 u15 15) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2175,Z5720,Z2175,Z2175⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6997 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4594 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1504 32),(R (R Z5313 u27 27) u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z5842 u112 112),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3386,(R Z7244 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1787,(R (R Z5422 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2690,Z6358,Z2690,Z2690⟩,⟨Z3707,(R Z7436 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3994 u78 78),(R Z7674 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1122 86),(R Z4950 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u111 Z2012 111),Z5553,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2930 121),Z6830,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z328,(R (R Z4350 u27 27) u91 91),Z328,Z328⟩,⟨Z1326,(R Z5201 u112 112),Z1326,Z1326⟩,⟨(R Z2210 u47 47),(R Z5744 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3199,(R Z7068 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4663 u112 112) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1562 32),(R Z5333 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5869 u120 120) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R Z7301 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z888,(R Z4825 u78 78),Z888,Z888⟩,⟨(R u4 Z1827 4),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z6469,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3739,(R (R Z7457 u16 16) u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4088 u15 15),Z7718,(R u4 Z156 4)⟩,⟨Z1151,(R Z4970 u15 15),Z1151,Z1151⟩,⟨Z2052,(R Z5583 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2947 57),(R Z6883 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4412 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1409,(R Z5227 u109 109),Z1409,Z1409⟩,⟨Z2242,(R Z5785 u120 120),Z2242,Z2242⟩,⟨Z3244,Z7118,Z3244,Z3244⟩⟩,⟨⟨Z609,(R (R Z4735 u15 15) u78 78),Z609,Z609⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5373,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2608,Z6078,Z2608,Z2608⟩,⟨Z3586,Z7356,Z3586,Z3586⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4855 u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z6594,Z2753,Z2753⟩,⟨Z3787,(R Z7481 u16 16),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4206,(R Z7758 u64 64),(R u68 Z173 68)⟩,⟨Z1181,(R (R Z5009 u15 15) u124 124),Z1181,Z1181⟩,⟨(R u121 Z2119 121),(R Z5687 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2999,(R (R Z6942 u16 16) u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z424 65),(R Z4538 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1472,(R Z5277 u109 109),Z1472,Z1472⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z5817 u109 109) u112 112),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3337,(R Z7162 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z732,(R Z4773 u78 78),Z732,Z732⟩,⟨Z1734,(R Z5397 u112 112),Z1734,Z1734⟩,⟨Z2660,(R Z6278 u46 46),Z2660,Z2660⟩,⟨Z3637,(R Z7403 u16 16),Z3637,Z3637⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4877 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z5496 u27 27) u91 91) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),(R Z6686 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3839,(R Z7574 u46 46),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3860,Z7588,(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1955,(R (R (R Z5504 u27 27) u91 91) u120 120),Z1955,Z1955⟩,⟨(R u53 Z2820 53),(R Z6712 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4230,(R Z7768 u64 64),(R u1 Z186 1)⟩,⟨(R Z1205 u22 22),(R (R Z5018 u15 15) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2151,(R Z5703 u120 120),Z2151,Z2151⟩,⟨(R u57 Z3011 57),(R Z6967 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,Z4548,Z436,Z436⟩,⟨Z1481,(R (R Z5285 u109 109) u112 112),Z1481,Z1481⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5822 u109 109) u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3353,(R Z7195 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4792 u78 78) u112 112),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1743,(R Z5404 u120 120),Z1743,Z1743⟩,⟨Z2667,(R Z6306 u16 16),Z2667,Z2667⟩,⟨Z3645,(R (R Z7422 u16 16) u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7647,(R u65 Z29 65)⟩,⟨(R u86 Z1108 86),(R Z4921 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1975,(R Z5538 u120 120),Z1975,Z1975⟩,⟨(R Z2885 u64 64),(R Z6787 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z254 u22 22),Z4310,(R Z7842 u64 64),(R Z254 u22 22)⟩,⟨Z1305,(R (R Z5043 u15 15) u120 120),Z1305,Z1305⟩,⟨Z2180,(R Z5726 u109 109),Z2180,Z2180⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7018 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4616,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1513 32),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),(R Z5852 u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨Z3417,(R Z7261 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z811,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z811,Z811⟩,⟨Z1803,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1803,Z1803⟩,⟨(R (R Z2717 u120 120) u124 124),Z6394,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3716,(R Z7442 u16 16),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4046 u78 78),(R Z7687 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1127 86),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u111 Z2023 111),(R Z5560 u109 109),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2936 121),Z6842,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z334,(R (R Z4366 u27 27) u91 91),Z334,Z334⟩,⟨Z1334,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1334,Z1334⟩,⟨(R u111 Z2222 111),(R Z5753 u109 109),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3206,(R Z7077 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z577 68),Z4686,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1599,Z5352,Z1599,Z1599⟩,⟨Z2581,(R Z6014 u46 46),Z2581,Z2581⟩,⟨Z3498,Z7333,Z3498,Z3498⟩⟩,⟨⟨(R u86 Z908 86),(R Z4844 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1836 4),(R (R Z5463 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6502,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3760,(R (R Z7467 u16 16) u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4106 u15 15) u120 120),(R (R Z7729 u46 46) u64 64),(R u68 Z162 68)⟩,⟨Z1161,(R Z4977 u15 15),Z1161,Z1161⟩,⟨(R Z2078 u112 112),(R Z5656 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2952 57),(R Z6902 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4486 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5232 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2249,(R Z5796 u112 112),Z2249,Z2249⟩,⟨(R u111 Z3256 111),(R Z7127 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4741 u15 15) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1666 1),(R Z5382 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z6110 u16 16),Z2623,Z2623⟩,⟨Z3595,(R Z7366 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z980 4),(R Z4862 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6657 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3803,Z7495,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R Z7604 u64 64),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4889 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1963,(R (R Z5508 u27 27) u91 91),Z1963,Z1963⟩,⟨(R u117 Z2844 117),(R Z6730 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4246,Z7789,(R u65 Z207 65)⟩,⟨Z1235,(R (R Z5026 u15 15) u124 124),Z1235,Z1235⟩,⟨Z2163,Z5707,Z2163,Z2163⟩,⟨(R u121 Z3039 121),(R Z6978 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨Z1496,(R Z5291 u109 109),Z1496,Z1496⟩,⟨(R Z2320 u46 46),(R (R Z5834 u109 109) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,(R Z7200 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4796 u78 78) u124 124),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1760,(R (R Z5412 u120 120) u124 124),Z1760,Z1760⟩,⟨Z2673,(R Z6322 u16 16),Z2673,Z2673⟩,⟨Z3675,(R Z7428 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,Z7655,(R u65 Z33 65)⟩,⟨(R u86 Z1115 86),(R (R Z4933 u15 15) u120 120),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1998 u47 47),(R Z5543 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2920 57),(R (R Z6792 u16 16) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R (R Z4326 u27 27) u91 91),Z281,Z281⟩,⟨Z1315,(R (R Z5052 u15 15) u120 120),Z1315,Z1315⟩,⟨Z2184,(R Z5732 u112 112),Z2184,Z2184⟩,⟨(R Z3180 u64 64),(R Z7030 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4634 u109 109) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1533,(R (R Z5325 u27 27) u91 91),Z1533,Z1533⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5859 u120 120),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3424,(R Z7282 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R Z4816 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5445 u27 27) u91 91),Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6422,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3727,(R Z7447 u16 16),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4062 u15 15) u27 27) u91 91),(R Z7693 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1131,(R (R (R Z4961 u15 15) u27 27) u91 91),Z1131,Z1131⟩,⟨Z2033,(R Z5565 u109 109),Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z6850,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4388,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1338,Z1338⟩,⟨(R u111 Z2226 111),(R Z5767 u109 109),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3211,Z7087,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R Z4714 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1603 u96 96),(R Z5359 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2599,Z6038,Z2599,Z2599⟩,⟨Z3540,(R Z7342 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z941 u27 27),(R Z4848 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R (R Z5467 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z6546,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3764,(R Z7472 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4116 u15 15),(R Z7737 u46 46),(R u68 Z166 68)⟩,⟨Z1165,(R (R Z4994 u15 15) u109 109),Z1165,Z1165⟩,⟨(R (R Z2082 u112 112) u120 120),Z5662,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2956 57),(R Z6917 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5251 u112 112),Z1447,Z1447⟩,⟨Z2256,Z5802,Z2256,Z2256⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7133 u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4745 u15 15) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1700 65),Z5388,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6154 u46 46),Z2645,Z2645⟩,⟨Z3615,(R Z7387 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4869 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6670 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3827,(R Z7530 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7633,(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1967,(R Z5528 u120 120),Z1967,Z1967⟩,⟨(R u117 Z2848 117),Z6740,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4270,(R Z7807 u64 64),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R Z5717 u109 109),Z2171,Z2171⟩,⟨(R Z3074 u64 64),(R Z6991 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z476,(R Z4579 u124 124),Z476,Z476⟩,⟨Z1500,(R Z5303 u120 120),Z1500,Z1500⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z5838 u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3382,Z7228,Z3382,Z3382⟩⟩,⟨⟨(R u111 Z751 111),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1764,(R (R Z5419 u27 27) u91 91),Z1764,Z1764⟩,⟨Z2680,(R Z6342 u16 16),Z2680,Z2680⟩,⟨Z3684,(R (R Z7433 u16 16) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3984 u78 78),(R Z7666 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z4945 u15 15) u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u111 Z2008 111),Z5550,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2927 57),(R Z6825 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4340 u27 27) u91 91) u109 109),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1320,(R Z5056 u15 15),Z1320,Z1320⟩,⟨Z2188,Z5738,Z2188,Z2188⟩,⟨Z3196,(R Z7052 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z546,(R Z4644 u109 109),Z546,Z546⟩,⟨Z1553,Z5330,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5865 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7296 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z859,(R (R Z4822 u78 78) u120 120),Z859,Z859⟩,⟨Z1818,(R (R Z5453 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u53 Z2731 53),Z6454,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3735,(R (R Z7452 u16 16) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4078 u15 15),(R Z7708 u46 46),(R u4 Z147 4)⟩,⟨Z1137,(R (R (R Z4965 u15 15) u27 27) u91 91),Z1137,Z1137⟩,⟨Z2044,(R Z5571 u112 112),Z2044,Z2044⟩,⟨(R u121 Z2944 121),(R Z6870 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4406 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1405 32),Z5224,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2234 111),(R Z5776 u124 124),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7112,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4726 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1611 32),(R Z5369 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2605,Z6066,Z2605,Z2605⟩,⟨Z3566,(R Z7349 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z966,(R (R Z4852 u78 78) u112 112),Z966,Z966⟩,⟨(R u68 Z1859 68),(R (R Z5472 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R Z6566 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3780,(R Z7477 u16 16),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4194 u27 27) u91 91),(R Z7753 u64 64),(R u68 Z170 68)⟩,⟨Z1178,(R Z5001 u15 15),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z5678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2980 121),(R Z6935 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4522 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,Z5266,Z1469,Z1469⟩,⟨Z2267,(R Z5813 u120 120),Z2267,Z2267⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7144 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z669,(R (R Z4749 u15 15) u78 78),Z669,Z669⟩,⟨Z1720,(R (R Z5394 u109 109) u124 124),Z1720,Z1720⟩,⟨Z2649,(R Z6218 u46 46),Z2649,Z2649⟩,⟨Z3632,(R Z7399 u16 16),Z3632,Z3632⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1925,(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),Z1925,Z1925⟩,⟨Z2806,(R Z6674 u46 46),Z2806,Z2806⟩,⟨Z3833,(R Z7566 u64 64),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,Z7643,(R u65 Z25 65)⟩,⟨(R u86 Z1103 86),(R (R Z4900 u78 78) u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1971,Z5533,Z1971,Z1971⟩,⟨(R Z2880 u64 64),Z6773,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z228,Z4291,(R Z7832 u64 64),Z228⟩,⟨Z1288,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1288,Z1288⟩,⟨Z2176,(R Z5721 u120 120),Z2176,Z2176⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7000 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4598,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1506,(R (R Z5315 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u111 Z2444 111),(R (R Z5844 u112 112) u124 124),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3390,(R Z7247 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1788,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1788,Z1788⟩,⟨(R (R Z2713 u120 120) u124 124),Z6362,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3708,(R Z7437 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4008 u78 78),(R Z7677 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1123 86),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u111 Z2014 111),(R Z5555 u120 120),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2931 121),Z6833,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z329,(R (R (R Z4354 u27 27) u91 91) u120 120),Z329,Z329⟩,⟨Z1328,(R (R Z5208 u27 27) u91 91),Z1328,Z1328⟩,⟨(R Z2212 u47 47),(R (R Z5747 u120 120) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3200,(R Z7070 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z560 4),Z4674,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,(R Z5336 u120 120),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5872 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7302 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R Z890 u22 22),(R Z4838 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1828 4),(R (R (R Z5457 u27 27) u91 91) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R Z6478 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3741,(R Z7459 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4090 u15 15) u109 109),(R Z7719 u46 46),(R u4 Z157 4)⟩,⟨Z1156,(R (R Z4971 u15 15) u109 109),Z1156,Z1156⟩,⟨Z2053,(R Z5584 u124 124),Z2053,Z2053⟩,⟨(R u57 Z2948 57),(R Z6886 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4414,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1412 32),(R Z5228 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2243,(R Z5786 u124 124),Z2243,Z2243⟩,⟨(R u111 Z3245 111),Z7119,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5374 u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2609,(R Z6086 u46 46),Z2609,Z2609⟩,⟨Z3589,Z7357,Z3589,Z3589⟩⟩,⟨⟨Z970,(R (R Z4856 u78 78) u124 124),Z970,Z970⟩,⟨(R u68 Z1864 68),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),(R Z6626 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3789,(R (R Z7482 u16 16) u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4210,(R Z7759 u46 46),(R u68 Z174 68)⟩,⟨Z1182,(R Z5010 u15 15),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5689 u112 112) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),(R (R Z6945 u16 16) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4540 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,(R Z5278 u112 112),Z1473,Z1473⟩,⟨(R Z2290 u112 112),(R (R Z5818 u109 109) u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3339,(R (R Z7169 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z734,(R (R (R Z4784 u27 27) u78 78) u91 91),Z734,Z734⟩,⟨Z1735,(R (R Z5399 u112 112) u120 120),Z1735,Z1735⟩,⟨Z2661,Z6286,Z2661,Z2661⟩,⟨Z3639,(R Z7405 u16 16),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),(R (R Z5497 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),(R Z6694 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3841,Z7576,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R Z7593 u46 46),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1023,Z1023⟩,⟨Z1957,(R (R (R Z5505 u27 27) u91 91) u120 120),Z1957,Z1957⟩,⟨(R u53 Z2821 53),(R Z6716 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z193 1),Z4234,(R Z7783 u46 46),(R u1 Z193 1)⟩,⟨(R u86 Z1209 86),(R (R Z5021 u15 15) u109 109),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2157 u46 46),(R Z5704 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3013 57),(R Z6970 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,Z4552,Z440,Z440⟩,⟨Z1485,(R (R Z5288 u109 109) u120 120),Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5823 u109 109),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3355,(R Z7196 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u111 Z740 111),(R Z4793 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1744,(R Z5405 u124 124),Z1744,Z1744⟩,⟨Z2668,(R Z6310 u16 16),Z2668,Z2668⟩,⟨Z3647,(R Z7423 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7648 u46 46),(R u65 Z30 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1976,(R Z5539 u124 124),Z1976,Z1976⟩,⟨(R u57 Z2914 57),(R Z6788 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4314 u27 27) u91 91),(R Z7844 u46 46),(R u86 Z264 86)⟩,⟨Z1310,(R (R Z5044 u15 15) u124 124),Z1310,Z1310⟩,⟨Z2181,(R Z5727 u109 109),Z2181,Z2181⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4622 u109 109) u112 112),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1516 32),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),(R Z5854 u124 124),(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,⟨Z3418,(R Z7264 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R (R Z5429 u27 27) u91 91),Z1805,Z1805⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6398 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3719,(R (R Z7443 u16 16) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4056 u15 15),Z7688,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1128 86),(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2026,(R (R Z5562 u109 109) u120 120),Z2026,Z2026⟩,⟨(R u121 Z2937 121),Z6843,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4367 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,(R (R (R Z5215 u27 27) u91 91) u112 112),Z1335,Z1335⟩,⟨Z2223,(R Z5757 u120 120),Z2223,Z2223⟩,⟨Z3207,(R (R Z7078 u16 16) u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z580 68),(R Z4694 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5354,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2582,(R Z6028 u64 64),Z2582,Z2582⟩,⟨Z3501,Z7334,Z3501,Z3501⟩⟩,⟨⟨Z914,(R (R Z4845 u78 78) u120 120),Z914,Z914⟩,⟨(R u4 Z1837 4),(R (R Z5464 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R Z6518 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3761,(R Z7468 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4108 u15 15) u120 120),(R Z7732 u64 64),(R u68 Z163 68)⟩,⟨Z1162,(R Z4978 u15 15),Z1162,Z1162⟩,⟨(R Z2079 u120 120),Z5657,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2953 57),Z6904,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z384,Z4490,Z384,Z384⟩,⟨(R (R Z1444 u91 91) u124 124),Z5233,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2253,(R (R Z5798 u112 112) u120 120),Z2253,Z2253⟩,⟨(R u111 Z3257 111),Z7128,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4742 u15 15) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5383 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6114,Z2634,Z2634⟩,⟨Z3596,(R Z7369 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4864 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),(R Z6658 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3806,Z7502,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R Z7622 u64 64),(R u1 Z17 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4890 u78 78) u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1964,Z5521,Z1964,Z1964⟩,⟨(R u117 Z2845 117),(R Z6733 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4254 u27 27) u91 91),(R Z7790 u64 64),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R Z5027 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z5708,Z2164,Z2164⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6981 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z461,Z4570,Z461,Z461⟩,⟨Z1497,(R (R Z5294 u112 112) u120 120),Z1497,Z1497⟩,⟨(R Z2321 u47 47),(R (R Z5835 u109 109) u124 124),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3375,(R (R Z7201 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u111 Z747 111),(R Z4797 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1761,(R Z5414 u120 120),Z1761,Z1761⟩,⟨Z2675,(R Z6326 u16 16),Z2675,Z2675⟩,⟨Z3680,(R Z7429 u16 16),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3963 u124 124),(R Z7656 u46 46),(R u65 Z34 65)⟩,⟨(R u86 Z1116 86),(R (R Z4934 u15 15) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2000,(R Z5544 u112 112),Z2000,Z2000⟩,⟨(R u57 Z2921 57),Z6809,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4330 u27 27) u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1316,(R (R Z5053 u15 15) u120 120),Z1316,Z1316⟩,⟨Z2185,(R (R Z5734 u112 112) u120 120),Z2185,Z2185⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7033 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4635 u109 109) u120 120),Z541,Z541⟩,⟨(R u86 Z1535 86),(R (R Z5326 u27 27) u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z5860 u124 124),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3425,(R (R Z7289 u46 46) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R Z4817 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6425,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3729,(R Z7448 u16 16),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4064 u15 15) u27 27) u91 91),(R Z7696 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),Z1132,Z1132⟩,⟨Z2036,(R Z5566 u112 112),Z2036,Z2036⟩,⟨(R u121 Z2941 121),(R Z6852 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4396 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,(R (R Z5220 u27 27) u91 91),Z1339,Z1339⟩,⟨Z2230,(R (R Z5770 u112 112) u120 120),Z2230,Z2230⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7091 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4716 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5360 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2600,(R Z6042 u16 16),Z2600,Z2600⟩,⟨Z3550,Z7343,Z3550,Z3550⟩⟩,⟨⟨(R Z942 u27 27),(R Z4849 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),(R (R (R Z5469 u27 27) u91 91) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6549,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3775,(R (R Z7473 u16 16) u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4118 u15 15),(R Z7740 u64 64),(R u68 Z167 68)⟩,⟨Z1169,(R (R Z4995 u15 15) u112 112),Z1169,Z1169⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u121 Z2977 121),(R Z6928 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4514,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1450,(R Z5261 u112 112),Z1450,Z1450⟩,⟨Z2258,(R Z5808 u124 124),Z2258,Z2258⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7136 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z657,(R (R Z4746 u15 15) u78 78),Z657,Z657⟩,⟨(R u65 Z1703 65),Z5389,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6162,Z2646,Z2646⟩,⟨Z3616,(R Z7391 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u4 Z989 4),(R Z4870 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R (R (R Z5488 u27 27) u91 91) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z6671 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3828,Z7533,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7637,(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,Z5530,Z1968,Z1968⟩,⟨(R Z2857 u120 120),Z6755,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4272,(R Z7817 u64 64),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,(R Z5718 u112 112),Z2173,Z2173⟩,⟨(R Z3075 u64 64),Z6992,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z482,(R Z4589 u109 109),Z482,Z482⟩,⟨(R u32 Z1501 32),(R Z5309 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z5839 u112 112) u120 120),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3384,(R Z7237 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z752,(R (R (R Z4803 u27 27) u78 78) u91 91),Z752,Z752⟩,⟨Z1765,(R (R Z5420 u27 27) u91 91),Z1765,Z1765⟩,⟨Z2681,(R (R Z6346 u16 16) u64 64),Z2681,Z2681⟩,⟨Z3686,(R Z7434 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7672 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1120 86),(R (R Z4948 u15 15) u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2010,(R Z5551 u109 109),Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R Z6828 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z307 u15 15),(R (R (R Z4342 u27 27) u91 91) u112 112),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1322,(R (R Z5193 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2189,(R Z5739 u120 120),Z2189,Z2189⟩,⟨Z3197,(R Z7053 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z548 4),(R Z4650 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1555 32),Z5331,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5866 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3443,(R Z7297 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z864,(R (R Z4823 u78 78) u124 124),Z864,Z864⟩,⟨(R u4 Z1822 4),(R (R Z5454 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z6456,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3737,(R Z7455 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4082 u15 15),(R Z7714 u46 46),(R u4 Z153 4)⟩,⟨Z1143,(R Z4967 u15 15),Z1143,Z1143⟩,⟨Z2047,(R Z5573 u120 120),Z2047,Z2047⟩,⟨(R u121 Z2945 121),(R Z6873 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4408 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1406 32),Z5225,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2235,(R Z5780 u124 124),Z2235,Z2235⟩,⟨(R Z3237 u47 47),(R Z7114 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z595,Z4732,Z595,Z595⟩,⟨(R u32 Z1617 32),(R Z5370 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2606,Z6074,Z2606,Z2606⟩,⟨Z3570,(R Z7352 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R Z967 u91 91),(R Z4853 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z6568 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3782,(R (R Z7478 u16 16) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4196 u27 27) u91 91),Z7754,(R u68 Z171 68)⟩,⟨Z1179,(R (R Z5005 u15 15) u112 112),Z1179,Z1179⟩,⟨(R u121 Z2112 121),(R (R Z5680 u109 109) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2981 121),(R Z6936 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4526 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1470,(R Z5274 u124 124),Z1470,Z1470⟩,⟨Z2270,(R Z5814 u124 124),Z2270,Z2270⟩,⟨Z3319,(R Z7154 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4750 u15 15) u78 78),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1726,(R Z5395 u109 109),Z1726,Z1726⟩,⟨Z2658,(R Z6234 u16 16),Z2658,Z2658⟩,⟨Z3633,(R Z7400 u16 16),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4874 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R (R (R Z5492 u27 27) u91 91) u112 112),Z1931,Z1931⟩,⟨(R u53 Z2807 53),Z6683,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3835,Z7567,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z7644,(R u65 Z26 65)⟩,⟨(R u86 Z1104 86),(R (R Z4901 u78 78) u124 124),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1972,(R Z5534 u109 109),Z1972,Z1972⟩,⟨(R Z2881 u64 64),(R Z6781 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4298 u120 120),(R Z7833 u46 46),(R Z249 u22 22)⟩,⟨Z1299,(R (R (R Z5039 u15 15) u112 112) u124 124),Z1299,Z1299⟩,⟨Z2177,(R Z5722 u124 124),Z2177,Z2177⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7005 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4606 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1507,(R (R Z5316 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u111 Z2445 111),(R (R Z5848 u112 112) u120 120),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3412,Z7248,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4807 u27 27) u78 78) u91 91),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1789,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1789,Z1789⟩,⟨(R (R Z2714 u120 120) u124 124),Z6377,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3710,(R Z7438 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4034 u78 78) u120 120),(R Z7678 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1124 86),(R (R (R Z4954 u15 15) u27 27) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u111 Z2018 111),(R Z5556 u124 124),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2932 121),(R Z6835 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R (R (R Z4358 u27 27) u91 91) u124 124),Z330,Z330⟩,⟨Z1329,(R (R Z5210 u27 27) u91 91),Z1329,Z1329⟩,⟨(R u111 Z2216 111),(R Z5748 u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3203,(R Z7071 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z561 4),(R Z4678 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1593,(R Z5337 u124 124),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5954,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R (R Z7303 u16 16) u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4841 u78 78) u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1831 4),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z6486,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R (R Z7460 u16 16) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4092 u15 15) u109 109),(R Z7722 u64 64),(R u4 Z158 4)⟩,⟨Z1157,(R (R Z4972 u15 15) u112 112),Z1157,Z1157⟩,⟨Z2057,(R Z5585 u124 124),Z2057,Z2057⟩,⟨(R u57 Z2949 57),Z6895,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4416,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1418 u27 27),Z5229,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2245,(R (R Z5789 u109 109) u112 112),Z2245,Z2245⟩,⟨Z3246,Z7122,Z3246,Z3246⟩⟩,⟨⟨Z637,(R (R Z4737 u15 15) u78 78),Z637,Z637⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5376,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2610,Z6094,Z2610,Z2610⟩,⟨Z3591,(R Z7358 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R (R Z5479 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z6628 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3791,(R (R Z7484 u16 16) u46 46),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z175,Z4212,Z7761,Z175⟩,⟨(R u32 Z1191 32),(R Z5012 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2125 121),(R Z5691 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),Z6953,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4542 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1474,Z5280,Z1474,Z1474⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5819 u109 109) u112 112) u120 120),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3341,(R Z7172 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u111 Z735 111),(R Z4785 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1736,(R Z5401 u112 112),Z1736,Z1736⟩,⟨Z2663,(R Z6294 u16 16),Z2663,Z2663⟩,⟨Z3641,(R Z7409 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),(R (R (R Z5499 u27 27) u91 91) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3854,(R Z7577 u64 64),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R Z7596 u64 64),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),(R (R Z4887 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1959,Z1959⟩,⟨(R u53 Z2822 53),Z6722,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4238 u120 120),(R Z7786 u64 64),(R u65 Z202 65)⟩,⟨(R u86 Z1211 86),(R (R Z5022 u15 15) u112 112),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2159 u46 46),(R Z5705 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3036 121),Z6972,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z447,Z4554,Z447,Z447⟩,⟨Z1487,(R (R Z5289 u109 109) u124 124),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z5832 u109 109) u120 120) u124 124),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3357,(R Z7197 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u111 Z741 111),(R Z4794 u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1749,(R Z5408 u120 120),Z1749,Z1749⟩,⟨Z2670,(R Z6314 u16 16),Z2670,Z2670⟩,⟨Z3651,(R Z7424 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,Z7650,(R u65 Z31 65)⟩,⟨(R u86 Z1113 86),(R Z4923 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨(R u57 Z2917 57),(R (R Z6789 u16 16) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4316 u27 27) u91 91),(R (R Z7851 u46 46) u64 64),(R u86 Z270 86)⟩,⟨Z1311,(R (R Z5048 u15 15) u124 124),Z1311,Z1311⟩,⟨Z2182,(R (R Z5729 u109 109) u124 124),Z2182,Z2182⟩,⟨Z3158,(R Z7023 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4626 u109 109),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1519,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1519,Z1519⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),Z5855,(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,⟨Z3420,(R Z7271 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,(R (R Z5430 u27 27) u91 91),Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z6400 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3725,(R Z7444 u16 16),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4058 u15 15),Z7691,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R (R (R Z4959 u15 15) u27 27) u91 91) u112 112),Z1129,Z1129⟩,⟨Z2030,(R (R Z5563 u109 109) u124 124),Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z6844 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4382,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R (R Z5216 u27 27) u91 91),Z1336,Z1336⟩,⟨Z2224,(R (R Z5761 u109 109) u112 112),Z2224,Z2224⟩,⟨Z3208,(R Z7080 u16 16),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z581 68),(R Z4698 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5355 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2585,Z6030,Z2585,Z2585⟩,⟨Z3503,Z7337,Z3503,Z3503⟩⟩,⟨⟨Z917,(R (R Z4846 u78 78) u124 124),Z917,Z917⟩,⟨(R u4 Z1838 4),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z6526,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3762,(R Z7469 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4110 u15 15) u124 124),Z7735,(R u68 Z164 68)⟩,⟨Z1163,(R Z4991 u15 15),Z1163,Z1163⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5660 u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2954 57),Z6910,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z387,(R Z4498 u120 120),Z387,Z387⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5234,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2254,(R Z5800 u112 112),Z2254,Z2254⟩,⟨Z3259,Z7131,Z3259,Z3259⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4743 u15 15) u78 78) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5386 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6126,Z2635,Z2635⟩,⟨Z3613,(R Z7379 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4865 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z6666,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3823,Z7506,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R (R Z7629 u46 46) u64 64),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4891 u78 78) u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1965,(R Z5524 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2846 117),Z6734,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4258,(R (R Z7793 u46 46) u64 64),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,(R Z5714 u124 124),Z2166,Z2166⟩,⟨Z3072,Z6986,Z3072,Z3072⟩⟩,⟨⟨Z462,(R Z4574 u120 120),Z462,Z462⟩,⟨Z1498,(R Z5296 u112 112),Z1498,Z1498⟩,⟨Z2391,(R (R Z5836 u109 109) u124 124),Z2391,Z2391⟩,⟨Z3376,(R Z7214 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u111 Z749 111),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1762,(R Z5415 u124 124),Z1762,Z1762⟩,⟨Z2677,(R Z6330 u16 16),Z2677,Z2677⟩,⟨Z3682,(R (R Z7430 u16 16) u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3974 u15 15) u78 78),(R Z7659 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4935 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2001 u47 47),(R Z5547 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2922 57),Z6819,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4334 u27 27) u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1317,(R (R Z5054 u15 15) u124 124),Z1317,Z1317⟩,⟨Z2186,(R (R Z5735 u112 112) u124 124),Z2186,Z2186⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7036 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4636 u109 109) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u86 Z1544 86),Z5328,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z5861 u124 124),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3427,(R Z7292 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4818 u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R (R (R Z5447 u27 27) u91 91) u112 112),Z1816,Z1816⟩,⟨(R u53 Z2728 53),(R Z6434 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3732,(R (R Z7449 u16 16) u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4066 u15 15),(R Z7701 u46 46),(R u4 Z145 4)⟩,⟨Z1134,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1134,Z1134⟩,⟨Z2038,(R (R Z5568 u112 112) u120 120),Z2038,Z2038⟩,⟨(R u121 Z2942 121),(R Z6855 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4398,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,(R (R Z5221 u27 27) u91 91),Z1340,Z1340⟩,⟨(R u111 Z2232 111),(R (R Z5771 u112 112) u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3233 u64 64),Z7108,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4720 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1607 32),Z5362,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2601,Z6050,Z2601,Z2601⟩,⟨Z3563,Z7344,Z3563,Z3563⟩⟩,⟨⟨Z956,(R Z4850 u78 78),Z956,Z956⟩,⟨(R u68 Z1854 68),(R (R (R Z5470 u27 27) u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3776,(R Z7474 u16 16),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4119 u15 15),(R Z7744 u46 46),(R u68 Z168 68)⟩,⟨Z1176,(R (R Z4998 u15 15) u120 120),Z1176,Z1176⟩,⟨(R u57 Z2086 57),(R Z5672 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2978 121),(R Z6931 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4518,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1453,Z5263,Z1453,Z1453⟩,⟨Z2264,(R (R Z5811 u120 120) u124 124),Z2264,Z2264⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7139,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z658,(R (R (R Z4747 u15 15) u78 78) u120 120),Z658,Z658⟩,⟨Z1706,(R (R Z5390 u109 109) u112 112),Z1706,Z1706⟩,⟨Z2647,(R Z6166 u64 64),Z2647,Z2647⟩,⟨Z3619,(R (R Z7394 u46 46) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z990 4),(R Z4871 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1919 u109 109),(R (R (R Z5489 u27 27) u91 91) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6672 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3829,(R Z7556 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,Z7641,(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,Z5531,Z1969,Z1969⟩,⟨Z2875,(R Z6764 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z219 65),Z4274,(R Z7826 u64 64),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R (R Z5034 u15 15) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2174,Z5719,Z2174,Z2174⟩,⟨(R Z3078 u64 64),Z6995,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4591 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1503 32),(R Z5310 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5841 u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3385,Z7242,Z3385,Z3385⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4804 u27 27) u78 78) u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,(R (R Z5421 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2684,(R (R Z6348 u16 16) u64 64),Z2684,Z2684⟩,⟨Z3691,(R Z7435 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3992 u27 27) u78 78) u91 91),Z7673,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1121 86),(R (R Z4949 u15 15) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u111 Z2011 111),(R Z5552 u112 112),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2929 57),Z6829,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z327,(R (R Z4346 u27 27) u91 91),Z327,Z327⟩,⟨Z1325,(R Z5200 u109 109),Z1325,Z1325⟩,⟨Z2198,(R Z5740 u124 124),Z2198,Z2198⟩,⟨Z3198,Z7057,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4658 u112 112) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1557 32),(R Z5332 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5867 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z7298 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R Z885 u22 22),(R Z4824 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1825 4),(R (R Z5455 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6466,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3738,(R Z7456 u16 16),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4086 u15 15),(R Z7717 u64 64),(R u4 Z155 4)⟩,⟨Z1146,(R Z4968 u15 15),Z1146,Z1146⟩,⟨Z2050,(R Z5582 u120 120),Z2050,Z2050⟩,⟨Z2946,(R (R Z6880 u46 46) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),(R Z4410 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1407 32),Z5226,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2239,(R (R Z5783 u120 120) u124 124),Z2239,Z2239⟩,⟨(R u111 Z3243 111),(R Z7117 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z599,(R (R Z4734 u15 15) u78 78),Z599,Z599⟩,⟨(R (R u32 Z1628 32) u64 64),Z5371,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2607,Z6077,Z2607,Z2607⟩,⟨Z3585,Z7353,Z3585,Z3585⟩⟩,⟨⟨(R Z968 u91 91),(R Z4854 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),(R (R (R Z5474 u27 27) u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R Z6586 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3784,(R (R Z7479 u16 16) u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4198,(R Z7755 u46 46),(R u68 Z172 68)⟩,⟨Z1180,(R (R Z5008 u15 15) u120 120),Z1180,Z1180⟩,⟨(R u121 Z2117 121),(R Z5685 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2982 121),(R Z6940 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4530,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1471,Z5276,Z1471,Z1471⟩,⟨Z2272,(R Z5815 u124 124),Z2272,Z2272⟩,⟨Z3331,(R Z7159 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R (R Z4769 u27 27) u78 78) u91 91),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1729,(R Z5396 u109 109),Z1729,Z1729⟩,⟨Z2659,Z6249,Z2659,Z2659⟩,⟨Z3635,(R Z7401 u16 16),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R (R (R Z5493 u27 27) u91 91) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R Z6685 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3837,Z7568,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,Z7645,(R u65 Z27 65)⟩,⟨(R u86 Z1105 86),(R (R Z4902 u78 78) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1973,(R Z5535 u112 112),Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R Z6782 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z250,(R Z4302 u124 124),(R Z7836 u64 64),Z250⟩,⟨Z1300,(R (R Z5041 u15 15) u112 112),Z1300,Z1300⟩,⟨Z2178,Z5723,Z2178,Z2178⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z493,(R Z4610 u124 124),Z493,Z493⟩,⟨Z1510,(R (R Z5317 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u111 Z2446 111),(R (R Z5849 u112 112) u120 120),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3413,(R Z7253 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4808 u27 27) u78 78) u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1790,(R (R Z5426 u27 27) u91 91),Z1790,Z1790⟩,⟨(R Z2715 u120 120),Z6379,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3713,(R Z7439 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4038 u78 78) u124 124),(R Z7681 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1125 86),(R (R (R Z4955 u15 15) u27 27) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u111 Z2020 111),Z5557,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2933 121),(R Z6838 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z332,(R (R Z4362 u27 27) u91 91),Z332,Z332⟩,⟨Z1330,(R (R Z5212 u27 27) u91 91),Z1330,Z1330⟩,⟨(R u111 Z2220 111),(R Z5749 u120 120),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3204,(R Z7072 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z566 4),(R Z4682 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1594,Z5338,Z1594,Z1594⟩,⟨Z2560,(R Z5970 u16 16),Z2560,Z2560⟩,⟨Z3493,(R Z7305 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z4842 u78 78) u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1833 4),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R Z6490 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3758,(R Z7462 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4094 u15 15) u112 112),(R Z7723 u46 46),(R u68 Z160 68)⟩,⟨Z1158,(R (R Z4975 u15 15) u120 120),Z1158,Z1158⟩,⟨Z2060,Z5586,Z2060,Z2060⟩,⟨(R u57 Z2950 57),(R Z6897 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4420,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5230,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2247,(R (R Z5792 u109 109) u120 120),Z2247,Z2247⟩,⟨(R u111 Z3247 111),(R Z7124 u46 46),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z639,(R (R Z4739 u15 15) u78 78),Z639,Z639⟩,⟨Z1659,(R Z5379 u124 124),Z1659,Z1659⟩,⟨Z2611,(R Z6098 u64 64),Z2611,Z2611⟩,⟨Z3593,(R Z7361 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R (R Z5480 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z6638 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3797,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4214,(R Z7762 u64 64),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),(R (R Z5014 u15 15) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2136,(R Z5692 u112 112),Z2136,Z2136⟩,⟨(R u57 Z3002 57),(R Z6958 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4544 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R Z5282 u124 124),Z1476,Z1476⟩,⟨(R Z2292 u124 124),(R (R (R Z5820 u109 109) u112 112) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3351,(R Z7190 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z736,(R Z4788 u78 78),Z736,Z736⟩,⟨Z1738,(R Z5402 u112 112),Z1738,Z1738⟩,⟨Z2665,(R Z6298 u16 16),Z2665,Z2665⟩,⟨Z3642,(R (R Z7410 u16 16) u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1952,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1952,Z1952⟩,⟨(R u53 Z2818 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3858,Z7586,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31993 ok31993)
