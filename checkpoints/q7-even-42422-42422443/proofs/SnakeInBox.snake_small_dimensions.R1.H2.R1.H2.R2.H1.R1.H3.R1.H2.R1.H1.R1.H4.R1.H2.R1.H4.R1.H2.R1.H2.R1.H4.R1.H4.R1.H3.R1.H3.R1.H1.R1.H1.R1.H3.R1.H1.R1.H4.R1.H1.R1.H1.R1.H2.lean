import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s18004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12482986042) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 7969714098252183502870) (lf 12416524453) (lf 12416524453)) (lf 977398781112287384) (lf 3506547)) (node (node (lf 10403029131) (lf 16912449626) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 1153011675298037792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8389500973) (lf 94566456066076)) (node (node (lf 810731505810817156) (lf 855787292689154060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325425) (lf 103365233852454) (lf 4228325425) (lf 4228325425)) (lf 14093884496544902398014) (lf 86869874950174)) (node (node (lf 88521357615255) (lf 855762000834707470) (lf 88521357615255) (lf 88521357615255)) (node (lf 44535523106831) (lf 140750777450566) (lf 44535523106831) (lf 44535523106831)) (lf 3440955) (lf 835630))) (node (node (node (lf 1335435) (lf 13690945612) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 103364159995926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 69825364418639) (lf 3441023)) (node (node (lf 43433863667727) (lf 140749300326448) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416516248) (lf 8560118000500578123808) (lf 12416516248) (lf 12416516248)) (lf 679987) (lf 112156226453532)) (node (node (lf 963853893275631750) (lf 990873291411587086) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681115941660810297348) (lf 120958896963632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3293449) (lf 94566456082476)) (node (node (lf 18144022470673) (lf 7010438369321756573716) (lf 18144022470673) (lf 18144022470673)) (node (lf 14430134419) (lf 1153040264614051902) (lf 14430134419) (lf 14430134419)) (lf 3227975) (lf 116560312827956))) (node (node (node (lf 319495) (lf 1135024762163740750) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 87971265757216) (lf 1450033) (lf 1450033)) (lf 827491) (lf 102263507337262)) (node (node (lf 5435957261) (lf 639588118269378572) (lf 5435957261) (lf 5435957261)) (node (lf 103916399665325) (lf 7969885240535582031904) (lf 103916399665325) (lf 103916399665325)) (lf 16980549861) (lf 8456454172)) (node (node (lf 12416393367) (lf 7010483402019495477262) (lf 12416393367) (lf 12416393367)) (node (lf 117661167575174) (lf 855787295641944120) (lf 117661167575174) (lf 117661167575174)) (lf 3326231) (lf 954857685043019820)) (node (node (lf 88255274414891845003001860) (lf 990882087907393556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9003002018649834406084) (lf 17180639312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211609) (lf 112156226453558))) (node (node (node (lf 1253511) (lf 1026937271729553492) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 120959031001150) (lf 31339638464533) (lf 31339638464533)) (lf 13208400238713586335782) (lf 1089626)) (node (node (lf 14161191059) (lf 720652911562194956) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 8560118002699601379364) (lf 8523341871) (lf 8523341871)) (lf 1007707) (lf 837756396002263070)) (node (node (lf 18143888187405) (lf 990888684574605326) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044953874296258756) (lf 120958627741752) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 3391789) (lf 442414)) (node (node (lf 1384489) (lf 855765299369590804) (lf 1384489) (lf 1384489)) (lf 135804250415255) (lf 3424613) (lf 15301640246)))) (node (node (node (node (lf 548871) (lf 12483084346) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 1153012774138593302) (lf 15637881001) (lf 15637881001)) (lf 1558312547387064394) (lf 3187075)) (node (node (lf 42333143932939) (lf 15301853284) (lf 42333143932939) (lf 42333143932939)) (node (lf 34638441930791) (lf 846773497706709024) (lf 34638441930791) (lf 34638441930791)) (lf 2105521) (lf 12080021532)) (node (node (lf 954862087250813060) (lf 7305766414088694906892) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1441185969377509408) (lf 1153025969352065062) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 3162371) (lf 9298122870339612098590)) (node (node (lf 105014166282391) (lf 990900779202691086) (lf 105014166282391) (lf 105014166282391)) (node (lf 12396576851988690042896) (lf 118759873036376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3350935) (lf 12080037940))) (node (node (node (lf 1597603) (lf 1026932873683042380) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 140750106050582) (lf 103915728511117) (lf 103915728511117)) (lf 12913288357382577569822) (lf 8926216220)) (node (node (lf 81605370723245044590043142) (lf 107764756799556) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1414197357364863026) (lf 103364831199264) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 2007219) (lf 117653516173340)) (node (node (lf 1677910037) (lf 6789077437138304417806) (lf 1677910037) (lf 1677910037)) (node (lf 7822338331541218279556) (lf 7969849220534656024624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3260685) (lf 94566456148012)) (node (node (lf 10805829777) (lf 828747003764080660) (lf 10805829777) (lf 10805829777)) (node (lf 12544308436063486623764) (lf 140750239809598) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3440973) (lf 12080332852))) (node (node (node (lf 1368199) (lf 138546787336270) (lf 1368199) (lf 1368199)) (node (lf 11879686289) (lf 103365905432624) (lf 11879686289) (lf 11879686289)) (lf 1876069) (lf 12080685108)) (node (node (lf 9731956877) (lf 6051198665889813790732) (lf 9731956877) (lf 9731956877)) (node (lf 138551150198964) (lf 87967239110688) (lf 138551150198964) (lf 138551150198964)) (lf 16443547829) (lf 16912449564)) (node (node (lf 14563877013) (lf 720654012013346830) (lf 14563877013) (lf 14563877013)) (node (lf 5436416069) (lf 120958897029176) (lf 5436416069) (lf 5436416069)) (lf 3522847) (lf 117659287601196)) (node (node (lf 125906229502117) (lf 846777894947979284) (lf 125906229502117) (lf 125906229502117)) (lf 9003002018649834291348) (lf 3359067) (lf 117653516173366))) (node (node (node (lf 1384581) (lf 1026938369496268886) (lf 1384581) (lf 1384581)) (node (lf 11363716797751741415444) (lf 140750642954308) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 15638241449) (lf 16912523388)) (node (node (lf 12013756563) (lf 7231862344203410636812) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 990896382632509476) (lf 69823216705591) (lf 69823216705591)) (lf 1711436586065756268) (lf 7822257243650597011486)) (node (node (lf 1302559) (lf 7010591488410552565774) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 972878680890736696) (lf 1679437) (lf 1679437)) (lf 3408175) (lf 102263037575214)) (node (node (lf 7046766631) (lf 140747421122580) (lf 7046766631) (lf 7046766631)) (lf 972895731106496662) (lf 3457383) (lf 138546921832502)))) (node (node (node (node (lf 286739) (lf 13690847308) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 7010591492808599076886) (lf 3959808043) (lf 3959808043)) (lf 139103053717709) (lf 3416479)) (node (node (lf 81000833945388945089052676) (lf 103363623280654) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407855654) (lf 792721501656055840) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 958547) (lf 6040240156)) (node (node (lf 84023517438318590189256710) (lf 1153025967607234572) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 828759093828583472) (lf 13356277955) (lf 13356277955)) (lf 3449251) (lf 86869875048478)) (node (node (lf 105014032031887) (lf 140747018469390) (lf 105014032031887) (lf 105014032031887)) (node (lf 6107603027) (lf 17181409374) (lf 6107603027) (lf 6107603027)) (lf 3178821) (lf 112162266251316))) (node (node (node (lf 303109) (lf 1135019264740130892) (lf 303109) (lf 303109)) (node (lf 103365905588364) (lf 990910675344359446) (lf 103365905588364) (lf 103365905588364)) (lf 17248788641) (lf 918821194462494750)) (node (node (lf 86871016292486) (lf 14765490275) (lf 86871016292486) (lf 86871016292486)) (node (lf 105016045559987) (lf 7969849211738563002400) (lf 105016045559987) (lf 105016045559987)) (lf 135256306499762) (lf 116555078336540)) (node (node (lf 2214797333) (lf 720660612304338958) (lf 2214797333) (lf 2214797333)) (node (lf 8412670172896167501956) (lf 1153029268558086192) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3260687) (lf 918828888023990316)) (node (node (lf 11208532131) (lf 84672328220692) (lf 11208532131) (lf 11208532131)) (node (lf 121510599237829) (lf 1153040265016705092) (lf 121510599237829) (lf 121510599237829)) (lf 3211601) (lf 12080627764))) (node (node (node (lf 204817) (lf 835662) (lf 204817) (lf 204817)) (node (lf 3959857203) (lf 855785094605422648) (lf 3959857203) (lf 3959857203)) (lf 107598678076771388835266596) (lf 1089590)) (node (node (lf 11879456909) (lf 990874390789013516) (lf 11879456909) (lf 11879456909)) (node (lf 4228341815) (lf 120957017243680) (lf 4228341815) (lf 4228341815)) (lf 8523800679) (lf 7822194193255813709854)) (node (node (lf 7969822190145161576596) (lf 6789149494732342476814) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7047094345) (lf 7969849224932702535736) (lf 7047094345) (lf 7047094345)) (lf 3326241) (lf 94566456442924)) (node (node (lf 8412526040113757855876) (lf 1153022669609173012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 48934106488855) (lf 3490139) (lf 963886874261880886))) (node (node (node (lf 1384601) (lf 1026938371241181270) (lf 1384601) (lf 1384601)) (node (lf 103916265447573) (lf 120960775831640) (lf 103916265447573) (lf 103916265447573)) (lf 892971) (lf 86866653331484)) (node (node (lf 29139004465171) (lf 990888684440387596) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307647519) (lf 8560081975002093977638) (lf 34638307647519) (lf 34638307647519)) (lf 141304224522429) (lf 9297996769550045495326)) (node (node (lf 34636831121423) (lf 1153022669206519822) (lf 34636831121423) (lf 34636831121423)) (node (lf 12249124497688531386436) (lf 140749837156408) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3375413) (lf 6040436782)) (node (node (lf 3825606697) (lf 140747421237268) (lf 3825606697) (lf 3825606697)) (lf 1777753) (lf 3457387) (lf 963872580610670650)))) (node (node (node (node (lf 1138823) (lf 954875279644983372) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 828744801116946454) (lf 24741897609229) (lf 24741897609229)) (lf 52232909938719) (lf 3539325)) (node (node (lf 774698310208405636) (lf 103364831240224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716906541208) (lf 828750297735561248) (lf 101716906541208) (lf 101716906541208)) (lf 974931) (lf 954865381221548060)) (node (node (lf 118208171548823) (lf 120955675066380) (lf 118208171548823) (lf 118208171548823)) (node (lf 55530505183301) (lf 8560118009296671146032) (lf 55530505183301) (lf 55530505183301)) (lf 3178761) (lf 10604232734)) (node (node (lf 855771900802187406) (lf 140747018584078) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14430150867) (lf 990900782423916606) (lf 14430150867) (lf 14430150867)) (lf 3293509) (lf 98962086936628))) (node (node (node (lf 1351813) (lf 116556688949326) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 828750302701617184) (lf 34637904994319) (lf 34637904994319)) (lf 140752254075040) (lf 10603446279)) (node (node (lf 3288473615) (lf 17181409403) (lf 3288473615) (lf 3288473615)) (node (lf 855787295844221082) (lf 882793493264105504) (lf 855787295844221082) (lf 855787295844221082)) (lf 8389566517) (lf 14362001436)) (node (node (lf 5972959257) (lf 140747824283662) (lf 5972959257) (lf 5972959257)) (node (lf 118210990497987) (lf 1153040263674527792) (lf 118210990497987) (lf 118210990497987)) (lf 3211543) (lf 963864884029276204)) (node (node (lf 55528894275619) (lf 720657309608706068) (lf 55528894275619) (lf 55528894275619)) (node (lf 134705007206597) (lf 120959567380550) (lf 134705007206597) (lf 134705007206597)) (lf 3375445) (lf 102260621656118))) (node (node (node (lf 598041) (lf 963886874530332756) (lf 598041) (lf 598041)) (node (lf 12148170899) (lf 140749837647928) (lf 12148170899) (lf 12148170899)) (lf 134155989721252) (lf 1105998)) (node (node (lf 1543675923) (lf 120956614967308) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 8560081973902582349860) (lf 4228309039) (lf 4228309039)) (lf 7986667575) (lf 86866653462558)) (node (node (lf 86871821664394) (lf 747675609777618958) (lf 86871821664394) (lf 86871821664394)) (node (lf 15638012103) (lf 882806687403638840) (lf 15638012103) (lf 15638012103)) (lf 3227943) (lf 1135001672554086444)) (node (node (lf 92370185240710) (lf 140750106034196) (lf 92370185240710) (lf 92370185240710)) (lf 119311441748167) (lf 3318163) (lf 14362001462))) (node (node (node (lf 1006739467) (lf 1135024762298269782) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 17181671578) (lf 134702322458773) (lf 134702322458773)) (lf 8389501029) (lf 94561624227868)) (node (node (lf 83418980732527781374738436) (lf 828739302619283468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564858) (lf 1153022670817132582) (lf 1564858) (lf 1564858)) (lf 1153060609204125884) (lf 9298077834343338311710)) (node (node (lf 52228882882575) (lf 120958896685070) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758922892) (lf 140750240579646) (lf 13758922892) (lf 13758922892)) (lf 3424567) (lf 116556688949294)) (node (node (lf 11879653543) (lf 84672462438422) (lf 11879653543) (lf 11879653543)) (lf 1549287205720621080) (lf 3359091) (lf 954865384040333370))))) (node (node (node (node (node (lf 155653) (lf 102263037837370) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 990879889018322966) (lf 15637749925) (lf 15637749925)) (lf 12765696389844703002698) (lf 3539315)) (node (node (lf 10403045515) (lf 1032282) (lf 10403045515) (lf 10403045515)) (node (lf 9002857884217955877012) (lf 6789149504627947126816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315497005) (lf 3624255516)) (node (node (lf 954846693886673028) (lf 120958896668684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228325409) (lf 140750106181670) (lf 4228325409) (lf 4228325409)) (lf 1720444884831944766) (lf 116558836432926)) (node (node (lf 88521357615247) (lf 1153025967741452302) (lf 88521357615247) (lf 88521357615247)) (node (lf 52232238784527) (lf 14765490256) (lf 52232238784527) (lf 52232238784527)) (lf 3473723) (lf 16912449582))) (node (node (node (lf 1597579) (lf 1135019264605634636) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786243596) (lf 972880883672088598) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 52232641437727) (lf 3473791)) (node (node (lf 81604190059559036492267526) (lf 140749300523056) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716906541208) (lf 1153022670414479392) (lf 101716906541208) (lf 101716906541208)) (lf 111830139851395718072385586) (lf 13690830876)) (node (node (lf 963857191877664902) (lf 1153002877996924942) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97926681115943860034904068) (lf 103365904941104) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 3326217) (lf 98967589650476)) (node (node (lf 2214846493) (lf 7969669061156398088212) (lf 2214846493) (lf 2214846493)) (node (lf 1744981) (lf 120959030509630) (lf 1744981) (lf 1744981)) (lf 3260743) (lf 954862085505450036))) (node (node (node (lf 581639) (lf 117656200593486) (lf 581639) (lf 581639)) (node (lf 3288719405) (lf 140748227035168) (lf 3288719405) (lf 3288719405)) (lf 843875) (lf 1089582)) (node (node (lf 3288604689) (lf 990869992742436876) (lf 3288604689) (lf 3288604689)) (node (lf 139100906021045) (lf 891800693458386976) (lf 139100906021045) (lf 139100906021045)) (lf 16980549845) (lf 15301640220)) (node (node (lf 14563877015) (lf 7305631307199385174030) (lf 14563877015) (lf 14563877015)) (node (lf 1646665) (lf 882808893406216248) (lf 1646665) (lf 1646665)) (lf 3375389) (lf 116559775957036)) (node (node (lf 99517413499043) (lf 846773496901402644) (lf 99517413499043) (lf 99517413499043)) (node (lf 8117540287063797563540) (lf 120960775340120) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3227993) (lf 13690830902))) (node (node (node (lf 1384583) (lf 138552693194836) (lf 1384583) (lf 1384583)) (node (lf 11363716797751741530148) (lf 104463940173886) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1908841) (lf 15301910628)) (node (node (lf 10403111059) (lf 990879888347234316) (lf 10403111059) (lf 10403111059)) (node (lf 8523341855) (lf 1153022670682914852) (lf 8523341855) (lf 8523341855)) (lf 1007675) (lf 10603642910)) (node (node (lf 156132798865428) (lf 792711606051405838) (lf 156132798865428) (lf 156132798865428)) (node (lf 5302231115) (lf 101161378644024) (lf 5302231115) (lf 5302231115)) (lf 3440941) (lf 138546787041326)) (node (node (lf 2751782949) (lf 1153025968144105492) (lf 2751782949) (lf 2751782949)) (lf 118211661586583) (lf 3457381) (lf 835638)))) (node (node (node (node (lf 155659) (lf 138550948364346) (lf 155659) (lf 155659)) (node (lf 8560118009301034123428) (lf 990888685111476246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14832804045) (lf 3219847)) (node (node (lf 42333143965709) (lf 138546921832550) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638441930775) (lf 792721500716531744) (lf 34638441930775) (lf 34638441930775)) (lf 17181769904) (lf 102258474139676)) (node (node (lf 1237015) (lf 855760900383555596) (lf 1237015) (lf 1237015)) (node (lf 175926021652528) (lf 140752253665318) (lf 175926021652528) (lf 175926021652528)) (lf 3195139) (lf 963857190132301854)) (node (node (lf 105014166282383) (lf 8560181040999756775438) (lf 105014166282383) (lf 105014166282383)) (node (lf 1513254010252492816) (lf 140751985410136) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3408193) (lf 98964502659124))) (node (node (node (lf 7158066364012550996100) (lf 1135019264605732940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 990896381692985366) (lf 103915460010125) (lf 103915460010125)) (lf 12913288357382309134366) (lf 1105948)) (node (node (lf 711647915559436422) (lf 108864268427334) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1414197357364863018) (lf 140750106132512) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 2023635) (lf 6040436764)) (node (node (lf 2214797335) (lf 846759202847375374) (lf 2214797335) (lf 2214797335)) (node (lf 8412634141899923931268) (lf 990896383437815856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3162383) (lf 837764093925867564)) (node (node (lf 88521290481808) (lf 103364428988436) (lf 88521290481808) (lf 88521290481808)) (node (lf 12544308434414017740820) (lf 972885277557784644) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3457357) (lf 125356405981236))) (node (node (node (lf 1630343) (lf 8456454222) (lf 1630343) (lf 1630343)) (node (lf 97318323159184) (lf 120958091477040) (lf 97318323159184) (lf 97318323159184)) (lf 59930430971941) (lf 12080021511)) (node (node (lf 10805715087) (lf 6789068428839538032652) (lf 10805715087) (lf 10805715087)) (node (lf 138551150198956) (lf 1044923081460154400) (lf 138551150198956) (lf 138551150198956)) (lf 16443416757) (lf 1032220)) (node (node (lf 12416458905) (lf 1153009475066789902) (lf 12416458905) (lf 12416458905)) (node (lf 5973286981) (lf 103366441812024) (lf 5973286981) (lf 5973286981)) (lf 3178785) (lf 963864886713696300)) (node (node (lf 6641602578041397330052) (lf 828743700665794580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1761367) (lf 3391835) (lf 639030))) (node (node (node (lf 1253521) (lf 14362034262) (lf 1253521) (lf 1253521)) (node (lf 101716973740181) (lf 120959567872070) (lf 101716973740181) (lf 101716973740181)) (lf 128108407095464) (lf 16912539772)) (node (node (lf 14161240211) (lf 6789194529629104635916) (lf 14161240211) (lf 14161240211)) (node (lf 34638576082975) (lf 6789194543922755797030) (lf 34638576082975) (lf 34638576082975)) (lf 208915598884980) (lf 837756398149779486)) (node (node (lf 18144022421519) (lf 7305739393590442262542) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535388921869) (lf 1153040264211398712) (lf 44535388921869) (lf 44535388921869)) (lf 3457327) (lf 112155421147182)) (node (node (lf 3288670245) (lf 990910675210141716) (lf 3288670245) (lf 3288670245)) (lf 1108004270019068054) (lf 3309929) (lf 918836583800078394)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158642389068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775267) (lf 7231952421693516349462) (lf 3959775267) (lf 3959775267)) (lf 138553297895628) (lf 3441021)) (node (node (lf 81000834017446539126980612) (lf 103364025933844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655861) (lf 1153018272367902752) (lf 3825655861) (lf 3825655861)) (lf 958515) (lf 442396)) (node (node (lf 84023517546404981246148614) (lf 1153029266142167052) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 115462010077379) (lf 7969822198936891752496) (lf 115462010077379) (lf 115462010077379)) (lf 3514795) (lf 125354929586206)) (node (node (lf 105014031999119) (lf 1153040261392826382) (lf 105014031999119) (lf 105014031999119)) (node (lf 6107619411) (lf 140753059151976) (lf 6107619411) (lf 6107619411)) (lf 3195205) (lf 918833288486420532))) (node (node (node (lf 565253) (lf 963886874261880910) (lf 565253) (lf 565253)) (node (lf 103365704188044) (lf 120956346155030) (lf 103365704188044) (lf 103365704188044)) (lf 17248755873) (lf 954849991481524254)) (node (node (lf 1187857) (lf 12617277534) (lf 1187857) (lf 1187857)) (node (lf 105016045559963) (lf 990896382364074016) (lf 105016045559963) (lf 105016045559963)) (lf 2007157) (lf 14227767324)) (node (node (lf 3825410069) (lf 855768601125699598) (lf 3825410069) (lf 3825410069)) (node (lf 98530627489893313900199942) (lf 1153030368069730352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3195157) (lf 112161729380396)) (node (node (lf 12013854883) (lf 140747824332820) (lf 12013854883) (lf 12013854883)) (node (lf 121510599237781) (lf 140752253911108) (lf 121510599237781) (lf 121510599237781)) (lf 3244369) (lf 1135006070600597556))) (node (node (node (lf 335889) (lf 16912449614) (lf 335889) (lf 335889)) (node (lf 3959873587) (lf 101165405175864) (lf 3959873587) (lf 3959873587)) (lf 128108474179749) (lf 12483338298)) (node (node (lf 11879587985) (lf 828747003227209740) (lf 11879587985) (lf 11879587985)) (node (lf 4228341807) (lf 140752253616160) (lf 4228341807) (lf 4228341807)) (lf 8523800663) (lf 94568603549726)) (node (node (lf 102815008776339) (lf 846767998940528654) (lf 102815008776339) (lf 102815008776339)) (node (lf 7047159881) (lf 990896383974686776) (lf 7047159881) (lf 7047159881)) (lf 3195173) (lf 125355869110316)) (node (node (lf 56628540203047) (lf 855787293226024980) (lf 56628540203047) (lf 56628540203047)) (lf 52232641470487) (lf 3539291) (lf 14227767350))) (node (node (node (lf 1646745) (lf 1135024762163871830) (lf 1646745) (lf 1646745)) (node (lf 101716973625493) (lf 140751985131608) (lf 101716973625493) (lf 101716973625493)) (lf 811051) (lf 86867458637852)) (node (node (lf 29139004497941) (lf 1153018271025725452) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216672815) (lf 1153018272770555942) (lf 69823216672815) (lf 69823216672815)) (lf 139104664395965) (lf 837756400565698590)) (node (node (lf 52229017165839) (lf 855787292823371790) (lf 52229017165839) (lf 52229017165839)) (node (lf 12249124496039062568972) (lf 1153049060304551992) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3424565) (lf 639022)) (node (node (lf 7046832169) (lf 720660612841209878) (lf 7046832169) (lf 7046832169)) (lf 12691760790363645214744) (lf 3539307) (lf 12482887738)))) (node (node (node (node (lf 1204359) (lf 963882476483821644) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1153022669743390742) (lf 26941055082509) (lf 26941055082509)) (lf 69825364451407) (lf 3359103)) (node (node (lf 918813498284261508) (lf 103365099675684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416614568) (lf 7969822190140798730272) (lf 12416614568) (lf 12416614568)) (lf 974899) (lf 102260621656092)) (node (node (lf 118208171532435) (lf 140752253452300) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042086981) (lf 1153022671488221232) (lf 55531042086981) (lf 55531042086981)) (lf 3211529) (lf 1134993975972691998)) (node (node (lf 855771900802154638) (lf 1153049057485979662) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14295916739) (lf 120959030394942) (lf 14295916739) (lf 14295916739)) (lf 3342661) (lf 12080234548))) (node (node (node (lf 1613957) (lf 117653784674382) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 103364831690784) (lf 34637770711055) (lf 34637770711055)) (lf 17181671584) (lf 10604306462)) (node (node (lf 5435957263) (lf 5903597691702104670220) (lf 5435957263) (lf 5435957263)) (node (lf 104466222637210) (lf 882793494203629600) (lf 104466222637210) (lf 104466222637210)) (lf 7852564565) (lf 117656200593436)) (node (node (lf 5973155865) (lf 6493974567954688507918) (lf 5973155865) (lf 5973155865)) (node (lf 963880284776317062) (lf 120958090985520) (lf 963880284776317062) (lf 963880284776317062)) (lf 3227927) (lf 94564040425516)) (node (node (lf 55528894308389) (lf 7969714097152671875092) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510330671253) (lf 140750776680518) (lf 121510330671253) (lf 121510330671253)) (lf 3424597) (lf 12482723894))) (node (node (node (lf 598057) (lf 117661971955796) (lf 598057) (lf 598057)) (node (lf 12550824099) (lf 104466222366782) (lf 12550824099) (lf 12550824099)) (lf 127558718357668) (lf 14228168788)) (node (node (lf 10134659219) (lf 84671791349772) (lf 10134659219) (lf 10134659219)) (node (lf 4228309023) (lf 846777896021721124) (lf 4228309023) (lf 4228309023)) (lf 2023638) (lf 86869874688030)) (node (node (lf 102265185853586) (lf 1153012773601722382) (lf 102265185853586) (lf 102265185853586)) (node (lf 14564270277) (lf 990899682509619256) (lf 14564270277) (lf 14564270277)) (lf 3260711) (lf 12080021550)) (node (node (lf 92370185240710) (lf 7305766418486741418004) (lf 92370185240710) (lf 92370185240710)) (lf 119311441748119) (lf 3342687) (lf 1135024762163740726))) (node (node (node (lf 2885787659) (lf 15301640282) (lf 2885787659) (lf 2885787659)) (node (lf 6936804533563976614036) (lf 17181130846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693645) (lf 954857684640038940)) (node (node (lf 83418980840614172431630340) (lf 7969822179145682452492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819316894) (lf 855787294433984550) (lf 12819316894) (lf 12819316894)) (lf 140754468700348) (lf 918821193858514974)) (node (node (lf 52231030431767) (lf 103363623239694) (lf 52231030431767) (lf 52231030431767)) (node (lf 14765629580) (lf 107764756758596) (lf 14765629580) (lf 14765629580)) (lf 3309881) (lf 14362001454)) (node (node (lf 12416524455) (lf 140747824349206) (lf 12416524455) (lf 12416524455)) (lf 14564384981) (lf 3391859) (lf 117660227125306))))) (node (node (node (node (node (lf 548869) (lf 125356808634426) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 1153009475603660822) (lf 12416589993) (lf 12416589993)) (lf 1558312547588464722) (lf 3252619)) (node (node (lf 84671925944459) (lf 138546921832538) (lf 84671925944459) (lf 84671925944459)) (node (lf 9002857885867424645268) (lf 8560036935707285307424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2105577) (lf 376860)) (node (node (lf 7822230218758660702340) (lf 103363489021964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228259873) (lf 990896382766727206) (lf 4228259873) (lf 4228259873)) (lf 14093884496544902398014) (lf 954849990877544478)) (node (node (lf 105014166282395) (lf 7305793436785970806798) (lf 105014166282395) (lf 105014166282395)) (node (lf 52232104501263) (lf 17181409360) (lf 52232104501263) (lf 52232104501263)) (lf 3506491) (lf 1032238))) (node (node (node (lf 1335443) (lf 112158642487372) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 120958896750614) (lf 103915728511141) (lf 103915728511141)) (lf 69825364418591) (lf 3506559)) (node (node (lf 81605370651179753903570950) (lf 103366441852984) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1531963) (lf 855787294031331360) (lf 1531963) (lf 1531963)) (lf 2023669) (lf 112158642372636)) (node (node (lf 963857191810515078) (lf 693636815516778510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377215173) (lf 140750106263600) (lf 125908377215173) (lf 125908377215173)) (lf 3195149) (lf 810742499382820908)) (node (node (lf 10625473221738958618640) (lf 990874391325884436) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933972254741) (lf 1044956072580546622) (lf 48933972254741) (lf 48933972254741)) (lf 3342663) (lf 117659824472116))) (node (node (node (lf 1171591) (lf 125351037190222) (lf 1171591) (lf 1171591)) (node (lf 11215841098488869093392) (lf 120957286170660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 811075) (lf 954862082686615559)) (node (node (lf 5436088337) (lf 693635715870916620) (lf 5436088337) (lf 5436088337)) (node (lf 139100906021037) (lf 1153030366995988512) (lf 139100906021037) (lf 139100906021037)) (lf 16980549813) (lf 125352782102556)) (node (node (lf 10805780629) (lf 720654011073822734) (lf 10805780629) (lf 10805780629)) (node (lf 5436416071) (lf 103366441697336) (lf 5436416071) (lf 5436416071)) (lf 3490077) (lf 954857687458938924)) (node (node (lf 99517413531813) (lf 990888684977258516) (lf 99517413531813) (lf 99517413531813)) (node (lf 9003002018649834406036) (lf 17181671518) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277145) (lf 1135019264605519926))) (node (node (node (lf 1646727) (lf 14228111444) (lf 1646727) (lf 1646727)) (node (lf 11363716797751741530132) (lf 140750240301118) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 13282128667113555558440) (lf 15301640199)) (node (node (lf 12013723795) (lf 720652912501719052) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 855787294299766820) (lf 34638576148527) (lf 34638576148527)) (lf 2072701) (lf 86869874753566)) (node (node (lf 156132798865420) (lf 1153018271159943182) (lf 156132798865420) (lf 156132798865420)) (node (lf 6107537483) (lf 140749837041720) (lf 6107537483) (lf 6107537483)) (lf 3457325) (lf 8456159278)) (node (node (lf 3288670247) (lf 1153029266679037972) (lf 3288670247) (lf 3288670247)) (lf 135804116066455) (lf 3506533) (lf 16912449590)))) (node (node (node (node (lf 286731) (lf 12483280954) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 1153018271696814102) (lf 3154485291) (lf 3154485291)) (lf 16980353237) (lf 3375485)) (node (node (lf 42334217805837) (lf 16912466044) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 7969786161343779700768) (lf 31339772698647) (lf 31339772698647)) (lf 974965) (lf 5234933788)) (node (node (lf 47832447049751) (lf 990896381021896716) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 140748629196838) (lf 1597507) (lf 1597507)) (lf 3326211) (lf 10603937822)) (node (node (lf 87421577519247) (lf 1153030365788028942) (lf 87421577519247) (lf 87421577519247)) (node (lf 1513254010118275088) (lf 14765490270) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3522881) (lf 102266661453876))) (node (node (node (lf 106501) (lf 138552156323916) (lf 106501) (lf 106501)) (node (lf 103365905588388) (lf 1153025968278323222) (lf 103365905588388) (lf 103365905588388)) (lf 17248788697) (lf 8455946247)) (node (node (lf 79174434898054) (lf 12617277520) (lf 79174434898054) (lf 79174434898054)) (node (lf 1414197357163462698) (lf 7305766425083811184672) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 2023603) (lf 639004)) (node (node (lf 3825410071) (lf 990874390923231246) (lf 3825410071) (lf 3825410071)) (node (lf 8412670170696942895236) (lf 855780692532379696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3211535) (lf 837764094731173932)) (node (node (lf 2617548835) (lf 855768601528352788) (lf 2617548835) (lf 2617548835)) (node (lf 119311307530389) (lf 1044942872669454404) (lf 119311307530389) (lf 119311307530389)) (lf 3539277) (lf 1026919679543509044))) (node (node (node (lf 204807) (lf 15301640270) (lf 204807) (lf 204807)) (node (lf 1466419) (lf 140749300777008) (lf 1466419) (lf 1466419)) (lf 57731139018789) (lf 98964502642693)) (node (node (lf 11879456911) (lf 846758103201513484) (lf 11879456911) (lf 11879456911)) (node (lf 138551150149804) (lf 140748226428960) (lf 138551150149804) (lf 138551150149804)) (lf 1135041811574325428) (lf 138546921832476)) (node (node (lf 14563942553) (lf 7305649321597894688782) (lf 14563942553) (lf 14563942553)) (node (lf 7047028805) (lf 140750106329144) (lf 7047028805) (lf 7047028805)) (lf 3211553) (lf 11543461932)) (node (node (lf 8412490009117514285188) (lf 7969822183543728963604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 52232775721031) (lf 3440987) (lf 138546787237942))) (node (node (node (lf 1384593) (lf 1135024762163773526) (lf 1384593) (lf 1384593)) (node (lf 103915996995733) (lf 14765211728) (lf 103915996995733) (lf 103915996995733)) (lf 893027) (lf 1089662)) (node (node (lf 7748434236364146507923) (lf 846773496364531724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 990888686185218086) (lf 69823216705583) (lf 69823216705583)) (lf 208915598884972) (lf 8412553054010376405022)) (node (node (lf 34636831121431) (lf 990893082621181966) (lf 34636831121431) (lf 34636831121431)) (node (lf 44535388872717) (lf 120958627856440) (lf 44535388872717) (lf 44535388872717)) (lf 3178801) (lf 1135019264605519918)) (node (node (lf 3825541157) (lf 120956211937300) (lf 3825541157) (lf 3825541157)) (lf 1108004270018969750) (lf 3359083) (lf 918836584605384762)))) (node (node (node (node (lf 1138821) (lf 954875277229064268) (lf 1138821) (lf 1138821)) (node (lf 3959775243) (lf 828744800177422358) (lf 3959775243) (lf 3959775243)) (lf 52232909938767) (lf 3473789)) (node (node (lf 112711552835723) (lf 103364160151574) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772813353) (lf 846777895753285664) (lf 31339772813353) (lf 31339772813353)) (lf 1007735) (lf 8456159260)) (node (node (lf 84023517546408279848181766) (lf 1153030365653811212) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1613893) (lf 990893084902883376) (lf 1613893) (lf 1613893)) (lf 3547567) (lf 1026907584915603486)) (node (node (lf 720663361889681550) (lf 120955809284110) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 6107586627) (lf 990899682912272446) (lf 6107586627) (lf 6107586627)) (lf 3227973) (lf 954862082686828596))) (node (node (node (lf 1155205) (lf 1026937269984591950) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 140752253534230) (lf 34637904994343) (lf 34637904994343)) (lf 17181671640) (lf 86870479028254)) (node (node (lf 1140973581) (lf 127555966140515) (lf 1140973581) (lf 1140973581)) (node (lf 103916399648923) (lf 855771896439357472) (lf 103916399648923) (lf 103916399648923)) (lf 8389566565) (lf 116556688949276)) (node (node (lf 5972893717) (lf 120956614983694) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 96763332132912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3326229) (lf 9298077842039919706156)) (node (node (lf 97867676287139) (lf 6789122476433113088020) (lf 97867676287139) (lf 97867676287139)) (node (lf 119311307415701) (lf 120959567265862) (lf 119311307415701) (lf 119311307415701)) (lf 3260753) (lf 102259816349750))) (node (node (node (lf 598033) (lf 1032270) (lf 598033) (lf 598033)) (node (lf 12550840499) (lf 972878684917268536) (lf 12550840499) (lf 12550840499)) (lf 134705543946405) (lf 12483354682)) (node (node (lf 792721505079378060) (lf 103364428922892) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4228341791) (lf 140748226543648) (lf 4228341791) (lf 4228341791)) (lf 8523800631) (lf 774706005782396958)) (node (node (lf 102815008776331) (lf 7305658328797149446158) (lf 102815008776331) (lf 102815008776331)) (node (lf 13490512069) (lf 855785090578890808) (lf 13490512069) (lf 13490512069)) (lf 3227941) (lf 138550008840236)) (node (node (lf 88858040197222780681601030) (lf 120958896734228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 52232641372183) (lf 3162463) (lf 116556688949302))) (node (node (node (lf 1646761) (lf 138552827412566) (lf 1646761) (lf 1646761)) (node (lf 134702591025301) (lf 14765211742) (lf 134702591025301) (lf 134702591025301)) (lf 614443) (lf 10603446300)) (node (node (lf 46732801187861) (lf 846777894411108364) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216672799) (lf 846777896155938854) (lf 69823216672799) (lf 69823216672799)) (lf 140754468896988) (lf 918821190637289502)) (node (node (lf 52231030448159) (lf 103363623125006) (lf 52231030448159) (lf 52231030448159)) (node (lf 121509793800333) (lf 104466221760574) (lf 121509793800333) (lf 121509793800333)) (lf 3473717) (lf 8456355886)) (node (node (lf 7046897705) (lf 855768601662570518) (lf 7046897705) (lf 7046897705)) (lf 12691760790363645214744) (lf 3285391) (lf 1135009369000886330)))) (node (node (node (node (lf 1597575) (lf 117661435084876) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 855787293360242710) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 52232909873183) (lf 3383707)) (node (node (lf 918828891447050372) (lf 103365233893414) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416614552) (lf 990893083829141536) (lf 12416614552) (lf 12416614552)) (lf 811091) (lf 12482723868)) (node (node (lf 711652314142883974) (lf 140746884366348) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97926090784102505085681668) (lf 103365904826416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3227913) (lf 94561624244268)) (node (node (lf 855771350710796430) (lf 5903633724897170210836) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14295916691) (lf 140750239694910) (lf 14295916691) (lf 14295916691)) (lf 3162439) (lf 98964502855732))) (node (node (node (lf 122887) (lf 1026938369496236110) (lf 122887) (lf 122887)) (node (lf 11142112670088899674150) (lf 855771900465889312) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 17181638816) (lf 11543814188)) (node (node (lf 2214731789) (lf 6493893502061884063756) (lf 2214731789) (lf 2214731789)) (node (lf 103366643826842) (lf 1153029267484344352) (lf 103366643826842) (lf 103366643826842)) (lf 7852564533) (lf 125351037190172)) (node (node (lf 10268893333) (lf 6789122473134578204686) (lf 10268893333) (lf 10268893333)) (node (lf 109964519030918) (lf 140752253747248) (lf 109964519030918) (lf 109964519030918)) (lf 3277079) (lf 11543363628)) (node (node (lf 55528894341157) (lf 846766899831537684) (lf 55528894341157) (lf 55528894341157)) (node (lf 134705007206549) (lf 1044953867785797712) (lf 134705007206549) (lf 134705007206549)) (lf 3490133) (lf 1135009369000722486))) (node (node (node (lf 79791760605869320014184452) (lf 14227816532) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 14765490330) (lf 12550824083) (lf 12550824083)) (lf 1099005867796758692) (lf 14227767303)) (node (node (lf 10403094675) (lf 140747824267276) (lf 10403094675) (lf 10403094675)) (node (lf 8523341879) (lf 7305739405685070168100) (lf 8523341879) (lf 8523341879)) (lf 1024123) (lf 98966650126366)) (node (node (lf 102265185853578) (lf 7305703364793423233038) (lf 102265185853578) (lf 102265185853578)) (node (lf 15638012101) (lf 1153029269094957112) (lf 15638012101) (lf 15638012101)) (lf 3309863) (lf 112155286749230)) (node (node (lf 11275657350) (lf 855765298430066708) (lf 11275657350) (lf 11275657350)) (lf 135804250415303) (lf 3514795) (lf 125351037190198))) (node (node (node (lf 5033287691) (lf 1135032458745249882) (lf 5033287691) (lf 5033287691)) (node (lf 9002857885867424759972) (lf 140753058873448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315693613) (lf 94564040146972)) (node (node (lf 117110136283283) (lf 990893082486964236) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819316894) (lf 103365233737766) (lf 12819316894) (lf 12819316894)) (lf 1720444884832141406) (lf 10603839518)) (node (node (lf 52231030431759) (lf 140750105985038) (lf 52231030431759) (lf 52231030431759)) (node (lf 120960037978252) (lf 140750643232836) (lf 120960037978252) (lf 120960037978252)) (lf 3359035) (lf 737326)) (node (node (lf 15637749927) (lf 6789122477532624715798) (lf 15637749927) (lf 15637749927)) (lf 14564384969) (lf 3424627) (lf 9298122885732774887482))))) (node (node (node (node (node (lf 155655) (lf 1026922978078392378) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 846767999477399574) (lf 15637815465) (lf 15637815465)) (lf 1558312547588464714) (lf 3449251)) (node (node (lf 1155085) (lf 138553766936676) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 1153012774809681952) (lf 31339772796967) (lf 31339772796967)) (lf 1908913) (lf 98962086723612)) (node (node (lf 954862087049461892) (lf 140750105968652) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825606689) (lf 855775194974240806) (lf 3825606689) (lf 3825606689)) (lf 2105597) (lf 117658348077086)) (node (node (lf 88521357582479) (lf 1153029266276384782) (lf 88521357582479) (lf 88521357582479)) (node (lf 12396576851988690042896) (lf 120960776110168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3522875) (lf 138546921832494))) (node (node (node (lf 1597587) (lf 125358016593996) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 103364160110614) (lf 97318390243469) (lf 97318390243469)) (lf 69825364353055) (lf 3539327)) (node (node (lf 81605370723237347941498886) (lf 104466221916222) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11585104751532957909034) (lf 120958896832544) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 2007251) (lf 116553870327836)) (node (node (lf 1253401) (lf 6124994650483552600078) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 855780691592855600) (lf 125908377247941) (lf 125908377247941)) (lf 3244301) (lf 11543167020)) (node (node (lf 10805829785) (lf 720660612706992148) (lf 10805829785) (lf 10805829785)) (node (lf 12544308436063486623812) (lf 140752253861950) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3375437) (lf 963869284760207412))) (node (node (node (lf 1237127) (lf 737358) (lf 1237127) (lf 1237127)) (node (lf 11879686313) (lf 120957420388390) (lf 11879686313) (lf 11879686313)) (lf 811043) (lf 98964972716084)) (node (node (lf 5436219409) (lf 5903624713299868942348) (lf 5436219409) (lf 5436219409)) (node (lf 139100905971885) (lf 972865486348484640) (lf 139100905971885) (lf 139100905971885)) (lf 16443547861) (lf 835612)) (node (node (lf 12416393365) (lf 990879888481452046) (lf 12416393365) (lf 12416393365)) (node (lf 5973286983) (lf 972880885953790008) (lf 5973286983) (lf 5973286983)) (lf 3522845) (lf 963864884297777196)) (node (node (lf 125906229469349) (lf 1153018271562596372) (lf 125906229469349) (lf 125906229469349)) (lf 9002984002601856041108) (lf 3342681) (lf 116553870327862))) (node (node (node (lf 1253509) (lf 1135023662786642004) (lf 1253509) (lf 1253509)) (node (lf 11363716796102272647188) (lf 120959433654340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15638241481) (lf 835589)) (node (node (lf 14161207443) (lf 1153009474932572172) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 140750106165284) (lf 34638576148511) (lf 34638576148511)) (lf 1711436586065756268) (lf 7527109338470707314718)) (node (node (lf 156132597465100) (lf 846777894545326094) (lf 156132597465100) (lf 156132597465100)) (node (lf 6107553867) (lf 990910677626060856) (lf 6107553867) (lf 6107553867)) (lf 3522861) (lf 12482723886)) (node (node (lf 3825541159) (lf 1153030366190682132) (lf 3825541159) (lf 3825541159)) (lf 1108004270019068102) (lf 3539301) (lf 1032246)))) (node (node (node (node (lf 548875) (lf 1135009369135480890) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 846777895082197014) (lf 3959791659) (lf 3959791659)) (lf 16980353229) (lf 3391869)) (node (node (lf 80999653353768227677749252) (lf 103363489062924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 990888685782564896) (lf 34638307581975) (lf 34638307581975)) (lf 958563) (lf 116553870131228)) (node (node (lf 84022336846697872777953286) (lf 855760901323079692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 846777896827027504) (lf 4765294659) (lf 4765294659)) (lf 3416479) (lf 1134993975838195742)) (node (node (lf 105014032031895) (lf 120955809169422) (lf 105014032031895) (lf 105014032031895)) (node (lf 5839167571) (lf 17181671612) (lf 5839167571) (lf 5839167571)) (lf 3547567) (lf 918833286070501428))) (node (node (node (lf 172037) (lf 13691240524) (lf 172037) (lf 172037)) (node (lf 96768634421388) (lf 120956346040342) (lf 96768634421388) (lf 96768634421388)) (lf 14832836769) (lf 86870478667806)) (node (node (lf 86871083442310) (lf 118759873077336) (lf 86871083442310) (lf 86871083442310)) (node (lf 11585104751532957909034) (lf 855771895499833376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1728691) (lf 8456355868)) (node (node (lf 5972893719) (lf 1153003977508569102) (lf 5972893719) (lf 5972893719)) (node (lf 8412670172895966150788) (lf 1153025970023153712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3244303) (lf 837764097147093036)) (node (node (lf 2885984291) (lf 120956615032852) (lf 2885984291) (lf 2885984291)) (node (lf 121510330785989) (lf 8560262135479863541828) (lf 121510330785989) (lf 121510330785989)) (lf 3178833) (lf 138550545711156))) (node (node (node (lf 598023) (lf 125352782102606) (lf 598023) (lf 598023)) (node (lf 3691421747) (lf 103366442303544) (lf 3691421747) (lf 3691421747)) (lf 107598678076773038304280644) (lf 98964502642695)) (node (node (lf 10805715085) (lf 6789077436038792790028) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 8560262115688654241824) (lf 1564735) (lf 1564735)) (lf 2023543) (lf 6862963501421172195358)) (node (node (lf 14564139161) (lf 1153011674090078222) (lf 14564139161) (lf 14564139161)) (node (lf 5973352521) (lf 855785089639366712) (lf 5973352521) (lf 5973352521)) (lf 3277089) (lf 1135001672419590188)) (node (node (lf 8412526037914533249156) (lf 990893083023835156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 52232775720983) (lf 3473755) (lf 8456355894))) (node (node (node (lf 1646737) (lf 117656200626262) (lf 1646737) (lf 1646737)) (node (lf 103916265447589) (lf 17181130832) (lf 103916265447589) (lf 103916265447589)) (lf 893003) (lf 837756396002066460)) (node (node (lf 1220629) (lf 792710505600253964) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 792724800190939174) (lf 69823216705567) (lf 69823216705567)) (lf 1711436586065756268) (lf 102265185058846)) (node (node (lf 52229017165847) (lf 828740403070435342) (lf 52229017165847) (lf 52229017165847)) (node (lf 59928820162573) (lf 140752253812792) (lf 59928820162573) (lf 59928820162573)) (lf 3244337) (lf 117653516173358)) (node (node (lf 7046766629) (lf 140752253517844) (lf 7046766629) (lf 7046766629)) (lf 1108003719927611542) (lf 3391851) (lf 918836587021303866)))) (node (node (node (node (lf 1204357) (lf 116561923440716) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 990893083158052886) (lf 1417261) (lf 1417261)) (lf 69825364451415) (lf 3506557)) (node (node (lf 112711552868493) (lf 12617728099) (lf 112711552868493) (lf 112711552868493)) (node (lf 11511025036863824265240) (lf 7010591498306157215776) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 974947) (lf 918836583665713180)) (node (node (lf 118207768879251) (lf 140746884251660) (lf 118207768879251) (lf 118207768879251)) (node (lf 55530505150531) (lf 828759094768107568) (lf 55530505150531) (lf 55530505150531)) (lf 3383707) (lf 138549069316126)) (node (node (lf 855771900802187414) (lf 140752253468686) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 6107586579) (lf 1153029269497610302) (lf 6107586579) (lf 6107586579)) (lf 3260741) (lf 963869282075787316))) (node (node (node (lf 1220741) (lf 14227767374) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 140747555454998) (lf 26941189316623) (lf 26941189316623)) (lf 14765719712) (lf 10603446277)) (node (node (lf 2214731791) (lf 17181409379) (lf 2214731791) (lf 2214731791)) (node (lf 104466222637234) (lf 1153025968949411872) (lf 104466222637234) (lf 104466222637234)) (lf 8389566549) (lf 117653784674332)) (node (node (lf 3825475609) (lf 84671925567502) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821732469624815622) (lf 140749300170800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3162391) (lf 918828890439909420)) (node (node (lf 1351717) (lf 7231844334202947633172) (lf 1351717) (lf 1351717)) (node (lf 134704738771093) (lf 140750776565830) (lf 134704738771093) (lf 134704738771093)) (lf 3342673) (lf 954865381221548086))) (node (node (node (lf 335897) (lf 138546921832526) (lf 335897) (lf 335897)) (node (lf 12148170915) (lf 120958628347960) (lf 12148170915) (lf 12148170915)) (lf 134155989721284) (lf 1089614)) (node (node (lf 1204243) (lf 855768600991481868) (lf 1204243) (lf 1204243)) (node (lf 8523341883) (lf 6789194542823244169252) (lf 8523341883) (lf 8523341883)) (lf 7986798647) (lf 837756396002197534)) (node (node (lf 837756402512576650) (lf 990883187016384526) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14564270279) (lf 1153025970560024632) (lf 14564270279) (lf 14564270279)) (lf 3326245) (lf 11543756844)) (node (node (lf 92370185240710) (lf 103364025892884) (lf 92370185240710) (lf 92370185240710)) (lf 65427317907479) (lf 3277151) (lf 117653784674358))) (node (node (node (lf 7379454317793767374980) (lf 14362329174) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915996881045) (lf 127558114033768) (lf 103915996881045) (lf 103915996881045)) (lf 13355992207900459745322) (lf 86869874556956)) (node (node (lf 83417800140907063963435012) (lf 7010591487311040937996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216607263) (lf 8560118003799113007142) (lf 69823216607263) (lf 69823216607263)) (lf 140754468896956) (lf 112160789856286)) (node (node (lf 34636696838159) (lf 972880883135217678) (lf 34636696838159) (lf 34636696838159)) (node (lf 14765629636) (lf 104466221875262) (lf 14765629636) (lf 14765629636)) (lf 3522869) (lf 14227767342)) (node (node (lf 11342766245) (lf 120956615049238) (lf 11342766245) (lf 11342766245)) (lf 1549287205854838808) (lf 3482023) (lf 116560715481146)))) (node (node (node (node (lf 1204363) (lf 963882478899740748) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292748) (lf 882808891124514838) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 69825364451359) (lf 3408255)) (node (node (lf 918828891648401540) (lf 103365904982064) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716906541208) (lf 828750298675085344) (lf 101716906541208) (lf 101716906541208)) (lf 811059) (lf 102263037575196)) (node (node (lf 7895918115861830975622) (lf 6789068429939049660430) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681079912863791333380) (lf 972880885416919088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3260681) (lf 11543101484)) (node (node (lf 1318945) (lf 6789077440436839301140) (lf 1318945) (lf 1318945)) (node (lf 14430134467) (lf 990910678028714046) (lf 14430134467) (lf 14430134467)) (lf 3211591) (lf 954862083089530932))) (node (node (node (lf 188423) (lf 14362001486) (lf 188423) (lf 188423)) (node (lf 11142112670088899674126) (lf 120957017735200) (lf 11142112670088899674126) (lf 11142112670088899674126)) (lf 140752254075040) (lf 98964972404782)) (node (node (lf 3288473613) (lf 6789041407241773760524) (lf 3288473613) (lf 3288473613)) (node (lf 104466155454618) (lf 891800692518862880) (lf 104466155454618) (lf 104466155454618)) (lf 7852433461) (lf 737308)) (node (node (lf 10805780631) (lf 846764700405596174) (lf 10805780631) (lf 10805780631)) (node (lf 963880284776317062) (lf 140749300285488) (lf 963880284776317062) (lf 963880284776317062)) (lf 3293463) (lf 94566456344620)) (node (node (lf 88253503491431971867082756) (lf 7231862348601457147924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 134704470204565) (lf 14764720208) (lf 134704470204565) (lf 134704470204565)) (lf 3178841) (lf 102263037575222))) (node (node (node (lf 1187975) (lf 125358553464916) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 17181409434) (lf 1482805) (lf 1482805)) (lf 134155788124324) (lf 116556688949255)) (node (node (lf 12013707411) (lf 6493974566855176880140) (lf 12013707411) (lf 12013707411)) (node (lf 4228243487) (lf 828752497698340900) (lf 4228243487) (lf 4228243487)) (lf 1040507) (lf 810734802801426462)) (node (node (lf 102264984453258) (lf 792711605111881742) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638143177) (lf 891813887597920312) (lf 15638143177) (lf 15638143177)) (lf 3375405) (lf 6845546542)) (node (node (lf 11208507526) (lf 990896381558767636) (lf 11208507526) (lf 11208507526)) (lf 119311441649815) (lf 3375461) (lf 737334))) (node (node (node (lf 9597722763) (lf 835674) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 738678305187987488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8389501005) (lf 11543085084)) (node (node (lf 117110136316053) (lf 1153022669072302092) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564830) (lf 972880884745830438) (lf 1564830) (lf 1564830)) (lf 1720444884832141374) (lf 1134993975838097438)) (node (node (lf 10551960982613844549646) (lf 990896381156114446) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 52232238784583) (lf 120959568150598) (lf 52232238784583) (lf 52232238784583)) (lf 3391803) (lf 138546787336238)) (node (node (lf 11879653541) (lf 846764700942467094) (lf 11879653541) (lf 11879653541)) (lf 14564384921) (lf 3473779) (lf 1026922976333479994))))))
set_option maxRecDepth 524288 in
private def p18004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138c15644ed89ba13b2282c4df0a09101e270840688071384201440589c21012204c4e10811114622084508443120c1104c4f808e313a04cc0d1013130460258c10839b07dc0e64c0983fa302219fc037067d077e02481de867b012c19e433b80960cea1a0c04b0681077602481dc813b00d404e409b806a026a083c037020d040e01b8102820300dc08040ad808a02b2058c0450161144601b8510823f011c08f4121808e0482092c0470249048e0238122815f011405740ab808a02aa04fc035013d041601b8104823b011c08e4109806e04220e5c0390395074601c81d0839f00e40e7432b80760caa194c03b06510cbe01d832e865b00ec196433180760cc25eec4dd17b931a626e8c688a1314240094c6f818e0d14629439f873e0e840154c6d95562d341838b2498d711f40de821c98d3138426f888498cf012c1f4487389a2134c4394c65930608dc5844c6387320f1a630c90d13be05845594c5f82c2236262ec9ed02c224624a0caad12820e0455744d78032006c0ac44618886135c0e9846089ff137427f44ef89ba13ba62dc4b508f213a626e84e88aeb15d42b2c5f70ac931661b38bce983f084460f44eb89ba13aa5ecc21117b1304e1c98417080913fe2748c1309fd315e20b84fc91ab28ec0b088d487b30f642584c5584863152148c24f05260a422b1c56309453156106823c8bc717dc2f1451d8c0a147402e45518b6e06942c4855098a70e2c61dcc3b00b9312602e8c49037d16fe2df85378c1214da625c14b189517ee30885fb094514ce305853298a303640884c4f828604722bcc6070af117f630385fd0945170e30285c2985b152c295c6090a5521b66278c2d10d9313e20b8421109117a62f485828b6316c4292c60b0a4931360a68c4b81a601da624c5530a35147e02e851f0b8930ee61d851c988f170c61dc6050b6530e629785558c0a15522e8c14f00ed05762698417072610142e885dd0c4a14120adc15d003e056a616c41b10810f260f581be87870f0c25383c89837120427645878b0e163c2e945e189c6178230dc58f0b0d17a62fb85e88afb138c1748c1a89ff186c2be82a789be13fc24d82a6983f138c1688c1a97cf13dc25482b6979b134427e475b97da30b22e4c205054515ee1ae80768a2f147c02e44f38bb215ea1f6c3fb188d088e1f682230c1e2f12111c2230f5e1ea427083ed1876183428b85c909e51c8e5f684fc89e71384203840506ca30e2111c7a90c1e0fb460f840f081a2f3434487910f4217241b285170b4e177c11185810f5611ec18d8373011a2f9c391422387da1ea460f8bcd0b92145c2d3855f081a1e84207879106ca1a2416284f30e4602342418373062a0c6c3d5845f036e088c121875a8be317c423b4c1f8c1e0fb45e2450189ba134c280460f983e1ea2287c50f0c1d2f36270840f081a1e443d08365179930e61c88c38988f0e641f54c458c3a172260fc3ed0a0e1ebc5f684e1183e1ec2616c4e1185a101260fc3ed183d140e26f85028b17183c308858a988713542804bed89ba186c30f85170a1e18342e58bec9883038c0ac4c1f983e140a2f7c2e10bdd0e6e1cd839d00550fb63d487b108361e6a1f4c3ed09560fa261fc4df09aa0bcc27f44e789be139c6108c3d89be134427f4c3b89d613b425b847f18731e8420587908bdb145c2f684768a27144c2e84c3788fe30d620d84df1866139c30685170b92186c5f14c3388360d9c26f848d092213f45f48402986318442e54be997d2172a617c02702b130b624c84fc9857134c21084fc8b5717dc2d54c29881e13ea613c4df09fd3096260845898472adc4f1816112213086609861a983f0b743c44c1d842208f260dc253055d13f626f84fc9833103460bc4c309e930562e48c138c3a18322b5c5f70ad5147e2fa851e98230c4419e41d980920762142c03903ee06c40e7427b84f612a414241d7809207e40eb4099806a08a404c4c0f8a66182c2a640e181c2037c2584c0d84aa0ada605c4ad095e0f9a560cc0b15820d145634acf981a2b3c1a88ac6981b0d4c1a78aca98170d1c1a78abe98130d640ed41cd83620732603c35506ed30160a7835f180500060078001074a0c720edc04903b5300e02481fb00ed0cfe06e810083b7076c014833e9803052c0d54bff80960d6403b4bfd84de0a625fdc0dd04e604025fcc22d17e52fde159815697eb033c0d54bf3806a02622a9c60b0aa52fc60fb80490362076a5f7c04903f207722cec6090b3913be30684ee97db1014203849108de13ba2f0c2ad094210222d4c233045a0af404080d1013508860de82208b03130427b45638bfa181c2c0451181b6041a110c31b0976023422084510bc214442b185a9044211d41b94beb8c3a15f25f4c50f0c3d0886241822097af110425e847d17ad2f9e220831b09760dcc2288087036e08ca5f2c53b0c0a14ba5f1c4df06ce13f424c84028b1b083c15545158a2a16325f0c1c917bf0c9c22f4bdd897212042744bd58552124c5ea4bdb8c3e15fe308857e844302341104bd984a20a9a5ebc1bd08a12f56155847109d12f4e26f85cb0a1e187c27e4bd18a5618242d745ef89be140430f850f0b960d9424185ef093a100a2f7c4df041a13fc14ec4770c3e18442f7429b853a01c414d4bcf89c22f361c88402979713841554bc98c3a186a5e3c08d02c9) (ReplayFast.packedGroup 6 0x11561f2804112b605044b8865d0c960e941308987129e11541964d73808626340a18d7186ae10026b7c1211297009c19d445d8082256c021898d03b200940d983e302410f961f2894b0082256c021898d08ba009c01280e503b20f8c03a833a88bb04fc020895b00862634090811d07c606240d9898303b207e40fd8965060225c21f2c043131a35bc22e83e387c60f942584d6f8082256c6b781b31ae234044b84d71860e075c4b24d6f83f207ec4b2830712e11176020895b00862634308898717e230244a7845d13361996226866483b701cc03881da9adb036c09e81209ad706c40e54411898610426b4c0d117e5359e12d82b69acb05140804d6388be080c22b4d618196306a6afc14b0545357620185130c4a30aa251c1bd09452f4e2698bd29ab730542044d59849e13642904d5795162abc1808a9898af134c62b4d558c36189c6134bdf898e2f7a6a9c2dd184d35460d383ff0879353e2f6855e9a9b06a421e44a39a1e093c2514d4b8bc6173a6a4c35d0661351e2838c889a8b083c157468385ba1a0a6a1c4ad057935065e48c26822f009400f811719fd039e07380e5096134fe0658183035534f61d9829e9a770e9469cc0d901f515460628551070d34de12d82bc853f05140814141828207ec14f4d35805a03042864d33804a00840af4d318296032c2bd4d2f8b4a1502696c2d305b21efa008c10f002207522eec14b0bb934ae0a782a0852f038c627405180a2014c14b4d2989e60a5a693c0e901020ad40af4d2588a60cb2691c0e90961348606c80f89a3f0f7c0904d1d81ba040a68dc081013514b6292852c814f01e40534d198766040a68bc07f019202aa153c4e31a2a176c2c18623054d345624b849f1a27309c688cbdb055d343e127829304c515ee01d857a9a1b12ec25e87a08c03132c1cd83c68ac7158c3004d0b817202dc5454d09818a02ec49d4d07805e00cc01889be9a0b01cc03a82a099f301b467c4d0380da01ac1514d0182820a8267fc39f07d533f625684af07d533e603582a08c230d543084cd999f2336267dc149021133e625482bc99ef30842764cf5984213aa679c0cf013d33c609f8122815f032c0574cef8a6614e2676c08102b133ae041815884cb15cc1324ce9898a0b0c27b4ce7897e0a4c1278ce581ea0992671c1ef0a2d331623d8cc499c309441544cdf86ca0dca66ec0f50755336e622854299b30b1427b45b18b62024a66bc47f09d93356071811e99a702341b942f585ea17c2668c475055d333e17b8502999b12dc2754ccb898a13da664c1bd04c5331e1c88404998b0c6c2284cc383920a0a660c2b5096131d62648c74997f120410e4cbd827a047265dc255057908f60e9823c8573095415c4cb997da14125f0c4c717c132de25c84ea996b14843064cb386220f1a658c253055132be0a181228a9315242e944a38aee128a656c1fb03b932ae121830a99530e641e24ca782960a82652c25504fd32362138c8c994704fc08e4ca18392117a64fc46f09d1327612882ac99370acc17d4c9984aa12c264bcc3b0711325628986250a09324e25a84e89923185c647c54502c93236171850297a72f4c201846f09d2308427e458f8b1e16ca645cc2109d1322620784f4990f0e641e04c8583fa076214cc1470531320e18e859b00b9320626084f498ff038c63ec141023931ee013833c8163020c0584c7981c20402227c47b089d31de207843a98eb072413e4c6f890213a25d9c31b17653146285852c8227044c625c5370a19310e2638456864f102c193839907f6131c1e04c1b810602aa609c47f09d12ff660a84ea97ef11fc5fb8bfb982a13a2208c41109e92fde1c9836508052f8e0ff81d097b30d9c2014bd581c60472227c31b089d2f3e06680ae8c3b08342ed461186220cea305c365179d18260218c6e8c0f080414f45e186ca17820aec4e302b9181626e8bd48c07106c5f1460189c62f622ffc03f18a117e61028c4a8bef137c609458d89c616321e4c031079117d626e8c1a8be3137c6214001869600022f5c14717f517761008bfc8b6b02045fb42ab89c60aaa227c441089d03de01780f6838300c40e041bf806206fa18fc033063d0c76019831c864300cc1904093805a024a047c02d011d02460168090822700fc0894111807e044208ac03f0229043e01f810e81f700bc07d40a3807a028a053c03d014d029601e80a4815300f405441d580820752191c033064503e601780f8866b010c19a433780860cda199c0430665158630885608a43187429045978bea165a2adc5f50ab514a62fa85288a6317d429845a38bea16d22d0c5f50b45165630285948ab318142ac453b8c0a14ea2c7c6050b4115de2c785768acf163c2b345498b1e15222a3c58f0a8d16f62ee85bc8a8b17742a245db8bee17c22b9c6070ae516ee30385ba8b1316242ed459b8b12166a2e3c5890b8d16de2c485b68b4b16242d245d98bb217aa2aec5d90ab9142e305850a8b27182c2c945098c1214222eac6090ba9128e30184a28be7180425145238bfe128a290c5f9094511de2f9847680bb148c02e451b8a42017228cc51b00b9143628c805c80271434009450b8a16004a639c31b08f612ec1b98087046606dc2284c71883e0bbc15484a109be0aac23a849b0a0a172e30f86110b96100a157c4e3055d0aa627182a8855b)) (q (ReplayFast.packedGroup 6 0x38063d782930fc937fe600806d194d352e25d831b1a9637f61c88dfa98e7178c2d58c729bf70d94204452d8a5a029a6c2cd0f0d2908ce6c280810465352e6a584509bdf034404f4c5798ae37bc1944c2f804630ba6fcc06f00e606aa6fbc7b105261f9a589c0d303552a36589830106062a325adcb67139e0e945ad4b1396260c1454d4df5872210226f9c047008a066a6f8c88310aa105443b4def98ae01d41ae81cb08b137360138dcc9bdb0a841404deb80e207ec081828098af117c6b181ca8bc3134c42d447786ca11dc2ed861b0b9e17822e5cc570726105c2e5409d810202726f4c7d505ce1c123dbc7b705ae0b443ea47b78ff20b743db411f81b6047a24dc49b184d379e120848a9bcb00e4034803700ce0a8413d4de3838606d26f0c41f0eb534de6ec8d3698d7090c1068c6a9bbf0b5c26a8c8a9bbb107c2814dd9804200940ac4c8b9916309a6a2c2511a890a7626f829c9b8305c46e04c0f8262303a082c147020915f626a857c9b930d3c6e44dc786a6371a08bc067022d32f606d8cbc9b9f094c6ec451b817e146a6b5c0bb1ad50f4609783d08ce702ec3394d31841234c269dc12f1a75114e0a18dce879b080c1e640fd8406114a00bc0fd002d09d61ad82749bb70d6419e4cd9858a3362053c0b5014d342e05d8d0a9a13031c68445ff825217fa2f5c0370bd5167e2838c1880ff01fc2cf4d77828a3472003c03d000d35d61aa8d769aab03246ba4ca189923282608c3551821073601c81cc8afb0ba46aa857c9bb3083c17482ae853b110c14e8c3c90df05ac0b7896e84b309644374dd782c22722665c5850a26102207cc13501f10b1e1638cca9bab106c2034dd38b0e0ab2689c4711a25174610285d09ba307fc0e54dcf87c204826e6c459065936be1a780c70a190f361ae8dae809f0f3402783cd06fe0cca6e5c07500de092a229c453039d37261c183869b8f07d409d851c9b8b03446dc4bd1816a01e41c18d6b17a20e1a437c25700551c2e23f836506e1108e211870b0e02105438844238846210c20e886e8847108c20c884a9b8705140d54dc1816e14bc17080a89b7f0f0c1e084cb067d36f62958537014a002c0874495892e125423b4dbb819e36e60408bf2810b02540424d2386920c3c1bf8d9a9a4304a469045c58a2e17141fb40eb81d6348a048c079016a02426dbc30f1b4536d61bf8da29b6701c403681aa9b630d5c03b4d2f86d20e1a300c5170a9e069200bc01f0036005c0128600866f34bc19b4daf88a611aa6d6c1831a2d157619b855d064136ae1ae832c9b53115c0e74401829e0d7c200409b819e026a6d3c0cf17e5369618883550651368e1a283329b4301e405a80a49b3f038c0904d9d80fe032404d4d9b87aa0cca6ccc20317fd365e1c385b30b5e1654295831d001e02925fcc08117f1365606e8d189b27005c00d8076802b005400c807681c303840814d91868a0dfc1c3427586ea0ec4194426b841211aa082c10504d609d42584d6b870605cc0524d2586ba349260dc1f71ad519de0c88c1a8ce701e41b680928ce3103427cc4c309f116c63388673083619da2cfc0c917e500d601a80cf00ed0e261a480bb06da01e42d883888abb164c2cf43d187a2044228dc21b012506b60d680410a32146c2a9855d037e090c0ea4ce38052073a288c031025e00fc1a98ce281f3144407c4d19829234626c7c021015536360f181ad0381362e035806f0801303e0d28c0f01f13626019834b0a2d361e26284c1039d3616116823301a2026a6c1c3b31af9360609480d9021d35fe01c8035046535f609e80db0205076e18781da989306b46244d7b8032017c04d4d79840a0a826bac07f015935ce29e81109adf04fc0c481aa9a3f0514084499b8552058c2a28584930f04442df83f283b70f340ed494f81ba041a026c13d0099248e00f809a8cbb04ac088464b86be11aa322c7a905261f7a2e3c1470211147e30f857f0551117610081ce88ab12f4226826287eb0e0430443bf876633ea003c03f000e24ba13cc51f07e5076e1a7837f0666163c1c3404f87ea16842e240078082256c021898d009e076401281b3000e0f8c0ed8120800f010c4c6804112b6013c5f8894f000e09e4263814112e20efc4cd835908d50efe2638665130e192c1df826112450fe60a18d1e809f01044ad8bf1129e01044ad81fb12e201c4003864b04c2248c026c0db0201001e13c804112b6010c4c684cb000e0f8c0d981de800f09e412f83a3000e01341fc80ff009e248c2e0853301f50fe622a80431ade2632027c27907460134027814307f2264a22ac27900ea01cc265845c87cb050c1ef8d7084f30f94021898d0cba0f7c4c98d7504f2248c2e38987062235dc26484548b8f09e44918043131a19741ef8993079601044ad83a50b8e19146b98449050a253c130814112e1171e1d283cb000e0134027825f01f6144629a85c707e509e66ba8043131a0f94020895b0a2209e4264894f1aee261c332899b03fa11aa6bbc311065935d6021898d0cba0f7c4c983cb0082256c03a835906aa2fc40ec899b130e253c012844d1ae60e94491829f087935ce004804d009e0fcc19085970b891976021898d1ae6264c6ba807306aa04844c380db0cba248a6bacd73132635d4090813f087935d61f2802701b6248c22a84c9065a261c32ec3a50cb9) (ReplayFast.packedGroup 6 0xb6c16886f29d4f032c6e14ea585660b22751c2710b8d3a861bc84129d3f102c04f4e9d9c5e2192749ce2f10cd13fe1b384fe9ccb04fc0d547b38f661b3407a88669c37131474982a29783386c30f4a819502239c10d8a92972b0e945ca45618ac215a2132c26509d12ee67328e88976f2efc4ca8381177126464c88385176d2eee5e08bbb070226626ccc0391b31252e1ab83f907be252a148c4d505ba0a4267bc48105c233dc6134e9b8c1a2f24725c2dd1879339625c8e4b19c9314662880a49d330c145bc4db1809636c2647c08d191e163271ac0f51c690a76107848305393a5e25f8ce48937126c1544e1b986231d2480c1611201334620b839319a2187c2824d1187262f62313c4d10a09100e16b841709a60e4c20186271c3513fe20e8406892713fc74b84931a213a5e613848d09fd37b616a8ce0992711ec6494deb8a26189416b850284b7096c15f4cb58c3e143c2fa4c9186ca32d25eecc9117b937562a2861684031314141827f0402329a66dca2902d625f2661cc451792101424c8504996b101c66d8bc697a70e4c20b8bd298eb0d9c6ea4be1897e03d413341478582381c12a8cc318ea2f840a340698942126424882d71969019e0cb8083033500de2628069007200dc0338dec83ef07dc6f541e38082078a74ac4a1080511f6220847c8bdb138c2f64e93894e12941ff811907d535860c18d608343068404581649d23068c5e34c219842309a5f4cbe91d1111f623e861c8be30b742f84e8f85c2140a5fdc41d17f53a3668d823089971d841748766843311d410c44c981a2346a262c4c9098a308474684c50996132423c8e8f186a1f2a747cc4909953a3626284cb0966391e275860d1792325671b8889184d132e44184c50996219426484790966391c27444c5898a22342628783192a0bcc3f24c95898a2204265886310a60e4420d8367192a1f921d5c39106360eaa64ac40309aa325271bc2dd0fbd222626a87de910f0b743f244c989921f8426488870966222471b8e8b89aa0b746a04ddf89aa377a09ec13d18dd221e26484c5110d2f6e7338bdb05553a2620d84fc9d0f105c64a85f681430b7c050421984320dca742c4270a053a0e0d18a409d03056c53c4e7f883e29ea2e5c3650b9539f620b8bf69cf70d9c2e54d53898e11622fdc24f097e17ea624c4d51aa51566171869e83c7078c62440118a7615640084e7980f2028a73bc2291b8939d61b48da49cbf2ce44e383a5166137760a2833e9b93097415f4d31860a2d5a027c347009d33161c9841517b1000e4c3800304f1317628382c68bb70d942ed42ef85de37725f3c0bb1b91045e030811695a3134c72f478f89763312227c4bb089d1cc61628be68db7011469841ad806206b22fecc5d15a111ce39882c70f1d0b9e17386da855b17342e985fd0c3611cc1564e73898a3222738c311065533462bf8c3119a1261e097898699a3334420140fd836203f2734c2f903313986734841b1cc137766388bdb1bb9189e30d8627082e1412737c39907f60fa41f584a51cdb30441e34e6b87f610e2669c3650906334a734c41b0a09397e21085049bbf094c1748dde991f323c2c24de787e210f265acd13191511b61c8846c9843308462d446d9bce11b464545e9888232d462d426584ca184a230cc1f0bd211822f6c2110bd93836271820f06c638320fec1fd03b9379e26e8e5e9957020404d49d58bc6159422789d508c6379a2f6c3630bd9327e64f8df498b3185c65b4bfb97f631625a8cbe501490a9e24182d7041e0a9a2c5ca8d16a108f6106824304790a9e1b182a6827b162c655411f827a047a733c2e1184d39965f48e638836316268ac4df1a29377e6898dde9ca7138c2bf8e529cc32fa45ec4d159a2a397e2fe8621184d34562398d149cbb066c0cb8083015933d61708cf5184d396e5c58b7d074a276272cc079016a024a72bc1f9049527be56989ef02c2246a72acb9112fa05e45144e539c8217ea728c97f145605ac5594c4b98960442713c5cf0ba615942a3861b1c4d393e1ad83309797083c16a8bca9c9b00ec01c845e8e53389c3944e2f9c5e220a725c4eb0aee1862655c2d9195539261838a4e9c5f38bc25b84eb1c8f18346228ccb10a93916106824313a9390e1a985c49c8311cc24f82ae9c7f0afc15d8255059938f67148b149c77113418f4e3986a2147271bc60d09d5156e5f58c45072238720eac1d50ab614f2714ce29165538d60d181629c672efc2188ac89c630c041838ab29c5f141c4464e2d8606058a715c06b12451fa665887e89c530c0c54742ab85a608441554e27841e2754046858d060a0592658c2d11961389616982111795388e2c382aa82a30ffc0a84e21988a37f270fcc310afe38762048e1b88ea0aaa70cc08102bd385e00f81029c2b06140d54e139bfa336c0b34dd39ba637f2708c94f1afa065a6f1c2571bc5383e1ad832899970e441b3840897970e441b28ccb1795330e2648cc2954f05cc54b49d5811a120c10f417f80e201ac12540a18346028420e817e920727544818161154d23b64768a8902c2270a706c4830bb527fe49f89ff02f22aa2705c947140605e45684e099c12289c0b9892a9c1305bc0b5897a90df21bc54f89fd02f224f2437c86f143205cc4944147828e3472703c25505820af2702c2c11819380e1c8841d17b1))) (q (q (ReplayFast.packedGroup 6 0x34260618d08964f2c9c6844d4582da05bc5314b27818e351256cc1ed03ea2b62545c6690a56029a493c041007a249a024c04903f201da542c96902da24a2541c03d1259275e099813516d5257e4da8eba91cf030406288e692772a0c54248ef808a275a173c2e70ec9237e05a80c112bd230646080bd018a23ba460c8df01822a2a45dcd4b127602d446f40b7816e230406080bb1175230647080b5128902de05e80c5016e2302588cb1106062c9a685c045019201da684cd0b1a12257a6adc1ff040a0a026a5c0bd016e22f2500c1311401351605c89449a63012c1aa807695ef02e405f88ba940304d40948a00934704ac09c89a295e317fc6778d208327064c65e41e38276078a575caf115d607cc0f28af695d72bc457581e916312bc60f381f503e22bc2550caf903ca2c6a541c1e903ea2a0a542ca8503ce2a824c6c1f51c71235633a808d0da51a3e0468cde8d1b23544d5400b846e002a2d0c3850b411a2e49889f302f2290233cc18b015d0b461a2837f0b410abe5dd838306fe2632126cc5d0d160b44126859f1a6219e4347820f055e1a442c285130d2a398c3464d318b3e0b4436584d50d661afc1c88e610d591a2e12a869c85a30954168868b05b21a12168c2d10d25344e189802a99bb12fc66e4d0f858a30a2686c39308321012249c20f0925330e06e8cec8b8b0d4c0fa85c4993f0d146cd49b5826a04e409d89b497fb0dd468d4b958362075a201cdeb08052dee4388221103d235e4d68a3d02c2235a572c4170c15270607a81bd138106ce0d981d888fb2e544ef436386c611f24ebc0cd00ed12ee25d84bf0f5924162d8841f084e1aaa354c41708361aa22b6c56d154923a648289d702c22aa23b4cb7b13ae0e945c446478f461d1432387f88daf05ec4fd42ed806600c401688e885d70b943df82f70dc10ba63b482e30dad0b9e17482e685cb0bb417282eb0dc9274e6c781d8802b00546c9815e920327e40b589368073083c241803890bf023470945bf84aa0b0c15e456f95ca2d0413089d28adb24044e944b7896e327a2aac50719d10f2620f82e31c6a330c2a1425385ba13541298e8b1a26183427642038406082414040a39a1a1eac25f885e801b02e42b7856d0aaa14ac1e4800d0145126609783f70b7e15f224ac41f0809123610683651c8a120c2b3849483ab3a5c07a8e2c8023123424c8bfc80170794008852f0146002c00681d481530e0c05444a183fe09f2154c4a10551304e7118cca937f0d946ad8c128bb713842ed48c9805a00c4019802f138223241ba89be99ff0b5c613861f0afe143c3024ce585ba3982668c2dd15a133260d381a900ed329625c8e7c993300c401984bd08a1320e2768c151989051e1608e070392051c1194c4d83ba077c03a8029067900de01b8db084b300dc12c45d1806e1742602c03719fd0e7e01b839e8bf300dc2fc439b806e0e6a601c03718052ffe01b8c048b5300dc5ff44cb806e16a2015c037005501de01b807685e7132c17982ed0f752ff65fe8404876f361c27b410f825a043a0e3c3b700e201d40818109004e071c19644658292119261ac4d319a1078e01881e297f712dc5fd421988e20862616c4d31d0d137625a84dc83ef13140fb42db85ba0b6a1d5c4bb07552fde23d8d4a81ef04a407b49d5816a39e24b0c4c51949255e2628c9884fb131413e4283898a0a0a13fc4c504fd133626284cc8bd312ec4ea41ad83d606b226ec4dd0bd1231e7188e2886bf00dc1af8207189919b66b58c2d0cd903de06c80f68f6f089c6e245a182f204a406c83d5066635ca15ac2cb059a0ad4140c4c505010eb60a483ad08c90cce29885a1014a003c19943d181b20f42336c173034919a601680b50a19198e1b4830d065116d6071818f0b69196e25b885c8ca700bc01688c68ca308e411b8b048c9325844ab823512fd0e761ce81588c8f0a9443081bd0c8e15c45f587b71a89191e43084bd1a1e1f52321c9d902c2241a320c023004e057a31fc63f156e0c04551463f860e34c231ec34b063918a6097812d16cd15f6097811088ef161430d85130c32102423784ec88db02ec1c080a888bf00cc1b68349190508461c98408807712f46644037806e19b201cc4e108ed00de01d864300720b8401b846d1cce187c2bf86690c923794161858d0ca500ee2368643007200dc73386230aca31ac22f8668807300e46bf863c807300dc334863d058a194c32182110afa194201bc037007600e432d446d89aa194201bc0370ca1074e0e98290806f00dc23686470526093c672862888db0b7426a84b708da093c67a863e806f135425b8663006e33d43204663896e377a330cbc90ae1195e25a8bf688bf39343314113807e044a01bc255006d00ee331865708f230d43304039807200ec263845e959712941e349ff9c1227fa55cca7f1596113455c4ebb826e2732738c31b17ad39362608e4c9b9b0d5473845d985c60b543b4446599f6131407043b780e201d40848103098a37321d6c3ad076e12c219bc2290599015619b85fe80a7015402985d908c907560ea810e9d73033433b4eb78b6e0e2a75ac2090af5311e1a78387188e0fca759c3cd045d3ac61dd8d769d5f033c6e144e788f212d42734ead845e0b3270bce1717e53a8e1d98ea28b93052c2e44e1582963852755c14b16253aa6060851885b7) (ReplayFast.packedGroup 6 0x188c30f857f1c8211cc706874c88e70b5c568861f0afe141c739825f08e51086210825f0a0e39cc16b8ad10c46187c618857f1a2239042f68e0d1029057616b815d108d11ce2398dcf0f811e2e1c88aa88a3f141c27a41d58a3e219442a8883199617342e985730a8e186c0ea878a8a3f147c41f87f110d6332c3d285f78ba6186c2a385cd0ae6075228fc4d30a3e17dc1c787a915521e622fbc795093e1e7a28fc2510a3e12fc2fb884709a60b5c3f48ad08bef134c2fb451f84a2147c42e47998c0a1e623c5ccb10f151fc624f88588fd326c430f47418b3e100a24fc3670836127a24bc49710d6207401c87488c0b0b5c0ae45ed8f3e0b1c3a0448f8e7e391440942ad891e0ab22b1cd99045d147e16b8c348a03105c280447789a6105c391440388ee100c2f688788807220420187fd0fea0e4c61987bc88072204436840310820d9c24fcdeb1d2a147a201c86d080511de23b880d1002158c20b8e7b16821ed223bc49f0c0a21dc1c9847719621f9a302c883093f127c034c06905ae11dc3028c150551127e3f4886a893b316c43d42ad893a125c24f82ad0811158e30187f08a032fb428044e389c6094425f85628fd3134c67f4341980e0d022f6c857101e221466285d30c361fa2169cbeb05a639042f6456185b21582154c2a91c392c8e1c9841517b2144c62c4b19971628a41e78b908ac339142b0823c93630e3c4d845f7872617dc156c4e305592c061c98dfa91a7234c51c44119352122420845ef8bde2372476c4851b510c1647683050ad926c625f89b08bdf1944278868c891b12342f74aef858a0aea0eac25103aa338228fc2d70a3e140a554c2d71cc12a265948aa8860b0c1454443b387662e3a372c6e503312a2e01e8a8a95c325ec5a58a2716462c04005c0b900152b6611c823b15dd0a1656c828515c207ac58c4b2996960c1c59149f3947a05ec4f945d98bb22d8a558c9a3140226ea546c1e703e22bca142c1f3050927e614986e2919b00bc01688cc88cf11a42338076933f27e452042f1825e04d409d899e85d70bc417549a1825e04d44d0458b8b162a34558830716512a96591897b046e2c0249bca6302e224da4fccd4513f227d60ba89f49287010c01e894295132a945448a94995b3a645924a499c922922087c28b021d317e5d4816d146d282606c8986938b28244e28e50865f0cc4197807519c5280e097813b13f927fe1b38d5c85d312ac1e042e785ce0ba24d8c2511ca51bb637486ed06361b9a4d2c11f13fd24764f8891d02c22b524a3c9a51405230e461894691b729044d8816111b5231e4638a9d118e317c71e4a09941205b40b5897e941328ac0b8892c925f24bc11b8a0898cb0924166429d86ca0a72124c247049201da5fdc47917f530ce26a8ce49777066c15981948c0730cc275860d188a2f243014b4197da17c248dccf31235249649289d095af0e0c1bf8942955f382c5dd8a3302d626524adcc65046a08e44ad49e782f605f44974055868a0152492c16111fd240655789c68d171a2c480816f12490a160f781f515d60a1456b49e5922605844f2491593ce058448a43ad96820eb2336c0c50cd92d062548b4084af32b412b495f8262257a054c0bb015119a601e866899b704a469c4923819e248a56cc1f115b1268e09889a2800704bc001445f8182117a132c4b904c92eee0b7817312592cd6660815a8bb30c1c59a42df85be17622acc2d50ab12ed60cd8df301c600aa593ca6d070624d231fc63f164e2cba54fc35706791b861f0819a8d772ea45b88301167d1ade1798d2d05e61e12355c6e1162e2d541828a9e8d531aec35486ab08421ada35dc6bb0d821054357427d9be209f420d8417107d09f6423842110d5095e5f881df04ae09f25a7ca3f14ea05bc4fb4a43969e290a491c923053d264666d8bb4855f0abc4c88bba9aaf02ec06389649a1302fc0608b3691bf02fc46f46438c862aaa46eca4311ba26ca64fcc9f09860b2264fc4f505912bde1bf8c9e91772bdc45d4cdb870a263a5a7c9fb02de29ea566ccdb155522f606080c7017622f2557c16111e5242e4858aae93d32b3448b816113d12a1e5518a05051a2a1a593ca9306062c6a57bc0c315ed23760b088dc962334245934aed851e0a345ab4a8f945a28241448a1a81bf040406f8b4e935308a46f74651935228fa324c6510c922bb459549dd9c7e0b2a4e2ca0302ee251a485c90b02c22772005c12d001524866ab8921162106ce5f881b30501019e033815f032d23c654788f102c22712544c301151135ae15982ca95db08ec576425984b209fa005c28d001505260a48d1c9397272c0b088f898bf0c145a948f7860a0c1c47b49a998be26ba469c8d302c226a25a0c3ad04da2d024e1c9c3060e272263cc20711dd2696468816113492dd60ff88ee8ca31944324439d81020e725a7c33f057e0b225a0c14918f12bd614987ca92430c1c1828b4e918724840b088c28dcb367c0cd46e18dc20c041838ab48dc32cb41818a9085b70b6c37082d70dc92afe5078b41051e2bd253fcd5716ea2d120e7cda9098e073a4dcc1431b3d25564aa89b8928b2b244a28385157d255654c826114fd23860218041007a2552460c8c111c12dd61818b749a9707840ee8aea9183030c46048e19182031c05f88e0950700fc5414927807e249a492c1731249)) (q (ReplayFast.packedGroup 6 0x1341b48169012a06340c7842d05361e2c575809706f23044355858b12421f441a7846d0f8e2f4447b88ea812f141c1348661053610b42058095031e06340268119008e0da41ba839f059a08ac693809708b6082c266807707c60d821cfc42d069a0a6c575878b16222a243ca8a7f0fa20e3408b8c3a812b1984026829b012a0c4e46987d111b50256283866104d20a6c205811b008e0dd46aa874103321cfc166822b0562025422d81b500560e7c26683128f0f1f445274661886209a41b481690f82141c205842d129e0fa43c38c1106f20d346aa8b11124e066c14d8ea515d61984570838d0fa216cc4e4802f0a391f0613481951aaa1f0421683e8860b0a6c18247cd867a0fa23c3c9a30f0d11b64a188bb0ca62b042868c970a561f344a0894915862a4411c846c8fd301344a7819487430e0c62940ed8742097407647e787d2012c60247e3894a129c1f547dd93ee24d4525800b148d1f6e13483cb02d21f445df89ed178628cc06c834f0931127624e87a08faf1f5c53a47d989a21f8a23bcb5b142e11dc5b38003807e000a24bc6451bee125c3cd47d794ae1f463e886448fa70a2c08943d987ba0f623e7c7cf13211f463cd841b1bed1e6e57a879a8f9f0dfc1c189888f9b2b5c4a2478794022ac4097899c8eeb046c70c434d8f0e1dd45de834d17551996021803d129a2614332898a87db0e6456583ec8f572ae44aa87aa8f0f0d3c3c347c98f1613e43e3803d04f213741a58b588f8f22fc48f816112791e2e4af89b50f151f0660883788f4f0fb408347a5805e00c44de479f8272280a3ccc029004a0cf403981008f2f39bc19e8073067d0c4e1f183128f2b00bc01989c3136d1e2e54d8133026e26ea3c3c34906a22eba3bac34b06a62eb239cc739163d1dbe08a892a8e9300fc01e892a8e833554734473f949228ea020c041007a254a330cb4514422c7433089748e732d1c511897700162bfa399c391186519860058afc8beb03d424e45f1809a0efc1f545e1808600f44b545019a0e13aa27cca9b139a058447d44eb9a96162c49089b509bb0d3c13c4117808200f44a841078212041c67d811689670c0452544a39496295c1808a60893b0a4c3e9448f993e13e2201cb3f07272c345b88999001628da143c2870ea109a609e859f027a123c2758c8102ba100c24e826909ba0e4c28f84b30e6620fc1c884df09a621343cd844109461f2a1c9c4dd1902147c2598393083639ec39c43938bc2137c3ca8833106a0e4c22084a30f8d1376330873c84d332043a6885d108e12e464484b30c8a38dc4358ad10c4215cc3d480f509ba09a40de87dc89731d3442e87a910f60884410449d82ba04f424784eb1902100c44184b906f6127414d8df714ad12e62f8875710ca140425c45f1909e1e74409873f044220e2275c13d081e103427585f10bea1cce73d87328e731e2c3e8473390b60e4461987d88cc339ec3a445f590ba21ac3d484dd0fbd17c6275888310ca21dc280ccc50b9a15cc3d88ce70fcd13ae42a8847106e20fc4088ae50b9a15cc3cd8ce70f951376673866119a112e65bd87a6893b36e46c58434891f141c09e447791be22f447c4421939e2a740b088fc8807141c162873119b2343c33881850806108220ac8f51bae2a521a0c65105663182156cc690eb2221444588310f0e08361b281d58906110c10681d4850f0234412413d827a223409e849d050e127409e886d072627fc15642878682210209ec49d027a05742478477082a21dc1438854882b057442a83670582051c20a887118b61834622827d080d105620a8b90847b0b6411e447788ee180c3b785010e821ce224bcbe918e9123e24e848f10ee1ec45918854891f127423b86030f2e1dbc25c873319e910163ab87851c8a20ba09ec49d027a13ac4464341978221b42f887da855b21041c9886d080a144c31285f10f9904f624e815d055a1e641a0813d10ee0a1e64184810ead04f6421873f0bea18542b5856507261ca43ba820d0486123c65f81b717be213c25a87cf09b20b6409e84dd050e31521a0ce2f1c0a0b040a38e07031e0d0443b841519062e3423f84791052102c43043418e52210c4278479096a125c2058b8d144a0f541a08b7e8f3312743018477107d1d0667b873389aa1f22280c6031c0a051c1678501107a1d043e4449d9102220c24e884710d630ac30f850f0bea1d322f6c5f519ae1cca24ec2ad02ba38140a382cf0bda12743eb88690e831354610449d9856187c287849c8bdb20ec4228479096a17b2156c2ad111a1d04275c86d10a613ac3ed878b978217c2275c36707263572156c7410f161e643ce87a7198a144c30b82ad09d51e6665b860d188a215466288768f171d04301879b0e82180c25c8bd3107d1d06440884711061d0430f850f0e8f32dc3d44741985621aa394ce2f107117b62698c8a892f0e4c6418bd3137e204a239c04d067e01ac72e42ad8f6212e4446403986ca0ab401c4421929e346c32144039b1635320aec15d101a05743fd815d100239ec3f942a786ce0d943f541d59a9e39120aec4030e8207540ae8507058e39cc15388651106332c2e785d30aca151c30d8cb10e5220ba153c84310961cfc4098e27160105760ea815d10b620fc28382c71ce6125c3c58747054e206a0aec1d509a60574210838f1552141c16382d715a2) (ReplayFast.packedGroup 6 0x100c0cc894f022e31dc04e4199881a39aa084cb7113a2286c4b888ff16ca17fc1c1807901762d4204bc0050016025c39884030212060c0cc8b7116ae25c45b282f3070621520ccc7d103962ea2084c0050016025c3988c191c22042413481170eea35540cd4117923a1f4415841098332237453c840f1b39025e0028097030a096a04bc00b000a0be468782c519b2025c2648c6c81bf2dc42fa89f081370a3c57c40978c8619c44a740959bb6122a005c005001604240c0825a80932e0c1c189788017002c02482cd048e09a408483370136034c0028e6f022e069c21783e91a623a82024c3eb04d2042421783e9013639bc024834306aa09a404d8005079605a41c28b47141e27245a180d9074a261a024c269021210bc18981850306026c73783e900961f8c00580d3034e0f2c0b48cc9049201240f0820703fe36ec04a84590f4a35d41a68097168e23d45a58b4512ce0bc405a822a8137002c08480d3034e09a400283cb02d21e9c68f8ddd0202133c1d183fb0036035c0e783bb013606d41668c6501be085c1a183e7059e10d42398389130e29521c4ca151426233c4948383071111ce5b48499143110d66fb86450fa21e6c5e08504839f0fec21a41b58212347c13483fb034e040406b81691a3e0e8c6ee83cb039e0d0c3c38b89130e289a084c269000a002c0848361036908ae3a4851718a614f41c1876e836b29641588e771699002e0058005022f2dbc3e88bc48017002c1668269000a06d408b84030302069c0d4842f0455100e002825b88e629ea115c3e90ac6122a08bc1b5085e09a4002800b059a06a40d3819f0796021c115809b022e060c6558bfd02ca102c46485430a8e311430c800704b6125c58d81eb15c5096e322849d096e380208bc1b5085e09a400582c90806062415f8c0b059a096c0d48187034e026c11580050796122c0ef85a9182207846838477022e125e4e88b6b16ca2d744eb83a51aae137223bc7d10d75100e13481b5085e0fa400281691aaa313420184738fa22962005c1b50016060418943eb800a2e3a1c2cb8b13b22df41d2849c8137347c080840b003e026a0a0c141030a05546b382b7095a1f9a005c1b5000a0c4c0c1816900150c4e0028a5e8563249455141b588e606d475280050c7d06d61c28269000a11cc16482cd02121f5c1898d5503320ac41158d550236011c21e83e307f60f6c1fc81b508260dd40428d12870b09a40028473059204245dd8d55062504261f58108801728a44be8b4d164a2e44005879b16060e146268b8088e700146364095812a2afc50e828d15f504266a8810888db0e643f18cb307d1117e1c1899288b704b43e943f592b62cbc579823b12c90fae1fd843c87cf040400f80ac87c707f424543c189163acc1bc43bf946a2c2c5b78b3d0016265a1dec34917610cfe49d827918a62b1a0a0cd430281041e08385f0800b122400241cb85e637da04acabf05160a2450340058a0e001413483cb02d2072c19f80951bba060c0c083bd059a08bc5f88433034e06a414d83e91b322bac3ed8c11069a11da1dec1cb012a06046ee800508660a6c3ed8b48867f072c04a818104d232ac21983e9000a0cfa04ac1cb000a0254752829b118d0256002829b012a2a221cfc7e319510cfe608837683970a6c00287d682830fac25782bc82331f7452b40d587320fa43f18c11078102563e88b48800b141c002404f86da311a002c1cb04d20254002804f053610b421884131cde04640c6818f02820b34355822f0fa22fc4142811701aa23041d183cb067e30446cc8d4b0f910cfe460839907460f2c1f384a5078e0f342754285805e00b446541cb84d2025402687a7099e001419f8071085a0fa420983bd0776013c14d83a308621e5c3cc8497061a07640e582cd11da08ba0e5c33f024e01c402684730322249c11881cb15b623d45a18b45161e07ac22f404f882610b4218809d1a3601ac19f806d1b3a02041e58e6f0416046c0c78e19056e08ac242829b16220e8c6a9828506c2077408b81b5176a0c340278c110a01013e08b878b16221aac2c5804f12410d866fb8497060b13543ec4005890a0012083c399020d00162188004839f01341df8d6518f60fa2002c507000a0254209829b062610b40028269009a1e9c1dd819707d212b43cc8305059a08bc0e7807500e20cf40138100860b0af417c4005890a025418284f108260e8c13482c9053610c42168d9d177601343c58b11059a08ac1e58d53050a00146088c4d069a341c1b0811704f229521b0c6451bee1e6c3018e00800b09a418284f10592025414d82cd0456104c6a982851b3a0e641d18431085a2eec02683cb07ce133c0028043007a250c2f0830712b9001614d878b1622125c529836114aa1374002804f89ba013c0188adc86c32c5c4b78b5f15be00c41fa430588620a6c52787d11511082e1cc84a91cda302a04ac48501290506474829b0fa2105204bc49d0fa21da204ac431012a09a404b8507081610b44a7814106f230441f4818f060a2fc4756414186d20dd46aa834d05362fc46268b110f16352c22d88c907d219940c7805d0b6e0e344904097812a025c28387c1009a2fc4756868c812f35545888375012a0da4205842d032a1fa41a6814117e231344648d4b0f16116c332851d0b660e3452987ab0fa2176204ac4310cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x28fc0b98a74850b02ec1c083328507106c5d4427d97522adc0b78a2c84f30b9c17282eb0de5095e150896084a72f2c34041c38346070a122c38d000508f66178dd918ad059e0d18dfd0ba6151c5e3816683ff094407a899a83870b546474171858a34dc66c8233076e01b40ff8e8c82cf38d439241658e9a0b1c3d440ff883e01c620d86fe800703fc44080ff00e2000c205886310a61ccc3f2414782c2242207fc00300e203fc20581238cb6391a07fc00300e2102c058c603106e33343068bc9016102de30186fc81630c147448c490f9501c6001840b1d3a10f2008c41f05c6004465c401785c21a0a001c0030d96005c364406989aa1a4a020c17b13f9000e20980030082220444681231015010607f80410fbe094c400404180d2180c3f9400380060eec1d18071008202c4002813d04aa381c70282c10506054c0aa818f038611b401540b18e2e02c418a80b70c2a184c30c85ab0af214540a383cb0e320a6c3c582470dee18e431b86dd0e1a1b8c23f870b19be0b74148808701820c2c0f284dd09f1051e38c86f70dba1c346528706816f335c37b40b184aa381c0a382c104fe30bc682832a8083000c1dd807100820b34002829b048e293c04e84148083000c1d78957099e0c540588041110e309c3aa8623105a15942d584831c8a1a3c3bf40418bda185430685ab1792010405b8e3709021a3c73382dd0eb902de73382dd0e3902c615685ed0c2a15942024071882605a400183bb00e2056c0b482fd05be0592038c00300e202c40b480b705fe0afc6088c0a816f05a413e839c816305a417f8e3e80e3000c1dd83af077201c40b48dd9074610f405884850912304458880b707960fa40ef82ff01c62f544708e0502b231f409383610102352c27c82b1050a137205bc16907720ebc13e82ff09b63814660829b06c22d2a038c3a302e20f2c04e81691bb210f417f8e6f0162038c5ea80b702ce31f4038812702fe2cd424281d91822133c47086ab047a107c213873b0ee233dc424423d9106068c20e8acf0ca60cfa0b8c169013a02c40b482ff02ce136c59a4167880615b20b2c3eb1b3a235a083c1711421000e00186c90006005c083411f8d3a094c349410780061b2a00bc6a30d7e30dc35640038006041c00b811e8247127c429411f8f06047c3de87d917b5047e61f861f0afe307c4054017823e000c0838005002e3284179812304a62024273880482471f7c03487ba802f17b43068bc905e630f4404801704a61f62083c88d01ff03fc66b882e81ff18345f580ff0eca0aac3df40ff8c1a2fac658880c8007047c00284c5027a104c6318399020e255c267800301fe22340b28623024615ac39a882b0eda08f43e241659cce31243b141238c4615943aa8e450f0503fe002813d0732255c26785ed0c1a2f240918e6701fe0b743b040ff8bda01066a0860c802f17b43068bc91cce1e02001c4c518c603fc00b83a3079605a41608e051942381c2658257031e05540c881c5038609cc1f4804100560ce4124846b16222bac39c834d00061e7c13c8033143d048e07785ed0c2e15141228166823f047c38b811f02461bdc3868c370df9048e08f8718820f0954083411f823e048c17a88808247048c2f68c5b19ae32dc4138ca10f21048e3068c45179237846468846823f220c209811f024620c442b81a3083a290455d8ac9078a05641b6808111c9048e4178cd70c1a311427f8854814313fc2a480a0823f104c13e8165087a0a8c1ce811f0e3212742118362823f048c46d811f08490e767038e830e3211dc1b1c41908e50a8e242848905461c641f684770e461c32151c0b106c60e7466180811a360f1c0ac806d00d6131407182a306c221ba1b1cc4302b637641b1822f19360b0422e86aa884b0bf44cf44239942126220cc61f0a1e2fb43a342f788460a1c38384170e190a1e20f842510d5059621e827d050e31a417b816486c7269447442f7883211dc43982f709fa208c424887d0e9e1dfc1b18622883317b43068c4517921d6c44484fc850f1214621416582ca1c6c43c88850832125a0b2c5ed0c1a185c62285450e32068c0b282871a1a1d2c5e3881e89331264386449d8e1e1c2430286f089331c4c37b86570e0d0bde3c182f7185a21d224bc831110a1d640d18c9085eb2234416841f06ca101c289862505ea1f921e2c0dd01c60f12083c4a9095a041c631449385ae1baa23bc70f0e12172c37c44738e0e30ac37e4403880623a221ac99f13e635144fa440382ea05f449f43ed89a61c1a1f5c3eb07da05d40be893087db24dc52043eb87d628f40b9893287d724dc55a43e78ab20b5c33741098212243a091cd9d02461a2a092ce2f0e09048e0918e2b02490f161fd83ec85d705a4175439b8902124a1c6c50708790e261b6838c870b3a7c70b42db85c60b6a19bc01b00c2040a122c757011a20ba006c00d04890c4e26284f485e333bc66d409b951e0a2c04d42b193962a62134c39b0789096e5468aa0848f27e436e422b929e27ba0e7c58f0715072e5848aed145906d6002815a833311ac245411791aa1bda084c9e102c22ad2002c29b0009037e2fb8cca812f1f5416c87788017279455e40058016001413483cb02d2025c08b81991a3e100c0c08185030636ec08487d101be28dc5d4828b0f11066620681ce822f09a4002800b012e) (ReplayFast.packedGroup 6 0x84c10a8471035e094410c84bd0bbe150c2b8822108a232643c78319062e1ad432f80050e0a099c13180f301e207d428481a10a1906f60de839110c906f60de81af044237ec2c38c9c844315c4128881917c21a920dec1af17d632720b3c82f0892088432381af02ce06f45fb4167844206bc224864702ce1a02110c1af097a088435a86a50d0206f473885e70aee3612110c005035e20bc0b3874505621c14046886703462f720b3c0050442059c36a421990ca20bc0d7844f0bca16f418d839119ba1b2a0d7c7930f4606bc2278e210bbd06be3c987a3035e173c6fe41af88921e8c25d847b06360d94326864f0bc616ac3c7837119be07bc0608351043206bc2a98519037e0bae71085b8843311ec22085da837f0e4418d83ab026a0e9a0d7c1af043206fa15fc07f1b4e0652158c5550493092400286b284931acc158886510ba0b9417f82bf0492205a15fc777091a1d0a158c86510ba107c20d8703000a1a9a134c2691a3e0402156c341118605f42fe42698b3e33ea12cc04d0f4d037e38087110e0a1b7c06f86f284af331c2038365102d092620785071a8e0a8c1bd84a91b8a0afa122c431085a055a00ac01505d5000e00a800282af00541564101802a091203bc01504d1019600a8cc880c700542334061802a092202fc01504b1012e00a8eb4808f00541af4045802a174201ac015006900ae00a857a803b00542fc401b802a00aa00cc077002b0054030805f0356005400c84e50c56012c0228047027a0fa421982af0cb1005600d84d700360064272862b00c2017c022804700c60194002813d05620cdc00a8bbb04ad006e1b783870c750066335801b003204041b58157003a167c207865500be01840d583870c6a18cc3188e250c5d0e1e02280470d15007600d810100320dac0ab805f00c206ac315801d00ca141c2cf8c81066e0cb432883771af50dae3158005098a0dac28f436f808e01140ca436b808a017c03080630202019400a8047032a18ac025804705e1040631581010aaa0012080c101003600640ac85be8203135c17f8061003618ac080805f035600645778bf30bdd0d8e1a78c52867f2c0c1468b4c85630fec15843338f9e2eda18ec427083a221218ac39109c5083610686dd062a1ebc307833309ea130c3d087a907220c742c28513092a1ec218ec223063a1e32199c2230f1a0c543d7860f0f52306420787a10f2237f42e9861b063b32c43c443158d121ec43d4800500221b72106c0050d11039e07383e1195d0486270820c814b036c052812085d312941744285869e34d2108c9050b621b0420e86ae836309cc60d414f879e0452085c0050d0904160d88c848153097c00240a587c20f6c082400f967a003c50680a5167210bc6c18a93167e2cdc4e3833f018a00bc098814f02162934480821101c60204592800712ca16d41c180a9165e0f841ed83df16660d1414285d7085618fc6e0851d1a4e05640f08e1b096108460c683628217053c0528b39085e2a4c0078a0d1b06271c0988b37018a0cfc59f81a50a96153c2ce85a302160fec1fe83df16660dfc6db8db51b22198c598414f8796042e0528b390153003c50681431b3e2932052c00f141a011c1f88245149a01f607181811945003e59b807d001e2cf421e8d95149901f60078a93018a2cf4095833f114622844e380d900fa23cc48081a5181e152c2a6854f0a5614dc29285330b4619746c080f7071e136412784bf0a42148c2dc80a512ca011412283f1074e0d241c440a58122275403c836b06de1874047407d938e0c5459c800f167a2cfc5498a4d014a0f2c1ea8b3300fa345c6ce819108162cbc1818b1b029e35c203ec00f167e293405283d707a6036454980c502560cfc45188a112ca0e0c08581a5181e19b42a5854d00fa14ac2ea8dbd0a6602a407b824f0bf612fc2f9861f0a2630fc10884288217003c59f80a507aa2ccc1ab83cb02162c940ae8bbb185e0cea052c00f167e2a4c062812b067e042c2ff853d0a8214dc2d185310b12152c0d28b25014a2ccc18e8965070602a421582e1165e349c64d82b3000a057426283d8863b345c06481911cb9029616880a51b210c566f3800f801e2932052c96506d23672007cb3d1ac22594052800f16622cdc2178eb1167e2ce44e38179079e0d3c50440a587462cf46bb89c7001e2cc459b842f167e2ce41e7834f1ac225946ab81790b4217fc599853d1b4a168c1b48be6801f0c541d7800f1cbe10bc59e400f875e271c0948b37073a0edc0078dad11e6342459e842f167e0ccc59c400f966e0edc1ce834912ca355c1c385b30b5e1654295831d001e02940bc8b3e876f35844b28383167d0ebe59f8d7707462cdc1ce8349071a25946ab81790706365a1cec36906da32ac479438d81ba060c675433988a60ce219fc33f141a05bc59f4363997a345c480433f833e0cfc023824516790cfe0a1816917aa293219cc3db09610cce1e78c46841308242d4430b82761712001c003087d0bd619680231ad10bc60028431085e0fa40ae8ce90279039e0738c4e85d7091421c42e79a1e05c2172c2c50a0e30a40b842dd85e217fa158c04718cd00ee635857500750a46148813c855b091421b42ab830a381a151c59f1a8e103c260837b06ee122c6d5835d004611ac0368bf285431adc52d4291800a16fc0ae4173926a)) (q (ReplayFast.packedGroup 6 0xe0c0274093860e003a02ec01500ba0ecc00a405d8292297a021c01914521004604833e8033010c5c580191372297a021c0931bcd00661e5809701262aac5c2843d018a0f7c1fd8b8100860d1406189d9005e04c400c8c9700ba0da42d280c88033024c21e83fd0286078400c8099012610f414b8a5e8133024c55580c313b204c421e83df17020fec5c283cb02d2026452f8643031e03446564099868a025c0498aab013215442a583690b3a03266db8da316fa0c3470740c3812610f41fd83e108c9025e0498b91170a10f41bf80968173170c1fb40a5885e2e3a04bc94b1701024e03e8a5e80b334040368c00803b2d340f6801d15cd015e0808b8e80ab07b45a64047818a2e1200ecb4d03ce07c45818b95164900065c289070182052c069800117260824025804717022df45c5836d03b62e42000c597170a241c060801d040a00045738055171614446808a288003241c5c2801d040a015c02c800080af015c5c0405984e60a6202bc531170a241c0a58a5f00ae2c4c0b481831b4225f202bc381001335844be40018b2e14a406089d906860d5c1aa8b8b16fa396c09a836d00020c8c31e80930892002410b8d89039a07a4581405586860d5c1ad8b8116fa0c3c1b68e3a80a704d4017834f1d5100de2218667115a03cc44c80c5006e22a409c889500ae1114029888f00aa22cc02c889301b205840d2854b0b3a14dc57b80a50cb9016602c889680ab04e444a80f3113205bc4594053912e014c01b88a901922ff44584053912e03cc44c88ad02722254448816b00b2224c06c809700f2223c4588053115e22b401b88a9027222541d883751b4a22ac02a83d5116501660298059115d0156222844300a9014e02980f31131025e05d8037115204e444a803f00ae111c222850b012e14e41c08111014b22ac1e58610812f111c2228c5080a70fc40cf80de806f11142208037024a22bc1a580a5063e0c844498369074622c4456836d111e248c080403782ce014c45780371126225c02ccd95116100de019859b006e226402988af0b2214dc2ce8139112a00fc02b8447088a110c06c8509012e017405c80591122227c03c888f01a2030c4528045115a0d5c45583810669030e0f681e711362e5444e4097806e025c44c40b98272225405c803f00ae017402c889f0186229c75c88968187033409c88951b020364087828f114a22745ff8bf1116a07bc44d40b98272225401f805702d605b444b8891114e3ae444f80c300ba01660f281f303d6227445a81051135014e078803782ce02e41d18037115e0e9444981451a3a225a01bc1670b2a149c2cd8591006604e444a803f00ae111c22288ad006e02cc06980cb019e017444f8891111e01640f881eb0ce601e444e88a51136085c28481b101b2224a01bc8ad029a059c2c8859d006604e444a80371156348c45940378b36166409c8895007e015c221844106ae00dc0f0805d0176031c448889f18f2014c45a4167869222b205cc591006604e444a803f088e11140b3889301b2142444b80b9111e01e46b088908173059c2cd8535027222544498d21006600fc66d825f000a225c02b8dad1b7622445fa814b114a098444d8227113e07c405c805c82cf059c06e889682cf059c4578d3d1161059e45985930b8204e444a8057079e0fca09cc13900fa225a09cc0df024b22c421688b681e722c421888b681e30fc406fc101116102961a580a48057081c01540a5888a11041d28320813303140d24097818a22b202cc1e503d2227c02388b480af015c44c812b112a04c444980db026e229409c88af00b2049c2228443088235b405283f907960e8c1da88ab0aba22a202bc05900ae1114220889700fa2254094812d112622946bb80970746155c2cd812f064222bc1da88a8812f111c2208ddd0bd6097c0e0889a811f2ddc50e817912e5022e5aa817912d102262968e5880f726a404c8023090e10441bb8c25065900c636286c10007000c365800502b601ec1648a5d048a00c404489aa80f7000c365800502b6004c20780df05fa0b7c53040038d96004c224800300f6103c283837b0546372c17a837680f7000c166807b00622764044c00510ca03d43d986df17f61e72001c865000a112425d82e500f6223423c84e90c1a311400186df1c061e72001c47909d2185c2a286130b760e4407a83a907e2000c0cf816280f700144328e93024a2fec394403199f6347c00140138062205c00987f902ce08640d787d5049e0ac4433847b06ca12f414982651926185430986190b5615cc28a826308aa06dc1b98087045e090404b86b502c20c22018c07b06360e4400981af00621a7c1758cdc806301ec18d836502ce06bc04585cf0b9a144c2dd86170062324c04486cc811737f403d4089858a31ca03dc1af0d4a001437d807b1c06204a03dc5d30a8e38d2009c219035e03c422680f30b72004c40c86a500630e4466e401381e616e42d3821901e211340d781bb0372112c018825102ce085c25e836500260e4466f8cdd037e0e9c1b880c106a618b428c8525011e01ec6e9401386ca197c35a800519be022c382837101120d446f685850a2637ec27f8395072e3adc00940f381e606bc7108beb188a206464e84751be903c60de847501e231140d08df5103106860788bf701e72fac62286b5000a37a415440f1837a) (ReplayFast.packedGroup 6 0xfc51f800d0042001452e827114ae0c0c530403f804200140c58a610d6e0ae41618e0713b900de1fd80d4804300347538037001a2974023827114ae28fc1838a4b019a02ac01081d6806f003452e804704e2295c13b8a4504be236465e8a47006e29c41d689f7051a28fc05e812b14da00fc1a2834914d6299c1ee8610806f27dc523828d03da00da01fc1ad179e292a01bc8d9147e27dc095803f005a29b453a8b4f006e053a023c00d197a2d3c21b800d19f60ed453388d914da0df41b686f6806f0d3c29e85370a2e0a1406288e28057091c52b401d89560e64070400d8ca2032c46c89af001a06ac0c389f70056010c538400d8ca2236400e814b14ae2974023803700190076328814d14e204fc00e89f6806f07c40f68a4b006e2912023c0c114d900360938651027e27dc4d788d9001a03640a68a71005a044c1a78a6c806f08940bf402b81de021c32880cb02d2062c0028a6114ea0f3c0d3825f001a360429c85331a76299c29f84f30a7a00fc09a8a5d005e00ac01b8a5680570c04525802b14ee07d40288e42806f09bc0258a4514ee144405f8056801b03bc0438651001a032c01b8a61008e27dc145828f14ae291c0a58d051805011e0778087001a1944022c0cb030e3992021c43314f100de328818b009d003602280ef010e194449a800d006e011c4fb804300a9011e0c48058808700dc022852f0a7617fc1e580ef010e194467c8291180100de07780870ca2003402280371ade27dc02180470a5e14ec2ff83cb0521011e53a8935008a2c9c6d04043810e03bc52b8651001a00dc6b789f7126a01140d5814d14e2010c297805a80870a3452380b5007a0114017853b1b8e17fc1e88042806f021c0778a570266194452e893500f202d401e8045005e034c5258a6d035200dc0298a47023208dc67889d5079614bc023851d14e20d141ef8a6a80a703bc0438a5d006e29b40998935016a00f4022802f00b614bc295851d131a014c6d7834514ee27dc5388a6b07be302202dc93500ab36845938a7480a704cc05a803d008a00bc29d851d131a17fc1a28043808629da006c93500a6021c0778a61008a2974328814b00aa06ac002825f04de291400680579af2292a006c0b50472003202ac0870ca202d40698d031496097c1378239148a00360f5821b0019014e04380ef14c2194452b805301a612ca029c0ef010e194452b828b13ee04fc1448a47035600141808a4b03f206ca022c053126a02d4022405382d203bc043804f8ca2032c6d981ab180204fc52b89f7051a274c523404582d203bc0438651126a01145388a7502f22c9c4fb805901ce295c262879a808b03bc043893500f200f4328804502d2011c00cc01913ed011e07780870ca237e409a802f027e016408e8b1314ae009c5368a4b03e2390c02984dd14ee14941d183a514ce0ca469283690a362912022c3cb02d2043467889f68033006449a404394d60f2c60440378ca207c40f58a570bba291200ec3cf14e900660bc8a748013340c0d54001800200240238aaa80130004004897d01762e12004c0091b5a297a004c001120e03045c240018086002401b8b8b003228a402789d901b204a4022801d00b6078400083f3130e170429980fb04be01546af8acc80ab05a402b805c8003016c0f0801d0012011402a85b3006e2e2c00c8a29009e276406c83a31cb62e3c048857d0a7a04040a58b91170a025c4be80cb000234c41784097806e2e2c02789d9003228a42d08be71cea2e02000c6db1a2e2e4c00081f3001d024600c816900ae017456640578032015c514405b803a011401b8b8b003228a402789d901b204a4017803f0a1a14dc5c7857d0202015e5c88e5502f6032c52f8e1516f10076022803717160064514804f13b20364094802f007e2d3400e850d08b614dc5bc8b8f0afa040472a80cb0cee297a022c037008a2e2a02ac0371716011402d4009806e2e2c00c8a29009e2764094804300122e041a380b90b662e1401b8b8b00122e041a38b9106fe0e2a004c0371716013c0218055171e396c1d18da506d20dd45c28907069e015c52f805b0a4e0244004405b806e2e2c00c8a29009e276409480b880af00dc02b4055806e2e2c00c8a29009e276406c80f9008b0d3c5c24043806e006458c4037803228a402789d901b204a445c8037014a2aac02380970086011460781a50746152c2a685370a6617fc6c080f707960e3c25f824f052a35645a685710802098c0f78b92808b01540228b8080ab02940278b91170a190c021805b012e2aac02380191452276406c812906fe0f54168811112fa14f46ce85a31a5d011602780a514be190c021835701321edc068804500aa2b9a04cc043001e07940f981eb16062e4c0828ae6808702945558047003228a402789d9025200bc01f809912fa2e1402183a11721026604c8b850087025c0528aab008e0064514804f13b20364094834506a20d245c08b9316fa0c440618c0f034a0e8c2a585370bfe36041e5804281870294027864304ea2e3a04cc097014a2aac02380191452013c4ec8129005e00fc300850d0c86297c02e853700fe00140c885ff1c0a0f2c0ae4097814a2aac00c8a2902de2e4202ec04f1a2e190a027cb8514be2e3c00c8a2900ba037469e8b8b025e35dc1dd8b7d07460e342058b91163225f46558907016a))) (q (q (ReplayFast.packedGroup 6 0x1cdc712872081ef03dc40181c30e2103de1c88dfb0072174c37985471d21037e609881281970054283802d19d23174640840f1832205c42e874306ca138401c880903aa1d9a00ac507005a33a462e8c81081e306400a86b5102e1a6442e867b05ae0a7435840158a0e00b46748c5d1902130460c80df0cea0934342867f05f2090c065817f01ee06a406680150dca066c1ed83e1096103de0bf824b00c6358c0e38d5a81bf141c0168ce918ba320420780df0d3e031435240df8a0e3204207802d19d2037c34b82ef0d41037e0b483e70d7e107c30585d30a26186c3128c710c4e2022062c2530d8100b606f80c50a0e306401686890d0a0b8435f80f38d8e1a74359844309a20c52016c507098232042078c190b0200b400280df018a026c16d82fd041a26b453180f510ba107c38140df818a037c106800501ee03cc38640f78a0e306464082b101ea03dc260840f0b0200b4162809b03460f2407c808d0e9903e64d38cf3118903de2838c81081e2084079c50718320ac4078c22301c30f2401540df8d7e141c1828c1905622ee435640c58a0e30643658005041a219407a80df054a141c640840f105e220c42f80c481bf141c2608c810136103c2c08c19000a00b407a82fd04f226b206dc2e30925036620e841f0e5101c6038831d109203fc42b40718e1e01c438d40d18916376c0148c848197091400740c985820002063c25f02c903163ab82e71019030e43f877d0fbe05942b08820817f073c6d140bd955a051c4ed40b387c2255a055c0ab18be2b52055c17b02ea2812054ca11152e05bc5aa40a78d6e308a029c07d052e0052026c04d00a50286542816b020d027665e80e319da014204dc40d04d1022606d83391ad9017640388610f5a0b540ff404d95b2256411a896280930814250403d87f6052200bc685002e0b6434a402b800a00ac05b871680570834002802b081a091420787030dee03d401e8171022e384a015c20d000a167c38180f50056056c4d78cfb1a3e10da015c00505ca01242cf802b0a0e00143698703041a320402e87131b6607444e0402b800a253c2e3802a8093001437b850700b100f637785f71bf900260a58008806b0b740548af0805b001464d815b0e6208f2003c007007a00146fc8db300122c4c245846b0b02167c002802d0e061c6437e80050e1a398c20d85130d7618941678502805b167c002802d006a109c35d8c9b14f500d63c280a1110500b642a820d108e0f2441b4007809200f400281ab1bf236cc01a80091626032c007804d000e2dbc4e8800116ca25c447f842f13ae0b347528b7116d6085c5ab8383069e08e40448a8b06da096c0f981eb16ba2dcc07e8ae2800f013400380011d4a1aea003c0cb0136003c0008ea5000e0c044c14007801e001c1808b9c800f003c0f880cb000e0e0c18089e3026600b45d3834f085e2e82016c02d0166314a04dc00f00023a941808910809b296400781f114de032c00380b3136624e4017813314f210bc53d8a7307060d8a024c03d000a00246ee8049048e2962024c005007a01346ee81ab019627ec49c817914f500f60028431035637e46d9803500122c4c01e8b6d033e0014719843108662f0c1a7813b12322cec0f880cb132a19a42958a75171a326c5d1823913aa05dc03e8a32807b001421884330356032c0598009162600f42518ddd013601f4024409b800a2c4c0048df91b6600d40d580b3019610cc218803d09463774055807d079602e404d8247139e2d8447e8b150bfe14f4298896d070608e4053409b942e282c468892d145e28c404d81f104720272055c00519aa012405580b982fa05ec49640ab8156273c5b0896d11fa2d9c50b83831b4203641e78be50af902ae002824680932a0c4ef8a2b173e2d4c4bf8b9b13422cac01780d902f20f3c1a781f1189500f60028431035637e46d9803500122c4c01e804b0f36295a01ec005086210cc0658ddd193601245a480b3013623345908b8312f22e1c0f8803d06c5029619e8332813f10c4000409d869e0e0c545409b827604cc4f54009800a002204ccba302f225fa048c099013602440c5809f0312381c0b4822d085e10cc04e8bf1077d027e04d80910312050404c8e07000a1aa4048809b03160264703822d17e200145528684813b052c303409b85fe024204cc091012f061417f40918462033c15d8e05056e02046d68bf904ba2fc40ac80050d0a0fd411882bb1b5a033c5fc8e0501020adc12e8159000a1a145f884310c91022e3548a88810f2d2c507817912cd01ee4b0815a8027004c414407981162842037c0c7017e245a036cbe31b9601ea02eca7909f6343c18982b300ba39dc6dc8d030c7d0176189822a80b70c4c00282491d01016602c84fb058a0c4c0028e8080b30da402d8059033e27bc53c8313182e253a02dc09d14f1016653c8ad300b2016c1898005011a0da42cf8c811bf20cc43a98bb30491016e18981b480b30da448d8ad280af37bc04f848b00de01b423540559a92122a029cb07165a08dc4c040518682240a027c00d1269011e2638046803b129c00e404b801a2c9a023c32500c6115a01fc09b039500860bd817d125500366aa800d004205a4002803f147e297413b8271148a295c09b8047032627dc148830714960f2c0f6825f00960454694853e80970a345f78a46808f) (ReplayFast.packedGroup 6 0x22c34486cb00d21b2c61386210af203ca003c08b000a0a6c1b08007048a296402f808b05360d8407f80c900a625c40bc8a1a800f022c002805f059e0a6c1b080ff020e25b40bc8a17000e027452b41078116001414d83610192295a07fc08b06c20a6c5b6824516e103ce34981d30d8d03261598d1701fd02465868ba904762662026c15703060132045c08b05820bfc606408b81920b040838245045a07140488c0d1c0e063c0798d2b12c2052401b80c30115041e24480c881230b04063809101e33aac589814512c102e621a819700bd02663e6833a811f026405c899502ee28ca010c08f0042289c0bb897a807703c40ad803b0002091452e4007827e001a039c3fb190e0ba41e184c504b1016e3c2807300b61c7c240876109da3a6c3c040738d0a001402d80730192381c122818f018600dc05840739c0a042a01ac1690069011e0398046816f0d941b3881280bf02dc02f41058ade09ec34440ff9d7208c207dc2af01f503f65d4899902ee28da032c06507fa030a07dc3f50ee502de38c80b70e1903e623f82d309dd03de11282808133026451540ab815609f207ac083188102c6058812280230044171885d199a18345e48e85108d03ce063815680cf1c9c3ab84d50e3e399c3a6861f0a1e1c8c666874318b61d4c20b8067064e17b2078c00501c103ae06180e18102047c36540df898a039a033c6b90186019c070870680cf1dec43b870700ce037c66740e1850e21da06fcbed10d5036e1598000819717f40bd8946818f0aac70240c584e20022001c00310c501c600180708187000c09e40bf80062772051c0031ad5028600182b48137000c71f408d80060b2a040c0030d9101b6001885280cf000c43a405f80061c5a02ec0030fc9016e001878280b3000c446405780061d6202ac003082500ee00182c8807311f45cf40318006104c1fd8100805b29ec1228a748057000c1664015802a1f7c5f68e8f179a1d7a00ac7cb08361f7a009c0811b7233e402f400b814227f449e8177152d000e2cf8003001600b42838013005600c434480151a1e1a7416b80f30d0900560058013002a0152015c013081e167c283803a8027004c28380008027167c001800b005a004c01c86b3005601b43fb40398016004c00a859f0146000c016839100ae1a2434e82d704a200e434e4057805a002c001803181c20832009c0130d4600b42cf82b10006002c0784013805a167c1588003001603c400a86c30016167c10682b1058a0c6c00985cf0bc62f5c33f40138b3e00b46fe82b08007002c01680150a0e004c001840d091d000e0018031000a1c540d1805c8027002c01680150a0e167c001886500621eb400282e70e2a38d42a18055188a37f4009403b80b61aca01cc0691a29002e01680390aaa0bcc283800b00761ab2005c5070aaa00e401682f3001600ee17c8282801700ec28383130016040462e8e73002a015c2aa803902d20bcc17c8b9d12222e841a780c1071616bc2958da11306358433c8a648017141c2aa84c509ee00e41798059005a00e42aa850700760c4c0ae8e73002a1034727842f0796317402b814900ce27a448e800b011a239c20d8349061e02fa033c4c507ca0f7407582f900cd023648a8ac480b30b0c17c8a64807300e42aa880c8073141c739882f005a317401c8756807700b42838313081a33a40ad8e7318ba005401d8059011a39fc36786ed0dce1ba466985a70b5a31142b38e631c8a1b62046c02d0a0e39cc189840d18ba00ec16b806d011a31d437a80391bfa1b42046c5d30a26186c312849a80db107c638858704ad016633a841f04ae174c30d8c710d3900ee2838313081a33a47398c5d007619d434f86a5018a1ad201dc50718ba0c4c206802d19d239cc01d80f90e8900ee0168507062610346748e7300761fbc40b86fb041e0b5406f403b807203dc3fc402d8a0e00b401d8059062639cc206885d19d201b43a886c101ee2092036c50700b200b467480db02b60bec53240558a0e015202cc03b002a141c35f859f09720156614840f054601b41bd403b8a0e00b41738015007630a4207837b04520bf41bb848b06ba06641358db30c7d00ee01d8507058e026c60c885d005a0b9c35f805501ea083202ac15b136500ee28386bf00b22082016c883002a141c0168555000a1a1c35e859f10ba1a441278293007619f468782c519b21a84119829b06360cbc5ae403b80761a12016c50700aa031c016820f0a0e0154189840d10ba39cc00a882110f602342c18dcf0fbd02362f486be80ab001435f402d805a001434d402d802a141c1898c5d1ce6103434d872d0fda023442e87ff0636141c02b89130662372c02a40158a0e3204207802d18ba33a400a80c31012032c39687ed0efa15843dc40cb81960e4407d8507190200b467480c31012134426f801518ba103c17987671cc20a9c39581d50fd5030e06180fb019600b462e82d701fa0e4439e83051cc103f60618507018e00b2061c50719020054016825f081e03f401c80c281fb03ec2838c81019600b412f840f10420b5c1078449072216342ad8c131c3e16142af85690a2612546fa846f01fa141c640840f0ed503f616b820f048608fc60e821f043a368461c8d8c81f7141c640840f105e141c00a802d19d231743ab80fb0072220a07dc803101204843b340f98e5e)) (q (ReplayFast.packedGroup 6 0x1a40c286b701860f2c1f489e3174228b401a83a518222e5a000c00d00160914000805f00a602ac17f800180160914006800101b60be4000c00b018600041228101000a00346ca86e10336038c1ed89571c32029a000c00b018600c41228d5102020ff4002800d0322000435b800d001604046ca8083048a00140618d5100620ff40c8800102be03a40458d0b11de122c3208ddb08c60f04084890b017a0dfc0214001801a36547028255000201fc0458d2b11de028424583cd06f1002e006800b001e030c01e8436801f003400580dd19d6002c65e8aaf00bd002e007800d000e002c67c8db900a2004402f8c7f01950046007800b001a33e40aa80ad000e003467c8db91206028c00884c50025002e00780070022131400689610142028c005801900a2006c00980c3001a06340a8830111e2019c5ba401b801e0064028800d00be006c04180cb1882003200dc02100bd006600780070022258400680a3098a01fc6dc806b0026017c5ea89c4802700340618153033610dc22983db1981002e00684211cee01fc6dc8bf100d6002c324805a8017003402f8bd50015004614d836100562d22007c00d02b610ec00686410022030c21b83fd07fe003a008c03b001a02340098902801f00343208061090a1adc17c8a9f15662e6c5d28b9916562e8c4ef813103e60dfc0178608801b00cc007800d1c0e008a006c00f0066381c00f800d0022030c0d38027085e0064022811b00522fbc6bc8de300e2006c105808500a900a600780331c0e009c1228019008a0be400f83e3012a03ea013c00f0066381c17c800f0066381c03d401f801e01040078e07003e008e0138010803f003c7038023048a007a011ca75009613140148023001a29e4219807710aa02c403640278e8200b2007c027011a00ac12a80bf001e00340088169018606240c581a901da016c012806f00f2292c027823700e607dc5234073801a329c0d9811880df069c0d4800d08620bc404585a90915003e006800f00fe009c015808d00222eec0ab80c307b602ca013c0331976009a019c005002100b600682f90d6e235a013c2f9054100966ad824a801f194412288dc801b0034122800f003f0be435b8a64801f0034008801f020206a412280c31aa200140638385001a007c0808011000a031c04d818905e2062c12a82bd04ee0314061824500b606a41e5800f17de092c4938207182200ca007c00d0202004417881a9018609146a883cb02d2122c0fe83590b52026460881e1004e0bb414f83a3124e003c537892f072601bc01684dd08be0092016c12d025e2daa012c4dd077a314a00fc00d00220914002842f1a32360c012801f032a077c039800700020afc7518277015a033452c8093005901ce0068011085e360c17c819680871dcc42a80430fe61184428404380da1c9c1cd87b4801b003403980c30086020401b8189013602fc1504081800a031c17c807b8d6e2982021c00d00e6001402180cf028a35f470b80c7003101ce0068eaf00850036008800d0009010e1bd8011000a010c006ca5d04da003426281950112055a021ca5d008600340a280c3035201ec5f7800504be131413b826d04e20204063824b040e02fc0c48a8308b2078403a83cb02d20fa46e6807305da0d3414f802701ae02944fb86290222312c29e853111b23684060898e8103023417c86b70032085c030897f16a624345828ae901120d0c05a81e3173d01ee002827104ee0514061800d098a05a411780bf031204640fe81dd03be116403a8029004a0cac039810280f30fec1cf406787fa055a019ca7314de24e452c8a6914fa02ec019830a80330be435b801880930fec3e6400390ca02c40014021855a240a00ecd6100f1005604080e10d96001c0338015196a392c3634017803a172403d801d0076012403e825d002e017c6758020802f007401d807b1ace377400b80071ba1012615b803a802f001400b8104803b01ec6068087034e35e404380eb003a10cc000401d810e06040d380d319fa0fa413f80491a6235dc00e809f1b7d021e078815a80f7034c70a81851b8601ec0c2805f01a635bc70a8eb906c2021a04ec1451625015e03380568117356c101848a80f303f44f3898302f228b2038c0f7040101a60ad801080bb1f843b087cb0f7601743e184b501f100b65438a810e4d006605c80190862299200cc01900be0674016800d01c100b6003809a803305a4008c02d0032004402f893902fa0bfc5324019802201e4022805f05fe022a008c011048a0034108401180be004412280188023091403c8433197a33c403484c519520042034cca301ca00ec03482bc8023017c06c80710022220a045c6d714c901e604e807900be04040b9407980be01e465e808a80f3345c03c809d02021944070409d80f200ec06f82fb017101e6003809d02ae037c03c802b0579027602f808b82ae290c2168b4e80f312a40734069800e00aa020c03b000f022c0208005002e001c14d8361013a2d5a020c00701160a6c1b080ff00be01a403c80af008102761228b5280f303fc04583610536001c034805f008a01e40ba80f5147101e607f808b06c20a6c0038069008a294414b815680d3017c0348079013a2a9c4b4409d82fa05d449e407980fa3724651406980f205f40bd8928808302a40ba8040800f0bfc02d8007059e) (ReplayFast.packedGroup 4 0x150002003404b800501a6002c0018007001209540124009800a00340158016800b001402f800f001a01f400e4005801e122c004800b001a01f40018005034e06a4061825500c60a04045864b1b320fa2004c00f0016000c00482550116329a007c489001e003403e801100be09146b0808e8023002c001800d000a060c02d8255048a0a045f88648801f000c006814b1a7e37fc02d82450c9207ec653400b801a03740a281030016003c006807d006e030a007c00d01ba0514081840b033e00340778ddd0006058c2a18bc9001e3814008801308363252009c06d02c637542f64011833e015c44180b702c6150c2a38c450c3210242488c6f00b1003e0068d951bba000c005807d01860fa40a281a9048a34fc702800f0006016c72b8090801f000c00680d1009a016a005c00d028a0374081807d013a36cc6fc8ca7185e012417b800b048a1aea005c00d028a01f469f808f00bd000e0008003001a01f401d843300d219040618065007a022c25684af153e0fba001c00d0002000c6bb807d00d2030c3208d33030a06a402480d500ea3414023824508160764006800100fa00fc02e4003801a000403e803b098a002c1228069018606140d381a907d233f465482010006023435b80391aea34c40e4846908b1002e006800100fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18004 : (runProg 6 (evenMask 217) (s18004,get4 s18004 0) p18004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h13 h30 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h119 h120 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z7197,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2292 u124 124),Z3840⟩,⟨⟨(R u65 Z206 65),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,(R Z7410 u64 64),Z1338,Z1338⟩,(R u53 Z2762 53),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R Z487 u78 78),(R Z6839 u30 30),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1611 32),(R (R Z7594 u30 30) u111 111),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z3234 u64 64),(R (R Z5011 u103 103) u127 127)⟩,⟨⟨Z732,(R Z7006 u111 111),Z732,Z732⟩,⟨Z1984,(R (R Z7753 u30 30) u64 64),Z1984,Z1984⟩,Z3593,(R (R (R (R Z5304 u60 60) u87 87) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5684 u60 60) u109 109) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),(R (R Z7251 u30 30) u104 104),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2418,Z3883⟩,⟨⟨Z301,(R Z6489 u64 64),Z301,Z301⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z7442,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u57 Z2928 57),(R (R Z4841 u78 78) u109 109)⟩,⟨⟨(R Z543 u91 91),(R Z6897 u46 46),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1736,(R (R Z7648 u30 30) u46 46),Z1736,Z1736⟩,Z3357,(R (R Z5072 u87 87) u127 127)⟩,⟨⟨Z760,Z7044,Z760,Z760⟩,⟨(R u121 Z2125 121),(R Z7790 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3645,(R (R Z5379 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5723 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R (R Z7304 u13 13) u111 111),Z1182,Z1182⟩,(R u57 (R u53 Z2512 53) 57),(R Z4198 u87 87)⟩,⟨⟨(R u4 Z347 4),(R Z6725 u104 104),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1531,Z7469,Z1531,Z1531⟩,(R u121 Z2977 121),(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨(R u68 Z580 68),Z6937,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1816 u103 103) u115 115),(R Z7688 u30 30),(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,Z3430,(R Z5149 u109 109)⟩,⟨⟨Z888,(R Z7091 u46 46),Z888,Z888⟩,⟨Z2183,(R (R (R Z7841 u64 64) u104 104) u111 111),Z2183,Z2183⟩,Z3726,(R (R Z5446 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5778 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,(R (R Z7366 u13 13) u46 46),Z1302,Z1302⟩,(R Z2635 u55 55),(R (R (R Z4638 u60 60) u109 109) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z6787 u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1562 32),Z7520,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4952 u91 91)⟩,⟨⟨Z663,(R Z6978 u46 46),Z663,Z663⟩,⟨(R Z1865 u104 104),(R (R Z7719 u46 46) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3528,(R (R (R (R Z5219 u60 60) u87 87) u91 91) u124 124)⟩,⟨⟨Z970,(R Z7142 u111 111),Z970,Z970⟩,Z2225,Z3778,(R (R (R Z5496 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5578 u60 60) u115 115) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R Z7226 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2320 u13 13) u46 46),Z3866⟩,⟨⟨Z237,(R (R (R Z5861 u60 60) u124 124) u127 127),Z237,Z237⟩,⟨Z1346,(R Z7424 u30 30),Z1346,Z1346⟩,(R u120 (R u119 Z2894 119) 120),(R (R (R Z4796 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z492 u78 78),Z6849,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z7604 u64 64),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,Z3317,Z5027⟩,⟨⟨Z737,(R Z7018 u46 46),Z737,Z737⟩,⟨(R Z2053 u56 56),(R (R Z7760 u30 30) u111 111),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3613,(R (R (R Z5324 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5697 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R (R Z7256 u30 30) u64 64),Z1116,Z1116⟩,(R Z2425 u48 48),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨Z306,(R Z6537 u30 30),Z306,Z306⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z7450 u30 30) u111 111),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,(R u121 Z2934 121),(R (R Z4850 u78 78) u103 103)⟩,⟨⟨(R u4 Z548 4),Z6906,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1760,Z7655,Z1760,Z1760⟩,Z3376,(R (R Z5101 u91 91) u127 127)⟩,⟨⟨(R u112 Z793 112),(R Z7057 u13 13),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z2159 u46 46),(R (R Z7795 u64 64) u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3674,(R (R (R Z5394 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5730 u103 103) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u120 Z1224 120),(R (R Z7333 u13 13) u30 30),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2560,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u68 Z361 68),Z6734,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7476 u104 104) u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u121 Z2981 121),(R (R (R Z4901 u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z587 68),(R Z6943 u111 111),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1831 4),(R (R Z7693 u30 30) u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3467,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨Z908,(R Z7118 u30 30),Z908,Z908⟩,Z2188,Z3733,(R (R Z5455 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5790 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1314 u30 30),(R (R Z7376 u13 13) u64 64),(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u120 Z2705 120),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u65 Z430 65),Z6798,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,(R Z7535 u46 46),Z1566,Z1566⟩,(R (R Z3180 u30 30) u64 64),Z4969⟩,⟨⟨Z705,Z6983,Z705,Z705⟩,⟨Z1924,(R Z7724 u111 111),Z1924,Z1924⟩,Z3538,(R (R Z5234 u87 87) u127 127)⟩,⟨⟨(R u4 Z980 4),(R (R Z7162 u64 64) u104 104),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2237 u111 111),Z3789,(R (R Z5508 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5660 u60 60) u103 103) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),Z7239,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2391,Z3875⟩,⟨⟨Z250,(R Z6061 u30 30),Z250,Z250⟩,⟨Z1363,(R Z7431 u111 111),Z1363,Z1363⟩,(R u57 Z2917 57),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z515,(R Z6855 u64 64),Z515,Z515⟩,⟨(R u65 Z1689 65),(R Z7637 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3333,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨Z745,(R (R Z7026 u64 64) u104 104),Z745,Z745⟩,⟨(R u57 Z2089 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3632,(R (R Z5360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5707 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1126 u85 85) u118 118),(R Z7283 u46 46),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,(R u112 Z2496 112),Z4076⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R Z6553 u30 30) u46 46),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1474,Z7456,Z1474,Z1474⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4863 u78 78) u115 115)⟩,⟨⟨(R u4 Z557 4),(R Z6917 u13 13),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1764,(R Z7666 u64 64),Z1764,Z1764⟩,Z3386,(R Z5130 u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R Z7065 u13 13) u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2173,(R Z7811 u64 64),Z2173,Z2173⟩,Z3690,(R (R (R Z5416 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R (R Z5744 u60 60) u103 103) u115 115) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1242 57),(R Z7344 u13 13),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2585,(R (R (R Z4358 u60 60) u91 91) u124 124)⟩,⟨⟨(R u68 Z372 68),(R Z6760 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1554 32),(R (R Z7483 u46 46) u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u57 Z3010 57),Z4911⟩,⟨⟨Z595,Z6960,Z595,Z595⟩,⟨(R u4 Z1837 4),Z7700,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3475,(R (R Z5171 u109 109) u127 127)⟩,⟨⟨Z916,(R Z7127 u64 64),Z916,Z916⟩,Z2198,Z3739,(R Z5464 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5806 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1326,(R (R Z7388 u13 13) u46 46),Z1326,Z1326⟩,(R u53 Z2725 53),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨Z446,(R Z6825 u46 46),Z446,Z446⟩,⟨Z1570,Z7576,Z1570,Z1570⟩,Z3200,Z4977⟩,⟨⟨Z713,(R Z6991 u64 64),Z713,Z713⟩,⟨(R Z1945 u46 46),(R (R Z7731 u64 64) u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3563,(R (R (R Z5260 u87 87) u103 103) u109 109)⟩,⟨⟨(R u4 Z987 4),(R (R Z7171 u64 64) u111 111),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2242,Z3806,(R Z5533 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5671 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R Z7245 u111 111),Z1082,Z1082⟩,Z2414,Z3879⟩,⟨⟨(R Z275 u78 78),(R Z6309 u30 30),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7438 u104 104),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u57 Z2921 57),(R Z4816 u78 78)⟩,⟨⟨Z526,(R (R Z6878 u46 46) u111 111),Z526,Z526⟩,⟨Z1724,Z7641,Z1724,Z1724⟩,Z3351,(R (R (R Z5055 u60 60) u124 124) u127 127)⟩,⟨⟨(R Z755 u111 111),(R (R Z7035 u64 64) u111 111),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u121 Z2112 121),(R Z7778 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3639,(R (R Z5365 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5716 u103 103) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z7296 u13 13),Z1137,Z1137⟩,(R u112 (R Z2503 u111 111) 112),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R u4 Z340 4),(R (R Z6567 u30 30) u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1496 u125 125),(R Z7462 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2953 57),(R (R (R Z4873 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z564 4),(R (R Z6931 u13 13) u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1793,(R Z7681 u64 64),Z1793,Z1793⟩,Z3424,(R Z5139 u103 103)⟩,⟨⟨Z873,(R Z7076 u104 104),Z873,Z873⟩,⟨Z2179,(R (R Z7827 u46 46) u111 111),Z2179,Z2179⟩,Z3707,(R (R Z5423 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5753 u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1271 121),(R (R Z7352 u13 13) u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2608 u113 113) u118 118),(R (R (R Z4544 u60 60) u103 103) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z6775 u13 13) u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1558 32),Z7510,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u57 Z3015 57),(R (R Z4926 u87 87) u103 103)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6968 u111 111),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u68 Z1854 68),(R Z7706 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3501,(R Z5192 u127 127)⟩,⟨⟨(R (R Z966 u87 87) u115 115),(R (R Z7136 u30 30) u64 64),(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,Z2217,Z3756,(R (R (R Z5478 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5816 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1334,(R (R (R Z7394 u13 13) u46 46) u64 64),Z1334,Z1334⟩,(R u53 Z2758 53),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨Z462,(R Z6833 u104 104),Z462,Z462⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R Z7587 u64 64),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127)⟩,(R Z3207 u125 125),Z5000⟩,⟨⟨Z723,(R (R Z6997 u30 30) u46 46),Z723,Z723⟩,⟨(R (R (R Z1973 u101 101) u104 104) u118 118),(R (R Z7740 u30 30) u64 64),(R (R (R Z1973 u101 101) u104 104) u118 118),(R (R (R Z1973 u101 101) u104 104) u118 118)⟩,Z3575,(R (R Z5276 u87 87) u127 127)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7185 u13 13) u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2268 u48 48) u60 60),Z3833,(R Z5550 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5565 u109 109) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R Z7198 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2316 u46 46),Z3841⟩,⟨⟨(R u65 Z212 65),(R (R (R (R Z5836 u60 60) u109 109) u124 124) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1339,Z7412,Z1339,Z1339⟩,(R u53 Z2763 53),(R (R (R Z4769 u78 78) u87 87) u91 91)⟩,⟨⟨(R Z488 u78 78),(R (R Z6844 u30 30) u46 46),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1612 32),(R (R Z7596 u30 30) u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R (R Z3235 u55 55) u64 64),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨Z733,(R Z7008 u64 64),Z733,Z733⟩,⟨Z1986,(R (R (R Z7755 u30 30) u46 46) u104 104),Z1986,Z1986⟩,Z3594,(R (R (R Z5310 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5685 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),(R Z7252 u30 30),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2419,Z3884⟩,⟨⟨Z302,(R Z6491 u64 64),Z302,Z302⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7443 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u57 Z2929 57),(R (R (R Z4846 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z544 u91 91),(R Z6900 u64 64),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1738,(R (R Z7649 u30 30) u111 111),Z1738,Z1738⟩,Z3359,(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R u32 Z761 32),Z7048,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z2136,(R (R Z7791 u46 46) u111 111),Z2136,Z2136⟩,Z3647,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5724 u103 103) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1184 32),(R (R Z7306 u13 13) u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4242 u60 60) u87 87) u124 124)⟩,⟨⟨(R u4 Z351 4),(R Z6727 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1533,(R Z7471 u111 111),Z1533,Z1533⟩,(R u121 Z2978 121),(R (R (R Z4891 u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z581 68),Z6939,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1818,(R Z7689 u30 30),Z1818,Z1818⟩,Z3451,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨Z895,(R Z7108 u30 30),Z895,Z895⟩,⟨Z2184,(R (R Z7843 u46 46) u111 111),Z2184,Z2184⟩,Z3727,(R (R (R Z5451 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5786 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1310 u30 30),(R (R Z7367 u13 13) u111 111),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2666,(R (R Z4682 u60 60) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z6789 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1563 32),(R Z7521 u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4963 u60 60) u91 91) u124 124)⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R Z6979 u111 111),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R u53 Z1874 53),(R (R Z7720 u104 104) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3530,(R (R Z5220 u87 87) u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z7144 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2230,Z3780,(R (R (R (R Z5500 u60 60) u91 91) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5584 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,(R Z7234 u46 46),Z1018,Z1018⟩,(R u112 Z2385 112),Z3868⟩,⟨⟨Z243,(R (R Z5868 u115 115) u127 127),Z243,Z243⟩,⟨Z1347,(R Z7428 u104 104),Z1347,Z1347⟩,(R u120 (R (R Z2911 u104 104) u118 118) 120),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z493,(R Z6850 u104 104),Z493,Z493⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z7629 u46 46) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,Z3319,(R Z5028 u127 127)⟩,⟨⟨Z739,Z7020,Z739,Z739⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7762 u30 30) u64 64),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3615,(R (R Z5326 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5700 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z7261 u46 46),Z1119,Z1119⟩,(R Z2426 u48 48),(R (R (R Z4040 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z329 u103 103),(R Z6541 u30 30),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R Z7452 u30 30) u64 64),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,(R u121 Z2937 121),(R (R (R Z4851 u78 78) u103 103) u109 109)⟩,⟨⟨(R u4 Z551 4),(R Z6907 u30 30),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1761,(R Z7656 u46 46),Z1761,Z1761⟩,Z3382,(R Z5104 u103 103)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z7058 u13 13) u30 30),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z2161 u46 46),(R Z7803 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3675,(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5731 u103 103) u109 109) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z7339 u13 13) u46 46),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2573,(R (R Z4303 u60 60) u124 124)⟩,⟨⟨(R u68 Z365 68),Z6737,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7477 u104 104),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u121 Z2982 121),(R (R (R (R Z4902 u60 60) u78 78) u124 124) u127 127)⟩,⟨⟨(R u68 Z589 68),(R Z6945 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1833 4),(R (R Z7694 u30 30) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3469,(R Z5164 u127 127)⟩,⟨⟨Z911,(R Z7122 u104 104),Z911,Z911⟩,Z2189,Z3735,(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1317,(R (R Z7379 u13 13) u46 46),Z1317,Z1317⟩,(R (R Z2716 u115 115) u124 124),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u65 Z431 65),Z6818,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1567,Z7567,Z1567,Z1567⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4971 u109 109)⟩,⟨⟨Z710,Z6985,Z710,Z710⟩,⟨Z1928,(R Z7726 u64 64),Z1928,Z1928⟩,Z3540,(R (R Z5247 u87 87) u103 103)⟩,⟨⟨(R u4 Z982 4),(R Z7163 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2238 u111 111),Z3799,(R Z5521 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5662 u103 103) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1041 53),Z7240,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R (R Z2399 u78 78) u109 109),Z3876⟩,⟨⟨Z251,(R Z6129 u30 30),Z251,Z251⟩,⟨(R u32 Z1395 32),(R Z7433 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u57 Z2918 57),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124)⟩,⟨⟨Z517,(R Z6862 u64 64),Z517,Z517⟩,⟨(R (R Z1706 u101 101) u113 113),Z7638,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,Z3337,(R (R Z5044 u60 60) u124 124)⟩,⟨⟨Z748,(R Z7030 u64 64),Z748,Z748⟩,⟨(R u57 Z2095 57),(R (R Z7768 u30 30) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3633,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5708 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1127 u85 85) u118 118),(R (R Z7287 u46 46) u111 111),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,(R u112 Z2499 112),Z4084⟩,⟨⟨Z334,(R (R Z6557 u30 30) u111 111),Z334,Z334⟩,⟨Z1476,(R Z7457 u46 46),Z1476,Z1476⟩,Z2946,(R (R (R Z4865 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z6923 u13 13),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1787,(R Z7672 u64 64),Z1787,Z1787⟩,Z3413,(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z7067 u13 13) u64 64),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2175,(R (R Z7814 u46 46) u64 64),Z2175,Z2175⟩,Z3691,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5750 u60 60) u103 103) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1248 57),(R (R Z7347 u13 13) u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2602,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u68 Z377 68),(R Z6768 u13 13),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1555 32),(R (R Z7485 u46 46) u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 Z3011 57),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨Z637,(R Z6961 u30 30),Z637,Z637⟩,⟨(R u4 Z1838 4),(R Z7701 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3489,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨Z935,(R Z7128 u30 30),Z935,Z935⟩,Z2202,Z3741,(R (R (R Z5470 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5809 u115 115),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1328,(R (R Z7391 u13 13) u64 64),Z1328,Z1328⟩,(R u53 Z2732 53),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨Z452,(R Z6828 u64 64),Z452,Z452⟩,⟨Z1571,(R Z7577 u64 64),Z1571,Z1571⟩,Z3203,(R Z4978 u127 127)⟩,⟨⟨Z714,(R Z6992 u30 30),Z714,Z714⟩,⟨(R Z1949 u46 46),(R Z7732 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3566,(R (R (R (R Z5265 u60 60) u87 87) u103 103) u124 124)⟩,⟨⟨(R u4 Z989 4),(R Z7173 u13 13),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2264 u48 48),Z3809,(R (R (R Z5539 u60 60) u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5672 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z7247 u64 64),Z1088,Z1088⟩,Z2415,Z3880⟩,⟨⟨(R Z276 u78 78),(R Z6361 u30 30),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z7439,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R u57 Z2922 57),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z532,(R (R Z6880 u46 46) u64 64),Z532,Z532⟩,⟨Z1729,(R Z7642 u64 64),Z1729,Z1729⟩,Z3352,(R Z5056 u127 127)⟩,⟨⟨(R Z756 u111 111),(R Z7036 u64 64),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u121 Z2117 121),(R (R Z7783 u46 46) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3641,(R (R (R Z5370 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5717 u103 103) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z7297 u13 13) u30 30),Z1146,Z1146⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u4 Z341 4),Z6716,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1497 u85 85) u125 125),(R Z7465 u111 111),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R u57 Z2954 57),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R u4 Z566 4),Z6934,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1813 u103 103),(R (R Z7682 u46 46) u111 111),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3425,(R (R Z5140 u103 103) u109 109)⟩,⟨⟨Z879,Z7077,Z879,Z879⟩,⟨Z2180,(R (R Z7831 u64 64) u111 111),Z2180,Z2180⟩,Z3710,(R (R (R Z5428 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5758 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1279 121),(R (R Z7353 u13 13) u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2609 u113 113) u118 118),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z6776 u13 13) u111 111),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1559 32),(R Z7512 u30 30),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R (R (R (R Z3050 u91 91) u115 115) u124 124) u127 127),(R (R Z4936 u87 87) u127 127)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z6970 u64 64),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u68 Z1859 68),(R Z7708 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3503,(R (R (R Z5205 u60 60) u87 87) u124 124)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7138,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2219,Z3757,(R Z5479 u91 91)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1335,(R (R (R Z7396 u13 13) u64 64) u111 111),Z1335,Z1335⟩,(R u53 Z2759 53),(R Z4758 u78 78)⟩,⟨⟨Z464,Z6834,Z464,Z464⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z7588 u30 30),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R (R Z3208 u118 118) u125 125),(R Z5001 u127 127)⟩,⟨⟨Z724,(R (R Z6998 u30 30) u111 111),Z724,Z724⟩,⟨(R (R (R Z1974 u101 101) u104 104) u118 118),(R (R Z7745 u30 30) u111 111),(R (R (R Z1974 u101 101) u104 104) u118 118),(R (R (R Z1974 u101 101) u104 104) u118 118)⟩,Z3586,(R (R (R Z5282 u60 60) u87 87) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7187 u13 13) u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u112 Z2269 112),Z3835,(R (R Z5556 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5574 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R Z7201 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R Z2318 u13 13) u46 46),Z3854⟩,⟨⟨(R (R Z225 u85 85) u101 101),(R (R Z5837 u109 109) u127 127),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨Z1340,Z7421,Z1340,Z1340⟩,(R u120 (R u119 Z2890 119) 120),(R (R (R (R Z4781 u60 60) u78 78) u87 87) u124 124)⟩,⟨⟨Z490,(R (R Z6845 u30 30) u111 111),Z490,Z490⟩,⟨(R u32 Z1614 32),(R Z7601 u46 46),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z3237 u55 55),(R Z5020 u127 127)⟩,⟨⟨Z734,Z7009,Z734,Z734⟩,⟨Z1995,(R (R (R Z7758 u30 30) u64 64) u104 104),Z1995,Z1995⟩,Z3595,(R (R (R (R Z5311 u60 60) u87 87) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5686 u109 109) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z7253 u30 30) u46 46),Z1113,Z1113⟩,Z2420,Z3885⟩,⟨⟨Z303,(R Z6493 u30 30),Z303,Z303⟩,⟨Z1447,(R Z7444 u30 30),Z1447,Z1447⟩,(R u121 Z2930 121),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R Z545 u91 91),(R Z6901 u13 13),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1752,(R (R Z7651 u30 30) u64 64),Z1752,Z1752⟩,Z3373,(R Z5087 u127 127)⟩,⟨⟨(R Z780 u48 48),(R Z7049 u46 46),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z2151,(R Z7792 u46 46),Z2151,Z2151⟩,Z3651,(R (R Z5387 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5726 u103 103) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1205 u56 56),(R (R Z7316 u13 13) u46 46),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u57 (R u53 Z2524 53) 57),Z4275⟩,⟨⟨(R u4 Z352 4),(R Z6732 u13 13),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1535,(R Z7473 u64 64),Z1535,Z1535⟩,(R u121 Z2979 121),(R (R Z4893 u78 78) u127 127)⟩,⟨⟨(R u68 Z583 68),(R Z6940 u104 104),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1825 4),(R (R Z7691 u30 30) u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3456,(R Z5156 u127 127)⟩,⟨⟨Z901,(R Z7114 u46 46),Z901,Z901⟩,⟨Z2185,(R (R (R Z7850 u46 46) u64 64) u111 111),Z2185,Z2185⟩,Z3729,(R Z5452 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1311 u30 30),(R (R Z7369 u13 13) u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R Z2690 u60 60),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u65 Z427 65),(R Z6790 u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,(R Z7522 u30 30),Z1564,Z1564⟩,Z3158,(R (R Z4965 u91 91) u127 127)⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R Z6981 u64 64),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R u53 Z1879 53),(R (R Z7722 u64 64) u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3531,(R (R (R Z5221 u87 87) u91 91) u127 127)⟩,⟨⟨(R u4 Z976 4),(R Z7151 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2235,Z3782,(R (R (R Z5506 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R Z7237 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u112 Z2386 112),Z3873⟩,⟨⟨Z248,(R (R (R Z5872 u60 60) u124 124) u127 127),Z248,Z248⟩,⟨Z1349,Z7429,Z1349,Z1349⟩,(R u57 Z2914 57),(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨Z512,(R Z6852 u46 46),Z512,Z512⟩,⟨Z1659,(R (R Z7631 u64 64) u111 111),Z1659,Z1659⟩,Z3327,(R (R (R Z5033 u60 60) u109 109) u124 124)⟩,⟨⟨Z742,(R Z7021 u64 64),Z742,Z742⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R (R Z7763 u30 30) u46 46) u111 111),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3619,(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5705 u60 60) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1124 u85 85) u118 118),(R Z7264 u64 64),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,(R u112 Z2492 112),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z6545 u30 30) u104 104),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R (R Z1472 u13 13) u30 30),Z7454,(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,(R u121 Z2938 121),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124)⟩,⟨⟨(R u4 Z554 4),(R Z6913 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1762,(R Z7657 u111 111),Z1762,Z1762⟩,Z3384,(R Z5107 u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z7059 u13 13),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2166,(R Z7806 u104 104),Z2166,Z2166⟩,Z3679,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5740 u60 60) u103 103) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1235,(R (R Z7342 u13 13) u64 64),Z1235,Z1235⟩,Z2576,(R Z4309 u127 127)⟩,⟨⟨(R u68 Z366 68),(R Z6738 u30 30),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7478 u64 64) u104 104),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R Z2998 u124 124),(R (R Z4903 u78 78) u127 127)⟩,⟨⟨(R u68 Z590 68),Z6952,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1834 4),(R (R Z7696 u30 30) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3470,(R (R (R Z5169 u60 60) u109 109) u124 124)⟩,⟨⟨Z913,Z7123,Z913,Z913⟩,Z2194,Z3737,(R (R Z5462 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5794 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1320,(R (R (R Z7384 u13 13) u46 46) u104 104),Z1320,Z1320⟩,(R u53 Z2722 53),(R (R (R Z4726 u60 60) u124 124) u127 127)⟩,⟨⟨Z436,(R Z6819 u30 30),Z436,Z436⟩,⟨Z1568,(R Z7574 u46 46),Z1568,Z1568⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4973⟩,⟨⟨Z711,(R Z6988 u46 46),Z711,Z711⟩,⟨Z1937,(R (R Z7727 u46 46) u111 111),Z1937,Z1937⟩,Z3545,(R Z5256 u87 87)⟩,⟨⟨(R u4 Z984 4),(R (R Z7167 u46 46) u111 111),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2240 u111 111),Z3801,(R Z5524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5664 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),(R Z7242 u104 104),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2412,Z3877⟩,⟨⟨Z264,(R Z6193 u30 30),Z264,Z264⟩,⟨Z1396,(R Z7434 u30 30),Z1396,Z1396⟩,(R u57 Z2919 57),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨Z518,(R Z6868 u64 64),Z518,Z518⟩,⟨Z1712,(R Z7639 u46 46),Z1712,Z1712⟩,Z3339,(R Z5046 u127 127)⟩,⟨⟨(R Z753 u111 111),(R (R Z7031 u46 46) u111 111),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u57 Z2100 57),(R Z7772 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3635,(R Z5363 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5711 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R (R Z7289 u46 46) u64 64),Z1134,Z1134⟩,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z4092 u109 109)⟩,⟨⟨(R u4 Z335 4),(R Z6561 u30 30),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1479,(R Z7458 u111 111),Z1479,Z1479⟩,(R u57 Z2951 57),(R (R Z4867 u78 78) u127 127)⟩,⟨⟨(R u4 Z561 4),(R (R Z6928 u13 13) u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1788,(R (R Z7675 u104 104) u111 111),Z1788,Z1788⟩,Z3420,Z5136⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z7071,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨Z2177,(R (R Z7819 u46 46) u104 104),Z2177,Z2177⟩,Z3692,(R (R Z5420 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z5751 u60 60) u103 103) u124 124) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1268 121),(R Z7348 u13 13),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2606,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R Z384 u104 104),(R (R Z6769 u13 13) u30 30),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u32 Z1556 32),(R (R Z7487 u64 64) u111 111),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u57 Z3012 57),(R Z4920 u127 127)⟩,⟨⟨Z639,Z6964,Z639,Z639⟩,⟨(R u68 Z1848 68),(R Z7702 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3491,(R (R Z5190 u60 60) u124 124)⟩,⟨⟨Z938,(R (R Z7133 u30 30) u46 46),Z938,Z938⟩,Z2207,Z3750,(R (R Z5472 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5814 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1330,(R (R (R Z7392 u13 13) u46 46) u111 111),Z1330,Z1330⟩,(R u53 Z2735 53),(R (R (R Z4748 u60 60) u78 78) u124 124)⟩,⟨⟨Z459,(R Z6829 u30 30),Z459,Z459⟩,⟨Z1572,(R Z7578 u30 30),Z1572,Z1572⟩,(R (R Z3205 u118 118) u125 125),(R Z4991 u103 103)⟩,⟨⟨Z715,(R (R Z6995 u30 30) u104 104),Z715,Z715⟩,⟨Z1968,(R (R Z7735 u30 30) u104 104),Z1968,Z1968⟩,Z3568,(R (R (R Z5267 u87 87) u103 103) u127 127)⟩,⟨⟨(R u4 Z990 4),(R Z7179 u13 13),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2266 u60 60),Z3823,(R Z5540 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5677 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R Z7248 u30 30),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2416,Z3881⟩,⟨⟨(R Z279 u78 78),(R Z6409 u30 30),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z7440 u46 46),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u57 Z2926 57),(R (R (R Z4823 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z540 u91 91),(R (R Z6882 u64 64) u111 111),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1734,(R (R Z7646 u30 30) u104 104),Z1734,Z1734⟩,Z3353,(R (R Z5058 u87 87) u91 91)⟩,⟨⟨(R Z757 u111 111),Z7038,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u121 Z2119 121),(R (R Z7786 u64 64) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3642,(R (R Z5372 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5719 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1151 u55 55),(R Z7298 u13 13),(R Z1151 u55 55),(R Z1151 u55 55)⟩,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u4 Z345 4),Z6719,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1498 u85 85) u125 125),(R Z7467 u64 64),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R u57 Z2955 57),(R (R Z4877 u78 78) u109 109)⟩,⟨⟨(R u68 Z574 68),Z6935,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1814 u103 103) u115 115),(R (R Z7684 u46 46) u64 64),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,Z3427,(R (R (R Z5145 u60 60) u103 103) u124 124)⟩,⟨⟨Z882,(R Z7085 u30 30),Z882,Z882⟩,⟨Z2181,(R Z7835 u104 104),Z2181,Z2181⟩,Z3713,(R Z5429 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z7358 u13 13) u30 30) u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2610 u113 113),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R u65 Z418 65),(R (R Z6778 u13 13) u64 64),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1560 32),Z7515,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4949 u60 60) u124 124)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6975,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u68 Z1860 68),(R Z7711 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3505,(R (R Z5210 u87 87) u91 91)⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R Z7139 u104 104),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,Z2223,Z3763,(R (R Z5482 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z5826 u109 109),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1336,(R (R Z7397 u13 13) u64 64),Z1336,Z1336⟩,(R u53 Z2760 53),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨Z476,(R Z6835 u46 46),Z476,Z476⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R Z7591 u30 30) u104 104),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R (R Z3232 u55 55) u64 64),(R (R (R Z5009 u60 60) u103 103) u124 124)⟩,⟨⟨Z725,(R (R Z7000 u30 30) u64 64),Z725,Z725⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7747 u30 30) u64 64),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3589,(R (R (R (R Z5289 u60 60) u87 87) u109 109) u124 124)⟩,⟨⟨(R u68 Z1006 68),Z7191,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u112 Z2273 112),Z3837,Z5557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5576 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R Z7217 u30 30),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2319 u13 13) u46 46),Z3861⟩,⟨⟨Z228,(R (R Z5860 u60 60) u124 124),Z228,Z228⟩,⟨Z1343,(R Z7422 u64 64),Z1343,Z1343⟩,(R u120 (R u119 Z2892 119) 120),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R Z491 u78 78),(R (R Z6847 u30 30) u64 64),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1623 32),(R Z7602 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u120 (R u112 Z3304 112) 120),(R (R Z5026 u60 60) u124 124)⟩,⟨⟨Z736,(R Z7015 u64 64),Z736,Z736⟩,⟨(R Z2052 u48 48),(R (R Z7759 u30 30) u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3596,(R (R Z5312 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5695 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z7254 u30 30) u111 111),Z1114,Z1114⟩,Z2421,Z3886⟩,⟨⟨Z304,(R Z6533 u30 30),Z304,Z304⟩,⟨(R Z1469 u30 30),(R (R Z7449 u30 30) u46 46),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2933 121),(R (R Z4849 u78 78) u103 103)⟩,⟨⟨Z546,Z6904,Z546,Z546⟩,⟨Z1755,(R Z7654 u104 104),Z1755,Z1755⟩,Z3375,(R (R (R Z5099 u60 60) u91 91) u124 124)⟩,⟨⟨(R u112 Z791 112),(R Z7053 u13 13),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z2157 u46 46),(R (R Z7793 u46 46) u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3671,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z5729 u60 60) u103 103) u109 109) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u120 Z1221 120),(R (R Z7328 u13 13) u46 46),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R u57 (R u53 Z2525 53) 57),(R Z4282 u109 109)⟩,⟨⟨(R u4 Z353 4),Z6733,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1544,(R Z7474 u104 104),Z1544,Z1544⟩,(R u121 Z2980 121),(R (R (R (R Z4895 u60 60) u78 78) u115 115) u124 124)⟩,⟨⟨(R u68 Z586 68),(R Z6942 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1827 4),(R Z7692 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3458,(R Z5157 u109 109)⟩,⟨⟨Z905,(R Z7117 u64 64),Z905,Z905⟩,Z2186,Z3732,(R (R Z5454 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5788 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1313 u30 30),(R (R Z7373 u13 13) u46 46),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u120 Z2704 120),(R (R (R Z4697 u60 60) u115 115) u124 124)⟩,⟨⟨(R u65 Z428 65),(R Z6792 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,(R (R Z7530 u30 30) u64 64),Z1565,Z1565⟩,(R (R Z3179 u46 46) u64 64),Z4967⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z6982 u30 30),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R u53 Z1885 53),(R Z7723 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3534,(R (R (R Z5232 u60 60) u87 87) u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z7157 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2236 u111 111),Z3783,(R (R (R (R Z5507 u60 60) u91 91) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5586 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),(R Z7238 u30 30),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u112 Z2388 112),Z3874⟩,⟨⟨Z249,(R Z5989 u30 30),Z249,Z249⟩,⟨Z1358,(R Z7430 u46 46),Z1358,Z1358⟩,(R u57 Z2916 57),(R (R Z4803 u78 78) u91 91)⟩,⟨⟨Z514,(R Z6853 u111 111),Z514,Z514⟩,⟨(R u1 Z1663 1),(R Z7633 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3331,(R Z5034 u109 109)⟩,⟨⟨Z743,(R (R Z7023 u46 46) u104 104),Z743,Z743⟩,⟨(R u57 Z2086 57),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3620,(R Z5355 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1125 u85 85) u118 118),(R (R Z7279 u46 46) u104 104),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,(R u112 Z2493 112),(R Z4056 u87 87)⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z6549 u30 30),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R Z1473 u13 13),(R Z7455 u104 104),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u121 Z2944 121),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R u4 Z555 4),(R Z6916 u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1763,(R Z7659 u64 64),Z1763,Z1763⟩,Z3385,(R Z5114 u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z7064 u13 13) u46 46),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2167,Z7810,Z2167,Z2167⟩,Z3689,(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5742 u103 103) u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u57 Z1239 57),(R (R Z7343 u13 13) u30 30),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2581,(R Z4311 u127 127)⟩,⟨⟨(R u68 Z371 68),Z6753,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1553,Z7481,Z1553,Z1553⟩,Z2999,Z4907⟩,⟨⟨(R u68 Z592 68),(R Z6958 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1836 4),(R Z7699 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3472,(R Z5170 u109 109)⟩,⟨⟨Z914,(R Z7124 u46 46),Z914,Z914⟩,Z2196,Z3738,(R (R (R Z5463 u91 91) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5795 u109 109) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1325,(R (R (R Z7387 u13 13) u64 64) u104 104),Z1325,Z1325⟩,(R u53 Z2724 53),(R Z4737 u78 78)⟩,⟨⟨Z440,(R Z6823 u104 104),Z440,Z440⟩,⟨Z1569,(R Z7575 u111 111),Z1569,Z1569⟩,(R (R Z3183 u30 30) u46 46),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨Z712,(R Z6989 u111 111),Z712,Z712⟩,⟨Z1940,(R (R Z7729 u46 46) u64 64),Z1940,Z1940⟩,Z3547,(R (R Z5259 u87 87) u103 103)⟩,⟨⟨(R u4 Z986 4),(R (R Z7169 u46 46) u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2241 u111 111),Z3803,(R Z5531 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5669 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z7244 u46 46),Z1076,Z1076⟩,Z2413,Z3878⟩,⟨⟨Z270,(R (R Z6253 u13 13) u30 30),Z270,Z270⟩,⟨(R Z1418 u60 60),Z7435,(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u57 Z2920 57),(R Z4814 u78 78)⟩,⟨⟨Z523,(R (R Z6873 u64 64) u104 104),Z523,Z523⟩,⟨Z1718,(R Z7640 u111 111),Z1718,Z1718⟩,Z3341,(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R Z754 u111 111),(R (R Z7033 u46 46) u64 64),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u57 Z2102 57),(R Z7775 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3637,(R Z5364 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5714 u60 60) u103 103) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R Z7291 u64 64) u111 111),Z1135,Z1135⟩,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z4109 u60 60) u124 124)⟩,⟨⟨(R u4 Z339 4),(R (R Z6565 u30 30) u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z7460 u64 64),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R u57 Z2952 57),(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R u4 Z563 4),(R (R Z6929 u13 13) u111 111),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1789,(R (R Z7677 u64 64) u104 104),Z1789,Z1789⟩,Z3422,(R Z5137 u127 127)⟩,⟨⟨Z864,Z7074,Z864,Z864⟩,⟨Z2178,(R (R Z7822 u64 64) u104 104),Z2178,Z2178⟩,Z3696,(R Z5421 u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5752 u103 103) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1270 121),(R (R Z7349 u13 13) u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2607 u113 113) u118 118),(R (R (R Z4542 u60 60) u103 103) u124 124)⟩,⟨⟨Z387,(R Z6770 u13 13),Z387,Z387⟩,⟨(R u32 Z1557 32),Z7501,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u57 Z3014 57),(R Z4923 u87 87)⟩,⟨⟨(R Z646 u78 78),(R Z6967 u46 46),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u68 Z1853 68),(R Z7704 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3496,(R (R (R Z5191 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z7134 u30 30) u111 111),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2208,Z3754,(R (R Z5473 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1331,(R (R Z7393 u13 13) u46 46),Z1331,Z1331⟩,(R (R u53 Z2736 53) u55 55),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z461,Z6830,Z461,Z461⟩,⟨Z1573,Z7586,Z1573,Z1573⟩,(R (R Z3206 u118 118) u125 125),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨Z722,(R Z6996 u30 30),Z722,Z722⟩,⟨(R (R (R Z1971 u101 101) u104 104) u118 118),(R (R Z7738 u30 30) u111 111),(R (R (R Z1971 u101 101) u104 104) u118 118),(R (R (R Z1971 u101 101) u104 104) u118 118)⟩,Z3570,(R (R (R Z5274 u60 60) u87 87) u124 124)⟩,⟨⟨(R u68 Z999 68),(R (R Z7184 u13 13) u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2267 u48 48) u60 60),Z3830,(R (R Z5548 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5679 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1100 u30 30),(R Z7249 u30 30),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2417,Z3882⟩,⟨⟨(R Z280 u78 78),(R Z6453 u30 30),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7441 u111 111),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u57 Z2927 57),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨Z541,Z6890,Z541,Z541⟩,⟨Z1735,(R Z7647 u30 30),Z1735,Z1735⟩,Z3355,(R (R (R Z5070 u60 60) u87 87) u124 124)⟩,⟨⟨Z758,Z7042,Z758,Z758⟩,⟨(R u121 Z2123 121),(R Z7787 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3644,(R Z5374 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5722 u60 60) u103 103) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1153 u55 55),(R (R Z7303 u13 13) u46 46),(R Z1153 u55 55),(R Z1153 u55 55)⟩,(R u112 (R Z2506 u104 104) 112),(R Z4190 u87 87)⟩,⟨⟨(R u4 Z346 4),Z6720,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z7468 u104 104),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u57 Z2956 57),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124)⟩,⟨⟨(R u68 Z577 68),(R Z6936 u30 30),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1815 u115 115),(R (R Z7686 u64 64) u111 111),(R Z1815 u115 115),(R Z1815 u115 115)⟩,Z3428,(R (R Z5147 u103 103) u127 127)⟩,⟨⟨Z885,Z7087,Z885,Z885⟩,⟨Z2182,(R (R (R Z7837 u46 46) u104 104) u111 111),Z2182,Z2182⟩,Z3725,(R (R Z5430 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5776 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,(R (R (R Z7361 u13 13) u30 30) u64 64),Z1288,Z1288⟩,(R (R Z2611 u113 113) u118 118),(R Z4587 u127 127)⟩,⟨⟨(R u65 Z421 65),Z6781,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1561 32),(R Z7519 u111 111),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4951 u127 127)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6976 u104 104),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1864 68),(R Z7715 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3527,(R (R (R Z5217 u87 87) u91 91) u115 115)⟩,⟨⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R Z7141 u46 46),(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,Z2224,Z3775,(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R (R Z5829 u60 60) u109 109) u115 115) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1337,(R Z7405 u104 104),Z1337,Z1337⟩,(R u53 Z2761 53),(R (R (R Z4765 u60 60) u78 78) u124 124)⟩,⟨⟨Z482,(R Z6838 u64 64),Z482,Z482⟩,⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R Z7592 u30 30),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩,(R (R Z3233 u55 55) u64 64),(R Z5010 u103 103)⟩,⟨⟨(R Z729 u13 13),(R Z7005 u46 46),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1982,(R (R Z7750 u30 30) u46 46),Z1982,Z1982⟩,Z3591,(R (R Z5290 u87 87) u109 109)⟩,⟨⟨(R u68 Z1008 68),(R Z7192 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u112 Z2275 112),Z3839,(R Z5560 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18004 ok18004)
