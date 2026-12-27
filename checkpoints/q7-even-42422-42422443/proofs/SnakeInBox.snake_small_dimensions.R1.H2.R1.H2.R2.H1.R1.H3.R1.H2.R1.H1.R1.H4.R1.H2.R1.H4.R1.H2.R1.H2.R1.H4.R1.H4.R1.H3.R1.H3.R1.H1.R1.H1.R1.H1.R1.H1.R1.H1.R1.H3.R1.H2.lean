import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36243 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473719) (lf 96767089967126) (lf 90117)) (node (lf 127005338427555) (lf 138547525812314) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 1117015860944044086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1022420480244023328) (lf 909387) (lf 909387))) (node (node (lf 1646745) (lf 3359079) (lf 108862389141536) (lf 1646745)) (node (lf 131403519221927) (lf 1026932871938015260) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071970524325265550) (lf 139651802185806) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 15235334214) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 131950455947292) (lf 127555160834096) (lf 1812127763)) (node (lf 134702322458773) (lf 16107044908) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865689) (lf 9298276018015710412876) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 6936804511016068513804) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 963872583764852794) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504349) (lf 12080037940) (lf 33539064504349) (lf 33539064504349)) (node (lf 134705812644037) (lf 8855473106447699329120) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178761) (lf 82473304375316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3195205) (lf 127553416003606) (lf 1204359)) (node (lf 7046897705) (lf 1144050653720461432) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 125356808634426) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1130507971215212582) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 3482023) (lf 990895283120865316) (lf 1155085)) (node (lf 62125695688721) (lf 136347495596060) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461298454544) (lf 138552827412566) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007667) (lf 15571116136) (lf 1007667) (lf 1007667))) (node (node (lf 83418980732527781374738436) (lf 11678048302) (lf 104466221613116) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 1135024762163740716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9150593986187843141784) (lf 1080977167783510094) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 990910674673270796) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111055) (lf 15033171975) (lf 10403111055) (lf 10403111055)) (node (lf 34638576148527) (lf 1026919677798547508) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288167) (lf 1022401787203895308) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195157) (lf 7231862348601457147924) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3211601) (lf 104463939911706) (lf 1351813)) (node (lf 11745452195) (lf 112155286749212) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 9371873833230728282170) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980517101) (lf 846777891659677752) (lf 16980517101) (lf 16980517101))) (node (node (lf 96216999387275) (lf 3375485) (lf 990893084231794726) (lf 96216999387275)) (node (lf 3959857203) (lf 1117018059967332380) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 131956697071716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 81373255860236) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 963869285229969460) (lf 8560181070686570725444) (lf 14429642899)) (node (lf 136901614280857) (lf 9297996778346138517550) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510272591) (lf 1117010363385823316) (lf 6510272591) (lf 6510272591)) (node (lf 1007707) (lf 990882087504740366) (lf 1007707) (lf 1007707))) (node (node (lf 15100813457) (lf 1117004866700378188) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 13690830902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 1022420479036063758) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211553) (lf 990893083023835156) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3359067) (lf 6936768493214165762080) (lf 598033)) (node (lf 1433647) (lf 13825064988) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 123158993305676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 138003474776124) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 95666571690012) (lf 101166881374256) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 117653515976748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 9298086866831360507980) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 87970325725196) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877015) (lf 113258757996598) (lf 14496235600) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 8265069182209072152622) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709823844512) (lf 1144031961552732246) (lf 123709823844512) (lf 123709823844512)) (node (lf 1139548160517701820) (lf 990896381156114446) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125905424130211) (lf 139646903238740) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 1144026463994478646) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 1022405086409916438) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506477) (lf 118757188632596) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548871) (lf 3227961) (lf 101165136543766) (lf 548871)) (node (lf 1035923583082487942) (lf 1035953267547095140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 1117019159478976566) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 10738229280) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 3539303) (lf 127554087092256) (lf 1006739467)) (node (lf 105015105872015) (lf 113255335444508) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 15301640276) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990184) (lf 811088) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 95666437472300) (lf 7969840217733447778360) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 112156226453548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297449857048) (lf 1008919572671791182) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114783975) (lf 990895281510252556) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025421) (lf 1116994971095728186) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 113261777895476) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041039229124) (lf 9371981942711529554020) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 6936669407425293664276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342661) (lf 990879889286758426) (lf 1597579)) (node (lf 15637749927) (lf 360476) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 124809335062566) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 11006509092) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 1080981565829988380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 15435874394) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 639588118269378572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83572884127876) (lf 95666437832750) (lf 12617121852) (lf 83572884127876)) (node (lf 31339772813353) (lf 1144050653250650156) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 8412724217184495861838) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238713) (lf 6493920524759159963662) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87971266216078) (lf 16644087928) (lf 87971266216078) (lf 87971266216078)) (node (lf 12819325103) (lf 8486529193584326639668) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 1022418279878557708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 6789149498030877360148) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3375445) (lf 10335420442) (lf 319495)) (node (lf 12550758539) (lf 6040240156) (lf 12550758539) (lf 12550758539)) (node (lf 12248998395249496195084) (lf 963872580879171642) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484301) (lf 120958627897400) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745222795) (lf 3473789) (lf 990895283255083046) (lf 11745222795)) (node (lf 12148170915) (lf 1117019159478976540) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 131956831289446) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056518695862450) (lf 5903651734897633214476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 1035926879268028468) (lf 13153992772) (lf 2214797335)) (node (lf 1116994424494424216) (lf 11677630510) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523571287) (lf 1035951066443415636) (lf 8523571287) (lf 8523571287)) (node (lf 2056379) (lf 747675608838094862) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 963883579015348302) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 737334) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 16845488142) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 103364025614356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3490139) (lf 96767761055776) (lf 1187975)) (node (lf 26941189316623) (lf 15033171996) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 136353133035596) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718439) (lf 12617474108) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 102263507337244) (lf 104465416306736) (lf 9731956877)) (node (lf 101716973740197) (lf 12482723884) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068102) (lf 1144026463994544204) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549813) (lf 738667310071709708) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 8926216246) (lf 1044956074325377112) (lf 12416458905)) (node (lf 105016045559963) (lf 963865983540953134) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 9372026971011221946454) (lf 1859683) (lf 1859683)) (node (lf 14093884496544902529086) (lf 8560172033800502018062) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1026913085091496068) (lf 1026938371845161046) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821732469624815622) (lf 1008919572671742006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 124809334931478) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440943) (lf 990876590483390486) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 104463671476246) (lf 286739)) (node (lf 3288670247) (lf 1135032459349426276) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1144050653250650166) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1022418281489170468) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 3457387) (lf 91270471270436) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1035941170838618140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434513) (lf 16912449620) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124957360) (lf 124809335472216) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12013756563) (lf 117656670355500) (lf 107764488110136) (lf 12013756563)) (node (lf 31339772796967) (lf 113255738097708) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 963883575995449422) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 990896381021896716) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 688133) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 123157382692916) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074083391570215076) (lf 9150666050922397696102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 6493974571253223391252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 990888685379911706) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 139646432804892) (lf 12416589993) (lf 12416589993)) (node (lf 5302214667) (lf 9298077849736501100602) (lf 5302214667) (lf 5302214667)) (node (lf 7584194605) (lf 828759095103651888) (lf 7584194605) (lf 7584194605))) (node (node (lf 112159649513604) (lf 3375481) (lf 6789194543922755797030) (lf 112159649513604)) (node (lf 97318457376912) (lf 123151745499164) (lf 97318457376912) (lf 97318457376912)) (node (lf 117661905731730) (lf 17046683738) (lf 117661905731730) (lf 117661905731730)) (node (lf 2007251) (lf 5903624713299868942348) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 107764890763326) (lf 1237015)) (node (lf 66524279136281) (lf 927837185984872494) (lf 66524279136281) (lf 66524279136281)) (node (lf 15034196172) (lf 9371954909019137376334) (lf 15034196172) (lf 15034196172)) (node (lf 1121531563521933496) (lf 6936651389728249266190) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 104463940632718) (lf 17046683653) (lf 104463940632718) (lf 104463940632718)) (node (lf 139650796044462) (lf 8855473082258443518004) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 124809334849548) (lf 1908841) (lf 1908841)) (node (lf 3293463) (lf 6936768486617095995412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3490133) (lf 6493992592248802672672) (lf 1368199)) (node (lf 26941055082509) (lf 139646432886812) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1080966172667232314) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 15235219512) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 104464745218086) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 95661135872044) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 136355548954736) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131093) (lf 693631313797922828) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410069) (lf 1144013269854748677) (lf 127556503011396) (lf 3825410069)) (node (lf 34638710399027) (lf 125356003328046) (lf 34638710399027) (lf 34638710399027)) (node (lf 1576329145255379022) (lf 1080990361923141716) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 1711436586065756220) (lf 792711605111881742) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013854883) (lf 1144027564110495822) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 16107044918) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136904835916005) (lf 828743701940862996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326245) (lf 7969876226739257507860) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1187973) (lf 3318163) (lf 103364830920736) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 16643981340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465167) (lf 117661569302606) (lf 5436465167) (lf 5436465167)) (node (lf 17114718383) (lf 15235268670) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 1105948) (lf 107763951239216) (lf 11879456909)) (node (lf 99517816152213) (lf 13690830892) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 8412724216084984234060) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147495) (lf 990883186882166796) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 131950321729590) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 8855401021365870575662) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892579) (lf 1144037459110920282) (lf 1892579) (lf 1892579)) (node (lf 140204511707326) (lf 120955809169422) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1368103) (lf 1117010363385823239) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 131948912214070) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150634525732254580904) (lf 1022418280818081818) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244337) (lf 87970996813846) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 120956346040342) (lf 1204357)) (node (lf 3825541157) (lf 1135033558861054054) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 12482936890) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 15235055652) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 3375473) (lf 96768029491236) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 117653516222492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298487368) (lf 125358687682646) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 958515) (lf 16846094424) (lf 958515) (lf 958515))) (node (node (lf 29139004497941) (lf 139647037456428) (lf 1044956072177893432) (lf 29139004497941)) (node (lf 34638307680295) (lf 1144027563506122796) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117015867454570696) (lf 9298122896727891165262) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164280) (lf 107761535320076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12819112091) (lf 14362001413) (lf 12819112091) (lf 12819112091)) (node (lf 138551150198964) (lf 136351522422836) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798886) (lf 9298276037806919712880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 990879888884105236) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3457357) (lf 101165404979226) (lf 303109)) (node (lf 3020251171) (lf 12080021532) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 8265069188806141919290) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 11811971120) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 3473785) (lf 96768163708966) (lf 9961593089371192508422)) (node (lf 1080961229026295952) (lf 1026943867054456860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 136354475212896) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 6936642381429482881036) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238889312262) (lf 918833288956182580) (lf 14765506622) (lf 10256777044238889312262)) (node (lf 94300641405253634983526424) (lf 1135002771930923054) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138553499295948) (lf 9372062995410194464846) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 84671925010446) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1297089471455658000) (lf 112159112200268) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13624713411) (lf 9372026952319524274228) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1022398488803180558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244315) (lf 96766955749396) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335879) (lf 3211609) (lf 6789149504627947126816) (lf 335879)) (node (lf 90673421238059478307651620) (lf 963872580610506780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 113263388508236) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 1022424880169648188) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 3539327) (lf 118758396592166) (lf 3288473615)) (node (lf 33538930286629) (lf 12080021548) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 139654620758136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 6789122472035066576908) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 1089590) (lf 118760544075846) (lf 5973155865)) (node (lf 34638576115739) (lf 138550143057966) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510223393) (lf 1135043453861691476) (lf 6510223393) (lf 6510223393)) (node (lf 139104127525053) (lf 990893082621181966) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88253503491431971867082756) (lf 126452763508820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 963882476215304246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 1044959918052671508) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375405) (lf 120956211822612) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3391845) (lf 7305793446681575456800) (lf 1253521)) (node (lf 105015240155307) (lf 112155823800348) (lf 105015240155307) (lf 105015240155307)) (node (lf 113813078204559) (lf 126457662455886) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913489) (lf 15235317828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 117656804573212) (lf 11811815472) (lf 1543675923)) (node (lf 134702591025317) (lf 737324) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 8855473095452583051340) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 7305703363693911605260) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 12483338298) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 9298194936729743179822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 1144046255204073562) (lf 57731139018789) (lf 57731139018789)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 125353251864666) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 1117010363385823286) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 138003474497562) (lf 893027) (lf 893027)) (node (lf 3473717) (lf 990883187553255446) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 6936804516513626652694) (lf 548869)) (node (lf 783718705347707014) (lf 139646903238746) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 1035953265466703926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 1022425977802244128) (lf 909355) (lf 909355))) (node (node (lf 1646761) (lf 3408231) (lf 10738073632) (lf 1646761)) (node (lf 105015240155279) (lf 1035940071326973980) (lf 105015240155279) (lf 105015240155279)) (node (lf 130855776895118) (lf 14362001492) (lf 130855776895118) (lf 130855776895118)) (node (lf 13577312605488510795824) (lf 16845946950) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 136348368306204) (lf 7010609525898806263864) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 16643981356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 9372062994310682837068) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114800375) (lf 828739302619283468) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477275) (lf 102263507599418) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860085) (lf 963869282075590708) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 9150621011627589025888) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211529) (lf 5903651739295679725588) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3227973) (lf 6493974574551758274586) (lf 1335431)) (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 126456320278586) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1022424878693253158) (lf 2056395) (lf 2056395))) (node (node (lf 42334217805837) (lf 3359091) (lf 103365099356196) (lf 42334217805837)) (node (lf 62125695672361) (lf 139646433132572) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461164236816) (lf 139652339056726) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 5903597691702104670220) (lf 811091) (lf 811091))) (node (node (lf 83418980840614172431630340) (lf 918829990421299246) (lf 107764756545596) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 125351037190188) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1117015867454455960) (lf 1117005965339344974) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456441) (lf 118756651761676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819062935) (lf 15301910628) (lf 12819062935) (lf 12819062935)) (node (lf 69823216705591) (lf 1116991671688134708) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 1022405085738827788) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 738671708118220820) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3244369) (lf 7969876230037792391194) (lf 1613957)) (node (lf 12550791339) (lf 113254932594716) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 1008908577555513402) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1022420481854636088) (lf 16175177933) (lf 16175177933))) (node (node (lf 11745239183) (lf 3391869) (lf 8560118003799113007142) (lf 11745239183)) (node (lf 3959873587) (lf 1135032458745249820) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486509076) (lf 136354743648356) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 98964972716084) (lf 108864805060676) (lf 963853893275631750)) (node (lf 101716906541208) (lf 9371783754641110941742) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523620439) (lf 1144031961552699476) (lf 8523620439) (lf 8523620439)) (node (lf 1007675) (lf 90169483231246) (lf 1007675) (lf 1007675))) (node (node (lf 123156108083344) (lf 1135019265209892940) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 13825065014) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 78071970005006) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244321) (lf 101165002326036) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598057) (lf 3391835) (lf 7305703374689027883040) (lf 598057)) (node (lf 26941189349415) (lf 688156) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062962225558880396) (lf 125358016593996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114734831) (lf 1044959920737026108) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 98964972404764) (lf 990895283926171696) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 6040240172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 9371873843126332932172) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 6493992581253686394892) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780629) (lf 8926167094) (lf 127558113624144) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 8486430111093989425198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101296800) (lf 9150593984532266614870) (lf 15101296800) (lf 15101296800)) (node (lf 9335178535360133824700) (lf 104463134605326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436579) (lf 117656670388310) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 113255335444534) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1022420479572934678) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522861) (lf 1044956069761974292) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 7010609507207108591638) (lf 155659)) (node (lf 1035923583015338118) (lf 1035953267681312868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 1117024657037197366) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 15235022880) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 3228009) (lf 6789149506826970382372) (lf 1812045835)) (node (lf 131404458746023) (lf 963883575726948380) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434573) (lf 15435874388) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 1859664) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403111059) (lf 102263507337260) (lf 990895284463042616) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1026932871938015276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1035941170838667342) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783959) (lf 103363488743436) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888187405) (lf 13691297868) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 12080283700) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074085041039229092) (lf 9372026978707803340900) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 693635711844433940) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3162439) (lf 87971265249306) (lf 1335443)) (node (lf 11879653541) (lf 112155286667292) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 1044959919260631078) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017453136398098436) (lf 3506547) (lf 118758262374436) (lf 81000834017453136398098436)) (node (lf 11216124826914795094032) (lf 1117010363385823260) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 16107044954) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 990869992742436876) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 1035923580733145134) (lf 118759872987196) (lf 810731505810817156)) (node (lf 31339772813337) (lf 98967723868206) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388194831515674) (lf 8486511193479468286030) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641107641) (lf 990873291411587086) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 104464343318678) (lf 16643981319) (lf 104464343318678) (lf 104464343318678)) (node (lf 140200551866543) (lf 8855464075059188760628) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394278) (lf 1022420478901846028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 990883187419037716) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3391829) (lf 990910675612794906) (lf 581639)) (node (lf 26941055131685) (lf 125351036895260) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386380) (lf 8855401027962940342330) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 120958628094008) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3506557) (lf 103365233573926) (lf 13892706443)) (node (lf 12148170899) (lf 1117024657037197340) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 136354877866086) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 6493947545257412608012) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 1080962875541815348) (lf 8560262135479863541828) (lf 3825410071)) (node (lf 136351858360472) (lf 117659421818926) (lf 136351858360472) (lf 136351858360472)) (node (lf 8523571279) (lf 1117015860944044116) (lf 8523571279) (lf 8523571279)) (node (lf 2072701) (lf 990883187016384526) (lf 2072701) (lf 2072701))) (node (node (lf 11476967587) (lf 1026933973798649934) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 15033172022) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642281) (lf 1022401787740766228) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 7305766418486741418004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3539291) (lf 6936804522011184791584) (lf 1253511)) (node (lf 34637904994319) (lf 15301640220) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 138552156323916) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 16845865020) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 229381) (lf 7969876242132420296752) (lf 10805715087)) (node (lf 101716973740181) (lf 102260219002924) (lf 101716973740181) (lf 101716973740181)) (node (lf 972895731106496662) (lf 8855401037858544992332) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 9060433974) (lf 14765719640) (lf 14563942553)) (node (lf 103916399648939) (lf 1116988373153251374) (lf 103916399648939) (lf 103916399648939)) (node (lf 827491) (lf 9298276023513268551766) (lf 827491) (lf 827491)) (node (lf 140204511772910) (lf 107761669537806) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 8412526037914533249156) (lf 1035945571099918422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 1135020364117164086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579048063176) (lf 16845553686) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457327) (lf 84672461881366) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 990899680227917846) (lf 548883)) (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1144052852273938486) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1022420480512458788) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 3506539) (lf 6789194542823244169252) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1080977167783411740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 17046683732) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506990739632) (lf 1044959922616074328) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14161240211) (lf 125353251864620) (lf 12348686392) (lf 14161240211)) (node (lf 34638441930791) (lf 1008919572671741996) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 8265105228598277226574) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440164409) (lf 104463000387596) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10478020865789331144716) (lf 1089620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139100906021045) (lf 125356405981236) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 9372026979807314968678) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 6789122476433113088020) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3342663) (lf 96767358402586) (lf 1089541)) (node (lf 15637815465) (lf 11677319196) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 9371864826031473524794) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 1022418282294476848) (lf 8389501029) (lf 8389501029))) (node (node (lf 112159850864772) (lf 3408249) (lf 7305703377987562766374) (lf 112159850864772)) (node (lf 131953275027624) (lf 125351037190172) (lf 131953275027624) (lf 131953275027624)) (node (lf 48933972369477) (lf 125359358771296) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 10256632912558071889926) (lf 98964972421172) (lf 12751339582) (lf 10256632912558071889926)) (node (lf 66524279119913) (lf 95663551856686) (lf 66524279119913) (lf 66524279119913)) (node (lf 16913268957) (lf 9150621001731984375886) (lf 16913268957) (lf 16913268957)) (node (lf 1121531563521802424) (lf 990874390923231246) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297054836503805968) (lf 17046741118) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1597507) (lf 9150620987438333214772) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 138003474382860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326231) (lf 7305703368091958116372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3408215) (lf 6789140497428692369440) (lf 1630343)) (node (lf 33538393350157) (lf 12482723868) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 9298185936127558189114) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 12349038648) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3408255) (lf 8560172046994641551398) (lf 1187857)) (node (lf 1482805) (lf 837765192095219756) (lf 1482805) (lf 1482805)) (node (lf 5839151127) (lf 138554572243056) (lf 5839151127) (lf 5839151127)) (node (lf 8121131061) (lf 990876589812301836) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 1144013270325116980) (lf 120959567265862) (lf 5972893717)) (node (lf 34638710399003) (lf 126455514972206) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843297) (lf 1117019159478976596) (lf 1843297) (lf 1843297)) (node (lf 1711436586065690684) (lf 990888684574605326) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8338730055520019054755) (lf 117656670355540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 16643981366) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803303) (lf 1022418280415428628) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 8560172037099036901396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3342687) (lf 7305766425083811184672) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 16912449564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 13825163342) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 16845881406) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 112159112134684) (lf 8560181059691454447664) (lf 11879587985)) (node (lf 103916265447589) (lf 13825065004) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 8486529206778466173004) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147479) (lf 6936768482219049484300) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404224881745549475850) (lf 136348368306230) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224227824150620029098) (lf 9298122879135705120814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 1035953265466703962) (lf 1859779) (lf 1859779)) (node (lf 1148555360443678910) (lf 9530114062) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 56628003282983) (lf 1117010364392734806) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 136347495596086) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 1022420479841370138) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260721) (lf 90170020102166) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 10066984982) (lf 1335429)) (node (lf 7046766629) (lf 1144040758250029158) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 117660227125306) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1022413883576811558) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 3408241) (lf 990893084097576996) (lf 11476885643)) (node (lf 1450033) (lf 123151745450012) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 126458199326806) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 1802339) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 810743599364210734) (lf 14765457464) (lf 46731190542357)) (node (lf 34638307680279) (lf 131948912214060) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008925627905540248) (lf 9371909873022863589454) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 108861046964236) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805764239) (lf 14362386518) (lf 10805764239) (lf 10805764239)) (node (lf 16912982202) (lf 138550545711156) (lf 16912982202) (lf 16912982202)) (node (lf 108203214782563297027211302) (lf 2056291) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 87970862596116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3490125) (lf 990895282449776666) (lf 565253)) (node (lf 3959791659) (lf 918833285130780700) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 8412643141396086767674) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 15235153968) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723237347941498886) (lf 3506553) (lf 6936804525309719674918) (lf 81605370723237347941498886)) (node (lf 131953274978448) (lf 1080987063388209180) (lf 131953274978448) (lf 131953274978448)) (node (lf 64327403610133) (lf 138553498501216) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 927840488210939956) (lf 127556100358206) (lf 10256777044238822162438)) (node (lf 11511308765289750265880) (lf 102266258800686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510305367) (lf 9372081009808703979598) (lf 6510305367) (lf 6510305367)) (node (lf 2056315) (lf 6493974567954688507918) (lf 2056315) (lf 2056315))) (node (node (lf 1297089471455625232) (lf 963882479369502796) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 12482723894) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 1022399588314824718) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277083) (lf 6936804515414115024916) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598023) (lf 3227993) (lf 7305658338692754096160) (lf 598023)) (node (lf 90673421238059478307651596) (lf 1026922976333217820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 13690896460) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 1022425979681292348) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 8925921287) (lf 14765309990) (lf 5435957263)) (node (lf 33538930286613) (lf 102258474139692) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 139654889193596) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 6936696424625011425292) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 442375) (lf 14765572166) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 139649654702126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 1008923970718351446) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703836) (lf 101164599672846) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 131950321729620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 112156226453558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915945) (lf 15234924564) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391789) (lf 9932767252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3424613) (lf 882793493264105504) (lf 1384593)) (node (lf 97318524510351) (lf 963882476215304220) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532684431) (lf 131955220676686) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856716849) (lf 16845930564) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 123151744991239) (lf 118759067680816) (lf 1812111379)) (node (lf 134702591025301) (lf 15033172012) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 9150621000632472748108) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 792710505600253964) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627467) (lf 918836587491065914) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9298276001523035996206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 1144052852273938522) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3482023) (lf 5903633724897170210836) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 126452763508826) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 126450683035702) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 15234973722) (lf 893003) (lf 893003)) (node (lf 3506485) (lf 91269531746326) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 828744800177422358) (lf 90119)) (node (lf 8486285992611741450374) (lf 1026943867054456839) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 1135032458745249846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 124809335013408) (lf 811083) (lf 811083))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 118757993938976) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 1080976068271767580) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855776862350) (lf 737364) (lf 130855776862350) (lf 130855776862350)) (node (lf 132507192074417) (lf 124809065988176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 139646903238684) (lf 7231970454783723536440) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 16912449580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 963883575726997582) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130791) (lf 990893082486964236) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 1026922978548154426) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 102266661453876) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108474179749) (lf 9150666047623862812768) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227913) (lf 6493947549655459119124) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3260741) (lf 6936696432321592819738) (lf 1204363)) (node (lf 11879653543) (lf 3624239132) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 131953878499386) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 1022425978204897318) (lf 1663147) (lf 1663147))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 104464611000356) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 117653784674332) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 15033172058) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 6493893502061884063756) (lf 811059) (lf 811059))) (node (node (lf 83418980840616371656237060) (lf 95666437783598) (lf 108864268189756) (lf 83418980840616371656237060)) (node (lf 93696104730988573316399126) (lf 131948912263212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107586587) (lf 1135020364117262414) (lf 6107586587) (lf 6107586587)) (node (lf 136905775325369) (lf 14765096972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819062927) (lf 15436128358) (lf 12819062927) (lf 12819062927)) (node (lf 69823216705583) (lf 9298122882434240004148) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 1022408384273760268) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 990882087907393556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3260753) (lf 108861986488346) (lf 122887)) (node (lf 11745452171) (lf 5637586972) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1080966172667183162) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 1022421581366280248) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892722831) (lf 3416479) (lf 101166210285606) (lf 13892722831)) (node (lf 3959840787) (lf 1144039658134208540) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 138553766936676) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 990874390789013516) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1026919680013271092) (lf 972885277557784644) (lf 1253401)) (node (lf 136351858458792) (lf 112161863598126) (lf 136351858458792) (lf 136351858458792)) (node (lf 8523620431) (lf 131948912263252) (lf 8523620431) (lf 8523620431)) (node (lf 2072827) (lf 6494001589552452780046) (lf 2072827) (lf 2072827))) (node (node (lf 2617548835) (lf 1144026464464650316) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 688182) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 1022435872199081998) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277089) (lf 7010609506107596963860) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014184452) (lf 3440987) (lf 792721500716531744) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 14362001436) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 126457528238156) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194319) (lf 12617277500) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 98965106622492) (lf 103365904662576) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 126450682740780) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1008918473160163404) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 6789140486433576091660) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393365) (lf 117653515976709) (lf 1802320) (lf 12416393365)) (node (lf 105016045559987) (lf 9150512897748741242926) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101264032) (lf 9371954913417183887446) (lf 15101264032) (lf 15101264032)) (node (lf 2089087) (lf 7305793436785970806798) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 1008923973335646294) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 963883575726948406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 1022425977131155478) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359023) (lf 14765162516) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3309881) (lf 990895282181341206) (lf 286731)) (node (lf 1384489) (lf 1117018060839911524) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1144046255204073526) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 16845635616) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3359083) (lf 7010510435711887654948) (lf 1812062219)) (node (lf 131403384938639) (lf 113255738097692) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 16107044948) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587504) (lf 1007696) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 1089580) (lf 103366441533496) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1117004865827602476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 1117005965339295822) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 7305766414088694906892) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477269) (lf 13825515598) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810925) (lf 117659824472116) (lf 68723570810925) (lf 68723570810925)) (node (lf 8707908163813707907236) (lf 9372063007504822370404) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178765) (lf 990876590349172756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3211591) (lf 90170288537626) (lf 1597587)) (node (lf 12416524453) (lf 5637505052) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 8412634134196832010298) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 15235072038) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 3539315) (lf 14765293604) (lf 79174300680324)) (node (lf 132503030849705) (lf 1135024762163740700) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 16643981402) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 78074720927756) (lf 2056437) (lf 2056437))) (node (node (lf 98966046916740) (lf 1080959577006932014) (lf 14765490236) (lf 98966046916740)) (node (lf 66524279136309) (lf 837765192095285294) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218701) (lf 9150593980134220103758) (lf 139103322218701) (lf 139103322218701)) (node (lf 136904835801273) (lf 81373390077966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 104464343318670) (lf 16912523388) (lf 104464343318670) (lf 104464343318670)) (node (lf 17114325179) (lf 9150611980239078457396) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 1022425976460066828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227927) (lf 91269397528596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1171591) (lf 3424597) (lf 14765211674) (lf 1171591)) (node (lf 24741897609229) (lf 131948911968284) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 9298122885732774887482) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 1044959920468590648) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198697611) (lf 3539325) (lf 7231979452087373643814) (lf 113811198697611)) (node (lf 12550824099) (lf 1144046255204073500) (lf 12550824099) (lf 12550824099)) (node (lf 5973401671) (lf 138553901154406) (lf 5973401671) (lf 5973401671)) (node (lf 8389599349) (lf 6789095450437302304780) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 1116991672560844852) (lf 118760409858116) (lf 5972893719)) (node (lf 1116994424494424216) (lf 11677679662) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523538511) (lf 1144037459110920276) (lf 8523538511) (lf 8523538511)) (node (lf 1711436586065756268) (lf 91268994875406) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013838499) (lf 1117005966212005966) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 15301640246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 1022405086275698708) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 855765298430066708) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3162463) (lf 101165807632416) (lf 1384583)) (node (lf 25841409253391) (lf 15435874332) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465223) (lf 139651667968076) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 1044959920871243838) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 1089564) (lf 990899681972748336) (lf 11879456911)) (node (lf 103915996995749) (lf 102260621656108) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270019068054) (lf 9298122895628379537484) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023543) (lf 6494001588452941152268) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 125353251864630) (lf 127557845188696) (lf 14564139161)) (node (lf 103916399648923) (lf 963865983809404974) (lf 103916399648923) (lf 103916399648923)) (node (lf 843875) (lf 9372081014206750490710) (lf 843875) (lf 843875)) (node (lf 1148555360443678910) (lf 990900779202691086) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1026919682161262724) (lf 1080981567239487574) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118210990497987) (lf 1144027563506122806) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150666052579048063144) (lf 1022405086678351898) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178801) (lf 6493974572352735019030) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 107762206408726) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 112162668904506) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 124805576261668) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3539307) (lf 7010555471708161441828) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1135020364117164060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 14362034262) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 14496325720) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 136348368306220) (lf 990910677626060856) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1026933971449659436) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 8412679181188222074958) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 882782498147827724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797015) (lf 688135) (lf 10805797015) (lf 10805797015)) (node (lf 12685099188) (lf 126455917625396) (lf 12685099188) (lf 12685099188)) (node (lf 57731273252903) (lf 9298276032309361573990) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 6936696429023057936404) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3375437) (lf 6936804518712649908250) (lf 106501)) (node (lf 15637881001) (lf 927837185984806940) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 7896134307331279798330) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 1022420481317765168) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 3424633) (lf 990888686185218086) (lf 1171471)) (node (lf 1080961229026295952) (lf 131948912263196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972369429) (lf 126458870415456) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056439) (lf 6493920523659648335884) (lf 2056439) (lf 2056439))) (node (node (lf 10256777027746147745798) (lf 12080685108) (lf 990910678028714046) (lf 10256777027746147745798)) (node (lf 66524279119897) (lf 1080959575597170734) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295948) (lf 9371981930616901648462) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 82472901722126) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625756950164750401552) (lf 17046683655) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 9371981916323250487348) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 15234859020) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162395) (lf 792714903646765076) (lf 3162395) (lf 3162395)))) (node (node (node (lf 139271) (lf 3424599) (lf 738678305187987488) (lf 139271)) (node (lf 33538124849165) (lf 927843783054671900) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 9372026955618059157562) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 16845832248) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 3441023) (lf 108862791794726) (lf 1140973581)) (node (lf 33538930286643) (lf 11677319212) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839052823) (lf 139654083887216) (lf 5839052823) (lf 5839052823)) (node (lf 8389566565) (lf 84671790792716) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 102263507337270) (lf 1044943972181082182) (lf 3825475609)) (node (lf 33539064487963) (lf 131953073193006) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288977) (lf 1117024657037197396) (lf 6510288977) (lf 6510288977)) (node (lf 14020088513050675347516) (lf 96766553096206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 125353251864660) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 16912449590) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 1022420479438716948) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260711) (lf 107762072190996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3514795) (lf 855771895499833376) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 17046683676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 123159127523406) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762097385646) (lf 1022425980218163268) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 792721505079378060) (lf 113258757996572) (lf 108863462883376) (lf 792721505079378060)) (node (lf 103916265447573) (lf 688172) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 8855464088253328293964) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 7010555458514021908492) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368996933625331722) (lf 139646903238710) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224227824150620029082) (lf 1080959575597465646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 1080989262411497562) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 118756785979406) (lf 3227907) (lf 3227907))) (node (node (lf 56628540203047) (lf 1135024762902249558) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 117653784674358) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052578913616040) (lf 1022421579353014298) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375413) (lf 6936723451720333836310) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 118757322850326) (lf 1597573)) (node (lf 3825606697) (lf 1135039056419192944) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 12482986042) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 1022420480646676518) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 3441009) (lf 101166076067876) (lf 13624369291)) (node (lf 62125695688749) (lf 126450682986524) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 131955757547606) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 1859804) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 837765197128482862) (lf 127555697705016) (lf 46732801187861)) (node (lf 34638307581975) (lf 139646433132588) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570648) (lf 1008919572671840334) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643491687329514818043960) (lf 120955674951692) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12819112087) (lf 14362001415) (lf 12819112087) (lf 12819112087)) (node (lf 16912982196) (lf 139650057355316) (lf 16912982196) (lf 16912982196)) (node (lf 131407277777095) (lf 1022398488668962828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3457359) (lf 103364428267546) (lf 1155205)) (node (lf 3020251147) (lf 1035926877187244060) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 9150512904345811009594) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 11812167728) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105863934074886) (lf 3187075) (lf 7231952430489609371686) (lf 9961593105863934074886)) (node (lf 1466419) (lf 1035953265466703900) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 139653010145376) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 666609716033650700) (lf 2056419) (lf 2056419))) (node (node (lf 118207768879251) (lf 98964972666932) (lf 891820483728162884) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 7600896323561772761134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305359) (lf 117653784674388) (lf 6510305359) (lf 6510305359)) (node (lf 1024123) (lf 720654011073822734) (lf 1024123) (lf 1024123))) (node (node (lf 10625756950164750401552) (lf 1026932874152804428) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 927843783054671926) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 1022401787338113038) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375389) (lf 7231952420594004721684) (lf 3375389) (lf 3375389)))) (node (node (node (lf 204817) (lf 3277145) (lf 91270202834976) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1080966172666970140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 117661435084876) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 124807186874428) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 136348368306183) (lf 990893084902883376) (lf 2214731789)) (node (lf 31339638464533) (lf 442412) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 7896134317226884448332) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 720652911562194956) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 112159112134710) (lf 127556637229126) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 9298077843139431333934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890961569) (lf 1080981565830021206) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703804) (lf 990895281644470286) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414894044026257412) (lf 136348368306260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 1080976068271767606) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 16845537300) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440941) (lf 990910675210141716) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646737) (lf 3457381) (lf 107762877497376) (lf 1646737)) (node (lf 105015240155303) (lf 112156226453532) (lf 105015240155303) (lf 105015240155303)) (node (lf 130855776895174) (lf 136353267253326) (lf 130855776895174) (lf 130855776895174)) (node (lf 62129454063665) (lf 124807857963078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 126452763508764) (lf 1044956071641022512) (lf 3422724115)) (node (lf 103915996881045) (lf 15301640236) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769429) (lf 9298194953222417596492) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 990888684440387596) (lf 7986798679) (lf 7986798679))) (node (node (lf 102264984453258) (lf 927843786745823290) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 9372062977818008420398) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 8486529217773582450784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 6789077440436839301140) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196643) (lf 131950321729626) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 131948912263222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 16845586458) (lf 892971) (lf 892971)) (node (lf 3359031) (lf 6789194535126662774806) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3211577) (lf 8560117995003019984918) (lf 155655)) (node (lf 1035920284480454790) (lf 1117015860944044039) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 1144039658134208566) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1044959918857977888) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 3457383) (lf 14765260832) (lf 1138699)) (node (lf 105015105904807) (lf 1117004865827602460) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071970524325265550) (lf 15033172052) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856689) (lf 127558583386192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 139647037456412) (lf 846777890384609336) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 17046683692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584074776) (lf 113255738146894) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 101164465455116) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 1080966174076698682) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 112162266251316) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705543946405) (lf 9372081019704308629600) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260681) (lf 6789095454835348815892) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3293509) (lf 720660608143589402) (lf 1335435)) (node (lf 12416524455) (lf 102258474057756) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 136351925076026) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 91266109538342) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 108862657576996) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 1035945568885194780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 15301640282) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 6936615359831718608908) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 963865986695086126) (lf 120958896177212) (lf 810731505810817156)) (node (lf 1515577) (lf 139646433181740) (lf 1515577) (lf 1515577)) (node (lf 6107521051) (lf 1144027563506221134) (lf 6107521051) (lf 6107521051)) (node (lf 136905641238745) (lf 127552744914956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12819030159) (lf 16107217008) (lf 12819030159) (lf 12819030159)) (node (lf 69823216672815) (lf 1135006070466101300) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805189808295) (lf 792710506875322380) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326229) (lf 90169885884436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3342673) (lf 120956614475802) (lf 188423)) (node (lf 12550758563) (lf 117653515976732) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 1116994970223018042) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 882806688678707256) (lf 15906676941) (lf 15906676941))) (node (node (lf 113811198713999) (lf 3441021) (lf 7010609516003201613862) (lf 113811198713999)) (node (lf 12550840499) (lf 1080990361923141660) (lf 12550840499) (lf 12550840499)) (node (lf 5973401683) (lf 139653278580836) (lf 5973401683) (lf 5973401683)) (node (lf 1728691) (lf 82472767504396) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1026919677798285319) (lf 1044942872669454404) (lf 1677910037)) (node (lf 136351858458776) (lf 113261375242286) (lf 136351858458776) (lf 136351858458776)) (node (lf 6107619407) (lf 139646433181780) (lf 6107619407) (lf 6107619407)) (node (lf 2089211) (lf 7305658328797149446158) (lf 2089211) (lf 2089211))) (node (node (lf 2885984291) (lf 113258623828046) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 14362001462) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 15234875406) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326241) (lf 990895282047123476) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1106053) (lf 3473755) (lf 990888685782564896) (lf 1106053)) (node (lf 34637904994343) (lf 737308) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 15235252284) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 8925921308) (lf 990896383437815856) (lf 5436219409)) (node (lf 103916265447603) (lf 139646432886828) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 1117004865827668044) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 7231862344203410636812) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 117656670355510) (lf 15570108496) (lf 14563877013)) (node (lf 105016045559979) (lf 9298086850338686091310) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709823844512) (lf 9298185951520720978006) (lf 123709823844512) (lf 123709823844512)) (node (lf 8523735103) (lf 882783597659455502) (lf 8523735103) (lf 8523735103))) (node (node (lf 810740302977712260) (lf 1026938369496236039) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217785703672605851654) (lf 113255738097718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 1022435872735952918) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408175) (lf 127553281785876) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 103364159832086) (lf 548875)) (node (lf 2751782949) (lf 1117018059967332359) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1135043453861691446) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1022408385884373028) (lf 1941731) (lf 1941731))) (node (node (lf 5033287691) (lf 3391851) (lf 990883188492779556) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 1008919572671741980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 16643981396) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990128) (lf 2056272) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 1105964) (lf 104465953177656) (lf 14161207443)) (node (lf 34638441930803) (lf 1135019264605519916) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509721) (lf 1144027563506171982) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050661371723990) (lf 855760900383555596) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 33537319477261) (lf 13825531982) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 12080332852) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003056068993060733092) (lf 9372081021903331885156) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 84672327663636) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3227975) (lf 990883187821690906) (lf 1597603)) (node (lf 15637749925) (lf 136347495268380) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 8855355991966666555450) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 16845684774) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 3252619) (lf 127554355527716) (lf 918813498284261508)) (node (lf 132503030849681) (lf 1144031961552699420) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 16912449626) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267))) (node (node (lf 98966248267908) (lf 1116988374025961518) (lf 127555966140476) (lf 98966248267908)) (node (lf 66524279136297) (lf 11677384750) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553499295948) (lf 9298167932724164952142) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933528) (lf 6124994650483552600078) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 104464343285902) (lf 16912539772) (lf 104464343285902) (lf 104464343285902)) (node (lf 17114325167) (lf 9371972909123995729972) (lf 17114325167) (lf 17114325167)) (node (lf 9076870067985174806694) (lf 124803965648908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 6789194534027151147028) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3473749) (lf 127553684439066) (lf 1237127)) (node (lf 33538393350181) (lf 136347495350300) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531337228) (lf 1026922976333479994) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523751535) (lf 12348842040) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892968591) (lf 3359103) (lf 990896382766727206) (lf 13892968591)) (node (lf 12550824083) (lf 1144052852273938460) (lf 12550824083) (lf 12550824083)) (node (lf 5973401623) (lf 139653412798566) (lf 5973401623) (lf 5973401623)) (node (lf 8121131109) (lf 6936669403027247153164) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 1116991671687872519) (lf 14765555780) (lf 2214797333)) (node (lf 1531963) (lf 123156980039726) (lf 1531963) (lf 1531963)) (node (lf 1576329145255411790) (lf 1117018059967332436) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 14020088513050675347516) (lf 6936768483318561112078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 1144027563976278094) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 15435874358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 1022407285298987028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309861) (lf 104463537258516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3277151) (lf 990895282852429856) (lf 1646727)) (node (lf 34637770711055) (lf 16107044892) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 13825114190) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 12751495230) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 229383) (lf 8560172052492199690288) (lf 10805715085)) (node (lf 103915996995733) (lf 1144016568389681196) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 1080976068271882316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 747674509326467084) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 126452763508790) (lf 15571058792) (lf 1269787)) (node (lf 103916399583387) (lf 8486466139891008454702) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876195) (lf 1135030259721961562) (lf 1876195) (lf 1876195)) (node (lf 140204511772862) (lf 108861181181966) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1026919682362613892) (lf 1117010364258517078) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393167559) (lf 123151745450038) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855486620552901755048) (lf 1022408385213284378) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211569) (lf 6789122477532624715798) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 990900779739562006) (lf 1138821)) (node (lf 3288670245) (lf 1080990363332509798) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 113262180548666) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 1044959919126413348) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 3285391) (lf 990888686051000356) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1144027563506122780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 123159664394326) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 15235481688) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 139646903238700) (lf 118759604551736) (lf 1220629)) (node (lf 31339772698647) (lf 1135020364117164076) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 8855401038958056620110) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 8560172032700990390284) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797007) (lf 1106004) (lf 10805797007) (lf 10805797007)) (node (lf 138551150198964) (lf 131953475846196) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798918) (lf 9372063008604333998182) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 720657309608706068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3440973) (lf 990893083426488346) (lf 172037)) (node (lf 3154485291) (lf 963865983540641820) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 927843783860142138) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1022421580829409328) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 8560081975002093977638) (lf 9961448974183116652550)) (node (lf 131953275027600) (lf 139646433181724) (lf 131953275027600) (lf 131953275027600)) (node (lf 46734814781461) (lf 131956428636256) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 6789068428839538032652) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 12080021511) (lf 118760007204926) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 1116988373153005614) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16913244364) (lf 9298276019115222040654) (lf 16913244364) (lf 16913244364)) (node (lf 1121531562716496056) (lf 990876589946519566) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1297089471455658008) (lf 17046757502) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 16845471756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195163) (lf 990888684977258516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204807) (lf 3178841) (lf 90170691190816) (lf 204807)) (node (lf 90671650296583557193433100) (lf 102260219002908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 9372062984415078187066) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 1022421581634715708) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 3473791) (lf 11140726822) (lf 2214731791)) (node (lf 33538661834773) (lf 1144009971319816236) (lf 33538661834773) (lf 33538661834773)) (node (lf 7986667543) (lf 138555109113976) (lf 7986667543) (lf 7986667543)) (node (lf 8389566549) (lf 6493974566855176880140) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972959257) (lf 442373) (lf 13288210502) (lf 5972959257)) (node (lf 33539064422427) (lf 136351119769646) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288929) (lf 1144046255204073556) (lf 6510288929) (lf 6510288929)) (node (lf 139104664395965) (lf 6936804512115580141582) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894341157) (lf 125351037140999) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 17046683702) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404841) (lf 124809334915092) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 108861583835156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3375461) (lf 104464342564896) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 927853678659469340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 125358150811726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 1044942873944719428) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 117656670355484) (lf 120958090870832) (lf 1204243)) (node (lf 101716973625493) (lf 14362001452) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 9150611993433217990732) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 7231916387398939181068) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404369013426299748362) (lf 139647037456438) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224227824150619963546) (lf 1144009971320176686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1135032458745249882) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 14765113358) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 1144031962157006934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 1080981565829988406) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 124809334964250) (lf 909421) (lf 909421)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 14765178902) (lf 1138823)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 123157785346106) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 1022421580158320678) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7010609514903689986084) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 131948912214044) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298487312) (lf 136353804124246) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 2056412) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 11678031918) (lf 990896384243122236) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 1026938369496236076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117012018962432152) (lf 1026933971449757774) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496542763149099064) (lf 9395896332) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12819112079) (lf 1089626) (lf 12819112079) (lf 12819112079)) (node (lf 1564735) (lf 9298086853637220974644) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 1022399588180606988) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326223) (lf 6936714443421567451156) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1220741) (lf 3178833) (lf 990896381961420826) (lf 1220741)) (node (lf 3959808043) (lf 442396) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 9298086856935755857978) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 16845766704) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3219847) (lf 828753596270444582) (lf 9731956875)) (node (lf 3691421747) (lf 1080989262411497500) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 126459138850916) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 990873291277369356) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 98961684070407) (lf 990900782826569796) (lf 14429659287)) (node (lf 136901614280873) (lf 9150422825756193669166) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523620443) (lf 1008923970718318676) (lf 8523620443) (lf 8523620443)) (node (lf 1040507) (lf 87970459942926) (lf 1040507) (lf 1040507))) (node (node (lf 15100813465) (lf 1080976069681348684) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 1116994970222805046) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 1022405085873045518) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178785) (lf 828743700665794580) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3342681) (lf 6789194540624220913696) (lf 335889)) (node (lf 90673421238059478307602444) (lf 13690830876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472097464516) (lf 13690945612) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 124809335242812) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 95666437472284) (lf 8560118009296671146032) (lf 3288473613)) (node (lf 33538661720085) (lf 5637586988) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 8412643151291691417676) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 990879888347234316) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 113258623778870) (lf 1044953867785797712) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 927837186387722286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101296856) (lf 1135024762163773526) (lf 15101296856) (lf 15101296856)) (node (lf 1139548161054572732) (lf 103363622961166) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274414894044227608580) (lf 136347495596039) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026932878649892996) (lf 1117004865827602486) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388489) (lf 1022401787874983958) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 8560262109091584475156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3506533) (lf 891800692518862880) (lf 1384601)) (node (lf 97318524477583) (lf 1008918473160097820) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813011087502) (lf 138552290541646) (lf 113813011087502) (lf 113813011087502)) (node (lf 13577312605488510992464) (lf 1022435875957178438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570207763) (lf 131950321729564) (lf 14765391920) (lf 5570207763)) (node (lf 134702859460773) (lf 15435874348) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426865737) (lf 9150666036628746534988) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798647) (lf 96766418878476) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 102263507550266) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504365) (lf 9372080992216517935150) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076771388835266596) (lf 8855464099248444571744) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 6936651393026784149524) (lf 3383707) (lf 3383707))) (node (node (lf 127005338443943) (lf 136348368306266) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 136347495645238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 1022408385615937568) (lf 909411) (lf 909411)) (node (lf 3424567) (lf 990888685111476246) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35be6b385e91416188c30c8d6f0a2e14344fa4d199082280645f878e93eb28042a4854b13ea346404280ed090528065008d5f010a153407684831a4935be6b385e91416188c30c927b1ade28042a285431a4a357c241851301da021293dc53f197549d604282af16b149ae0b58d1f81e6021268ac3a317a9314e1d183a5167126f630c89bd158717743444a0b8c32272e2f38688937b26f473589cb0e9230824e5ccc5071229aa4dec6ad0d6a2b0c39885d30bce17a43998c530c3249ac93a868f137a143493949bd937a188c30c8d15010a471c0268a0b13d23a0c24083e31395345674786230c3203b46e4848308e2345468f52798ab23a3a93bc78f117e1eaa93ac6ad0d6a2b0c399851724e714cc74f5271878612f2935cc530e8e331a68ac5490a963452710c849097d35de0fa87470e920ec46bb4d9b8f921e0a6bbc2091c411e1e032878710b92b0e6298d671b362b0c1be8d769b1f363c3c24dfd90b6363e45788429aef1cb42e985b10e7632fc6bb88d1118249b43a94d778e8e331c37b8655194e1afc35a88810b2e0f842a484e9193126f67478623008600f42318e7b1b6e110c4de4d678c321a2250ac04d05311f2e45787ca9427284c50a808498a71d249358396980b05b40424ac39aee1d246298ac302e237f474f8d770e8e363c60281a30a92359c29986bf0d6a49c2602cc051ce549c628684ec980b1d2462987471b1e0e8c602526f8a963462936ccc50c762bf2935c6bd0d6a1b942ee873105e6162a934c3fb0a1e13ac0ae8564a4cf085c0ec52298e8e19c491448199032207443548998e8e1c24334876c90ab22dc42a488d8c1619fc44c888ca3731d0c0b891b8a4cb207440c5263900249864508886a3fb182c8fe8814a3f71d0c1d191fa919f0fec2d44769919e203c39f87690d3e0d6a92fd1a71181497604182baa4b70f8c74052018ada480277ac2551de949661f18596a34718f405191a2a4af10d422f5255884a02123dac8bd0f69494e3e292518f0e0192927c7c3101322bc404480d90e22032926c74907561dc2925c5a30be11dfe3bf87d8a493190c34452478cce1a3a448c8910c154916331876a91871c2c3b547778eee230a921c243056549061218626a47f033c241523d91a2218228ec6630ee1146628c80810a3948ee3a483ad0ee548e606282b0856f08cc15842b3856e01ec15944f1874e48ca0fec1fd053113ae27886b909d548de32e873f0df60e9c3b45235887a10ec01852338e7e1d343bd922ea4630fec23e522f8e7e1bdc32a8768a45b15b42cd522b8ae219ac1fd870d0b5d48a61d5876ca44f08a4111858aa44b15c42ba8204a4471dfc446860a911f182c138888f118a1f9a434c7550c162304468888c8fc320ec43a87e08efb1df44344863918a218a910c439086e00c290fc5b30b31487644288d4a43715cc2ba80309073228441c52198a5a19243b052178c62122c21580a30895485634092139186231444d47e58c62480c34087e51133234444c52118c9e483e39f8768a41b15bc37386450b15482e83b8fcf03163c4a904c0cf04860ea414a520784860a523bdd1f5119d11ce2b68811102a1ddc3bd87e71106224413b859b08e6182a902c5990fd31fa4442c8b71109480e11b829d04e10d1e1a3860aa4030f8c2cd51ff8c16219c8fec8a1112147ee161835aa3f308fc1618362a3ef21848fac8d1118147ce45087eaa3e3080c3368206a3df0144101866d238147b619d806510161e1e44b8786a3d70edc1ff430d8082088c0e481ea86070c0c359830ca3d303cc0e151e78f42479645f87c0a3c703740d951e18212041c36451df858e0dca056c667016602b43218097048a189a8eec03f0dca04ba8edc04103960aec2ee81e8a3b300fc0b28084a393168c21091c8a0ff07240f4507b80a60ef421a83fca0f341e4205840920f541e683f841120f1475e32386430bdd475620e845ea3a719ac8e8c4350c4d472602891c8a39f01441138084824f041409351cd843a0cda8e5c10502ca049a3f7c7ef054d4726103802f0801471e029842101094226844867d210547161798342a38700f405646a18d4a1a8434f860b0b32223c46288828fdf1fbc3e4c8bf0f9146f602891bca383088c02881c9040d46fe13e8004a37b081c00d8084800b014411282088003003c002800100ca0f943c0882b917a20aa8ddc77f11821d528dcc3610d4e14aa8dbc0f1015d46d63a286450dce1d728d9d1b30eaa23043bf880f11460d6c30386a8a36717e42fe86a906b646c645388b7102546be081812c8ef30f2436d80a30ad615fc43d87790fba20dc8d6d1870c1211328d5c0790a35224e41d860b0efa224a8d4c673090d469e468880ea34b1cfc16186fb06c6462c3b451a3891210ac22551a187ea00c28cfc39b2241461e31e9186a30715ac36e8637230546763248530a3370b1c185519990c212a41e4877f109212f28cbc1ab050606a28cac56f0b11464e3d688af0f3546460ea829b04b1463e211872ea31b1b6431d838d0e9d462e4699189918a20428c3c0a304b94616160835aa307075c2bf5181884a17ca8bfc5b10e3145f63cb88bd107d45ee27e871a868f23144474345868e01fc1a251798d9a18e43a7517785860d828bac2cd040d45ce1db841d0dc60f6a8b8c8d1119d17b603c807f057517ae2f580830bd9) (ReplayFast.packedGroup 6 0x9a486845898dc6463c2c4527fa066060477f527d9f8605fc81c47398e0e13b43588732877f1c1c27584ed077e0ffa39bc7370d561ce293dc43d0196027a912c16b038525de28a8976a3eb05fc0c58ed2a3cb1aec35991b78e5e1cc40b68342a19b145c2b2508d8cca3b6e21a8482939719944e54e838e7a3a0a747d1bd052139562b686590dfe07d42cc48878e7a3b6a407c15123d91dfe3bf880e90c31ac426e87328fd31fa413847558ad621dc3fa857d05c216c419387308e9f1b54319859b8e7a1d3a1cbc571236d019e4d6873d0086216c284859b072e268c49a890d0c661b544ac806712f208ec1c387550eda26cc74191fa8edb1c0c3b64755858624341c3823b0086216c4d186d50c661cf41cf8e8e80cf1b94021885b13461b5431986670e7a01cc0388067003a01d403b82431caa0b1c93789b306fa1d5446088d110c20ea41bd899f0a92266c38388870ae21b0c8de82990342033c1ff84f2910f05bc4cf86270d9210a4252852a872f26b4021885b00820b4c4d1890d071a075c44383969cab1c0c91448878b36090c1698509211a221c846807305a601d4284859b0086216c4d1890d03ae0d0c4ac824300e2010403b90a5213a0c4c8488e55237a1acc2e98730a11b0ea42cd47df91421f7a443c6bb1ca920468518fc905ba4432400c03d008611a22cdc06700ea166c912857100e200f4020891f134a2564158890d03ea386c6d282511c1d1fae0c28dec8b3726b4021885b007e019c00d804100ea14248fa91e50eca166c4d1891f12f224d42b5865d047e0e941018959076246dc37d82c3134a07d4866908d0af216644418887118a2284408880123f60c7c1be83270605166e8f2873d0086216c0388067003601d44d1891f126a15ac31986d50cba49bc101895906fa46dc37d83a7056224344d2823703ea1d5446488a10fd6221c13b859b0b3211d42d8898d24f31994345526f807e0104372919aa047408c7c881851dad47d6021885b00ce006c03a8203236e47d2902c665090947d64d18959123e26940fa806700ea006c1018041121a075c84847518e7a1d428c2c23f230947964d98703248946ee7cd81851dc146de2e98705135d46c67cd908b9dc2061481550258cca1a3a76dc74f0ed347d43b4483d914220f2767ce991db606148124e9982fe062c7674e8f86b63a0e8dd880e9acb12e46b24e7b89b61b22739c743047e0e841ad487d85c21fe643e88a10ff10e5e1cb90a29cab0e741b94db78c3a1a3a6c7d1f31029359e8d886a884eb196437f81f5240a09d26adcd5b00c909ee13d828306f5282e021915093931994344476d8cc61db24dec0410086422c8618579217926be33085aa92c31c1c286872e90b715bc37185dd0b111f1e450887c8a13142401e80430c46118c01e804313163a3c73d84431b6d1e5e32a85968f0b22bc3c280648e77211c0da881b0f8d1b0625086ad9b1e0192284c9c90d5a1ad45058d670bd2186434789bd135e25846f585d30b621cec36086771c1a14243968797010a059c72a885a9b3701946cd81d89cab1b54319856b06120c1c0ea837d0afa1d3c6eec87b116e231a42dc749072e39cc73547979caa055474780e501e203b46db8dc90112011405c8797117a1efc93c81ba8a133a3c35686b51bd6383407287110e663a6420b81570ab6128442188af10b6142428384c51d06100401683b71cf612e46ee816502513a0e2668e8293931ab435a8a0b1ace17a430c868f12c237ac2e986770e2211ac7478e0d01ca49bc3998e9902ae156c8f28e8f1d32105c23586bf0d6a1314283885b115e210c25191b7139213bc076927582be02128dbc43f07fe47ac0148e7b088646dc6db526f9d1e49bc289808501da11c46e4526f9d1e11ac8f2c40308da3a0a717c4e1035d34560dd8d150a0d37ae935896b0e65347e42b87a9917a1ea24bbc517010925ae0b48d1e92c31864311804d00a612044b0872d12d627244bb48a5918a229435449c99d1e3a0c2378dc892ef1afc02780530d6a13bc4e48e9909a23a0a4b5c04f1bd52586311804d0c32014c240804f0e8e25846f5896b062e39524b5c0511c5d25864b589610a9625da739ce7315d20e0c56c4e73870e0e345c24d8780ca1e1445787f1055535de0da8a2394461eb26b2cd65024235be42c87a1917e1e826b2c4130a11356e5008782837b1f0c0de4d1b81f204d2689cd130a7614f429f8d1a9a27344c69885471ac9344e2a4854b1a25347668e854d1ab535866b085411a4d314e2a185451a21304e65e8ca50a92325a4d7c619135e1a3a3c7d1e50f1d2dfe6148c5318262dfa3ffc8b70ffd229e45b88a70d51357e457885a9a771efc697c8bd0f2d34960da8d1590b6288e45787c293eb27d49378d5e93eb15242a68d24935f359c2f48a0b0d6a1ab451187331a7626bc03c816902be1d2468a89f50561345668a8c2893eb39cc14186bf0d6a188c30c84ed090632842a1854d0aca34ba4d7c5e90d6a34ec35f86230c3226bc1578085238e013c27789f4935f17a42e98d3b0e9230a44d79275199a2f541d28d769adb498440a4d3b8e8e336a511cd670bd21d1c6b78a231a76361a609c3a1182534ee3a38d7b0c46186429e853b1a7635b423e84830a2603b48e34a239416359c2f487471ade288c6bd86230c32145c28680851ada03b424185471a75)) (q (ReplayFast.packedGroup 6 0x6ca997c7850f354cb636692a2a6570b0c1ae532981de118a993c22704114c962d8858aa64718741b9532182d20d2a98fc2c7060d4c7632383daa63717ec3a6531984760d7a98bc6730c4d4c5625384bca6270b1c36446ad8d5a1272988c8d3261f1ddc3a6530d8c661b543a6530b812a470a984c16901094bce38292f2a60f1744397530587760f5a981c7090cd21daa980c81d10854bfe3e3857aa5fb009c16852f38ba2489e2d485ad0c1a19b491392f304054bee2d884f50e2d4be63bd859aa5ef19b42d452f5839a079a465c85111954bce0e4858aa5e30edc1fe52ef879212f42238839109d4bb629692b6818309140608294a5d705941a152e983a2080a973c38f0b354b961e5882900c94b8e32286e70eb54b8620f84210e5d4b7e45f92dd8e2e4b6e43a88b08b13178c2c452d984860a6296bc32706094ae632292b8a5ab1b8491884270e654b4e3bb88b2a5a310ac43452cf846a17ba966c6cf0b6a1c62965c23106854b2614a82970482081a963c24306e51d560eb8754a58b16d48e2c63523894b0e2968562a58318ec2cd52bf8c8a465295ec13725771ea43ba52b98dce465295bc6490eb54ad62ae8736a56710d423e52b18ce24abe381876aa55b19c446152ab8ce21dc2954c57b254f12f4428887ea54b14c43ad52a38c721d32948c6490eb9499e33788c290d31cf411f838910d1496611581eea4631b843985203846617ba8fcc84d10c9476e36884fd0e2d47161e4857aa37308cc2f951b38e064696337876aa30b08dc448447f8c3611fa8bbc3b708013a6627c87168eab1b743aa44738cbe11ca68dc66b246125ae39e91b291a310b48dc47e5853a1f92056c03d0159231611591da8b1315bc2c442758ada09d245fc6fd24b11de631e8778917b0e8c8d248b78ada4a42430c6b910c109ee3a4827a916b063474c48af8e864612456c0471a351e5e2b68796915708c44b548a98072499a451c15f06852286329920283fb09040fe489f874247e244bc22d2389222e07882ba86bf1d0c1af457b8ad615ea08fc037023d165e2b6859683bb00e40ee41db8072076a0ecc03903b10f3601d83cc879700ec1e543cf80760f3a054c0350151029601a80a4814f00d405340ab806a02aa09bc047026d04d602381348277011c09d4139808e04e2099c0470265048e01b8122816f011405b40bb808a02ea05cc045017102f602280bc83f301240fc41fb809207ea0fbc04903ed049601b812487a300ec1e841df8072077a090c037024122063a1917687cf012c1f343e980960fa21f2c04b07c90fae02583ea8b3315b42cc47db918a1f6a425c8c5109521e646288788f1323443c4487591a222023fec8d10ff9209644b88248fab225c3ea47cd912e1f323c9c8970f251fce44b87f28f3b225c3ce4845912e2112418c897106100564578014905f22bc4454823915e208a3e9c8af0fa51eb645787ac8f4722bc3d1481d915e20ba401c81d10051f8e40e87e290a321d4428483b90ea20ea448c8a1112121ee450889e90e722dc45a47f7916e1fda426c8b7109921c645b887a9037206c4394829903620a242fc81b10bd211e40d88469067206c41947d790e21f5a3e7c8710f9d208645f88208f6f22fc3db486d917a21b2354c8ad0d51225645586a88f1722a4354478991461aa2305c8950c1501963c580648f071e2403247818f0601923bac78100c900563ba8014a43f19342b6921e86b71d0c1ad43638e860d8a1aec74306b90d863a183608e9b1cf43a647538e7a1d4a8bcc73d22f114ae3a0852a8afb15ac2be457f8ad615fa947c053251d1db63a3876c935f15c44d752a18c864092400c643100114263a285088a3b1d1c28e52458e8e4912926c6712499230e3a388c2a3df088c8f751f180a247c294fc0f12385489e2b79226a3d7014c8f552098ce6482290cc7452431477e3a491dea0ff088c83f51cb807e472a8e4c2292391049e01f8126a53b024c8e1420380a2080a102c0510409081e028820684170144105440180a61002202c05308090ffe02983fe87fb014c1fe440380a6100a3b7c7470edd1dc63a387708ed71d1c3b547738e8e1dca104c051041107a602081e8a2eb01448ba437b8e920dea3afc7450ebd02c601e80b0815f00f405741d38aea074a1e0c573078104b601f812c825300fc09440d1809a03422d7c5710b5d46be01f91ae8287013c0a140b3807a02ca095c03f025504be01f812e8b1715bc2c5458f8ade163a2d6c5710b5916ae2b885aa8b5315c42d441e78082079a0f7c04103dd07ae02081ea83db01040f643d980860f621ebc04307ad0f7602183dc87b7010c1ed43df80860f7a1b9c74906e50dd63a4837486ef1d241bb43798e920de28c6c73d231916362b7858c8b2315bc2c847638e8a1d8a3b0c7450ec11d763a2875c8eb71d143ad4d7b8e7a35ea42dc63f10b545ce02191729dd7094c1278eeaa3db039c8f6529b99a62d6414e8b04a5331b2408a9292a52f188412482470d924a5625684af00614a4e31092929acb054c01d8d64a527187c04f921aa52319542cc528f877a0ffa946c6af0d6e1cba945c04d00a20a4a944c56f0b161cc411691b6a50f1b8c2ee872ea50b18dc0eb82589af71d0439f8d7a919f1c1c33285710ba6233a1dfc3bf2507014c2755281810a471c0268484a31f067c2b24f639ec6) (q (ReplayFast.packedGroup 6 0x139427386c903a201541038229044e3de43978f5b13571c544d5405580963dbc6e38dc909ce139436484c51eea155c0248f4d000e015402b85a329523de44f387151eb6508416982e705d63d7c79681bb031a52be3e087a1023d279e02a805700b63452417cd5f0b9901667ba80491e9a012c7b789e70b26168c2d394a900b23de22e6c7c3037501666e38dc92866155c0248f4d00963dbc02a805700b60164a578f5b0e2a277c0a1808102b63cb40dd84b90f863dac41783b70b9a15dc1ed54af82be50840a182cb021e1b224f3cf7500923d340258f6f22ee3daca5791c123923d0c2c78f790af2275c4f384f9141d52be8e494af02be1cdaa57c143239200ac39b94ad844e081aa55c10302b6050aa54c5a30b4e1cbaa53c1c903cd52960f5830d045e16aaa51c2cd048e0dcaa50c591045e4652a25c6cf2895527e0788462a93b013c02681b0a93703cc912545f8792517aa4cc6fb241d525e11681eea92b00ac0f554938cc2174c34452898dc6177494447bb8f3a1eeaa48c6410d270e4c9af46918d26183434848bf8ada22faa47d1f70a555236337923aa9171d34a44d2d30e2d521e15f87010f1152160158202a8e751cc33f52df8ca215b42dc92dea90721d4460548187f61c3427441bd8f0a06f2a3fc5bf0e2d474e2b891d291b3499446c920ea89351242be547d84560ac2a3dc71725b6165aa3cd20f0c060d6aa3bc7f710e6229c17184b50e3551d638c947390e62272a38c70d0b5151be2e786610d1151b60df850f0ac951ae33188c2a8d31c5425e5467a4461f62a32c8910f15518e0e08564a8c31f1c433545f8af6111c41dc83b10fd517611781eea8b710941ef5459857e1e22a2bc23b06b54b5e46b88d50f8e21cc2be871903aa4b5aa2ac6bb0609510ea2188d6a8a70b1c8cd830502ca04a2a28c62d0ea60e4456a544f8d760de243cc87911354eee9dd88d4a89b16fc2be94490e31512e2df857aa89321e44595447a2e2483aa22c3890ea5510e43d8680a8831b641c1859aa6ab16548b748898e924d52401c6d70e990c9672a81f51112200c19252e98bb64ba42d7543f8bd2019c042543d821a043ca1dc7270e421b2209ec02b004a04f49d35439a3c2508aa1bc15f0e561c94a1ac1432867043c08686c8a863024407491c2a85f0f94a16c8330f3d50ae100866d052150a625c942781f2048a9a2c60d0c36118a234c5ef268a17d2230c4690c261182a12c45d08aa189a39dc0e50e76126aa11c163025107e62ca81f8a843057c1138348a3a30f6c1eb864723a1507e3d48132a83b00d40708774a837167423d83fea833167c26f8400a82f18543128464a82b00ac013817ca82705a40759254a82303ec0bf8120a81f0bdc095540d8c7e17c28ebc6eb0b2120a621085a323ae47441ff448590661eca23fc47f09091e561e588290f29502e87a84751ea94dde03f9376a81304cc00881f6a80f0ae4118940584661cdaa01c1690385500633b93eea7ff06643b753fd833e120a9f9c16b27e64fee03e81c2a7f319c41d78770a7ef183430d8464a7eb154c0e153f382d614829f8c5b307994fbe07982b900fe070a9f6c0ef24494fae9c681290a461b948f052158c5a48529f4c08305714f9e088809306da05f29f2d2610f154f8e08886c8a7c3088c10153df8b0a17d29eec11f001602929edc4e102854f66262851aa7af041409453d58b0a0f6a9e9c093015d4f461fe83ff0e1a13b29e7c3b722ee17441ed53cd811202e405393cb94021e629e4c11f270a04d29e3c3b709e502ee04480ba8f7304040ba81350f5a1ee29e2c69b0d4a4f0e907918ba3160d6a8d0d295274e13a40a091a0a78308ac0f55215a42a1d329dfc22d03d14ef60a493af02021e6c3d68134a4ab010c92a53bb90e61c629dcc53f16d92e8e36d86dd0d9e2e8a9dbc5f7241d4ed63c488b0a7670b0c4b553b181b2035c83253af811a02e2875c0e501b63cea24fc417082243aa24cc49900c2127a9d6c66509054eae040808306954e8603d93a0a7534b4c3a853a7a52a13b290ec6f7245e48743cb53a58d761b1c27653a3822a00c29d0c079069509ce11f8272a73f02041a55177883a45da9cec87311a94e6e1c28a38a7334e641bf838114514e66574838b14a54e5e14180ed05612c7e319863b163d4e561c78a28a727319c2448c7aa7230e449c7c63b0ea54e360b3812ea71713dc08e84a7097d4e2607780b2a70f047c9c2c7a10f554e0e3748393058e1d7430a8378a70304741714ceb891233aa9bfc21b24a14df63668750a6f70e44960c6d725814de631a9356a6ef01e415c5375885a11323ded23d0f794dce0b78378a6e315ac8c2536f8dc21cba9b6cd1901514dae31c8752a6d318741bd53678cd61c341fd85a8a6cb075c36e857ca6c70afc45348af870622ba9b0c6d70ea14d7e374875ca6bb1b84399535b8de2229a9acc1d705c14d5e1e4857ea6ab0b1c94b91dea6a70db43645351a46a189a9a7d29706f14c8e3b787710d764c8a68dc4351a354d363759194a5e71b8c979534b8e061dba9a4c09100614d1e31d874ca68b1c142d752e78db24b9a9a1c4f909794d061638378a67f487472a533d83ea3954931d263063d4cee2b686ff114d4ce61638374a30b197c8c2533784920dda99ac5b10b55115e22b8626a6670e3c36c8750a6631e244605253a4a6) (ReplayFast.packedGroup 6 0xbe417486c8aa97102c236849aa7bb28049ee554980f2551e03e8522aa8b011c929554387720f62aa0c00b014d54fe095953da3ba4782a9dc45907ad54e6383870508014b9602583b525c954de09582eb05f61b22a08c14f2821472e17a91caaa6b025404b8626aa6711c405c53d5884a4f52a98c26f016d529e11194a6aa5f11bc05c552d876a16541f3536d807a03bc042449d8822036c221808926da1272a95c66f0ee5057e0af834b044e08c414b5529875e080aa93c6cd0b3554961dd83dcaa4718fc4e449df8cde277c3b8447b88f211ec313552189a204d2a8fc2510151097e03f80810b4617ca12bc2570bfa097a947c4210b464a3a9efc42527bd160e2c1830c8f071e0c4068336aa3b00bc0f5551b80720534023841b26fd54660a481011aee04ca6b7c1211ade1412a8bc167025146ae03e91aaaa2b083c0e281daaa2708d4116858a800720c4928800307c9281e0718a06aa2306d48f38120aa1f00ec2099250aa1b023405b4eaf85f6372245ac8b51d5e060c75c5503aa06063c0c18da0aa17155c74953bd81ae4ef2a84cdd31471541e026806905320ae2a82cc1f07462f2a6e9cdcf1c22390c16f8dd28157110c07080aa9aa7051c07c813299ff15bc2b88cc3198233ee2dc8cbe975715c45d58d53079233fc67cc5b319f52eae2df85b519f20f246a84ba98ade15c45d48bad0b722eaaa81cdf3030236aaa80c025025153fe04580a4a78315bc2ba93c0a9fb059c29154fb82520c1a9fdc08127f553e621183daa9ef056ca7ac103025153ce0798dd582c6070a5dbc3af0ee52ece5db8bb29b9f53cc6ea82d91b9d53ce16d82dd1c254e7e2b8856f046a4e7c2f845a7876a169a6cdc1c51b3553c6a78818d0306372aa78cdd502fe37caa77c16527ad53b6a768780a7bb1e849ee54ed8f420492a75c45907b9538ea718dab03163752a71c18d29c553a617b89f0a9cf08c41a554e581220342a71c18f1b3953863d78134a9bf224440a8360a9bb3d0c75054db8102020c1a654d9899a3412a6bc163025d53562d98cd09aa715bc2b88d551a9e16cc6a954d3829a133ca68c1351a3e14122d3c4cd0b4d533e082812ca99b16cc6654abd8b7216fc55e4bb78b662edaa5bc0d524a13d0ea5b8f42a997297c53183c914d5532669780b6a98f1e3c0da4d81a83e1efa6bfc32d147d27c62b7857513e135f66bf8d7d0b7e36026bfc5b50b7235faa62c5b51d41530e1968bcaa983009405754b78ae252dc2dc8a6ca97f052409a54bd82da0d32a5dcea11d2e1c5472854b9884e17c2a5bc56f0ae22b1e56385b5157d52d60628482a967182429554b18ade15d411781eaa55318d41e492a8a94b14ec5c754219cf212e474b53db8ade15cc1ed48e394020292470c8e311ca021246fc8df11c20212970ce971d16156c705524b8a7e32b24d5c03f13553d0e2b7857115932b0456585b3159137260b2812e9b8f46241ae4d1d8ade15c4037806d0bdd283e6d8818b1bad281e3c285cc940b1adc35792e093e308b40f549e78eca344c68e49df834a121a4ebc235068526ae08280932435253e2b78571127f020403f85ee91bb01ec0e147a78c9e1bbc9074055808e015479a47878f0e14122d3c4170aaa11b41f29301093516963c1880d2399161e306861505291606418885c860305849ed4123805a050a02dc16109c2015e20f851e80ab01540258f6f0b4a13847ba88dd06023cb402b8f6b22e60edc4a386eb0b02161c7bc405786023cb40258f6f0b4a13847ba84c500aa01247a684b900ae24fc02d85a70aee0c347a1857905ba3de47ad87292841016e2aa8f7280af12e42628009000e015c02d82d30dd2048c3d287a7104a217c1e58505087e154c29c8f76860323740258f6f0b4a13847ba805500923d348d7830105f61b943758f431eb6251c7b5894f1ef208a4925494f8e2a15e45074947876e0f6a46ec04b1ede16942708f75098a01540248f4d01060fcc210841d2382081c7bc8f731ed63d0c01585550af2169c25c8f2d235e508c37585651409169e004805700b614141e7882510b9169602a80491e9a012c7b791c91ef2169c7ba88dd0102020c20e81431ed600ac08182071e5a169425c89df0e2a0d2c7ad48dd8b4e3dd40258f6f00923d348e48f7911ba050c0ae815f1eb61cdc38a89df13e213dc2b28a0691bb01540258f6f005a00ac08184011e5a16942c386eb07b63dac25c89df13ae1c542bc8f5b05f23d0a2c3c05500923d34a108f5b0e2a277c4a784b905ba3dac7a1858707b516960258f6f00923d342d286ab0dca45cc37194a51ed63d0c25c857913ad169e0258f6f00923d348e48f7900aa058420f81430a3e040c37291730e561b8c7968f6b1eb60c347a182dd0af2251a02ac0491e9a012c7b78dc91b8e01540b084e1083e050c01694330b4e100202ac0491e9a015411382290e6e3d6c7ba89ab1ef101566e38dc900963dbc0248f4d00aa3cfc0ae88dd1eb6279c0a1802b2866169c10349e780923d340ae804b1ede37246e3805903a2081ca54834a91bb015479f8f7511ba3dcc2aa81c11341237602a8f3f02ba01247a6804b1ede37246e388dd040e00ac0e88059028523767ba80491e9a012c7b7804f1b92371c2d185a729523de4a198715028623741f9808480b3139427386c880ab3dd40248f4d00963dbc6e48dc700b2)))) (q (q (ReplayFast.packedGroup 6 0x18ac2df84a9079210b42bd94610a55571eae38378aca7194c34056518e0a16aab27c1e3006159361d49624ac970194423849aa5e71b8c2e892f32c93162c2c7841d076e191c1eb56478de613e438d564582ce04aa1fcc05307f200c28b4c4f922d1590e83f8291053208acb154e4b84660aea724ce4b1c921e226c4c5b91b115906336820103a651742d5563f895214aab1ec04f009a06bab1dd577232a1084b1b5639857e3032b1bd4a10be6465296dc6f10c9a16e42cc92db0e3158d6318825aac6700a425856318e8212a4452562f86960c22b16c07f044e04a4184562b81da0aeaae0c6d12b8158a63218665086a423423e9431128e118a91fc673247d53ee12183a906f5182e216860b1122499443388d0a8a7024c05847638a5a1d8a9dfc2c728a604148cd93bf060d514e163945303d201fc11694faa8ab1aaca2a56278b621a02b12c24323bd588e062847eac43180c907561f8dde1bec5f9561d85361a42a21c6330daa15f213bd4430f4e0a7c15088d72c3a47cc024804504ed58763d388d70f8e512c46a8873288616fc37793bb0e2e0564a87880b23994eee2df93bb0f4d1fa60fa87e92c29537e11f86590e86537aa21c64f0c561e9c2df94429a8b311454f81711a89586e31a856b03ae08dc1c592230fb2461ab0cc7030ee5585e2da8e54a8cf0a7411b946704b551d6a3a8680a8830e9cb09939da73a1e9a3f1c38d046e0a748c692850fc6233297cd2f9241d498e37f81f524c65852457d44124be22bab0ac5b31ca9515e160837f28ad584e19686f50e3150fe2f3943e905308a4414534f8e924d3ab01c62d2c0558063169600aa23053ca88484181c22102972c40925c956e60a595b8aa6f0594a9b550780da541a001c04b00054ba635d92e8a5bf1bf496f54378ae250da94bc749252d236637d88d8abcf105caf3556781ba559a98ac6d7262935de0808d76ab430524ad0413d80e604f2192c6ff06494f162ff93c48fcb194c3f2560585865812a4cc64f293104960a88124aa5f036ca97551f81be547aa99c0db2a6554b620a952caa430534a9053cd81aa4f32a09c235282550a60a6942883f308540fc53cf884a4f3a9cdc37f27354e561c69394a59b1bc496656118846147aafcc0f12bf1564e1179592a7bf08bc9ef558f8452563aa9dc4232a75583e3859228a89718aca25540f82ca503aa0dc421283522fe32b88bea833109ca0c546f8c7e51ba05dc0d50175583611581e8a763036c9d850eb81ce43aa45bc6f7116d22b60a388ac8f2f1bdc3cb489f8e86227aa64c23111150aae06c82ab29921fb2b05c16327ad01560228054928f10744a354e581d25392b04c42327b54bc620e92f08a13184428451ef839247ba8f5c41d23d541fe020907eac0f19cc067829891b30e8c46c91faac0b08ec1d1835aac074c44a4c55db8596576ab00d2f9293157fe0c58fba9adf054c6b755fd8e0649129e1c81906c117de2fb85fd278557ee2138522a9b311d4a6c4c0584623012afcc22b05750bee0b2812f05f60be2ad9c3d72b660f6aafbc41701ce1dd23b1c6490ec5564e21295928b5b1c342d655f581060204101802b028557ce023814d0f094d360f3934d03d157c6041807d0562199c15d55ef8dc6162aaf6c6650d1a57ae3098482abd3143427555e78aaa11c424d55e5ab2204a2af1c0f1253945f68be849aabc318743128486824b0b7409247f38fe61f12aefc09d0136189aaeec43f2aed576e1648030a7c307249f055d98cca10d43218626a6271d249894bb78ce22edaaebc2c9059648d2aeac42b088d574e37092ecaba34b9c15f9330ab9f1ac435c8732ab9b13ac383886109d1173606b85cc852f34bc3d480b9001604ca147c2970c3a0a3aae5c66f0ce219a45b155c98ada193491155c78c2a1d8aae2c8d323124caa98ed31d08c9570e077929cab831bf427c92de917b08fc45e55bfa3861182aaec411076a11b4aae4841aa9611b4420507b88fe45dcabb907b0cd6120a1dcc3d72aee0ee423e55bd81ca06f2addc63f0b1556e619c956d02654f8e08993e2ab6b0224ada55b781aa3bca46ec07f11b956d606a80a6ab67191c2c555b1876a55baad7c46d2add56b60e281f6ab5700ec2089250a98f531c05355a9883e0212a97c08d2a5d55160a49544ab4f1c9439591e0ab4b10fc24d55a38f8a06d2ad0c17f0369356e0c2808b01c2356cab9559f85ba0cf2aced2d30e39566e0b58522ab331c441a25597890a0fa2acac16b26d9564e2c285f0ab2300948e1558f8b46081aa57d4af03695636ac494beab1705b41a55589944606eaac3c1852ae1561621283daab071084200558181de55fe22c80aeaafb05b439684270a3d36066c081b2aaf703bc05751e7823e479c0d9557981de470aabbc3b7083a0f5aabac4230a3555ce0708443014d55c604580a6aaa31c2ca9548419086210440e8a012aa255be20583e49aef05246bb813486770cecab6c80d0f6155ae1138342aad30354221956788e24f32ab2c08901aa02e2ab1c1b3249e0ceaab0c10b0285557e048955e94f71044221818b14fa1cec2a38a7aaabf03a4057555d89aa0f92aadc22f238d55660818300aaaf464c9d755558cde1dc2aa9c4110935554600780a6aa9f0414a8b554d8032008404242d1839a0b4200fc017003e0212a9ed53d02510be68f0812885d3) (ReplayFast.packedGroup 6 0x39bc3d35457a26a32f42a48c970a9631d40af8c1f09522f2c16187430dea1b443209457196a346c9b38c610b62173c659856b2cb64712a2bc3a305861d0c99d881328ae2e44374875d15f60df4b0254578e860b0c99d881328ae2bea737ce6f2e394b1636892c4a26b307c89a970b192d44d644c8cb50ada2f2c16187430dea1b44253878b24c244d298dc229041144d628e93f9196e2d3c18dc1f52d85057eb738cbb226a32f4388873d17961bd43688ca50952152c63a971b074e2d3c33980cf0a663a6cbb6816f02be229c43288c72635057e299831b061e407c0af972aaedb090cb7256e7997644d465e8bcb0dea1b4460f82c3074639bc65284a9276d0d5e1ab8890a76f1cf445288a711a6231c9db513599762f2c388970b0a32325c27c8899196a29a489a96e7118e4dec57d56e790e65b9c1879646aed71ba41c98888aed3577c0be5673870a08ec3189672aecf0e7c3d356f98da2129cb7c57658ae217ac75056ef894e5bbabb1c0932af55bb63c4884911625bb2172c1d726ca1fe4172561d8f8e1f7c8e2825b0b625872710c6d1094e13e43c48e209017211440557618b7e15ac377873f0da2235c46a87c710e65b2c453575f819e19cc91f862505295d7639f856d0caa51928ffd1ff2d01488e32f842b24455b4621796d08e2712a408e86d1058205c41c087130a5618243028d6706c15d6e5118138a26b14cc89a53b7a76e1d32bacd4e503595d5e1fc83d307810cd63688501066a1c6abaac5b5116d5d4e9b392fb29015d46431877726374c6cb1f45a5843a1692389c2c10da22194435877d109a1fdc93284bf05c60d84389860711295d3e1c48750a5830e1c960574d8c562242a6fc56d29bd5d2e895912f0e2a4432ba4c0a31dfd5d1eb2b868eae8b1c2c3645743a32602e2ba0c6410eb5593eb3d964eae7f0bb4364573d808200fc185573b85a60d12b9cc65d25f15cde3bb92a2911f15b432c81f5111d4dce2548741118e2304453923d057a4dccb325735819e0a3ab99c3c92d1d5cc67f2916b0972453ab97c0ef28055cb62549720ae5714cc88d57218e7e5c82b94c0cf21195c9e32e920eae4b193c31692f8a88f511c46057238eee1d42b8fc8132e3d5c869e286a9114e4994b8fc8d528f14f1630393c4ae3b58c4469571b8a6644e2b8cc1af0356026406852418cce4902b8bd12b224612e47e440a98112035405457158846148ab89c42109d55c4627684eb095a0ffab87d4e503515c3611282b0ad5715b421796aa85074a84141908cae171c2c3b753e980fa4fa2b84c4b922215c1e8438fe503163c92b82d477118d5c0e1d68770ae0310d4231532583aa1b9c992538781f2051c9c352bba57604d2b7fd5df2d393b260c88ec8adfb4e84a015547a44a05acaa347bdabf6109c3de56fb87564b1aa2cc6f528b116a633485a8adf31bcc9da8e98abab108c1ef489391265752b7bc6e72deb19142c8567b808601042c8564fac9e59ea953c70b09d149c636883c9254e5a9a38fc5b126cd1a76368884d10e61c7c38d85b10d3a49c48ca4e49857e3922b43c4a72d0d52be0bf94aeade71bac8c856f18ada195c2178890a8d347141e49468a6b715b49ad51918c7e1a348c8858aaddf13e4b76ce992db75b6c25e56eb80a64a5402c8114ad1f230491e96650952231c42688c910725a3c9ba56cf85861b5cb675673ace60d82b74c1710a555b9e36b873d094e5a32b67c4a72d9d5b961bd8377058e0e72b71c64708c55b862bc83ccadbf10643c256dd8ce6120ab6dc5b107864652b6cc24307520ddab6bc2c729f55b5638285a8ada71acc35d8734a5a318e432f92d0ada3197c44856cf8e0225aab66c1712d015b2e38b84b328955aa68d3923d095205c4b5456c982fe12fa3eac05100a616ba0fbc1f70faa1ebab33c64d2ccd4ece37a93b2ad8f1bd415f9476ad8b07d44504d199a32126ab61c64d0b721bc42cc54c7811603740c094c6ad8303ec08f5387a70e04caa57c0fb029e52bab5fc03700761302b5ec5b90de21c62b5dc3c32d73191c2c656b78ca21a02b46c56d2d195ad68f0812c8cf30f2436d856b085a18bc3e388391122471433c8446ad67030c07a56b18c6e15ea41dc83b26e95abe25e96ad90a2225240cc81906bd5aae32b92229d331b4474c56a98a5618241af56478da2591a9a1c4a726855a9e1e4944aad4b024c0be56a387b61182b50c1712cc95a7e421954a9d331bcc74c569da7c605f23dec07f0be9064eb3287bd03255a6e32885bf0c560f24245944b10f321e433f5699a7865992b4bc8132d2b14ac30288a6ad2717b4a735691895205c4b429664ad1f0614260568d8dfa229ab45d1f310f609c4340933583e24cd2b44c6690e1216aab43c4f9097d5a163a1886510d6229c932860706c551de3689476ad07108c1eb5681895210bc295567f8402074ab3ec1f10b5559ee8eb96770b1559e61dd9677884a0f5ab3ac43508c959ce3528890a6c71bd49b1425b814618f412d567180fe01e4158566f9f8e3c240c5906eacdb18f4448566b84620ac2b34c19120dd4b6e0fa92daaccf16e4340445b9f6e40c40c28efc88a7114c22d8626accb12a4b3056638e0e13b2a26c62b28995986216852aacbf54d4057565d831a063c75b565b8f1221dab2cc435247d595e07880b2acab183430d845ea4af192492b54618db6)) (q (ReplayFast.packedGroup 6 0xe8cb7387a7195549a6b1083a30dea5b9c907864b2dda48bc3d3979b2f2e264c6458c8d1692321432091910a92272415782ad190617549349280af3b32dc29f8caaaf2f5e5c643579b87461bd4b73920f0cb631babb0d6e707461bd4907865b2eaf31cc29f8c74adcf234c8c496e70da25d5ab73d62105861bd41d188d32312132cbb097992eee299cb1891b52dcd5e66514968515f15d8646991892eaf298cbbb8af4adcf15ac5355621ac425b9c1c486cd07461bd41618a632f1e299ab10c3a30dea0b0c5398c912d0a32ba1ecc3b707b1534606280f4961f18bc58751358cb644d29dbc6390c662a023f9c7f303654d463329350917b0534a68452985861d0cb7688bd11ae235445385292789149695193b70a4a23048b891a72c414f163a1865d047e22429abc6e90ebd130e1e486350d9e1bd419693c50e3622e445987c710964d5c16f84c2ac271b4cb0947d190be1f42b42c1712d0951fe367947e99bf123c24a8cdead0b1d0c36884a92d095a4651c8b872d222e3a2fbc6730bed5c7e1f087968997132cbab837d19225b9e37a86cd2d9522fe2dc88be89975d841be823b11b2193c26597571919132e26597608bef033c14944cb89961b3c36586f52eae17da8c8c641204917de1be9605102a1f7c11d88d90caa192c16183a30bee322464585cf2321132eb7384cb2eae5e5ab73d7572dce2bd41be9757047623643278c8cadcf0df4bab86412ec208ec46c864b2e3e1ba4bcb8c8725da316cb738a62af2f14fc6425761aeae2bd2b8fd75717155b9eb73829b0d1d132e1be86f507460b0cb90971f10e61ffc3fb9757065a584c171871b064203e40a3841b09965342b30c1712cc15d5ebb0837d0da25d5c37a82c307465c842548caeaf2b1ea4a5f5761aec21b441be83a30dea0b0cb9084a91956193cbba8af8aec30df4bca86e92ec21b441d186f505865e5c0af84fd2e425c7c25484a710e62be464a8717047616c446c93670caa32a2bcbc6410586272497690250b620a6cbcb8a671452297c254823b2c0a10b431e975d102a29b43e385cf238a29aabcbc3a305865e5c57c969115e15e5e16187432c0a5b9c409881718be1df4254969582e25a52bb0c6d106fa0e8c37a82c32e4212a4639976115f15e56368837d07461bd41619721278a12a45c7544794ca511c5c6579387f613cabc8c54d19295d8611d865b11b15bbe11d96eeaeaf1bd4b6554478da20b0ca2356e784765b9cbbb56cb85860e8c2fb859b2d965e42b96cfc91f36060c0c78f8f27a63b02b77c64f11b15b9e3bf825aad5f06247705621ac420d8aa38c6810cfe57dc38b53e58ada4f9472a545789ea15929b9c56b07925aba45ec65d11794beea3892fb09d14d8e94a92212eae00c28cec15f179532ce36896ee86ab0e2c141c237053a096a13ac7772ea20d543a8415f82be5b9c1d68ca5095232f439f82752dce1bd4368871105060df41c98a6917220d1419682bf023a393ca2b4283994a12a465e873f04ea5b9c37a815f0da246d4659856b07522d3cb7688d526c62e443748693233a1d7a13ac28304ea0df465d96e70dea057c3688751118245c41d496ed169d09d613a8283997a057c1d696e684eb32ecb7386f502be0e7c368827518c24a8c46091712dda483c5a785ff04864dcc652427582be1b44652839f0a96580c2a48c75196e325c33292a1211a346c141864305361a2405a8cb5169e16c413a564f8dd6593ab73ca692dce0df4b968c1f05861d0c0af839f075e2d3c981823f196a0d6c2b688151c42498464b831b28d632dab73d761183e0b0c3a186f502be0e7c36891b5196615ac5348ca509525b9a737c8730da215ac73757619976307c0af839f0da229a41c493b309523292b96cc1f05861bd40af839f0da232f4bb0837d2e5a3292bb0d793197a0b0c3a186f502be0e7c8da8cb314d25d8465b86410eba1ba4652871317215e4e65e82c30dea057c1cf86d119765e3c65257918bee4be2bc7c4a9276d5b2e4608603234e47eab4bc5b903ea1f92b42d6852d2e5b2abbdc6d12ef55e3611f8e829cdf39bc45354718cda51c2bc5c37d23695e263bd930ca88f0cb408e838105c5388611f82c30dea1b4425388a71026227c1ad81871c413a0e741835aa76f4edc2fc85ff288e1d32bc3c37f278958063279600acfb19a4384967caf0b1fdc17057838dd65b1ab43c6d12d0d5e06316874c8c0b181491e963eaeff08c48ec486390c612a429586052c615df62b5933126195dee19682bf071e4e02bbcc3f507815bb61d39726ad8f13e436896eca44f4654abb9226a4e313e493853c5865a0e8c16186ef0e865c7c9e296c6aeef0e14b025761aec21e9abbac23b11b15cae0fa88130ffe0c7aa2bc78928ad4b26415956e83730584afd40c381864b220dbc1b700ba06e2b64c56d2e552206b648880aee72324463926110e65dbabb8c30f0e315dbeb5e83132d855db609f95faae5716e4b7c571d8b725c6e44f8d6d1ca95b3e1c496cea61f4c3c45956038c9e580ab73c171114e5a1440994b2ad9705c4a59d4b306c539be36885bf2d95057e737815f17961b443888ca5095259b45c88345065a0afc534811d2dce1fd4171838b15f55b9e19687411c9e5162b36c39323be185434954578fea0b8a89ac42b2cd939be6528c1f179644d465e83a305861bd43689457196e) (q (ReplayFast.packedGroup 6 0x5cac61593710bf15aae11b96171caa331c2d896f2a6e32c1c1c8863b26e21994333866119022d6c66782372d555d3e9bd8c92ad57166c65896ab11814dc658383910c76190c163874924921a3c9b8974f085232c42cd88c1247a324cbb2d63f02de53eaba7c6430d1e492411982c724821abc2ba85710ade07a42f88081084a539c23183092a03540494f5371846616c458383910c76190c39e8b5b0562166c46487c724c24dc472a8625199e527c2e783c32d62331a9b8c5b10c86498472a8ccf0ae2474c2e786271902331c2149370a347468c58351db8a7a32028d1d1a318da1b349a391db19024cb665e853d1961476e46388730c8632f437a86650d1216c48ed8c92a34732f43a5932d119220e458391a31902199458380a3087e14d479292e7816250c404b84828bf32e7455386cd0dea32c415f8c93071e1cf49c084a90fea1fdc3c488c70bf24b9ab95c4c302be324ab7cc6430d1d218e431859aadcf10b444856c9a41a529c2d556c78ade5d92b55c7412d5549063a49240acd31b5cba755e7831659a2ae8c0db2bcd04f6035813ca6f31b6c9bc55bd8dae4a8aa94c6432e01471636d91c4a6cb18dc9b25413809a504aa23d1c7010a013423f4a7b8ab229ea96bc6cf25ad4ece36c95d0a75310b4225487d8c6e4d940eb887ca64b16d46c5471d8fee21cc17093250e394dce11d8ad4a57f39cc6b6831aa3fb0b0cb958e729d2b1aac30d876a9c430e145834e098c1a230a5c9c23f23fa39ca5b7c6ab24892a9e1968b9c8b531c242d44a3d88ca11849fb84372b0a4922303c86510d6229c932860706c122060fa84728e271ba495b45ffa7c259221c1c1cf0415057e389815f094e12a464a415f8e261b4437a871105862e4c5b7838302be146427e93a91d2a1b443a188a7118e5d3c51c438396de2e4c2ff86d10dea0b0c3a18383118e230442688a72676469c30385f91d362a9c27c93a91d2a15749818e09110228f21c1d74f0ea20e0c51c4b6f8dea0b0c5c987130e222dbc0af851909fa3a547104b6f97261c4c36886f50586154c71086070ada17e43a688c71182213442a8873234e5afc74d8aa709f25e1cb238e991d2a12f4198832f0aba10547048e89110256f2553c6d117261d3446091a70bfe1c4c5538389276639cc1cf889927f22dba553d303154d388636887432efa229c463974f0e9a18a4532978314d52e4e5c985ff0e261c441618e2102be146427e8e949c4315b4303856b1d364c0c5368ccd197e14b48da8ca918ca0df40b89698972717fc36886f505861d0c45388a5102622ccbcd871b065a511c71092bf17365e4c5c952bf9c42511c16186d10e861bd43c488490bfe229c409979b097a0f0c45288b30e2e16c43ee93732a52198c92496f90dd2190495f8afd0d1629ac631823b070a0a6c12d53739c42511c16186d10e861bd43c488490bfe229c409979b097a0f0c45288b30e2e16c4b6496c726e63312b63c6e9257e4c0c65f552999a6330437496c6a6e754a46664e218bfe1d0c16186d10dea229c409979b114a22cc38b871b065a4ed49b985b1288e16d40af8e212f3e5e829b9c6d126e616c4b738b97170e5e963319248adcf16d436893730b625b9c331924926063192b73ccd32dce5e8e37492ec9c431d0c37a82c30da222944298a73199a1c242d483e109b2226418a83af1c422d62bd0c53b1955511e16186d10e861bd43c488490bfe229c40987f52f3612f41e188a511661c5c2d887131942511c37492bf19324ed464e979f8cc61904344579b8e2613e45328af7070a39ccbccd3f916955be6662863f2f0554a637585ff0e1219a436886f505861d0c3c496f9109216c425e85ab0786163c0f181e52a522262bc9c6e72d8f1914b63488187122202bc3c04b008e1362b4bc6452cf55a4603a8041007e01cc1a58302ad0b173c2c65621819e46a2449c42b112551ce0518f10a78719342dc94728e2717fca35871290c7497c73947138e2632ac38985ff10c64ab45a6486387421bd4161930319525a5cbcc47138bfe51ac2ff84a90e161b4437a82c30e864ab4981876f073e5a145378a332d2229b2302c651091e19fa2ffc4c3196212a436884c30dea0b0c3a18a752d0a05c41d0871316b62e743028cdb0bfe218c0af93c310ca5a04b508c812e5231b29e1c6d12c42229c2b58cc690c71904374817127861d746368b0706fa08ecb4c460582e212a43a1974f118e230430288a68bff130c66a874314ea1bd43898b9d0da20b0c0b8886311665a141d08b5b09521ba42ff86492786057c8ed875d27922c1c1be96210476204c1b045ff8e8629d40b884a90da231b4216966510ce219443588a724ca17fcb398b06a7871ba40b896590ec632041be8b072d9a08ec9e15761a61a520cb0b56218c8a1b9c27e86d1109a21ccb1056ed878616c495c5473a8e6476ab73c6d126e616fc63356db865a2caab48c5b927c94ea637a832d07064ea438d4e73858639cab10d6db23b54ed62b593b528fd4f2666385bf19a949a607c93c8899708fc1ad44c3898649a4368962109960e8c37a82c32dce190490c875d0dd25a44bc39798adcf49a4b7383a30dea1e9c1618cab2d0a29ba940c70d2f25130eb1092810c825d84b73926902be150c27e853f074648bc2658ca9192a46d43ae8d1b194e1ba462f84c3171d4a06934815f0a7e) (ReplayFast.packedGroup 6 0x5d4a585c6eb235a1b2c1a98c0716162c8c9bd8ab2961756f42a585490e9a4d1c58a8b1f1a362c2a61dc16f180530b69b394812eda4a02603cc0726060d4a603c6eb180d300eb3291f72b791dce343862686a70d4c3b991ad0dd61ba43658c0324da1d32601c8c122e248dc5e647698cba08fc1d283890ed259a23b9c7730dd6331a219c6590de215b4254873d0c5a16e498793170e9a48543fd804903e6140446488c704c6498443d96d11122213443985970cfe10ccb5f92c928e109d6378978f245e09d4469477386a646b437586cb0d6232fc37886590ee6198c3378cc118ee16e4ae08c9918064a9c27a9316980718b41f0921d0b2d1dce355876a8ea34b4cade43538dd60d4c5a843ab8c8649021a9c3ab06a61bac60386ab0ce21dca1d5c6eb06a64f241d58cc686a74ea41a9839f235a1bac1d493710ea2308cb348389118245c4b548c2c8ea348bc46987772cd230821a9d3a9235a1bac36586b306a6300c61d8c4f258e0df43a888c122e248bc65f4c3ba35a1bac6018c2d11a61ddcb348ab2985b48bc6b94c038dde46b437586cb2f1e30b40af827511a648bc6014c2da35a152c37586cb0d664e04917923311a618e4ba8816f29f630b4b2c8c3a86a71bac1a98cbea6e34dc452d43538dd60d4c2a58ca6a7934dc4610435386a61bac63b4353a7521bac65391ad0d961acc1a98243258e0dec1be816f0ea2230491e93c886a71bac61086ef235a15b4365940909521cf43a687510bf60d441a988950efa58faa04c4a90e7a231c460935b247a0d649e4d63f085248fa9d4c6eb16a14b7637892dd116d301e00a8c06a7031bac65f537182be2f3298bc6f10c5a16e4a45530f8c5a5b0c90ed4830e9946b637586e91989468e1d6876ea30f16e490e5185995a16fc653517f8bba1a42226c24d089945ee337847c9c9311f4720c41f0801374638387349b37361c10e821f0e312b0e31f8ac2996703cc15d4aa784a63c924dac2bf0dbe22924d8c5b1238922ee275819b08fd212e3bb875290770fbc23f47fb8da218b49878e988fcb083c6cd47d38f5a1f4ca044763811202da38fc6e10eb517e639584dd0d9115a687d8fb9097243c225fc163024d095e26f847e822f47141e4883a802b095c00a8cdb022e4d5c08b8a7504ae1c441a28aa7173a1fec885411784ae324c53a801519b65cac61586f5097e045c08e8b9d058e1ba4185830703aa0c9c8da8cc70ad24de438f456990ee1f1c45c87e4897f324c65884a904ae1b4400a8cdb2e5630ac37a85f910fa1d8c2b484be8ec7324c65884a90da21d8c3f288b3109612fa3b1c6d1109222c42608763078631b41e48cc722fe4ae243eca75173a1fee1c58b068bf3324c65884a90e82095c368801519b65cac61586f50e2217e44248851117615a43f28345173a3904a2c47e5a47a32c4649876318da59940b793828ec71ba4368876322f632f22b4c257002a336cb958c2b064e2a9c16386e9060a07542b4871f98da180e32486928ad3213c3e38c9326f215a22fccc930952095c368801519b612fe25f84c109fa32f42968c6d079215a68da8cc684af324c3688a75002a336cb958c2b0e921bd4388837d07260d145538b9d057e04749c087f50ff62144658874109521e24b4382570ada15a46e88ca30eae333c38696b48b9f02c4a29824906f1171e0fa8cce86630e2c43e42578dea1c441a28aa71c922e7200ac01514e908f6bc288c6847319949244015960e005466a862d0d9a5cac61583910b36232446388c10fee48f4649977b173a0b1c11c8c81047a32c211cc01519aa18b436683910b36231c439884d0472095c3238c930fee5dec5ce86eb1966328c2b788c924c25cac6158749086a0cc45ad8243262d0cc6366865306360a74667871f242908f666a862d0e7a08f42178b5b05660a7471c918484af5cac615801519aa18b436683910b36231c3fb8c932ef62e7416388c1247a21cc46492610f8e08e439e86f5198e4f2473787191d320c441878ca3243e1f946678b5b1962346c640823d885e5d9211cc01519aa18b43668c6d2546232441c8239197a125458380a3275232c211cc01519aa1b3463692a3118e1fdcb958c2b0dea324cbbd8b9d058e2c1c63686cd254623243e38c932d4e331c37588c710e621343ef88390c5a1d2c1c882390e2e13d429b855e8473485c64080a30b6216e466793671946591cb438327022e0c240ea8257230e19f4304844a802b1b342fc91a326e231b431c8015199e2c1c1c8859b1192231c3e388390fbe21cc11c823d198e4714649423d814618fc37585cf047908e605185b10472331c31f86eb047b46542c583c303aa46b211cc5b10146154c33b89b5136217142e382390af2113422786090856096c64080e726ce1b046518c930662591a11cc77919250056583937118da18e48d185532e5630ac2fc86cd136e26cc4da89b10dea0e442cd88c90f8e20e43ef92612d62320433296ab16b60054b798cc6802b090c05186770e9215bc31f86eb248210a4226844b078610448eb919503aa078c2d88257230e4d440738603047a08e407b84a10b2e210c1da8014ade74b1464956b1a6e231b41c885f919261b3431c859b119210ac39e856d230a2d6c460923d2e5630ac16397651961166643986cd0e7a1bd42da92cd0e2e5ac42cc84b306224d6a9b8c6cd0e22))))) (q (q (q (ReplayFast.packedGroup 6 0x52c402d41f100a4732405c24d0a920bfc2618b328c03093421982ff167e0d4c30083a5169518063008b6d0ed22a92300cbf3261a180432e88c1247a58fc0b88a368b3316d4a3d44338dd209345b582fe875714dc2b142ff8dd20bfc65782ff08661ba42a585490b320eac40589b116b9202e2a4854b0dd2202cb2c8c7e901733846768cfd0f2f033c1fd847e87570bfc2a586e918fe1e5c59f859905fe12a41a986e9075633323cbc2ff0a921bae3748ca08b3310cc17f86eb049a2cfc2a483530dd216d42cc8b7313ea59646768b21155a18d43c5c0a3022d16662a58b3f09521ba463f859906a609342da86cb0f161e5c12183a92c0e07c496e47978f160d4c12685b5167e1bbc2b586e90d961c5c96e88b3116258c48b8922f06322ce23c5c65506a609342da8b3f0dde15ac37486cb0d621aac27a84e907c2165c441888524c258c446a88b918d6596459c86ef2ee248ba2ccc353049a16d459f86cb0d621aac2cc46eb849a2cfc2a4854b09520d4c37486cb0d621aac5a08c3f189a596461883ab184616d42ccd2c5255221dc27a88752e3e13a21d5c6cb0d624d9ca4085b109ea4aa217fc433167e0934377873f06a61b2c17f83ab0952152c2a4977d261a231c43985991846305c58a8c1a8b3309341a9930d118e21cc46492610f8e18cc59f86ef0d961ac435585b524664b143cb97550e2e0f8418c84f509d22f6459643ab983a0bfe1268433167e1bbc1a986cb0d660eac375964d29f6090c1be82ff02f205ec4cf874f15f2232446387c724c22134439878b192a202c5e485991951202e36586b30d621aacb3f83f925f51e2e2a684a72c8e31cca34965918bd1bae2198b4d07570d4c59f86cb261a232441c83ab0dd61e2c51946eb8a960eac5a38b3f0a96093429f8353261a23041d586cb05a61bbc39f84a92efa23243e3887b118e21cc8b887a70dd62d522ccc6550b311bae1d586eb2c522d123d3c6330dde193c2df8c0b28961a0433f947f0f4e510c38c83c7042e039c280830f0936202c19b43ab849a0d4c59f930d118245c491e88c710e6232443d86ef0d961cfc254977d0a9618cc35986af29f605bcb1f8c030852180490783ab0b7e1a0438c829b061e48245e143ab981e59641d58c7a981f48fc62c4bd997ca59645ec4c0bad4e1ee66ee95bc88671ee41a984330a92302a219c24d0f722cfc37783530dd61b2c6078c2d0a964c3446488c70f8e21cc5e18bc7162a2f3c21992c517a258a45e04c2d8f72302c1a94c0f849a1ee41a9865d074e2fca605cc0b26191ee637487b90a96152463f8ca117aa093437783530dd248dc46b88d524c221ccb0b8b151999302e4609171180f48dc5e44c01874e2eea5f9c6ef2f12483a5f7d171246d2dee31d83a707224be259fcbc5167e19e41a99789246d2cfe5a4824d16f61ba43598bef073e321460c854b048631bc1bd8af514c6596462d853728a62cfa5f7c6e90d66321460c854b18de596490494fb0752316caf18af50a6e51cc5314bdf9886130c5f74b7b89862f125bcc66508f9097612e80df04b12dae2618bd4967f028c7924b37987e130c5f54acb89fa46724d8cb6716e6346c5bc47b98dd232ba372c29b2df119e63748c90868f4dec3dc88c8849b1b9433c8cd9049a0d1a1abc3872d9509361ab824d0dd61b94b148c7c86af152c1ab47d182e232b2239d0e31eba09a486443478dca323c1a98473068e1b943e88c6890cb2cdc1d18b3e8fa31b943e3835326f20f2441c84730c6609343658b03089a1ee4538444d8c1211323dcc3912c391e2e1e4863326ea5a3c2cd8189032259948fc84c088f3189423c82988cf32dbc12645298be21a42260c4a907921302292c73f0586359c8fd424d849a0d5e3728cac864b56c4980954a849b0c94372824d06ae14fc6c24357864a1b94126847306a618cc39f86cb0d6214fc2a585491a5a352c6b184a9185a4c346c188c90dee48cc930977d243e0c64600424d8dca323c3728bd308e61b2c16986e90dca0d4c1928679049a1acc1ab83a70a4a59645ab4525984e2d5c6348c3b29f50d5e19284730d961b94b018cd0849b1cfc2b58357049a356460784a90df60b0c3c488770a9235ac68d936713623402126c24d1aaa302c25486fb07460b0c4b5838915950d5e2b587d10c66093439f8d551816364425486fb07460b0c32a88a70f1625ac40988652966149c1ab424d8c6615ac1268bf32c3e0e8c16185290a4a2dacb2c8ce6849b193c31985530ad612a498688c9118248f48b891a70a921a7c12687b917be596459b47d18e7e15ac6ac8d99181e365425486fb058616cc3c493e510ee2dec8e296591a011a7e1d293c5241e1a7c29394b28f730e8cb014679864a1b942a58c7c8b831aac8d244738dca1ba466b424d918e213446488390f8e12a4319873d079219e49bc91c526ea130425e81c70b861704126815303b21f4428343258dca0c9466c443189ee43ea1a3c8c926190c961a9856b0dca1ba436586ab176e46948d1876f26061dac1cf864b191e334466b8b5718fa309c6658bd30c561cf411f85b305861bfcb0a81f5267a4f94192888308e612a4253814b068e227c739843107121ee2591c0fb163f053c8f34b0bac5214da1a9c6e50dd6330c1a986eb19110d4e58588c710e6301c37783530dd6329c2a5854918ee326458ac6cb0d62) (ReplayFast.packedGroup 6 0x383c2bc8e22976b15bc2b88bb49b2b08bc5ba842708d12ed65d785b3176934d632686511a69364673e8e75088636b26c7d431052536360eb8b069b17386471d82511b69362670c8e5105ba376a6c2c6b70d861b1435e86af033a066494c4d838ade15c46b9c07d00f617ba405c5710ae6202a6acc5711ab135ae11282ba9acf15bc2b88cc70b66333a6b1cb5b053a2c1a6b0c53b196135666ac85bf0b66365a6acc56f0ae236246c64d478cfa38ea6a1cd431a1e151c6a34d558ade15d4b064d4b8ade362c2b88d930d6e1abc6a54d4d8e66109c9014d4b8e6253146684d2d884e17ba673cce71971340653a8c93023a2e7267ec50d26dd22260e3973d111133be06e814f031606ca676c42d2c35339e8ce8d4c8d3f10b42178c588caf15b432b869e99c303ccb3547e7a33a32e23edc7db0fcd313e5a6829d15f112768b2916f21fe42b48a78f251eee11c433e825109393136843855922c9312e843916b0ab64592621d0f92152094478f4c3f873a0dd2601c60d2bd5264e4c989ad1806262a470c38d072223821dcc425077130ee2f385e9010930de843818b03023f949eb904c98632ba40518a52985b3dcc23a9156981f1b3498b4c01abfa148a5fbc66500a6013421a848097e73c7c82481851fb52fbe37092b697cf48fc91c4bdb883e11f25ecc38f11212dd6020955a96e7107c18084e1005a0ff25b8c04f00a613ca5b6c2bf065a51da5b5c3dd128e59d45aed43108fd2d0637185d106a5265e4c9899701092cfe23893cc9673014cad44b2d870a4c62138c65904e12c8632e8694962b18ec1c8859a8dfb10d4b6e46cb8dfa1b2a51bc4a70df25c824fac6ff23f9121e21e80cb090d25ae2b5974c889f1a8c34b869b0d4a25aa224c44f0bf611224d8c5710ade17c2465cbef1181221eade8ddd26f11a5644386950d32462a34ad20f0d2a221a45cc3a329312246316859a90d31beca3c4271874239cc0fa8d8f04e1215611781e88fdf0b34123837a8fcb54d494f46e9838e0c2c183822d26411b2e32b92008cf3024c0184671835602640d745ff838e010401f83088b83344c6b04599838e01d4020803f00e658ba111c2232c590d4e38486690b5217fc2d542738ca618b43a688c923e60a744509335242909362a08c72838f0d4c12685c1038e166413986ab248a19c41d685c50b7e1fea338c24d038e1bcc2e084f904e60d4c36588990dd6522498645998d561ba412682730b8219c40e384f906a61b2c2cc824b0cd248ea338d48d04951666666859918fd1406611815f179d0d460af8c16838f19e42e0824d0dd2092c3658353049a1704319930d11921f1c1e382730ce251ac0e382d30d561dac981864b0dd6510c3f28351242a0a8457f8039261e4c5c280857a8fcb2f44bb08cc88dd716fc2da8cc88cf309cc35591a28ce31aac13992450dd6071c12683530d9632741a88af68b8b17145e844918922306a0e3c2730d5649140e385c104e60934355867116e22fdc914815f189519c65aa92ad04e517160af8c248923057c5e341c78b8209cc12686e9038e2d64125960f1941092e614815f17a9071e0e3824d0b8209cc3558bc9169a057c9148c1c838f1b2c1a9862b049a16fc98688c90f8e15f443d873d0ad60b4c2e28651085e485433f88910496085c24887ef038d171613986ab049a17048d28353261a231c25486cb0ed621cc39e86712b962cc49ad930f06224b322bdc0490fc90f1e1e385c50af517062e083530cf218cc434856b0d96306464288b91692215453148b98d562edc13945c198de17041394875a4be1d3a2ccc6f307c6195c2cc486990d209cc3559245191921a63748c9110d209341a986cb06a22bd2434cb4904e61aac91448558cbe10bc434480b88420ffa0e3c2170496071c0ec47b98f7247123d3c38914e91da60af8bec8d3f10bc8ff4601a1e215e484c443381da09fcb86427384e60934214c01517ad0d660af8bc086a316fc329829d24290bfe1d28c00858b2324463926110e65d5418992cc84ef2f9c2618c3684eb13e41a8427384e6093417f84c3179109ce139824d08660bfc261854b178609343778b3f06a64c34463887304ee1b2c39f84a92efa130c58a965904ea0d646018bc084eb130c13a8bce84ef0d4c2b58633049a2cfc254930d1192230491e9171234e10a42618b2e84e7093417f84c304e609dc162854b17c910a632e869e858b093417f84c304e62fd413bc24d05fe130c2a4854d17cd09ce126843305fe130c59f835304e6033c13b908d058a13e42a48bdb06a30f24ade88cb26290b16139846b049a10cc1a9863305fe130c59f86cb17b22fd4ade9733148d09de12682ff09862cfc13b919d0a7e150c5fa427784e609342198b3f06a6596413b8c5d1816327213bd6590aa611ac126843305fe2cfc377835305a61b2c27c854904ee32ac9ce947e84ef1cfc3778277094e0d443a788c9118e23043e3887b109a21cc8b887a72c8e51a46774277894e5df2139c24d08660bfc59f86ef0e7e0d4c16986cb0c0213e42a484a704e609dc5ba864f28fe4ed445988b10eee45c43a78351241d09de261865d0ed208fc1d28277156909ce1268b3f094e13e421983530c660bfc26186ef0e7e15ac16986cb0cca202c32e83a5241e235c46a91f3278a215443988a70852591c162847d09060f8405a84d904e6)) (q (ReplayFast.packedGroup 6 0x21541728127073e2d6c19586170c4215c48e093c105210cae19582e51b4a15bc2ca82e512a60cac1cc495390aa2d6c4d98a1490ab2f5c093839f0c421b141d08c2b136e26cc42a42e597ae049c1cf89d10c421b142ff82e5074230ac4db8855a1920dea172cb5b024e0e7c30b86210ae20b948e08d55052116de340921311210b964e886c50d5e0c24182832b024e0e7c30b862105ca014450d82951ab20dec1cd42e593a21b143578309060a0cac093839f0c2e18841488299009a0b92195cbd7024e0e7c4e886b70c2e1884362856f0aea1abc4a98c2b07420cac2ff89b71bd62d6c39885b710aa0a4414c8309168603b42e3432b8aea15bc0f6832b024d254e2ba856f024e0e7cb3681ed06571abc5eb89d10d6e37ac19587310b62384470b83130b6e383a2e3c6b70d5e1cc4399816718750b966ac827b0735049e5eb8deb0b8e2d6c4a982e5024e26dc5da860f1a061adc35789d10e621ccc6aa86c5287e059c184839c9a03187c307949f08c6007c94f4bb593a215bc2b88b770bd647e25bbc6b70ade15c43578d4d0e61286e2b88575044a081a50acd8f00a2185c31083a9142a363a4a9cb770c2e18844a982930b6e2ed24a9c12716ee365c36289d11ace254c5ce8d8d1856361c68086210c2e4a2c0d38a1b196205c453a4d9796ee1b144e88d6712a6188430b928b1b1f1b148ec4d878b62361a4a9c5ff12a536364e886c50d5e0c24310861725161b0c36285710aea15cc8e082fd05260a4406481a7034a4e8a6c3c9d10d6e185c30786af0e621a2c8fc4d6785a60b941ce8126943735646fa82891435356601f85750ae6026408280309a970da41cc4d018c2e188414885b71cd92ed64e886b70d5e1cc46f54baf84763a0a5bbc5c716b50b9609382e507262ebc5bb83b11ac60acc71b4b779bd62ebc5bb812705ca0e4c1be89d10d6e15bc2b88ccf198e2c1c53a8c2b19aa1bfc11d82c306b62054930921f03e20c5c5da8b4324612ed64e886170c420a441499431034a069c0cf8d9f143606046f04baf824e0b941c989d10d6e1b142b785750d5e37ac39892d50e6617a442a830902ce545caa68d03076239c25bbc12705ca274430b860f1c8a2ddc34486af07260ec44e886b70d8a15bc2ba88550612340c6f592d50e6617a40b3954d2a2d2dde09382e50726274472283b1160e27445d785b716ed2ebe4e886b71c9a352c9188d5896ef1adc30b86210ade15c42ba88550bd64b549018d8f1b312d0e6c18e4a92a305ac2ae91e890fb183c357875a85cb15bc093837d13a21adc5ce82bf198e37ac58386dd0c6e48c42d88d0105c916de2b8857502b708a410341278b8e27448fb887d1cae049c43e89d10ade15d40ad81ed0b2b384c195cb9d1b1a331a0adc6c50c420de47218d970bfe4322093ce431b2e185c31086c50ae21abc0ad8de3024e17fc18283072382040c0d1819d034e486c6f98e011b8207ac043815501ae0a4c05b8b4316ee34bc0b887bf0365049e0938b9c83d71b142b785750d5e5834182415b824e274472186c50ade15c42ba86af008e0c5c0a58e1d040e082c14491bf238208341148dc11c6a0c1473180d912a22ebc5da85b71b0d049e4e88e430ae215d4169832902b63874103820b051246fc8e0807f0452370471a8dd31cc607ac0938df283d702346b382aa82b72744721832b05a615bc2ba83171bc616546ef807f02b607ac6e7459585a62744721856f0ae215d42b981031b9e52c40f58e630106165472d81410801377e0d1819d034e37cc7008dc101ae543469787bf036604aca784d97809e01448fe487d9b2e21f26d2cb9d19b60e3c53a4d9793a21b142b785750d5e0c1442a89d10d8a1abc1838a750d6e37ac4e886af0e6a059c31086c51c4230ac9eb8378943737bc6ef83171be1171e2b8857504c2082c2e383b11436387a2e3c26123fe386c2b885750416274435b856f0d5e331c4db89b31bd6171c6f78a751b2e37fc0799671056630ec3984d979aaa15bc2b981811c523694a7580f11b2e59c41598c3b1c5547fe4db89b32191386e1308571143615c42ba82610416386c30b860f0d1e358a8fecde3062e38728fcd1f91d4147ee04080830685358e6b18cd49c0f05a41a1807b2805380e7038e02a3f335642b7857119a24c946c951f78ae2333a8f3c16923d1381e6ff85951c0d38b67168ea0a35b15c42ba94ac93a346b44e886170c1e1a22716ce2d0b2a3a028ecd0c929f546b68d68d6719a946b64e88ea0a3170bd46e44e199d4239e42bc8e18a19305e40bd921a9bd710a466c4a1b8b8e2d6a4e8c9d114351e9e61587a719b5286e357860f0eba399c66d8a7507222c1a4e8c9d11a3a360c11a894f24aa4e7c1a182f50e5a462a4fbc4630a6d27469cf872d1bd61adc30b861f0d8615c4027804d00a6286c24084ef13a2496c4fb4deb8ae215d411a82071c5a37ac864856f273e1cb42b99585231736b464950c99c664e7c2f3823523b20abc5ad4deb8ae2171e2e38bd69a07185c30782af0d1d33a661583a117ad30ce11a86b70ade15c435792cf1bd638ca5f0cbe119d2340c0af8c329ceb03c400f91c29233245c48c8c3a9cb3109c72847eb8fd6372e0c581811b95394611989b09c67185c307868e9c4736ac72c84431cb936b6a108dda8fd71fac6e64da980ea01c41584d999c6638441288da89b2f) (q (ReplayFast.packedGroup 6 0x169600a865513f5163602080430c8e1642259c6330dae5cca1e3c94b023a23fa1a4c64f0d010cd6320871e864725d4019801500e601c4020804300ea01dc49a86df057a268c6ff885b0dc6163c2c885d1135a269c15d860d0c2a2694708839f1d1d0af6725890c84eb26342a5899e84bb46346ee9182847b1c142e9872e806700544a689a90d9a2434191803312c6130c4bf8a09127a46341c681d7065a0afc11e403386462534486863b002a26a436686ef04c200cc15e88db096625541c3823b2582232446387c70fbe21cc1e3825d04ea257419a89710c9e16fca3f8719242a05642d242758f8e15ac39f82750f724b1489a89670b6225bc9b3895e866b00f4021834884bb0f1c439823b0dde1cfc16081d7250a0cd4737825d1b3512ce15e8323121a00544a689a9007a010c5048933231a075c46488870f8e25749b285bf12e20d26a9489690a96257a15ec90d129a01cc038807500ee0af447082bd1412253448683911352005426188e8857b005439f894d13521bbc191856b09861b343a788c709660af445384a9069228244c14349929a26a400a86ef064615ac39f890d069224d215ec9a9064e0c8c4a680150e9e231c42688c90f8e1cfc377890d0ad60d2431d86cd007a010c35382bd061e17fcb0092f91296196c49d952928d224e2259c9a90646253400a874f118e21cc39f86ef121a15ac1a486cd0e324b3438d96470b6212cc45382bd09fe17fc4a4894126ce250c2a5893a89ff01cc03a834a896701cc01f804300ea12d4259834b1f790d268c6838d065a0afcb824323921a00544a689a90d9a1bbc39f8073008601d45b688c710e613fc1a4832313aa25b44a2832d071a260438d432389fe2db446388730ffe22dc00a894d13521b34020804312fa163c2c686ab0d62183431f8647064624d45b688c710e600544a689a90d9a1bbc4738e430e35239e4a6890d071a01d403984ff06922db44648839118e22dc00a89a90d9a1bbc39f804309f226044b7896712e225749b3895f242e239a4c0c7f7065a0afca3b82e30972391a191c6ef12c6276449e85ab065a0afc0f8871b064613d409884cf09da274a4becb6d118e21cc4a689a90d9a005437785b10e32390c49a84ff96da231c43988c910f62534486863b002a26a436686ef0082010c03a807705a6071c5048e5723ae163c31f86470b6217cc38c8717064e13d42ff86c709fe25fc4c3897b09f2193c33f8981091652044be44ff82b200cc261896311b625c427f864f0d02169615285a49caf27544b6815f13092db64a6890d0c7626a43668b6c916f2534486863b13521b34988894d121a18ec4d486cd116e2db62cd837d2d2225344d486cd121a18ec2cd807300e201d403b88e0916f00544a689a9121a1bbc39f88c7116e2db44d148b7918e21cc4649261002a25344d4922f0d9a1bbc38c88b7062625625b6c56d0082010c2d885b90b1a163c31f81c712e2276c4a5838d16d9393631f858c929b24344d68e45129a392e0eb807300e200fc020807500ee265c476811d1f4d25362b580151c9627744a686db2d220e4c1be8989047627fc25489730a4b1bec2924e4b9c965a4449a4e4b9c9624d41c989789c97005426189589c8b37fc4d14e43865a256271bc9450b7e252a71ac04725792826163859893fb16e450449f993fa16fc4fc484b8c72212a00ac015256226ca715c03f007a010475f82511f4938a61e480a31ded38961c9926e9c3f3ae47ca81811f11387606795e12c0d00564d4801512ea25e40af895892eb01cc038807500ee265a00ad24d0029244e319863b122500564ba801514412ebe31d8bae9c371b6c9544e1787fe13ca3a8c7511d31384631692329bff1b9cb4b4d19ab6a11bc68c4df5876a019441993d907c937ce11484210b4617ba1ecc41d07b137c60bc82cf29f537be01a8045296d379e06d95aa9bcb4e340e382f89b0305246c04de3944606ca3f3c7e715351bfe37f93e49bc318d4a2f4ddf88ea11c489e4dd38aba070a6e7c9e7078636b26cfd5912845076e01e85750ae6076a030d5971159017602e80611b3e04d26d2c3b507c907de0fb81329b3f1ebc41883e4836f50443d087c1036d366620592509b2f103c9284d8f830235da6c6c1812ae12ec68d68bb09b0f08d492a4a9d95322a741f18a889afb37dc0c18e5e9767105c24d8dfd0a092ec602580491c492ea652384c314b10b962b88ba917660b942df8bb09acf040445e49e79cf2582435b86170c3e1b0c2b7894709d211f47408e8b1d2e11b44f34d598aea15cc026809100621b0c362819b032e04525d9c57117662ea26a6c1251971351e30b856f0c1e15c42f58e510d1d340e0a3926891cb374c4724c5381120aaa5dace2d13d52d0e30b861f0905286e7508d471d15285603581c293cf133463849d198a6279a4a9c953099a133c6f249539cfe13546f34011809e042c008485588e211d473e47bba79602920bac7bb02e913be35b86c3009e014c2774679820204d20edc04d2691076613582aa824b15bc2b88d7c81ff01fc9eb40fd8a0a2b2c28340118aea15cc01e8678800f1f0c40487c10f921e840a8803704320b74092811f067a0cdc003801101fe03f437a86d10f0a07640ed87890c6e21dc1e347f3abe61e6a2cac3a316750cae65381d715f10a9e07187f3054d0b962da94d4824f) (ReplayFast.packedGroup 6 0x25643a792d32c25019e3dc89a31002005400d8075057a019c4d242bd802a247c00d80750b26081415e4801802a247c00d80750e1208144d282bd92b20cb415e47b98082010c72646a7803226b2033c203135d00ce00c89ad0086216c4d1803300e601c403a807700ce265a019c0190066262a15ec1f51379006600c801500e201d415e88e7056a247c48689a7053a1a9a15ec2bd003200fc02087b9060624d23dcc01900e601d4b48834c85b30b644a146a7803200f40208275a1ca3bfc12a9098803300749818019003a37fc03a807704ea17c200cc0151b52007446d89a700320074353839306fa0cc600a891f121a0a74198478b831605fc76546a7802a006c03a83c784065a22198c015123e26944bc895904e308fc138425d927227f200cc0191bfe09744d489a3134a23b449a8959121a1b4c2da82bf065a0cc213ad5fd0bdd09b636e93588033007438186e100ea01cc1a18733236e00646ff807704ba30042f7425da606007612789b280330974ae98e450032190413a880104da2724a49801c84db391412e95d3049e09d44e286350032280c482826d00e601c42d881170146246200ec24f002a01c400b801d008601dc06889cf07fe377c7b3846d1ec909d612e95fd003109b612e8019049e57f44f040199c8a0974ae98dff049e007403a8077003227844dc89db0e06469498189c713b20ffc2f7848b0b6633f48aa83e313a50066722825d2ba6093c00a807100ea006449889c5143e241448b82b5053a09b200cc25d1bfe006400e807500ee1c0c98185ef19fa12c438192310dc21d143b5860d0c2e1d7436482e723c909767228dff002a01cc038803f00ea01dc12e892f11be09d42fa83c7124614b4bd1892512360ad4484811d1c563eda1e3c01504ea24b449489250b7e18ac01f804328c2045c1e481851fa509d600a824f126224a436786a728d6248c4928927248a12a427c8709255216d4495425d9bfe093c03a807704ba28844ff82750c8251ac4f792450e1217c44e48547139909d612e890319a2277403a80771bfe17d400a80710082010c15a8915053a09b44e0852d21fa43b42bc909684db00f40218e2884bb25d412789b304ba5e8c13683c9131509b6038825d002a01d413682b500ee37fc2fa97a300e6010c1e3851f04ea27e449989e2878f005403880170036010c03a926701a24c0c102893921a643bc1348f6884eb12a413a88ff11e649c447b427580ee01cc28f827509f227b44dd89110c5616fc3c5427580ea01dc6ff85f50086452c981893884db071c00a80730032005c02180770cee51aca48974111da267c4cd8da90a3e25e40be87b909f205c4821425d9bfe01d403b825d04da190433192450e1217c4344426d879218d400a8071007e00f400b801b008601d403b85f511fa499c0689303040a24e48e28fd31cee3c5c7b4914721a621dc1e38275088209b4ae449398b7e16d450b48fd80ea01dc2fa83c900e600fc021851f127216fc1e388fd13d924e61e48a0a926713e48a5425d9bfe01cc03a8077126617d449d851f04ba38dc49c89410a5a45a249dc70b0ed6262c30d860d007a010c296846684bb01d403b8dff126617d401f825d13da23dc4dd85bf023a14b47f1425d80ee01cc28f80751bfe24cc2fa803d008613e412e864925da14b474a846684bb00fc4df825d0b7e3f7a499c6a7131523f627c8fd08c171d0430547b98a5a37fc03a807710024c0c2f887b911b71904331868a9003093c4e283c913c11ee64ed83c9137d1a9e296880084bb09744dc424f86ae1a9c1ab824f11b61ee44d3801500e201d415c865d0eca00f4020890d053a23f4712897912b20ec4bba8ef5212923f66ff89a3002a01c403a82b9008224ec49a47b993521ee446b887b049e236c6ff83570cba269c4d1862b0b7e1a04467c29d12191ee63dc83568647061481942538082010cb3d858f0c52589a127c323135a24cc4868073007e00f4020807511fa0df41278253119e239c7598935069a0b6c77248fd921a0d5c32e82bd11fa24d215ecdff057a268a499c90d12660df446d8dff119e239c49e801500e600fc02080751b52268c1a681d721260b6c7ce42d9807e010416c82db1f4d250e01f8041213a0b7c7e1493d92660df446d88cf126924ce19189ad126624346ff8015008236a449a89a31277075c84c493386ae243432e88db11fb233c1c989792eea2562473c64111c31b843ae48db864626b2467c64126bd22de02080432d71221e36b96028d2b0e9434a47b9a46e2562353c3a712b11a5611f8b208bff0e1c34a4323864625d22d2c63f0b490c8e191895880cf019c48645a58082010cb424357802a247a191c3230df61b5c00a891f133e24d41d382bf2f1d0c8e19181c70df61b5c00a803f0082247c4bc83a72e4e466c469837d2e450c8e16183a30df61b5cbc7899e84eb23f408e894884bb23cc08e893880cf0f2412e40338c86019a00ac32312ea005401e8043121a25642ff8033135a0d5c4bc82c704ea53ec4cf816f1326152ca94898c84eb0054486895912ea17fc01989ad06ae25e403880750576482413a43578df60d5a019c90d064600cc71289790b4a0e1447645a580660c8c4ac8e2512f20b0c00a83a312ea17fc37d890d2e425dd451b84a90c9e196c4cd85a5134e233c4c645ff8db61b5c4d18dff1359)))) (q (q (ReplayFast.packedGroup 6 0x546c2499b802a30ca4cbc0151ab1264e00a8c3a931b005459c498b802a511a4c4c01526a1261e00a9362930b0054bb54983802a5baa1fcc01507f1260600a95d692ff0054aed497d802a46824bdc015269d25e600a93a692ef005494a4975802a4a5a4b9c015253125c600a929292df00544bb496d802a49aa455c015115525a600a923492cf00549104963802a486a4afc015239d257600a91c6806300540184085802a02124acc4431d892556108821d217d15ee128857a929b10246fa48ff9e160944851486590ca0e9c1d28bbe8c67584c47f88b0858b18cc367930d058a48ca4a5c7472e892526104932704521cda243c665090e48fc0678625052a0a6490282ad055e0fbc8de81bf027e06ba4a2c50d0abd250e0df90cc8267052c09945f98e0e17e2489c6531225228602588a0807f105c01f42bd82aa0af2444c1011b0117f616388888af700e42bd45c18aa61702226c5fd089925068ce8bde8447071c11145278096149a49ec6bf078d24ee0228de692731b645ec49358da24d0a499c4352969130636d84c088f319cc23c41178c6a045a498c6cd261d24be1d089f4925b1b5cba848f78d9e23da466c147119924ae2048da480eb10f403a401d883e0072494c20f2b59249e38191a2924b12b4bbc49238a5a495a3b1c0d50ec5247e0e3931e923b071c9894305838e0c12185c1c706150c1e0e383069237053c53d4919838e4b5a48bc7432ce524560e393be922718c4a3349118e7a4eca378c6f1278524363218a3c92171bdcbae490984825902482c6d328811fa632687e892074f6c8e848ff8da6516247ec6cf289923de37793ba91e700ec97248ed80a2541a475cbab13cd23a600a8427046649aa46fd5330ab234ec0da48cf843a281a466c0f9023d232e2c288b7877656122c1c1c70b0522860728d9890eb110c265483d828e03e426a862929c100fe2aa803e8d031a041c8838f15b1200646592a28fff1b7c9c547e38c1a184c24047db82ce53f43ed87070a351f6e0b393ea8f730e6c1ce836d0613071c184477f9a4a03f2354c4d51aed149e207825286c712a437d864f07461aa4a3292650a4e0d8a353c15101ba062c00391e28d034e5451c46298f3a20c405c800f07c917ee0a882dd066d0f3e1da8409079d07ee0e295150b6a07ea2dbc22d05ee5254a0745a9825200b403d808303ca5794b5145a5806a03543ba4599887e0ecc1eb458f846e0a7445087db04b5163600a86b90e5e573c11a930889ff033c33983a925b1121e00a86730e1a0fec2d79621090e080491a9295028213ca265c0dd1b1912de2088419228111de01b80351d610f1e0b38de4863f21cc3ff86f5065a584c18f85b12cf90ef6ab68138871b09ac13490ce86af3d4c7a582671ec109663188237053a0962198cfc903163c2a16cc029005a05f215ec18123c50ad620983ca84cb036406f8eaa84bb05340a5911484a700e49bf40178302005a127c8eb24a508160e382cb061503360a6813480eb0914066809e80e3205c932877d119a14ac2fd8752808700540428c0504661cc2020c63f0bba57ba01fc153099e03f468f88ac807b0ef4ac14033802a013c93a401d89c20c04016840080370c546a94017806a0374aa24015803a005c00a891f12f200fc27f801b049e0054019803d1366247c4ac82c307420104193926326062692020c033002a247c00b803f92b21a9c00d803f00820c0c1be88751ce500f612789b32bfa269a019c01d12f1006e00e8017038e0054038803d003601040218075006624744c291d70b1a163c31f820312aa25ec48582b5130e0a7410289890ba223a461180a303ea3bb2102c01d002a00cc48e8043002e2614485804123ae18fc4c3829d0ca6071c2c785b10d4e01de36692148067005c02080430066475c4d1403380662432039ce7324be45e2019c2050d4e0e1c13286a7070e0d5c00a801b00ea080c15e889b00e601dc1d08e7324ca23342cd86cd0066283203bc96d0c7e25c2039c017038e093c039807100ea01dc33b8653053a1a0412985b114262834b44825c857b1a9c8c487771ce6166c366897284cb005c00e81c70082010c4d1858f0c7e174419889a6840b1a9c00b8041008618a48eb8912806701040218017038e163c2d891d70c7e1a9c34c86cd0996334440a85d124c225c472a8a16803b093c4d991a3002e0b1c3818598803308dc1c2825b0efe39ca00bc019002a006c03a8033003a005c10285b104ca28744e188b7142216cc1e38a1884cb005c4c5890d002a247c49a82050b6222dc16c87e31345081601989a706ae24d400c8653135a1b64316890d071a0a742db4017857a26341ab82d90d4e18bc49a873d0db21d34245862f0cbe10ac03882bd003a005c00a80d1003601d446488c1107a21ec341867f0b62099423b8dc307c2488c2d48263040a3d22132c48b0c5e005400d807504ca09a491182031c4d0d363128462857b093c4d98015123e0b6446782bc85b300cc4d342bd8066269c8d986a7126a00544d4891f0c5a1b6400a801b00ea194c1018959065a1bd496d9475134a16c4b444033926a093c01989b280cf12ac295403380ea01cc019834d002a01c400d80770d4e1cf436c891f1352019c2d882bd134616944cb8205134a2564378803f00860afc19693e503ea42f425b8fa8857b26a403385b105b2) (q (ReplayFast.packedGroup 6 0x275c4ae82d305ce13ac9c486c92cf22b5c6f285910bde101c2bd83cf22863dac78c8fd503ba40522bdcf231eea3f8480e81dd22b10f3e1e790011f023fcc7638ffb01ce054c2bd43cf829a0f3c26887a50b0224aa1e7d0f51e36429c86a80e70af5046e8b28f250886453a006c7030dc21f2c08d81690e0600343b5860d0c360f3c0e141df9e46110c8a6400d82361c0c3708ddf0786279c3a29439001a1dba08ccf5508de43d2006c11b02d2070c07980ef0e061b843979413084a46cc47f819d248a4c0c4eb92cf23d60b4c2bb85850232379478f90a91fb6310c80d8bf30019046608d816903864abc07787030dc21cbc5db9303248a1094967860d0eba0df48d991eb075a03cc0698327023228d452a41198236504c8d987030dc204640ef8c749bcb11c42368f6e9bbf46cc3818bb702d223fc3708423089a5c2c91292af2606067c0ce807b00d203bc306861d0c3647ac1a193270eba027c27982e705e616260e9897682371c0c37087450e664b542c493db089a4894a1c970b28d6499c37087030e6206741d692af260618346b991eb0eba161408d4ddd8e061f2a47fc70327fd162637087030b121f2e4e6875a84eb09d477588fe8b131b843818733255e183430d9225079f4ca4298432386463bfa08cd1b50c8a1c0c37081190b0a48c4a8982f3236d046638191b5176e19142c486e1008248349f781190e661134b8583ad033a046e27986c706120e5208cc5e500aa1cb48b090fb22b23c8c7f08f752156046420580350236559410b932e83bf01542b787450b0a50e42aa90f91e3e42a47ed91571ee600d410b8153081a1e143cd9564823301542bb916121f645647918f75081600d4ab2879b1a5e1f2c41183cf229a1614855821704a21dd40ef82d302324bac7f04acd89862b32544c15f1511370e119895c9b5319043ae4da583ea24c26c2c2c71b0a294a6cdca6114d215045324d99947e0e845194d8d8bd610848f596369b0b1aec6c28a3f07422edc5194d85947e0e8c53a4d818a1a159233fc1c10561111e317887b1072111cb76867e8bff08ec2ff4869a34e45c416183a310d135c60e3973e8f9b4cfc91b47a5829a134428341dd81aa20f2052c3b5103a208c9f883e6801b23343d287930f9a077c0ee805f001a02926acc1cb03cd353e08084171ace2b2c4f74d2588de54bca1683e68137026404d8294942311649e948778b0a41fa41ac0f9297d11360b5851a88930f2443b87d9106a4714224844d0cfa58d23aac7890ea90e961d28a1095230744103426d857e0f24136458f83ea163a51aca91146a24bc5214a1194222bba689c29d04e130eeb11898a986703b40424c059f863e6c7c78ec11f5a3e040c0888896c74f8c5b14c018b0a517248bd49d036206ac07580848cf7028c318823b085a5a840b8844b90ce21ac41c87df24ca112c12d867b122d2f7e028822901092f662ac8fda977f0afc37f48cf82aa233a5d6c65d2c350d8e161836297571b6c8cc9664974707340f64b6da7c61b245b1d2fd02f92ce63af8b2da52214c2590c6530ca219345b14a8b8a92152c5454adb892a12245494a8f957629fc2458a8e8ff30e9c519426d84da1fe48c145798d760dca12ac2550af22bf256bcfdb2292455c8b08f7309725362569c4cf13dd29ee81990490cfa413a51ec0cf0b0d284e1c28a12946f2fa41d18d3094431c1c5104a238ab2155c8b04a21ae261cba508cad3074e2b6a1d2c3a51421287e01d8039006a3b9a50ec6370ea9286638285d12d91274668989d0942f020c03f851a93a327442e08d70942708ec31e860a94232b9c1d08ad6874b0e941d18ad0941b071c16383932b8d0b7684f910305ba3f12505cfe5271a45aa504c2c903d1281eae288b88e2f01e41a144c98de62214439935b0b2e132438b4a03831a3b824ffc2cf02f20dd238cc6cf10e221cc2be871903aa0c9c18246f5865a1bd438d49fd83223b624fdc203044e08a43984193823a028c0c948a989f2386a3f8c22f046a0c223f6c2af018e1f8e3f1868e87e72e8c5d686df1a9d00ce06c87f10fda1f2c69788a9001a02da002c225006600141f995f493f300d406f925093eb0c540dd8a23026527be0a685071a3e033243fc0e12b0d16562ca8b4c90a3066c27546338a7e2d322cacb490c662d3c29f859516b518ce2bb8851168a2d2425485bf0ad61d04bd18b2b0c662cba428cb51169216fca3091c5022e21fc42884c1030a28ca2cac53b0a7a2d2c5a39551075a2cbc0af8b3a85ff0bfc2ca8b2e88ab184c30d84552a6a55ea3cad57308861e524f6cc67053a2d124f1c56f0dc61b224f0c86710d61f4e932891683ef08443e9879b016e002c00681f693bb059caba40bd88e202f24edc3ad26452766115830493ab1c142e889d38dc61cc24e7c171165915fe2b582df05ae596c2bf481990325a024e6c60d0ed5271e32988c9118e21ecb4588730cfe0a7c15087190e2e105c3c1c1590f052716216948f2545270e8c995648b4316848e049c1853a594a4dfc7412dcd222618b8888937b00d401c803b006e3e9475984591f4126ee01a803b1e1644b422c912293731ffc36f84a72d5926ce3818732935f0eb428e49ad8c7a4dd24d4c1bf038202124d3c5dd2a4520160a583151009269618b93868b8f08241058083005e0ffa00ac0150b8d268e00a90c8933f) (ReplayFast.packedGroup 6 0x4122407ce6f101d1e963d29086992329ec787817f1fb50e362ed808486af0e341ab8c9121cd3f66b72839a9f9b3ee40bf90329f633f6478e8185208d3c3e84490689de709ac05d42ed85da4bd276bcf0f03163f3275aced71de63ad40c78fb09daf418476b81911f21416e2309417086a108c48183b708f9416677b8f3d1aca06f27e8c14b1fa13bce0c5818d1de526967db89a51ffd0d3630a834c88af582422b5055ac124072829c461005210e498e4d9b8a723b2c6cd504f852a161c1a650438872027a2e7c2c70b9d40a68e08a910611405e81490669b43011c80b478b9b421e2c0c08eb49fbf29cc5388a6114ca3f7c5364ed182fe062c76850299dfa062c7db501d8c1e187c22f44678c1e187c2334a0994120c1a80aca6714c2151c532500794d2123c5304897a94627fc44b50058e8e50d2504ca0906053ff61b4839a9fef28a414e8a32992309bc85a424b849632424b1c6c50d86258a7f9c18720513fbe4bf83068a03140464549a5a1ba269485a4fe3a94600c27f0c06f00d6146a7efc6cd25bd3f4e5388a73181e29b27e8c31703ed093e477824e9f7f125c2468c749f6b062c53b4ba79e922e9c0de4f0381063c0a7c3c2c906113e1603e80790a3d2e8e01d803517453e0e21385f31e0701fc28f4efba7d24ddc28f4ecd88460eecad94ec99f7e062c7814ebf9df6062c7da4dcb881610648794835a4a21e143d7884309363a3c0c58834907b2e9c8b147a5a3ea3e340c08ebe8f2b20f43ca87a51d923e0a6d0c78b1f093676766818b1f0d1fae3f58da31b9636740bf8da0998b33147754fa3846630ca6bfca711afe28e2775ca7314a628e44578a32871b0e341ab4b9f973e3ba61c0838f18512e7e5cf838917093b7e1128a909a534f8c1b4976899e33e8c82a818b1dd1337e66f8d2919be122c67840afab7e02ba765cedf1d963e6276fd66f031e063475f4ecbabce3b7a679c3ad035d2b6e2df85b919e52af633b8abc95933b2c7754a8f8e8e0584a1a4a778cee2a3c56d848f14ed2af655e8ac88807107c2014edd830a3b727e2c0f5003d3ef6ab081ae9f533ea45814fb38c561b3ca24947e9f5b16545a84fa995ba5cac574492192422c0a69ac64f1a693e9e726849513d93e965e0849517953e868019103063a42ea662c62d0c5633127cecb47053a2bca5d3c415081e44f25d2c1612ac12c3e3168631161d2e7e5cf8ba70a8e2e927c4c1552ac53d1e0258049008a3d1a75dc037007600d475d4f7b9f423e727b7d1550812451a775ceeb1ef6052c7c94cfb9ede33ec6614ef79f1205240aa8ffd0cfa401a5d1cba31ded3e860718ece9f3b3b3c07380df1db93ace01b8039006a3aca7b2c47f083e3d927cac48f092a316225bc40b096d3e260a4815520093dd610e821120b1258e08a89629edf16fca664f6981ca011c0a495ab2b45397e07480911cbd017626a810100b93cbe0238f2e9ecf17cc2f5822f2de93d963378f6189063d4623f843b08013d2607281b50f861f143c288a1096d3cf60238f3c9d4b038c7524e579cae3a92765c14f1d953c5e0a4975b03653c561b286c891c7085c10e9052816f02248f180b70f820a744714ba39e2e19f478a41ed974607b42ba86c88177169469780ba9e7b012c0248ff69e5f01240228f2e9e53014411280849df301147994ef582a2054c88b4eed806e53b2775c151029e051c7f74c33809a30ca751c0d31d4601340424875a0663bfc43a90f09ab741b483e8de72056420c0a88d5a9dcf493c19e4339862e0ce2772cee522ce103c8ab4ee58832102c8ae4ed99eaa4f3477f4ec39eaa54bc87a48359d863be426a88349d9f3b3c06e80e51df53b3e76b80e120c93aa64b491a89d033a0479d80d51dad3a8e7548ecf01c2036c7514ecf9dba035479e4ea981ba039406b8ea89d9705540a48f7c9d63013407480849d4b4ec48758f509d2b08ac11883089d1f3ca423a8fb29d03037406b8ea49cff1844311846493db27b45784921853a2d5a487c921053a243a73ec48b18e939e673c8af109162bca73cc677053a27b42458b469cef014c20e80849ce30404a694e6f8926125c6304e6d829e06ca731c0d901be3a8a3ddc7bb2ac904de07c81369cbf2edc0684e5781b23cfa6cbc04b1b2d393657d829d169d201608088049c970bfc5ad4e478dc64652722c43f2b0d390e20f84e102c2148271bc16b2ae938ae0b580eb0385348e3a2855324e509de13b8d229c5314f42a28cb09c4f1d142994d5b8822356a712c60f0c3e118a70fc46f2a5e50b4495448981c21dd43c28d2f0f22559424480a69bff15548b542f1838e0bc43644de78096012482d4ddf9bbe437410b909a9bbf086410e90969acb35946ef821f0422430a6efcd652162085486f4d658426088410e90b69887431410890e0816f06cc69d80b695af0884b6f4a358432567a4a4c4d12a4212141f548b584fe0894101401b828e0c5400d8337aada0cda44bd337006120f63ca818f1169098e13196668f974e6451c47a5830e062475847959d9e387a0fbc26903ed1a1e0c0817f1d81160623a883c802746ac912400b9aca12e400580130f2915ee205846d10790f3e30692ae83bb1a1c15d400d8e061b843888745001a154c8d995d3176e1dac92281c1037e183430b86690ede1d6c3ae9439033e06742ae87330e5e2524a038897046a))) (q (ReplayFast.packedGroup 6 0x3b9406d8580906b4f4c0d445358aba4fb21e0d3f9033e0eeeaaa94e480474fe433b80231df620d429a83bb00464c0c1e084f50ac614b47e94835877619dc01193031f060732403cf031f0a0aea343cc0f0a0114d6011851887a7158c28c43c581be038487c43c187824c0c9fc80231e06082433b8f831df6562c6b283bb09ea3c9c8588f7b1e1e073401a814f1fa646d4aea8abd22a223bc52f8a6b078a494a1e0d30327f2008c78182090cee3e0c77d958b1aca0eec28c85531f0a3c9c8588f7b1e1e073401a814f07822e941e99555034a3d921e9c4032e323cf41d68ba705b25a0a1e0c09f14f62c8c1698394877719dc9fc80231df60cc69818f8321921462174c33120e10b2e0cf8f64839b44d478740bfa3621a1c8758f8e813f0eb4043d1a30ee21aec9b44023813e02fc19f872d02da4abc0e382d325624d2c38187470cee0eb401188ff268a108c28d82b30aa6185c7518f0f216252bc53d81a527c63f140be40238e8e1c0c957860d0c2e027c05f81cd05961cb4723867725620acc9a58087067e0b4c7bd8f0f1e4e42c489a814f164629ec0d280f50a6a154c4b781b500461f040f4827527b90b2e05f867725620acc39690d4839b1cb421193052baa0ba4af740bfa366021c957860d013e071c3ae8303060e073416586770e061cc49818427045e17bc2c293450c36100c36383c126964ac415982d30c2e2a3c8f783bb1b36145c1e98085006202fc07a43d38cee0acc4878eb511e10eee33b82b3089a06640e0855d12de243c76889a4841f071c396833f05e63b3484a41f79ae20eec4e940878cee4ac415991b3255e1c0c9a58617013e071c547891b268a108c47f843f06fa0b4c9818403075a0e6cae98fe1142e146c1048f7b028a05b439885ef0aee0f4c2c2830912fe021c0fb9083202a1c4475f8cf11d92255419e880714021f24a8f95151ddd07de7598f3d26960eb433b92b1056646cc75b8c05034a07dc5b0848f091a393441a8e8f1e8a062c1078ee296c34c0c2ac8e4d18722d84695827117d1344e763818b1f01246e95886770566246a5b1c2190426424248dc37d013e071c957861726964ac438193030e8e249c29a85530a2a145c1cd800d200a2d8c16c81a527c65a0c07a84b102fa1b24013801f05ce082c1068d1315923dec04f82d3260646cc20192b10e22246c7c88e791d923b9c0dd491b9ef63afc71b90f11dfe246c7dc4e37a0f23cea5b1c92707360df400692b1236638dc75e8e790f15274ea7c93d513a5027e493809f255e2d8c7cb88ff25624d2c98181a50f2a1f2c6894e37a6064ac4689ca2914a628cc5368d13147d2d8e493809f255e4d1447f8e37255e185c381874703520b64a7c86e316c63baa731ce631d013e4656481f69c6f1c0c3a38161028600b4087810d222923fe30d860d11fe38dc23148ff8aba4fda04fc09f0cee4ac415943ab831e0634760409fa696027c957860d11fe1c9c83283aa9dd74f8c4f196332d390eae29b83aa961f42ac80f43aba55e183438f83ab013e4d2c1cf92b11a963b2c58783ad1dd53cee8318f3b1f2216047f648ff813e4abc306934b11fe1b84832c75d1f170da41ca48ff87562c3c7879135124e41921d5c8ff013f3e2c370809f075645528b1c14f02aa3f0a8aad155256219dc50b91ab057145567c586e10e4e434c1d5809fa55e186c98191b308063e2c35886e32baa0f0439386b30c3a4d2c9588677033e027c86a80f3057201b4115822503a600c40ce8114a29311d47b850d5a1aa43262ae909e9f174abc3068f8b1f2e1d7429b5065a6960e7c9588eeaa04f122c5304eb7a36640526cecd9d030205fc75b4f97a6960eb41ca4f8ba3663b4480a4edd8a2e14548644ed1a09a3f940c28f249d7b3af47c58ed1204d3af676e8ed103023af276ecedd1f2d14d68d991ab255e1834298871f244a14d275fcebf20c914d629a8f48a28308c4a5e513d870a0e245824fe7a036435c18b91129f6b42c40c68fb51fce19f4872448187b2550c24051359e4e062c858511593c653e283ac18b1dfd07de8348f3f222a3fc40fb905c9fcf44a40c68fda9f6b44bc0c68fe69daf3b5c83a4f6f9e3e062c7ed4f49a10e3c948b28fb51fc92e9e7a481bd174e3dba88ad06d1fe20c5c82e51038cfa4522845d08b1fc943f6230864925c6119421b83da839f073c10150f3800e42b27bcc67d1ef1408e0bf818d20791e2e3c59022a1db10d48d450478a66427a648cf0f14f632440bf90469ab7356c77049639a3a258a731c0e31cc5422e843817f2099301660290ed211543be0c281871e1543b6602817f21d7062c76a50e7829205548045021a042400433e901a9d4b19f489d4e579d4a395a859d0f921ae444c80d8f7301b2052c0fb4f459e8a11bc85950df863a0c5c8874ffba0223fec18990089cfb39f463050d5889a003421390d38a5e427a867d3cd1e4943360368042a193010c03682b8a1871b843af50bfa09a062479250bda10e44b40c1904ca17703c40214f279dfe3c9c33e8f1e8a4301bc0358520a16f1aec08a50b19f723f9c33e8fdaa157052479280b71eed429e0e382f50e61427e8b290ff0cfa45ba84dce9d078d425e3009100a12b1b2439882e7236d424e33b85710ade34b450d50899e3e02dc7b9506781da010a830c11b14bd411e7dc867d1fcd39be8418fdb02fe) (q (ReplayFast.packedGroup 6 0x3b4453b4e3794d2299c29f8a74939b49dc265478f8e0e38dc39885e5116e273215ece63209a421c7f2911b1e4a561c3c782bc9c9311fc27081b09c53260491f83b09b9753e44a384ad09e502de05b94312a9e02dc0cb81a503421314b839087223643fc80f913901c6372a673c67713452adeb598bdf052107deb838c2c82271c1c0fb83090d8e4f1c4bf40b7822602dc552d549253927364a384f2816f19dc08980b725c6268e3de909e928332e44a08ce6816f044c05b880f82d657ec82340b78226553c05b813f09c2148c211880e816f553cb838e631592421c7928f77016e43fa2c4c74902f60dbc1b689a30b1250ea4e1cf251fca3ddc80f8861938622b2089c7070a261444089804f032a042c43084e1139a4f9c0498e2902fa411c3938cf6939b553c07a8085139a2abc407d7070236203a4e6d707101e10fc08d90d30bca516a407c3bb156d044e28987112a9e1314089819903864fb4069880f203e3f947bb90ff1e4a10fc62b41138e0e06bc1b489cd27ce024c1cd817d022638a24e6d54f2e0e27348438aa522ca3ddc79295770236559a4e6ce57098a10fc4e64e378e0e1ac48b984f29c531d14918871f0c1e50ea6f2d40b1db10a9e0d982a70f7e08746978f070ec63d6a678d0e920020c5487049cdae0e2734678428d851a19d26e5c3151e2d366e23f8b431cf5352e27181ae9a571d249a94cf78e9233da67cce6d036605547e04cf786da268c3644cf39c523042678cefd1ffe3d4c7db95b524ee22b262bcc571159331633b8e4d1ac614fc6274c578f561ebc500879d015302a414e8762985b29d4530854514d13046bab8c80974f34a433683b09747454488190f08c2359d49fb861120b52e7e10e8f8896fb439c8444b619b961cea577d0f915cf11b487a4adb923a0e6a55bd0cf1eed2abe971842321fa5752552caa522c9203e02a91391fca459488d90ff203e0c5401b821d101d2a967f28f7722b643fc80f80d90af521e643c857c91c7238c828821920bd21964328aa518ae0e846084aa590ca2df2546caef2e562b9a545ca9715162a342a68aa4952f2abc55b8547152d1d8656d8760964715cc2b8861f0c2e3922587ca7514ce2a3e2a48a64942f285c5478f9903063e32547ca17031a3fca50bcfc720de05fc81d4a0ba7c2082c164830493bf3e5473e49d38c5618c457e42b9941207ba103cf2b1d56061479b4023857219bc8d9802302ce147c5ed86130a32015c9598423080e154c33b93031f063e1478191a50d6e1aaca55874713a6553c2ae89df0eba04a4b2f918b057600ac53d8f2717463c3c7bd8207030241624efc2b92366274c01181670cde015c959853693a70ae48d993030a325554165c2cb0ac527365879086900f421c792818120991d8667c8cf6866304140be42b9857219dc403802302ce1d849eb833129ee4fe4b8749a5a982508a3b0c2b90046059c28f84230a32154c33b93031f063c0c2018f2717460cc47878f7b2a9e29ec0c08f0f26064fe410494ab1e7a0d2c77b8d65174d0cc615c867706611d7e3af87610d562732478d14922a523be1c3827087a7059ca9e42b9a55e008c30b87030e8e0f1a011d3030572008caaa81a71ec9008e9fc8677134a3bec33b9303134a3e0c01182b911e223bc4e993f929ca395c4d281a314f642c478783d32e762c8a1e9c2b927f2008ca7293030806058447881430056082c7a389d307a6395c4d2802d2a7642c47878d65006e053c5d385530a31274e4d282b9004623c447781a30cee4c0c7c18c90934b008c15c81610286009494f82b927f2008ca7293030806058447888ef028600ac1058f470e064abc30b8a8f0e561d1ca1e83d3005a54ec0d190b11cae3c3c6488d65006e053c5d385530a36101c92948f18572008c1e9816101de374a1e9c02307a60ae40b08143004a4a7a477d2ab174a5d621e9c8ef057223c40ce83d291e323c447782b902c21dc4b08965491df0ae40b087470e0646cc95781430c1a185ca19871f038e249c1cd88ee91e3269447883d2934b0ae40b08747255e050c30b943d213d20d621391b887833f3483443bb9bca30b215cc67727f20f0477d89d3134a20d41e08a1700460ae41dd89df1415285e90c851893bf4c0c21a89df05b23902505c67726060f047c182b909ea3f7c7da8f0e93a7008c41a83c105720eec1cd92c30a310eee9fc83ad077633ca4d2c2b90046243ea1881a887830ae49fc8023236653940d495e3078123be80a8b9f22590f0695786170e060ae49fc8023236653940d4874707821c9c9f1934b075a5a921e0c02305724fe48d994e50352024c957861726960eb43818747121e4abc306883500460f0422c8e4705724fe48d994e50352024c30b934b075a0e7c381874702fa4f8c0e38d4b1e1e3ed466243c185724abc306871f0ac6411a15cc0230a6a008c07793f9260619dc1e08f031f060ae484f43c180460f0407793f9260613d433b87032366100c00989a51dba0ae411981c711dd26969818835004646cc957965508060f0484f816b01de108c5ef872d11fe37944c7936d0bca53e44aac0292af1246e06d80e71ea920d6011955f106a23c4011874719e606a404993d300f63e140788703212614dc487c6e12d3923fe7f390b2906b008caaf802311e220d42b191aa91e34e2401148ef941645947bb901f22b6) (ReplayFast.packedGroup 6 0x10fc39680172a9e144c213898b098a2df48348f9b1dc23fc46898c57034a3cfa5becf7b159213145be900121f23bfc7528de296fb3dec56484c51a2606946488b7d1bc715640da4d13ae1630b24c5c43529a2262c117878f08c61d643dc47e7921e005c29880170e0e02942338de30a661d6421f878b0e5a131475e8f7b0fce367460284270a262f7cb5994d11a26011c7408ebb08c64a3c192840b1d3715644674e8184521c1c6e585d10411378e00b8531002e1c1c05284670e5a243c6f14e43845e0bb26f1c43f17472b242628ba299231efc3e087a914023244ada8ea51e69324676088ad1d8d2e8e7bd8b610fce06cc3df87c10f5228045d18f811d4a3b025d1c8ad1fd621fc7634b619ef6406c8418de3209125360a8894c88cf119c29948418e0e14cc6e5875908c51f9e7cd8ee120563a047f840a5814a0fa62988016814b21049f680a516c2058429184072a922104a7b90b1006e5c54721843f098a3c3c0a7929d19221f9c2ac8ba321f2459c8ab80e3043e0fa2420cb61014a390ca7b84c52a92489421f88411e1d38ae0c28a7a96c340845b080a51c564fb47874e47a8624a740d84e2baa92005c02384c5029204248588037115a1ebc3d487bf1d9a038c75f91670ab206ea677c533002d2d86052843f2a9248947939021098a3c3c7bd8e9b0292553c85881cd1d4a33ba052c0170a6202949f68e4709c2029471583bb087e1c1c75190b11e4e2d842708de5032a0c8a5b0cb61279a06140ca8a7a9c8f029481080171c561c1c75190b10a2614442628e4700d24892723c147008e00dc72390f922023d54238891b083222b43d7879d24a25594106936d1e4d391e0a38047087e00dc5b080d918ae22b479387af1d7e391c8b34b619ef23dca052c0a51e1d2bbe0a781551f5d0fa6025878100ca208441983e8929b012c4a6400180aa1e1400087750f3620ac05c892b1ed50fa61da93f107d10c967eb818b1e35029675b84e1002e1c1c75185130a2213142988ee52162053c01b843f108211645d1832521f22bbc88090f501ca1564052969e864b10fc0718b6122ce45742ac846d06492d86772821f0cfa455c0258df528620eea420cee52162053c01b8f271ef607344208ed921f22bbc2ac8b609083459c8ae855910813b6610f867d22ae012c9294eb79d6e3c3a2e1c5c307993ade3838ea3216200dc8108149008e131445687af0f523adc766d0f92202039420c877504a6085411090992172438417994a69d93156487c4eb7a042131400b87071d4642c445687a90f7e1ebc01b814901c63adc81080471d7e459c2988e4788b2117472391512b56087410b911d215e0bcca4b4ebf843e19f46cb925122ae10545d184592aed3ade0a48f27039a478a752c7bf0f821ea4500954102693a8e853938c9d373c3c2628a7b030240846f1c1490202378c09a49cd99f222b424a89cc9d1f1564a634e81915a49dcac34e79820252fa736c43522f5397e717847e9c4f124c9294da18d9a4be26c7ccb9233a321a6bdc0d70369237e07288de9347102c4d1499f833e267a505d327141534662ae8e2699fb1d04b784a3582a228d20eec23303b933e606e8d8e813b02740be4ce78cca52d256dc641292502f606d80bc8fdb199c3f649c18c622702302c62d0c09169602285a48bf708642fd4ab9828e509a4d2c0ef134904de0a3813688ab188c22a4a778cca4aca49ec6b91279289e3838cfc924b10ec492471d8c8a1c724c1c02b13050d1e36d834683f708540fd49a381c2346232bc7410cad203e76a8251205912367529132857b11fc6cd848300a62602089d5352385005e00b816d057a005c396909e816f06bcb1e810b0061005e00b8167057a29dc00bc9a3002e203c00b80b7098a422c8438fe5209a427c513916301f657ec0d981610f7e5e5480f4017802e4fb43838017016e044c8d28e5f1cae422c24690868227268c00b80b7022614442898eb1211635ec843909f1fca446c74d8a2722c608bc87981b2956332f463a8a9b8a963292246ccf90f7e34bc02a91651fca446c87f9163153600dc10e848d24a52a6e82693af1eed268e00b874510fa268c08483c70e0e55224d1d2e30cee2a6c461860d0e3e268a54dd2e319ce005c9f6801717de557c089c0b70226422c61640079fb63a248898e8d2152001c7364a2781c6039487b410982ce579200bc109002e059c51390d32bf629de3838e9f213528be0258da0944f005c43e874502ce0f1c38382bc88cf1d141e34109802e059c230842327b6148c233870702112896a7b81a88213059c9c6812902122b6a233c74502ce148c38383c72c12119a308ca2f144e130c512411388fe13840d44017816e005c089816b057b57ec84f41138f4a31343f34017802e044c062804d0c2202dc28885130e0e021473e81c309ea1e9484f85b1189a2a6c5588a7f157212a470d4113802e11ac262847f09c2270a00bc0b71cf2044c00b90d32bf605ac7a4401788c2108c291816b02c21e943f3908722ca446c87f8f25209a407c24b821d002d044e05b8a770a22414c73f9055282e118473c82bd016e01347ec839d034e044a15ec0b71d0229dc21f8461057a108cacd4e81816e29dc73c80b7087e0af428890531cfe4154a0b84610a26070c7ec839d00d206740894e7d8dc617943984e79816e2abc2308a77a2ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3442999052814b000433b8533051209f4146970b01490a36af193ed035902969fb8461282e23b414c8423044a25b405281ae851309f41d4839a84fb000413cc6770565097e142827d0b5d07deb838167186d04267bb915b22ca11bc4e140a5a9ee14cc0fb401784f20a1431340018002286c00086b70d861b143578677129e34746c18427010a005caa787f119ee0e5200bc0170a62000433b84271b06253cb048bdf0ade185c6ca825f0d6e1b0c279880b014a042471240a58cee360c4a781c312c602940488b4284bf00042138677129e360c5ef856f0c2e365431094f71186070c05294310526331471d40a58fd6362c514401f9ec6099c1358f4c8003005c298801f014a00040b595fb0e0e1c9c00b81c31a324f8c0cc970b01d6119c3968cef0eb2097c3648d9b09b60eec608425f83325c2c0ca807b0e0e1c44363836d09e60b6404e9769265216748f593d5072a2a4491f82d3198a438467890011f722d8c4c5401f802e007c298424f859a0b241ca401f8002005c052816b2bf614cc0e180eb049e392400f807b27da00343a2870708ce109c48b84dd28762a44147825f1859093e00b80010a6602940b595fb003e19dc0e18d73001a1d643a2870708ce067414484f327da05ac0e180eb084e01ec61d8c2d037219dc6b995fb0e4e1cb412786250c3611442c891c105263312144c06900f600343a2872709b650ec1b282ed072a164471491ea849f1b1c99488cb06120e541d483670cea115a00fc0170a620004052816b2bf6176c213801f122e007c67780a5000205acafd8017038601a49f6800d0e8a176c39689d50e0e119c21386771a36210430d84370872093c26d897708d230b4100825f998a06e2127d43b06ca25fc1ca401f99de0294000816b2bf6005c0e180eb27da00343a2872d13aa164c383846709ba13840ce943b1a36390c00f94f907660eec6168bf303720a2412f8f2d049e3f5a144c80f15e5097e0c28f1b1d5a093e2058d2483a33f3c7898185208106e61918fb8803f4d1482792e88003005c29880010cee029421395fb00fe17cc981870d02c201ac3de9549002e007c32385330e8a1d5c9f181130c8e19c40be898706de474ca15971882271c341b48ba681eb32e48ce8ce4803f029400b80010cee007c21395492bf614c403f816108ba17cc2998745022619b4335970e81c708d4ac5401f803e0294213800129fa57ec071816d028a131481590691f3641b47708ff1237622b410e804717461ebc4fc849316c1038e1f480f501c6000433b80a5084e57ec03f85f3003e06a40d5816d0f7a5524a7e843f0c8e2e8c6ce8c05043a097c1448d1b049e03449ef843908c503d600080a5084e007ca7e84c5200240cc77f8fb9139a43e200fc0a50372000605280170e0e1c9c00f84dd000203d46958b7c83670bfc6748e4a81eb029421380170002007c27094f709ba1c9c39685130e0e1c4429987450d92390c2988459137a03d483c88e303663ac40d382291bce41a47cd906d20ee420c82e8151062647b20d9ce571f36420483683bb129a41f207ad43109c253dc23f83bb14c239bc2ac8c748153023446f4001814a1cb400f80010346068427094f70a26109c054906901ea2f7c7a38f7521063e6c840906d1dc23cfc83b83bb02a2102c77940a9803e00040d181a109c253dc23f83bb1a2631d4003c5591edd00060e88001000e41a40d99082800f007ca7b800108ee0744270804f014a1cb4289842701ea2f7c042820d0bca516c6ad8f9a8003074400f84e129ee013c052872d0a261c442138001034e02a47bd8007045e021461d96b3051a277c9f091132266435c1898b9e800f3dec0d98ebd000d06ce33b89df019e3e9a054c1d1014a1cb400f84e129ee3b3c3c58aef21f240cc77f8fb921c243d407d8559006a012c2058b1f037a0ca47d2400183a2007c27094f7009e02943968513084e131473180f517be02147a3820d0bca08bca2d8eb322c60eec0548f6f064a102c00040a9a2c63acc73180071c4e458c6f280a905460a7c15340a99d7601540d992530f82280455b84091ed602a478c41d1887e007c0a094f709ba0294393872d0e0e1c440e8902b20d23e6c8368ee11c1a46ec04580fb02a2087406f95870d921e443c688090f6a0cf451a817305a6415c1a782d083a30294396801f09c2005ca7b84dd0e4e144c38384270a661d143648e4322c610fc3f381d113f6093e21f91630fce3dec4de824f1ede0c946ce840b00963a6a127d16314d2093c24b8006956f41147eb95871e3527ee10e8c4283a32f7c0e896b313f51f9e87c90331d1e3bfa00fc017003e1f9c05287270e0e2adc0d7836916fb024c29987452d392ade00f87e701d24a724c5c0f92b7102a63df87c11a5e2804054401f802e007c298478f83163c1a146c28d13be420a146c9df1edd007e00b80a5084e144c39687e72a9e262c7bd8ac9098a007c23b908320d23e6c8368ff1115a087402387af1f7e494200fc017014a109c289872d0fce1c9c383828d035e03d41b48cef0e8a1d649f196ff02fa4d143c7801e851b029400b87e72a9e2df42c484270a261cb44c587270e0e19dc0d280992e1633bc3a293e302fa0dbc1469345156e33122c4d0751f710a363938707009a33dc1b781a52e1611446e588cb08ae1744146858896fb005c3f380a50a62) (ReplayFast.packedGroup 6 0x1b5c25393312cd1114e05991c3284a114c321809708bd113e22792d0949b1b34a44937c946f090c1584969840225a2501c191140528d6a788e0094473f24838817f207928767268cb693f749fc83449f9885a2eb2451c8a30351277e2c490688f171e2c89649d594f63c3c0c08f26939b3ef40d649bd848e0b340e9498b81b23f42060d1f10181261e309861b0d11188e30c86230905258e35d87308b0f161c923494f93be32da4a6cf011f76061481a401b8442006a246c48d21d124668588e2b1e4d201689c901f223643fc402904c922f084c10e90b89217277c9c948ed93ce0f0c71246eb99f633043758cd091c700dc01a8eb8919708b40f345c19196288c2e048cb9446421243ec6af0d6e1cd2425d3cf2a5121062f085df0109072e0e5960c901f210440795ec9083199424195ed0ba63d42122c245208520f60a6815302b23df241ad12d154e43fa394c7290e461b222e0c5552105047e0a9811e8a8b15142e04133862a04ca3ddc0890f7520668ea907a901f108423f4809899a103428348018b7e24623f3cd3b275d1ef62ec870507e24bda1eec3df07ba020ca8e478fa94e3564b03478ba10e06347f246a797522aaa33ac2010525073e11381ce8ce3150c6b045c595fa0f2457844fd8b8a320c27e8c9e8c174e649cd8ad88bf314ec60e4491993e124464145c589f613dc64745af874628fa1a0ccbb14d20e3c5c8429f86820a7a2d5c68114e62c141c58b9a8b3b167489e8ae9072230a22ceca5314520e1c539459193261cba2a2c5450a8631c2294c21f24a112de261815f1aad12ce309861b0d1d125e6a696c688ef11dc668445788ae334223cccd118aa5cac606447794ba2b34526446999a22f441968b9688cf37ac60e8bc9098632b212bc2571b350b26164852888bb185c3078d470d11115e2e28c8c88a3102c208913e864712dc41e42c9884e1a4213ecbc3065a2e22052c64306450276383809d0d862dc4052809d10fa0294288809d27b6185c30f860f0d5e144c383853104fa0b2419e427d813a185c461827d024d0b26a4f8042841f0a9c34740a5813a14cc74e409d814a0b24107809c859302741ce87490e0e0f1c052949b05910b46026805308fd083e28987070a221b84153949b07261d241b2820f09ba3c52164c5130e0e144448e82c71d2a137461983648503456c9aa90da841f1d24164409d813a57f4107426b82e22062107c09d05a2029204ec0a504d60e6c19a89510a261c1c28886e1054e19043a2809d0cce0ab415796ff0502021204ec0a5066a254428987070a221b8415386410e8a0ec40d695e327c65bfc04e83950a621a14231820f24610a1615682af0109029605295fd050a000465b4437875a5c2a1f4ccab0a7a31ea142c0a5000257f4655853d24ce31ea052c0a5050a5e5a1b6c84b11a50a16052828504d61c1c1be836d0c820cd437083930a624a2495083e90e7e2e245e18c7318ee2bcc36f82bf0df612a42b5878914390db6052828504d60db421b8451179631d46308cbb24121b5c4008b4e88a309ac14280a506da10dcbab920908a21b5c29f8c5f179220045a644518a7e32ba21bd2a12ead0fa62a28a9a86db11ac052854515610296649826b265a029419a836d0a610296996828504d61c1c288837d073a24741b6930510b629d466d8cb118da331c25980a486db4a846404365835e0da40d4433d8c821a3a192cce70c264092191d3450d1d0a7e19f8084850b09ac1cd829f06460cd42988ca525420a12191c26b07360cd429892a119e50a7e135839b066a32f465885312542476a142c54b18e90a0602781a884fb0004bce426b80025e740008cd4819309ac62940a5a6f61d3c57e40078476242a000c6770002001c2b88d55014a20d44f383c30cee5b1c70c8cfe814b000400385110a2603246aa80a48193279c1e186b70c3e183c357949f219a3402052ce8b13ce0f0c35b856f0ae21abc33b85110a260a9c9018b431c32337a003c0010cee032405286e10a261c1c28880070e8a000413e82a70ce6366c23f82bd09060fec76f839506ca11e212fc23f0c1502ee3c78fc2802f38243ad4007800219dc0648707014a1d141e380070002526c00b9657155e0a7a00bcbef0149001e003867701920002003c5310002526c2898511014a1d5c38382a70cee001c91894c904621d5c38392310eb21d1400b839305ce425410785f9095e118c04e81a8802f144c1a140078a620294000867704be0acc95682610a2614441198e7507261d5c3968707054e1d141e3875929360df400b81af035a38bc26e96ff1ae2192c1408f47050a0eec616800718722c4c5f497751a61001e24b80071dc23e6c82e906d1e7e084c0a880ba85db541465e42859e3e3a2474690831fb6444c35390a8822728dc61c4017850a005c0898d2908a2480c0d4859109ba35c2168d2ad0565097e12f80a50e8a0004a4d87570e0e144c28882a7059306bc0d6963d09ba33dc5b6425f800219dc15983a90729044e08984dd09c21b2412f83650761044e08981a8854f0134833429f82363134b838a7e85130fd401840a5814a000433b949b0512397c06782b2851b10e406841f78b56385a064c5ed2a92497429140a580020294b2b8539293607da052c0010cee02940769225051a032494f853303ef459479281f7200d0a3607693e929ca)) (q (ReplayFast.packedGroup 6 0x3e14a31426b84d6307460b8547183509ae00d8b13089e4fe421786870f7a1f840b896cd10d649943fd84570c82491428e86ab073e1d744e7837d04d64cac11f8ad08ff75b34435926502e257f49a592af073e1834470837d04d64cac11f8b348fc332acafe886317911a1e2178c6f0fc257f463d442fa6064fe40118b210cf61a1c3fd885302e25b34217886b13c24994434815f113e2d5a434d6cd10ce49845e98ae5117e2b82429c85310c7057c656485397fe2fecae08bf48ff732140b88bc519161fecb8e854716d11fee2a38d408d0f19ec98193f90d0e1f865e1815f18f91a1e5af8d071a1a2f8c5d48d0a8cf700342b2444f80362c4c3438deb0d0e574c710844f0cf6324c658817119aa2c1c6368adb047618f432b8cce8cf7349c6878ce3163205c411d8bed05865a62227ce210cf619446a18cb102e25b34217844e8cf7349c6878ce30cf62c6234cc54b08cd1a1e34386990a9a3254b66886b24ca2bdcbbb8bc68f7b1ef464147d38b7e3eca3dec54719090d661ac8c688ea30e1433d45d18e0a174491346cb89862ff2351c6ef0df62fe234cc54d0a9634f234bc3550fc2485a34ac54915ed1a1e5ef8c708c0f31641418af2889f219c43587d3160d0d7e34b860680370d7c22791b3003519d68388f0b030240f2120c2410ce901c633987050faa01c2334d72d14060ba22edc1c70d4501c633987bd00e226a226ccf25225a06447f2436da25644848948417231e06647af8acd2079006e00d8a7e86bf006c0ff435388fe00740d442cb8cd60fc42ec96d483ff336c0f8cbad194101ce14f830880e307fc2ed965080372c4c22780710e8e006c92293030d6e01cc29b93030a3a0b2c2af407394ee4234aec917728620d3200dd1b3003601ccb2c8699184a306c6138c190d965e043fd8c23118e16c42df884d2d12308449a93e12d7501ce00d91b300e6006c8d98699184a306c5dd86cb184e305460c97811846302c3a888c7184216c43fb83532ef6071c5c24073875e2edc44c86ed184630946138c1503e21b34602401ba3661244039866f25660f84b2c91b306be0e2422b8863178a2f2459784a7003501ce9fc8389236601cc8d9835f0712115c4318457178a19a427c868686b30d6462d435f991e2d5c5e983a12d9d01ce64f8bc7169601cc62e407180e230ac038836c803708fc27c869502e21bcc1c4835f26fa24b446388531166213426c96471d32006cb43407197e6113c589807110d20bfc1d88389233d21a64078b9f0a92119a407c0cf18060b444a1880f13960a12372c6651266190c1688943287e08e2038c071185601c41b6c44f06da328a351c29f0e650db63d38bd706da2d6cb2c8c6d26d6230491e8c932d4232c21b6c3a12d9e324a038c071184a2e8c64e4071889e2fcc038838910d218b4a2240718df20db42a496590d4601c2365cc1b184e256c60c46998dae1b3462345978a9230720f8c64d0b725b0c2cb81f107c2387234ac6cd0de60b045b1933286db2f941c4862d0d2a0d762a48b4c80e30e241b68cb118da12ac0b889c500e21a641ae436d871215246558c5f06da48421afc389095605c4038835e889f255c5f795fd14fe14741cf92450dda4c0c9fc95fd0cc61b2c60d838916962f1c64d86e5071231c45a58881089e3172365c51d073e4c0c9fc95fd0cc61b2c5d3854707122d1c5e18c7916fa1b9637282708d9730741c48c73169a2f243658ca8980b5cdc44146cb83ea1b2c73948818e7a2f4c634863911012df61c48b47178631f462c823f05861b345be4bf3983a152460d4bef8d4a1a6c65886a58d4a2f362a4854b18e11a96bc88c728d470e8c5e4469b979a328a303c6a30d361a94303852a979b151c6404347846e0d1a5cfcbc70986327a227c6cd089d1da669c87691a1d113e1c4844e92af255c5cf4ba982e25c725cfcba9194129fe1258cd692af2e7c4ab8c1b27f24c0c64e83890c5a325464d8c7116962f1c0b8842f0586537a4abc957174d271e45f8ca892af2e7c5f7845717de255c5e6895705861c041c48a7f02be2fcc4e34a7f999615b453f8c8e90c7057c431488198fa2d5c665823f074222047394bcd87122f0c5e78bcd17a52fce6458c8f179b1b3445f94831121271e63c8c7d18de256e27c8c0e92af0e243848899176e0e7c33496cf10c7323c4318b488cd322641cf8709176e19a43168bd312b62cbc4ab86f30d9a08fc45788911702271c0e385b10b7e0d4c5e64befa6960e7c5f7854717925b3c6424bef98de5b3c5e14be58a9232aa5efc54918e52e8e5e88c8d07465b3a5cfcba3194632845cf8d5d0a96345a5cfcb9f1892152c61a4b9f973e152c69e8bf50746221a5cfc38917ca34441d186fb02e22e7a434c8c110d22f1a5d1cba31902151c6584b37966e34da5d6c549195d2ea663f8547195d2e9e60b854718392e8e2a4854d18e52e7e316864f24224be446986991b8d2df631c8e8290c718b436688628a4b1b6c2924b6d91a61ddca284b63918248f4463873d09565a52589cd8f182646cc5894b61aa5245dc53b431f857e0c7a264d5fd1b1d0c46b5e831109912c4e64b8ca50a8e31d2577c66b2ca12b6635d8732922315b448848cb8bba01044658736959b036c8be93ae956f5b1465a4aafa256133c8074aa79ce62f2a365cd6d0d95181e3a18606953712acb304a7f8e7a) (q (ReplayFast.packedGroup 6 0xfdc5c78cab15f232545e48cad180e241415f86d30716313c46a88d3230a1c7471884c7114907b633587490dc2574c56d8a190e0a080497381ed16b62b545958b5516962d345978b510e7e1bec318835483db0acc0f68741065633545cb8b0118ce27e4660432b8ca60cac1ae8add068e2f021aec9d30e821bec34a8347170e31746318355857e0e2c255856b0dba1d521a3c29d0e82028c6d382590a920e2c5c6432b8e822e746368b0719da331a0f6c2b3171e32c46558af91792317c65382bf06560d5439f86fb189e028c2b586dd1dc61f7445384a503d90c6e165829d2e910b8e5ad835d16950b2e34a8b068507006c131803d03e30eb4aaa403d807a07c401e8cda84b3028c216891283ab1994a18908d25cd01c62b68659137d00f6131801b007a01c40ea80730b92165a0eac01b04c607fc2e482e280e7033c27f923f240a47244c340719bd600f600d803d058e071c589826300e201cc33289a705a22c2c2b1855f038214544b78869053e1a444c387311d2a11f4a9c80a1805a508a039c263003607fc18d82e280e300f4589826300e2203c37289a716b62c1c6368c93068e331a038c01b03fe2c4c00d8d63058e071c3a48cd516b62c1c1c88cb100e201cc3ef88c92e9d01ce11b963504b20a0c05081d518da191c4a192f32e02162c8bb83d50bca30ea038c2370ca618b44db8127198e15ac3a788c90fbe49844df825900e231b40ea866b05961c1449989432a7a01ca2e4c5c90a922d2a2e4c38f0cba152464f8af7178e1b345bd4597871e2d3432e886b17922be465683a70c76368218dc9570c5a0c6c46987770ea61d341c886d715e90c6e2a4888485c72f245a68cab074e221c64242ada4220c6a0ffc3a9019e482427f85ed044a32cc4e6407197ae333cb0a8cc6807b07fc01e8263003601c42cb82e312d20b446f884ff125a0ab2171c5970a921bfc2cb8549171a006c13185972666231c43987f7119221ec36c8549068a25a464e8bc7193e26644ce80cf241218b432782bf2c261bd4196977b1eb60a6c34182e30b9617240a980db0f0d165e2cb834507ee0e7488643f7971e2f241968cac871f1be435140719bd600f65898263007a1a044e7403d871e00f44ab83f704c6006c4e3807087ef098c00d8b13040201c44ab42018cd61c143ea820080e3152445f8881170500f61c7807112b62e3c64a8939118245c436c864f0c5a006c2cb8263007a0e7c4e288d080e332ac5898263071e2e3c2cb86d9127223048b88c950c9e18b401e839f180e2d340678071128627321c7cb130036098c4e0838f139e0fdc39e8911177235a46c986d9266612ac49a49119222328a4e7c6e5073a14dc89643f787ee271e1d489c5a41213fc1129175073a4b1a4e0cb1304c6006c33587050faa080413189c129260e5c2e98c0308661a424e0c38f073a0acc6b190e487ef2e745ad8cd5127223048b883f692d322fc2a48b8c917f4ccc2a488be855b0ea490484ff073a0ab48ba92c692b732ac4abc549193924d646396392d19220644088d30eee24e45c6491197ae12ac3168701199e24445ce492d92d248fa468c8d1246e2d32468cc0716650c6e5e8923716a908066f883a9019e13fc0388201063606b245fc8c122e222165e38881a46e2d2a1c7c38f17390fde6038cb0863705ec05b83f71d51098e00d8bef124e0eb444c826327f214746508cd319ae333465785470b722d9c58b89c1113a221418d8bea90c716e45df426397de4fe45f7801b075a226449388630a3a098c45f88810a8e31f2131c263193922fe2a38c7a84c7327c63886cd2f02232443d862d1696326c498826319f922062a3862d0d9a1d344649261168e31e418d8bc290c7218c64a486b87222be2431c3ad1132249c63989db0a3a0df46558cad0d9a22444649261138d1bfe1c78b8c88cb190c23246398c722bc2350d38f26fa4dac586469b979a1a6a2cbc38f171d00f637c92f880372c4c00d826b007a124460d93f910a619bc3b586ab25da4c0c61191b3184e309460e8bbb15d2305459d8c190da216e4317864d0e8212ac0fa842d046e1a8437f4491807a30ac01e8c1b007a165a1f8c3f1232100f6589826b003600f48d984910cde1dac35592ed0ee20e7c98193f92366214c431817110d60e145808b0315aa2b74b8e8afe90d705c444088bf153621ac93289cf26562b7245fcc6717822d1495f8c6491032c0c634844b19a1218e8d9859e90a74fe48d986412322272421782b68b3f2f244318c84807b09ac00d8b130b3e00f4320919107e237aa01ec59f007a328a3ecc23b04b61f6491e91a711a100f62cf8b13003609ac01e8e210cd233545838c6d089718c411d8171153610b4051844a8b3f2c4c00d826b007a167c320919107e215245cf459f9626006c135859f00791f86b958bc48cd35e8c1ca92188b3f167c40c8171193a317457b864f0b4710b4509838506bd167e2a4803c87e3272411982d110a500f63a287e10c8219948c889c905a208cc429842f0562033cb2c923f240a2d0c9738625007a0fc42cf85a31352581c2b18565078e19a405f87571a5121a64a189928fc31f8465548539392272ca498943132630ec01e8ce69033192421a852d124659d4a18881908fd1f863f08cb08ff70e14bba47e18c9e2be41c287bdaeea2f22343c29d1695113e7d68b56885f) (ReplayFast.packedGroup 6 0xe7403985fb1b0217ec2a989f90f160eac29b84590b563f24838910d21ca448c89489bb0d2e104449b88ce93f326dc03946998d321c724e9c10108e24ebc3cd87ad019a22b488b938d1f85273e1fb910c9317403c7af910d21ca262c13e90cb08ea171c89249cd87ee01cc262906d207205fc7e191af271a444c80485c11a9e445a2fdc39d0bf5271e93e906c8bf701cc26289c7139a06540cc84bf032e16acae185fb224127364e394d70a66253a4e3c5330f16533c85e49c5a256155c351431386263e848058317218d2706379886fab9a257439b435d8aa20d7443749bf8a66285a3d2c5330f490b96b638d8905c926e6811818720550eae1d582e8936f51b409743ab87563b840c88f9a933b2f640c6897c933341c44bec559225117ee8868f5f201e3c2c7e480d501120c5445687b10f5e20343ce85fb2a62428ca5390ca92f3060c7c749698aaa256e33e916c929f3f94826818722591f460a587d0924b249487c494d8a665c1a137cfcf1e260644890401f803e43a485c826f1ea924e694e95490b8124d62868738925b027439c4925a1ea3d548788e1f2065248630a8db692271994601868e92231a3c34886612635242e80f90db223643fc4c58f76920b1034209914291e328dc458d44f11610bfe17f8dea86273e8418a83131fe923563d680cc91a304bc09680792b2122fe88590e31eba3c24064c21d019122c627688630d8e25ea453c70702791fde3fb9036914b442c81b81891e090fde1fb8deb0a7e1a8e65c94c3172107b61a2875503da597435146f78dde1bec37b46a38d4641aa443c755129905460a8814b1efd22163e281ba91032484668487b882e39c243cc1011c690b3e25782cf022921aea4e889706ee0fd4af0428985a20a2423f486989d6014c4bc41ef89da12bc36395df2ed225e41b781ef03a5219e230965528623b6a34ac199032a1a5427648638d561ac4276481381b6203e23893ae8fff1fbc3a947fd972a11a48c38b988fef3fa479b9031131640ba127c395049e0dac93d897c85072cbcb6d8b568327064c14183468def1bdc60447558eaa0fda34ac6c7095e1a523f0d62b035d1f7609f83428fa30c5471a476989be39ea38bc71711e11d5613e854b1bd51c5e23684711ed91bfe38b86ff22be10548a24717882e1c5a3a9c97712fa42dc018474f806e00e47cf474d8ed2310239fc92500610a36b80828d08c51c7660b8c7d2e562f0a38bc4110832452a37fc4130836451a37cc417093637f430546f5a82a25e40a0817c8de7144c28880848dcb04e479846d999e62ac22ecc047008a3cc21c6c5d907191b2ea818e008d4727f47c9469b82ae34521a3c347160d1a5e08e83548d2b024c1b9817c8d07242c4a74647882e1e1a13ec27d18f904f6097812d271a04f2305c4170a0d181eacd97108c0b0eb43b6409f813e006a2e4c16323d21a3a2c7cfc320720614783448f891e40f2295c07b0e2d12ae0b1953e891f43bc7e4436182da146a1aec79d2ac90c860348a14863f06147ee4263ace247a2039c07304c60d8413589af0641098e131807306ba327c1b0826b124e0c7a1aec263192a1d0464e8b8d00e61b4c1b0826b06ba0c841d6930325562f1c64d886316950d86039826306c10cb61968cdd092a345a196c48f19d5098e131854106590d4e64787e118310cb603982630a7631ca131c38f00362c4c1318073075a4c8c9fc876f0a3a027c1be86ab02de4bb40c9835309561a7c29588670fbe151c3038b4684c70cb41318b8c870316e4bc092130c09098e03982630a8201cc5c4832d865a01cc131836198e214f464a432d80e6098c2a0807318fe01cc1319333118e21343ff8c6e864301cc5f7431f8d363252039c0730b2e0c7ca528b8c863f01cc2c78321193e5e645e3831f03e2306a18fc32d070239cc1d0892f10260c7c64d432180e6163c1b0955500e61b4c2cb84fb0de6163c1a2839f07160afc19686f5116622c43fe83211ca6393c26988a4871714ec5e443618b2e2f4c15f8b030716182c613823b0b921f441b0460b8b2e2f4c15f8701075a22646568ccb0e8215b44dc8c8e8b93204c42687ff191d165e0f8801a8b1f46cc039458b8d963142227c44f1945131e9cc860b170912960518f22885f313c655425f8ca6097a1d3c3a717910f567748b8507122e6a039c07307aa10bc227c53f192910be039854307a90fc6315887887ab01cc6b08ca2871f01cc5f7435d895612a464143559716323c1968bc483272e5c6558b0118ce064c646435398e62be45c78c5f0d2e2d321a3cadd074e2b52195c29d16910c6e18d854b0a92345a18dcd210a9a3572141c29d089d01ce141801b00e60b8eb3693830d260694601407396260a0c039801a85974b9c335834684031904332919103ff0adc34441ed9e0257fc835407383da1904332919107e201ca0f6c1ed040207fc1a382b305c60c6c165832a868f4e24a18945306a61592195c741199e2e746368b0719aa15b41c5825886372e3c6588cab15f22f246548c5f07160e9c2c742018c9214b4491967522ee2d720f6c66b03da0804320919100e71a24217823300e60ac2100c1ed0cd61d241a382008597255c18d832a840307fc17182b3059608046f543478cd619242968edb23a650c4a0b42cb9bd64b9c1658957068e0cae2a48c5c84030acc1c7873f068a)))) (q (q (ReplayFast.packedGroup 6 0x604a67826f07560e547c58699086e0d0437242cb853a11a2137d2c328a50756039815103021a6413781d5017e271c84587550a5a0b2a0eac9f903030544039837703aa01cc0c0926708d613141908195097e065cae183f70b8d0c860ea832127f62374039818124ce535caa387d126da04fc1fb8fc32012445c01f911283ab0544039837700e606049338455299e1aec34a95e303aa24e4baf86a3143a438235dc15100e6068c7c583ab28a62a94431929088ab01cc0c09267139906060a8807306ee060422a807303321aea3cacfc320123d6c7839113115a11c404480db2e851156039818129ae0c849fd88dd08aa5c2c3e880ef26da04fc72344558302054403994d72a8e2374262819d033e218c59c8395086e0ea43e880ef2af20ac4013820308a9060603981810d775c2c36c418182a201cc1bb8181034a068c03986d9255a4c0ca35843705660e54263898a83030544039826f06ee0602137c0730e1610dc09e826f017d060635d88d10eaa060239fc52d0e7d1d3e0d9920a8dcb1d5405d46c18aaa444a35dc3f7138d171e7e18f07201221847ad427d8d32154c262855d0a5a13ac43197112aee171c6c6840727d2359413e8579806e00ec7ea427d91fe246c02a857904fa11c479a8f391e9a052c18b88788d331c1c286935c8c8f1a646f545fb8e0e1b84470809d0e65176618e90c486ef1c1c3708733013a2cb4861436d86da5abc815436d8306063c76a426f872a131c4688a22830341b481c81811e0d069e348868f084219841ff415180e609bc0a8804f0bf6069c28695cd0e6e08cc210834d935236020d3c39d034d07b63aa858e834f07b40a881a7033a066c0ca826f01e601cc21b91af10d616ac1bb930b110d069e1ce81a68683397c2b241a782a207b403984370bf646bc13781a7034606842b28e5f0dc9069e1378151235e0eac0f6878b0c8e01cc0d385fa83db17ec0398151027e013c13781ed01e60d04286940513810d06039815103da0674b85819507aa0e648d78e67221a123c1b6894e83db01cc0a88141235e0e641ea8a232d4a0ba20a8c39d0bb20d040f6826f00e6054435d834d0aba490c50146bba7de526c1d496d929464b1c0bd89ba82a31764137834107aa1aec0df8073098a44348078fc902a222b43d9885f225a154c07984c50aba13ac89591290c16370cba546bb84de0d040f6807327de526c9568739139d1766a6b8341873a01cc1a081ed04de13142d58ac90c8e0eacafc80f10bb11a561fb80ba8bb31e2c1d58a2320e2403c7e490a31422011c45682192252448c3d783ed81ca56aa1a0c073136e0e7403988a7068107b61ce81ec869b0d3426c41ed83da09bc07985d903320fb435d8e4709b117661f686bb129d0fb613781ed0d2a01cc2ae84eb00a60fb41f789a9046608e429b43ed80e61a540f6855d09d6014c36081990bb2101c1f6841d0e9e27fc0bd8fe28e9f01cc34a86bb126a154c26283d50e9e44248018fbb220a03e425c88bc8e9f0f5450945d980e61a540f6855d0d8206640cb86bb09d6014c431826f01e606fc49a855328d619dc26289a91e520834119822b0b56570c18996490e9e251c37f875522123c048838f57107a03542ec46c18a6e01cc34a86bb03da1574275805304de03cc2a984c50d82020c203841d11e20f548958fc9201e448c81e84b91acd1b06321855d09d6014c43180f3037e51ac4d48285046608ac9249649130e18744a388b108c60ec472346bba9ae07b61ce86950ac601cc34a826f136e24d4a3585370d821aec0f646c18d82578c13746e58eaa191a360c0730d2a26dc487839d0f2917662ec92510d821ebc23886e48d7758a421a908d047217845f3469580e609bc35d88a7125a1ce4a4d86948d770e7435d47d187ee163a35dc6bb064209bca4d88dd01e601cc3e88a3713fa23c23e8c07328d60f544e746bb8d7609bc1ce80730cee13141d580f10b560eac3c58fc920e2288c80788ad27a628443d7843f2246267489488450822039425146bb84de53cc1ce8341a71a1aec2e083408d7741c44e2910c8d2b14cc3c54647938e578c05d426f80e617ec46781bf038209bc383850d126a21bcae687370e6606540cd819d1cfa17a46f986b32e160a3c61f839907aa06cc890426f873a09ba2bccfc3222e444c8888ef50972246c323445591fe246c3aa90392012274c7ad426f919e09bc8d78195129e233c13781950b5646bc24788cf04de06740ca85fb03821154985837688ab01cc467826f033a5c2c1ea8e67221a0db689084550eaa48fc17f426f919e09bc1a6836d097e13621b6d4d7129d0d36a6b95c3129d09be13785fb119e0704039855d09d60db42bc8199032e05ec0bc94a305120fe443491eb0d7614dc1a683728af301cc2fd88cf038209bc2ae836d0b5624da1b6d30b116206642bc869484df09bc1ea912c84df0f5446780730bf613142ae836d29ae238c2478199032e4434872900f04de44ac7e491291236087407c84170fa10db62ae81c129ae0db4508910d142744ac7e4912309720d521b6d10d286206c41cf855d0aa614dc21f8a1308d60db2509c755255a4c0c4c54a03916227f60cc817b29460dcc4ddc6bb10d122c62758053116124dea6b848e817702ec836473f8eaa446a0d3c141009e10dc2b283010eaa11fc29b81a7012211643f7873e919f) (q (ReplayFast.packedGroup 6 0x1af42b885750ae61abc0fe8545013a2dc42888191030e0c1c14f8011295a03a415e81f68a8b0954591831b1626185c9578544891f38b4664428384aa0c6c39684270506059c28d82550636183c2fd809d091e14cc2e3428384aa1cb418d86170d8a15bc30785710505163e182832d845e34b2141c1fd0fe20c246968d550d1d09562c782830636279c1e186b70c3e1b0c2b7860f0ae215cc35786690e6a53a42ec807d01d603bc0799329168638cc0fe83ff05ea13a4a558b1312a60cb46d78e871c2a095472e46698d6e1abc399858f0bb201f4034899a8b1f1adc3578733050653bc2c784ab05061adc357873305ea02ea2c7c2830b1e1adc35787330cd20a0c18d846988d214ca334c2832316171e6be8e0488d3183c35788d105ea1d72141c31b0d6e185c361828308d206540cc819709da58645a189d088d3171c18d89e70786187c30784630a6211a22e3c28306361b142b7857501de176443e85c703f9176618d94028b8f1fc40f4830885070c6c4f386b70d86171c2ec82831d2200442768dd71c0a37a425c8557099e34fa2ecc5d90636279c1e1861f0c1e118c29845d98b8e0c6c35b86c300224b842768b128b8f0c6c35b86af0fd64b84a18872f1686171c405885518e9171e6de8dbf02fe36e227bc6af0d6e1ccc39786c309de13dc274431b9d3a1adc30b831b0ed6049c2868b230d4916364f383c30b190c6e36185530d6e183c35785650e5e1ccc11a8169063602ec0e0869312ba13a400d431b93ce0f0c18d858d8c3e183c4fb44f7940a266a18dc31b0b1a14342a986170c1e4abc38f803c8637163428686b70c2e1dac357855306364bb401e431b8b1a1adc30b876b024e1434591860f0a6e595c27b868f00f6424c18d458f886e26aa2c6c5530d6e185c36186af255e1cbc39982350aca03bc0b484f712ba13a401e4187946a53c46f681871b9913deae980b2897f085c1088e0e8957540c3658da3031237b2247c6b70d5e553c23dd4ef0e6511a66fb8db1030a375a22ac3850fb110de010806b02510fde70c8d8b15f90f5674a888a877b08ccbcf4399a75611721c0c06f00da26c21bbce0b1bb605fc0c58dfb2bc636d21b6ca8d1651080e9f08f8704050aa60158128806700cc154435186a231f21aad38515710d06366838086431a143b9431f9ff60c542ec42ff877a4732168cf21063e412a165c91718850a462b78571051317ac3758ea08323538c6d18e0103223732141ca0f1c0909f686890df202109be51189b912f23e6a127c4f717f10806348940d0d1d079e90692b903ce00bc1eb41ef8d2219842f841818002008a0a8c36d0ce903168ea83fe817701cc05d80c502d206040a881fd13ae289a0a8c07303021c1c05d80c502d207bc0fe850d038207740278141033a06540cd89d712e225843598c3f02a107f605d8e07018907be03980bb0302229c38380c502d203bca01850d03ba06740ca92cb13ae258435886b30dc613a461f894707aa0e6434890e5225244bc81e97170cfa35120eec70709d6218c2768053144216320eac97506f5074644b817b0061031605d80c500e60744286834483a301cc05d80c503a20d1404e872b16710746062807303021434453809d0f1601cc0c080c50a1a14ca062c56500e602ec06282310fba13ac029886303fa03b4100874503021c1c39784ed03ba1b0c25688e1283607440d287e1251210cc0f741d1a72e06aa062c56500e602ec0c088a70e0e07540fe804d129a1b8439782350fba13ac2768a210d8e1b0c25681d1018a069404c88690dea14ac123824f1896405c97183350bde242450e424fa8361d143ac853108f620a41489718818b01cc0c0870703aa03120fec0730302229c38381d5017607f410086e10e5e08d43ee81af1f160742100c18100e6229c0ea894c83fb01cc453870703aa02ec45182350e5e1b843d241d581760754295929c83ab075405d8073068a1c1c2b29431114608d439786e1073a26fa0f6c95b22c107566e480ba83a32cb47654193842a365a0c0c345017505461cc83d51cd612ac247413da32219044e4946d05a208cc09e81c111d2257445d413da32219044e4823305a251b493385650a1630cc61d82851cbe13841fd83b10be20d948da40cb8cce0a1434740c580e604f405f40bb82a201cc26281810d3202ec0e094d7018a05bc0ca8199032e570cb8587950eaa11ac4e1852d0aba0b4423f8c0310c60f841f783fb2aee1d744d494a106fa0e540bc817b0512032c33981fc819737ac1aa8201056615a40c987fd0d2e3f3a062c0bb00e605440c094d70d32031493381d51da2157416881ed03a2093c0cd80cb019e13ac17f83f50ffd093e0c080bb02a201cc06281d529ae1a642c783551da215740f68dcf05a211fc60181b1049e1d5c43584c7091d093e273874500b2093c3ae41ed82a2060405d8073018a0754a6b86990b1e3b442ae852d038206740cf886309d6300c1f783fb2aee1d741ca83a904020acc7b3891908d10756abc938900524bb4296864912461b9c5b540c580e605440c080bb0d32535c06281ed0e164ab498188c328d65c2c306819d033e09f476840c5817601cc0a881810d324e2433484370e7d02ee039815103021a640ea94cf04de0eac05d83951f1610dc90586e50642031406782010566277c14182cb068d0c860ea807302a2) (ReplayFast.packedGroup 6 0x14c028804f0d6e1b0c2b7857116e214844a989f313ca27a44f585b52a16380a037c9531769008600886c30d6e2dc4035806f0016147c2b2401181ea008400894f3022a00440394115822a03d4008800b0d6e185c30f86c31ca21dac21084e908fa274208ac0210022002c35b86c30a3253f420f94f709e5008607a8011004204548f440f58022002c35b86170ade183c2b880f50d1a1dac50d812719a2332475081250a7e16d46ba40f58016185c2b7860f0ae21a3c2f54021825600440c380f50c2e183c344802081eb002c4f383c30d6e185c30f86c30ae2396472892e111da108465c919d1a9203d4274847d1b2234fc1f18d0880e7185c307868900e5061e09580110c2e183ca188b4303221a24008812b28622d0c0c3819180161adc3618e5910164b842748b128257004430b860f0d1e01ce00584971d16156470540118016279c30b856f0c1e15c4008812b11da01cc72c86891d423a2c6da88eb088607aa0c3c00b06ee5372095c6170022157430f86c50ade15d409581912a9e4e340ed960d01e20c14bbf850b17b6061c0fe41db8c421b141bc860f0d6e185c3b5855d001615bc2b8868f0bd6286c0c3847683230044307812b0c2e002c362856f0aea01ccb068e5906161a241728011025601cc2b785752c1a1b14185800b228104ae0088617001615bc30785710256064434782888257002c30b86c50c1e01ccb2b8e590a5a1a241ea839c80e7185c307868f0043002c14840118aa6002c35b86170d86183c35780110a5a15949c4875d0ed6049c01080f3022a01cc09794f7072613b424881db0d1208cc4ae89530d4d01ce30786af0eba4e2430b86b70ed6154c4f383c30d8615c42b98073032a33dc0cb8dcf09da12445a18a79080a2a746c841158016020422e85ec80e7154c03984ab27121884362899f03360dec4b88141003501ce30b86b70c1e1abc3ae93890d861b1435e84ed12e603ac039812b1aaa076c08a8689072a08cc13d82b080e74e240108d55022a01ca0edc00b0ade15c42f594dc822b002c3628e9506120e64b15401180221632010c617001615bc30785710d1e00842f583f6802318840ed86c5022a00441bc81e8822b159430b86b70ed6154c36184ed022a26ac4cb803d168607f208ac56503ee04520fec6170d6e1dac54541db8aca18840fb81db002206747ec41f781de367a0edc6c30d6e13b430b876b0aa60454af1803d0255045636186b709da185c3b581fd0aa6279c36285710ae604540ed8b43080a254c0fb88551b8a36ec6dc803d01f212e46b741f793ce0f0c6d68d0483d71d8467a41e98b3a399a0c3ce0b1cce060c6fd412b8016279c30b856f0c1e15c434785eb1e86286c7498dd909722a7a010c00b0c2e15bc30785710d1e17ac50d94bb19a1002e00585d8802b0e1c5d7400b8042002c0368015030e185c30789510d1e424c4804021801613bc029804f030e0952005c5d90016008400a855d03d6061c362856f0aea4fb446e81e9060a0a0c9c6812a83d700548f3872d0c2e183c3448a1b002a061c2b7857511ba07a433e40218d5e1adc01087328257002c00a81870c421b144cf83730825008600a86b70d5e1cbc27b8617255e187c00a899b140a11f42a2400b801602742c7400ba51a1adc3578733002a04ac07986b70d5e05a4a0185910042154ca6482f5001504ae94686af0d6e1ccc0fe8015030e15c42ba899b140a2ec409582d305ea0bcca5681f682570054010c16913ad00562e3832d0ade15d423486c5002a58341824015802a01ac010812b065a4f0423480150b8e061c4724015865a11a42e381eb1d3a0cb42348b770b8e183c0c389e70786187c9e0820f293e0054a84420f8cea0cb435b86af08d21cc4247842716ee171c307875d030e185c36285710ae6154c28685171c82083c6aa90bb060a16ac18d4469891e11a4a74872d030e279c1e1856f0cd111a6196856f0aea171c36284692c1a0c2a234c32d091e05b4965432d8b8e123c36284bf08d20c1435b86170ade183c2b886af0d1e0cb43984469891e1cb47198a1b08d21a1225fc5c70d2a12fc47681870d6e1abc39894b111a2542234ac9f1091e1cb450d8e330d0b061c33ec9e7078615bc70c8abe87ef11a41fb46758d5e183c2e3875d0a7119a670c8a6a8bb3061c4f383c3203a12aa2e3c48f013a123c2c7c6b70c2e1dac5918544813b143404e4545830e2a2a1fbc9e7078615bc1fb44bf830e12ae4f3856f2995123e9708565030e29a2234c9e70786183c2ba822d2699104e362830b0f950c6e4f383c31c4639746d58dc11346396a141c9e70786187c30784630ade388c7098a811476075c515425592a623e20fec9e70822104c742400b93ce3a5c20981870e22279c74b8e8b1bb6002c6da41f793ce0f0c74b8dad1d1638ec6ed815301ce12fc7764187830e095418d949b0c1e061c12a831b0c2e15c42ba85730d1e02ec0fb872d295a286c9fd922501d633245a183ff1c5907de0fb82550d6e1b142b785710d5e163c39841f78c1e095418d818729361adc30b86af0d1e07dc3988d83244907de30b81870c1e095418d949b0d1e02742b885731c8215d439694ad1436123a0c3c2550636061c2a2809d2a9e171c12a831b0a8a02740c3954f09560a0c35b86af08d21cc20c8c1672a01061e141825506361adc30b86c30d8a))) (q (ReplayFast.packedGroup 6 0xf2c819810121fe157487d84cf082e22f406687ab0f5e28043db879d00de3ee42b4837f1dfe560422c80912aee3b0a1bfc101078a022c0c294ff02e6340c1bf834f05a60e54872406fa1fe157487d84cf079640cc08080cd0f5e1e742a990f902c610dc0fb8eff078a01bc07585bd901e3d52037c417029a011c26780cd0f52507410687af108a27bc394844321e239dc92a90f5220211b42de806e8e530834aa584a321ea172c4ae9100815f00a405747279eaa10fcaaf471fa1ea1426abb90f0879743fcb058fb9079643c487c855d21f6133c20b81971eaa246c2c088ad21ea1ebcabb8845087e57421e5c3c32c160f2c2b4855d21fd0f2eb058fb9028e43e438f85530e4e0f2ca188eff078a43fc2ae850921f50f2e87c87270e3e10442a98f551236126c421883f104634bc1e5800f01711c9e0cb84711ea91c7e21f84432ec63bfa375d55f1ea91a06a778fb88c231844518454da9ee4002284c4cf1765136e11a895c87ef02ec51c434d96de36a215cc0bb14e9056e286815b12c2360439b8169038e4b2c348415b82b6179c2f4834c82b71434375402f89b617a42f3802f0a1a360437589a8805f57f438f84db0bce17a42ee83f72ba6142417287290a2e1c843938eb10e4615344d490bb2df200bc333815b1466595428888b7057216341ce868108e51ca6391854d13521592391c6430cca17ec950471f89b6179c2f4871f0aca26a4ae9871f2bfa154c5fb86eb007a1bac545471f89b6177448683f72ba61434390855d248a2d840ad85530079056eae9815b0a21153647c88f50a9a241a288cacf155a153454a44db8a221a444c384db08ca190c22f86890cce159caf795f112aa0f6a2b3c0f128f91446348898709b611942b385170a2a14440368e748a231a4426d85670a2a261c232864308be03c44b7822b2bde0f6c014929e89b7136c11c850d2f4a574c2a9803d1515136e34886430d12199c2b28ce12569114604e8dd0854f137426d84ad095e1afc28887070a260a9c04e850d098a11ac23e86130c4a10d43ae89030a5e459487f915b229e407c517845101ce24ac01d882d1066280438f820d00ca051c0a58fe522360cfcb22471f8a260274288804d1d621bcc41a8f2501d630dc055409f8176154c2ae84eb0036027c9c1803c8923027c24841258112011406e8035024a06f237ac50d00450d561aa88ac85f71c1c17d87388dd7013c94146e5875a02ec589870b13091b8e1c980ba8dbb1d0c5c946cba36a2bf2248c49100791b263c794a704565cd2363c3932c991b1636686ef2e491096976852d2df21b9c48696550d221984ac28425005217c403d91c28d8719043a292ed0a5a5be437385fb12191af62b585bf1119124605d8a0d09211aee2cb803c8d6f02ec51942c185822d22314c0db08de18a231cc63b0c7112c64908292891f29d42478a668627086c85142dd8cca3d820adc74b05ba159428695fd0e960b94545402f82b62a44017802b096213da16ec9a716150ae632185090d2245fc48885e90e4e1cb439086270ae20ec41cd859d0572282418981b305ba2e02357c50119951a9e5e48b4d1caa32a2160cb3b165e057c5ab40078582001a352c70712ee1632351c39313b50d661ac8c148d2f18bc31e8b0085230a4466841e7982e122c61241e186fa4d7c26340418bba0104465873703c247ec0f346958b7e045a346d1b5122a4e0a343ca4315122952342caab148e2a640af8a58864329cc51f8a6d14de3694538400b80160c8233ec00b0ed1114e00584528ceb002c39442f180160bc2334c00b2cbd189e00594348c43002c694461f80165bfa1e9c00b07a5185e005894a8c1f002c49e45ff80161f6a1e3c00b078d17ee00587e48bb3002cb4e45c7801626222d4c00b1305168e00595de85f7002c17d458f801657622c6c00b1239162e00595348aff002c9f142f980160be22bac00b2a6d15ce00595a68ae3002ca9e4059801601622b7c00b2865151600594388a43002ca1e44ff8016509227bc00b287513ce00591e0815b002c05644ef8016189a25fc00b0d9112de27f8d6b241112ae38385da892f0e24613448f8a962982244c7f9147d11a62cf8c1c86a30d445e1445d967a2d94598815f16bd112e2a58c7e8317062c78644138a961c7218dc31b19a107560e382c703a910161c48c1c87ef190ca4943e38c2a187434443d59d2a58aa1d3c1710b450e661d38b4c8703028c4d643778fe24602096c12d025e00b404083d686e729c45298339ae5628fa196c41b0fe50746a5181d086572f742618c2e8637162c6bc43118d9a5e0446388730e7a19342dc831112610b962a9803d124e006a148cbf1096e3112144c15f147d0476647811d173102c6059965700f602c2141c32b15e909ee3438af684ab002c39182fa818308a481440b1aabe02c4059828f004e0302120ca7114c628fc0af8a52841f1acc56c41fd829206ea0f5c385089507a6a35885283b705244fa41918d3217ea0c3c0d50f7501460a5805080431444010412b8cda0902093c03b1be904960228488822b1b742bf40f582ae1dfa05bc07f0b5101ce05b81ac80df10344a4406b8c7617fa028c213067100864318a2080232a1c1e48ac080173a74008806b004201a46e9800b00210086008802100e5002e277800b0702014c028804f0ae201ba039c00b0702) (q (ReplayFast.packedGroup 6 0xee03f807b000e070c03f8083000e00ec291406d85a60d5201dc05520660464834954f1f7200ec80080f9041a1c4403681a51eaa035c054809d21ca0b6c0c68b1e815341a40038ec9162500ee02a90330076042c180405580aa049a036d00102960c9c8748cf1067604ca02ac1b91eaa015408c8155024a01b40b7820d00f6001c87c8ec91626131405491c321fe3f340128459030e545c42e90fb093e03f20dcd4310249061e22c90f907da43c2092c06d087e05bc08c8eff030e41a44fd8155099628043e091e280db00ec08c806d1eaa061c834815502de083403d90f9037202cc8348eff13f604920dcc4110a1101b603f807b000e01b40e1906880db00ec87c8119041a01fc03d806d0ab2557c0b7927f02aa001c77f83c5006a43e4a6381b511f6110c3e181bd15ae43c4249910107b2210455d4127830e41a202ec1752002052c26a8134807743fc01d80070a6100ee87f90f500960464106803b1dfe00d402e906902ea40040a590f9078a102c9288775024e1ebc69790332a5e04047aa8133033e43a2093c11902ea40040a58327041a065c0cc8f5519e203542d28475052d017601d8eff087e0464106815521f2037401a90f50096102c57385592c9500ee21f90f50232116487c90f100ba41a40aa80e508da00ea02ed0f5076a04640ba900102962b9c01d891b032e0174819403b8096104401d820d0eea20ac479807f0106001cad8964b024e10c208cc07f00f6020c870895f045a08d485c9099220207140c3906903720d7487c837f21ea0ccc21f90ff08b243c484b83b5079a209c40f87d7105607e4a96826108d6539408c4333a1f208d41ae822d213201ec041807f12be42e4106807b27a640cc19980e5007201243ba8d2f2a5e1baa1bfc1b900f602cc870822d046a06e487f910106fe1164300437fa1c208d41ae822d213200e403d808300fe257c85c8049030e41a487c80e5041a0dfc3c087c92a2a0b4c05d925286ff05240ab814f200243ecaac8fb886bb440420c90f8837343840c381b9031f3bfc834858913f6063c8e590e4837343840c390691dfe03741169099007201ec041807f12be42e40248235220208340dc90fb06ba105420790f121ea0edc0038235045a01fc04185230e5656ca1aec20d21c201ec041807f12be42e4024822d213200e40c390691dfe03749299069066705240a7800f200106e60ab841b0aae06f20c3c00711b905d6003819b1eaa05740e18123032a001c0778eff037243e459f90ff087e14c2091c103284502e61cc8cb0814f138c26e85748123035c3f38d7a80df05d405c400fa9ee3ee2003d0ff001e40042a9800721f61574a7b906921f23ee4072814f014e02441e081a11eaa01bc27090f5081618a44424091814e001c87d855d20d2003c80094f71f72053c87c80e50aa606d43df87c510562114048850b09c243d423695b12b5e552c2cc90f0814f1314048c00721f6157487c800f200253dc7dc806f1eaa06841e0855320d203940a781b50f8a2114091809101d2029c2358a8b27f25392091c00f2002001c87d855d21f253dc7dc806f1eaa06841e0855320d20394819814f036a1f0450081611dfe21d4a638423087e048c1eb40a7aabe55fc21f955321e101be834800f2002058402b95612065019e00d803d2cda02ea02bc14f02fe02a2003c00f200213d42b28007098a133487a94ab001e40040ca903321f2105c2a98fb902a6015c77f80ef28623d54238806e80af00dc0079001032a40cc87c815d078a06140e0819b00aa3d5423893af2ad21e6c8788785041a39da003c00f200213d42b2819500ce13d42b280a700ae40cc77f90f9082e003c80084f50aa63ee40a980fb1ade12ec2b484b5000e066c7aa400781f6022c2388b3f030e55941ae843f088211143cd87992aee20743d187b721ea5b040b9800707d5029e819806721f2105c2a9943100aa3d5448d8471011a2b3405c879b0f3e1e8c6af8847103612842a8862f0c9e015c7dc803702a61e1430585052d821b4437785cb066651d2033c00f200213d42b290f9082e154c03380ef28623d542388195206601be566843f0165019e007900109ea159402b81950371015e2a6800fa1f2003c0378564801f019c7aa800f00de41a471f954f02ce40cc23893bd098a135487a9517078e107c02b802d2a71019ea188066811f263487a4067801e01bc77f808f00ce27ea047c00f00de41a407281490aa606d43e08a01011e55cc05390f1087e55dc87a85650d5202aeaa79032811f01bc045903300cf553c2b2400f80de41a407281490aa638f471c8fb901f2019c77f8589036a54443df87c10f8a1ea450087a110422114a5f8d53119a129c38082bf136a1b7c3c4889b1092159427a84bd0822110c7b4957301561cec251800f0c62170cb5b40679f7203e4037906901ca154c71e8e3906fe43ec03395a1295e05fc3df8d770d525464a888d2f09a6135c87a82bf0dbe107c3c48849097a3da4106832921c205b475885bc80cf50c4037843709ae134c07c906901ca05242a98e3d1c723d542388727036a544446f87bf0f82023c697886d052e1e8405e88cd057e26d436f889511a61df491b80670a9d1c9e0378437098a41a40988553031a43941b2801a886f01bc83480e50292154cac488ac879715ec393954a86ff515c037c55321f2) (ReplayFast.packedGroup 6 0x2d6933930327f202d4011867700d246cc03b866f0ed61dc43af86ab075a0df43ad86130226165c5198a5314e24afc5364113a7fa312a05ac0b5236601dc33785530b2e1dc453183ad14a6057c53840b58a6219dc034866f0e8e10d4499864909de46943858709016a4c2c2314077824a04e4093811300d246cc5e98bc1178a18bc03b93030d46125437885008273044c5e84127822601a4933881916260e2c5e34125817628fa089c1130233423433782390ee24a84119939682274c0cafe866f248a1c2c08c86410ee20eb409285531392044c00d8a490b62292c3428a451482293c25488a8824b57f4922870b023219bc320851917962f0427e974715ba129451f411982324fe45974119978a098408c8577024a499c034851d260657f4093918f0abe423429b41279f0a3c0c15882c8824b499c98180692bfa1d1c092411980d257f43a3930324ce0464092c519024a45ac29c872316c10496565824f19710466933851d2606154c2cb8a4b022718fca9190250bc2177c9cb82dc81ff0674275406980d203d60f891b308ad03760e3897f097d01a68d980690cde037453888c30d75037633788c301ea03740af80690b2e298a07ac06900ef499c2cb8a3e80d30374aaa83af2606499c0348bd5165e2f4c03b8bce80d3499c01193032aaa0ebc0348b5919ae328466681f50b7213ec86c931b22d901a69339555075e0e7c06e82c3260603d46658b5300d20c8207ac0f5193e36945a540f5862203a6440809281bb07c406e930324ce30a45dd8c2718460c4460d40ddaaaa0ebc1cf81f10e0630a459d8ae901ba30843168b3b177630645a08803184623248f996c481bb0a7411b81f1177630a433786d50fd209cc61140778b72194c31686cd12625e0403b8c0f0092099c0f988c7054213ec28188af10e625943c196bc81af2d2c05ec53b169902d68bb8e6c815712a421692ee815311644d240a781d603cc332807b00fa08041fd87e280eb162c03a40938566001a047c0cf075237c4a5181d107ea3aa2034c62d0d9a0e24bc640558206029c0a1404fa536001a022d549013a46aa01dc2f7294d003ea1793ae800f43e401d90fb001e40040038045015240ca022c03b21f6105c02a90690ab6011477f80dd001e400400384cf01ea063c05e806921c1011602780451eaa557c04787b310be1ebc01d90fb00aa41a400790010292011c00390ff030e155c03180fc811f01147aa80e9001e400402a90691cf24a74819404f801e400401d84cf21f500ee02a90691d9243e402a9069001e40040a480451eaa00ec07280931f7203e405581a521d2076c870816d009e22b43d787a9108a1efc0da858901d20f2c047404f800e013a055c00f2002024c7dc803700aa41a40728149008e001c81983c12b421aa46bb87c321ea131420f836121c22b5c4449101239242e2049c0ab02ce0154834800f2002052400380931dfe33e4a6384c5088627748784093801e40040228f5500aa41a401d80e91d62263421190f521e21354aae84851cf1003e00780451eaa0684819805520d205fc0038092808b01548348007008a024e7648a6880af1c94ac5404f898a2c4a022c05520d2001c02290fb0aae2c4c26290f90aae055c20b80fd1abe1732022c0572066011480081a321d2013c05d81c700aa41a405a800729ee3ee40c690e521f215642388b1309c61374b858e5f19ee044a022c0bb038e015483480572066035c05a80071c7e04c402290e1031e024c87c80ff21f6553c7dc818d21ca0d942bd85590bb243d426f8b1281ff015c819805520d2011487090f90292001c2ad84171626131407e88570f5222b4340404580aa41a402b9033000e01a4022954f21f643e405ec1490ab6105c58984c50272347c07e404580ae40cc034832700aa41a40a490ff1f72162401b8d530f5e43e43ce8045017a0b2a022c0451142061c49d871e817b43e405d803b0406098405e4069864e04c405d805520d243fc01d8e3f062e33c485c80690b12080c143828b09fe514a034c05520d2001c71f954f21f6155c58982fb19722b2c6434057816a01540b781a929ee015a02ec2ef097d015e02a8fb920d2015c87c405582ea400401d80071c7e015487d816b01fe40cc080805d1eaa0134075819f131a021487c90e921ea108c26a90f12aba20cc3d98133115a04ec8708fb9063a508c75790b9005615cc27994ad0e1a146202ec05521f605d4800800700ba131426a90f5083e113202ec0b501fe015487d805d0846107c492405d82ea400407f90330202015487d816b0076001c71f805d010a034c87c8471275e1e6c3d68135115a052c7dc90e1284615cca7e405d81fe05d480090330202001c029806921ea04643d7805d2806438208cc79d2a5e43e207fc0ff2c163ee207fc1971eaa43e4238891b00aa43ec0b58175200200ec003814701f215ec87a8053083e2634aca8eff2aca1e6c3d68135098a46aa02ac0ff00aa40ca07fc1752002001c87c80a9899e15546a7407f8392563a02ad60b02ea400400380ff1f7100ee003807b00fe070c02a9033007641a408c80a91f7200dc87d8159041a001c2ab89a1024a06847aa80d703761f0c3c2841721f1049601d90fb20d2155c0928119064e001c6788bca824b02a47dc803b21f6015481980070346400407fc03f21f102a602a80ff2065))))) (q (q (q (ReplayFast.packedGroup 6 0x7a489581051f925c5c114910d02d2136c89285a10ade403c268806d068504160f4912b01e608ac0b18103020a2dd4807903d290a4494894827f09a2387c7af4229864e00940168229294d0d26115815e86771c14386851e866720bc07e42bb8a361c1c291429f81ca378a112c22502bd003e23a800e847f3a5415d4237846e132465b4237a55a2d3c53480bb0e1608fc60f829f075a523465d81d5113231d4652862d190e2bec0b78cb5046e195a11fca69047e0e1457d423f954e20548f98bcb07424c0c55b8afa802b0c8400a838516022b541a7859d06fa08fc36540158642097c1d380150ca61d445a440158642097c1d3843f16aa197432f8d63002a31ea12fc42d02e20d7c34b8b0104be2b5211fc23f0ca610b40b8874312d6205444f8adc86433fdc53740ff8512298a055c43f015614dc81391648157298481380ab01fe46d4535969b01ba0d2452b42c9866629c40558a61059246d419d854b2d362aca164d1b5064102ae0558a61059203fa1a4c74308561944317969b0d7a08ec5164321958a5a6c55142c98dce29acb4d8a62815702ac07fc33314e102ae81380ab185a06048b08acb14c502ae00b8759066629842159027087e19dc0558565091e4c0c5338a6314da1b441648a6b2c76151c53280ff2e1502ae00b875906662984813832109ea194431786772606008c5338a6314da5c2c956850b0e821b44055856d146629acb1b83c3075a224c11f8a52867732142a58aa2802f29841908a670a8e005c5324321864229d2199c33314d20a8c24743338aa60ccc370833b001a1d740c085c08677154c6164333879e123a190c54b14cd0c762d78a5281e3003486181811895000e072846d0005002eb2b8649253e10e401480f12616002c22f920d07b50c060808ad283ff199432181ff254107be01781ef2df10a9625496e882b350c4abc81a881bb0c44a488c8d06220374644815919264934141c67705660a0c00342a3801a1bd42b24159990a14fc3158c85190e0c0464786ef0d9e16fc0ac8349113a21c42be82a31716075c57a42a387260b1c38c4159991e1bbc3158991132a2bd4151829d054a16540ac8b8b07260b1cb1288012ecd05662df86cf0dde193c0eb88fd0fa60fc40ac84170a921e1a180c301062302ec5314301aba619dc64283930d8e1a34b3693830b9e0acc01581990aca1524286951704f63ad454c42fb8da21b4c3678ba085b74e34a6b856482ff0dc40bf40c783b6031c3f691c90961096e143808104b50b262d98de08587193c45c88d911ae182422342c18a1a19ea153c0e70d590a86030856483cb17940f295ee812710bc049406187f6018206ec3932369013602680dc811f0134047429f809a1b9214bc04d0d49032e02680ca8517013425541d5809a0752143c04d0bb50a16026838c84e701343a94271809a1bca135c04d1351099e026884084b701342c8424f809a0a7a116c04d050908a60268fee83f3013485d41f5809a361a0f9c04d090d07a602688e88087013402141db809a264a0e8c04d0b8d0716026964e837701344c041b9809a4db20d0c04d0bf9063e0269254831b01344bd4187809a25da0bfc04d12e905d6026896e82bf01344b6413b809a22aa09cc04d12cd00c60268030810b0134042405391ba4fec2f9404d82720134029847f131d04e6029804d077504961e3830682330eb413541138cc613ba05ed0cb062e4432055c6350155018605e870d0cd61f549b38427245608a4030928102c2588c0424061a6ce19ac03081132bf5018626e86b126ce19ac262859302ce11f468d83b90c264a942978fe5229e456c80f8409076a0182089c6b1054e11fa05ed367084e48ac114850f187501de1598d63000d01c6529892f14d901a6538849719ad006607a8119002b0054038866f00325c0c60a4019a7f201dc33781f115d2307459d863d0e8210b411b93030ee2308c1cf888e802b499c9fc801500e202d403b80bd00d22be45a6801914cd02f66338b45069a4c0c1be827118c901a605a807700d22d54580801914dd01a603b866f069a07a4981877106fa0e7c03488170efa02f454d80d78a7629a205ecc9b04e22d2a034c2c31ce64dcc1ad4015802a01c45828c6b195e1154539401580ee02f416180690d9a057c06b952b073e005457a40d7a7f201dc05e80690d9a044c161874b0c7207c438580d707421674bc6406980e202f43a580692bfa31a4581838704761a8446487df04b629c2089c0bd0e9601a4afe807100ee0494922870927f2044a092c0bd0d9a01dc161866f0ee2499c1cf8597002a28a2089cb03199623bc5ab40bd83e219bc3a58c15073616749738c311e1501c6aaa80bd03e216741d781f101ea57f416080bd03e203d4afe8077027201c408986a11182469c09241138a7632ba038c139098a02f40f880f500ee165c038813b022629ca09dd5fd14e101c646488c1234e39cc6148c1515d2307431c8237260601c46114139817a07c407a8077027204ec08988c1234e39cca358c1a827757f4922870b193d04e6a358ca0822718e4a9340bd81ea0a6c03b866f069a07a446d93030ee2499c9fc837d0b620eb45898113017a2d2c64d8c951836049e0b8971a817b02f409388830a761a9a093d189024b39cc2fc4113946629b45148a5314ce297c2b686590c7a10b436e40f581ea) (ReplayFast.packedGroup 6 0x105c01d806d1e1650743d4805e80db00ec007912d2256000c807814d00b640f408080a9224650c47af893b0f5e017e55780cc807744b4895800f02c6083402f806d1e1602a4891808b087e00ec897895d0b4e449201dc22100764432045c9a5001d01b6106800f02c601b421f8443224604b4082818f05ee0c4c897406d80be44ac20b8003201e016c81e810100da022c2518aaf11aa210a045c00f02c64fd2036c00f02c64fd402f912b082e000c807805b207a04040078163155e0c0406685cb0f5e508c897884500da136caa5912480cb15548944055a25a058c2ae805480b7582c007403b84360854851803b2195003e838897d001d015615d83c6801f003c0b38003201e41c4735819300aa1314094954f078e00b407b903d09be52fc6bb91250f5e44b40a888312a7644a4891846d2b6101568388193001e059c001900f20e239ac094954f078e00b407b903d0096449435484d502a252fc89687af2a7644a4418955d2245012e20f833b1c810076001900f2afa472405e400f8aca41c48948003201e44ac557814901ca105c1994003801e019406a80030aca2c4a001c0d500060194007907101f652ac5d28fc9036e40f2001c00f20e225f4001912b001e41c40c9804b00b6107c0b08065001e41c473594ab174a050c5b9801d1f9240f40168025021a043c290833b15de52bc4f19437009a0c34408404b801e41c40c98003225603ec0b08065011644940259129081652ac5d2814300aa3f2481e802d036a1cec01b80910f7e1f1421f81bd1ebe20ac4229683041a128489183b508860f9c78585bb1d62109c89740fb80ca003c5d281f48007003c27a8565001e41c40ab84f500ca022c8ce8d8f29565c5c07d9125081a1334404885710ba20ac42283eb07ca0ecc001912881f74bc48bb9173279e52a45774065801e41c473580fb00ca44ac2ab8123224a139c2728141029e4674b8b91af1972040c0e385750e65053e007907100ca44ac2ab80fb190d0506007907100ca44ac2ab80fb098a022c0a0843f2252055c0728bb3233a1be20a0c1232aee4492091d129098a022c032912b081a003c838815701f6155c07e885710560fac1f283b31256448c42e88450007039400184a1093616ec21f9677225d0196007907100aa25f489480fb190e467465c808b098a138489284e309ba048c007907101ca019410682712c4605045f481f5017608dc0d1858d1a6244841d18c38824739ac01b80391f92428c17891ae80cb102c025806481f71314045800f20e2154c894856501ca1384892804b081603ec7e48037029e054c032d64b00ca10fc419812282a7003c2b2850b02c20834042800f20e203ec7e4814f0aca1384892850d09ba138c8948553098a022cb11814103ea02ec0d1858d2e161c720a0c40b0116003c838829f0e761efc21f882b024756c4ab7912307665a0a07dc00f0aca138c73583c680ab058400790711cd605540a7910d00aa3f22045c00f011611ac894856508da08aa045c08b1626035600789988117003c838897d29ee321c8ce8cb901aa138404540d58e0e11acb8b808b128e47ac8b99306811744942369128801f048c007912b2252105c2aa8fc9011603547af8471032a40f48778acd087e4e2206ac08b1f9250c487782288117003c06a84c5225644a420b85551f92065481e80fb1ade5c5c0a0855f01163c2c22c81528117003c06a84c5225644a420b85551f92065481e80fb1ade5c5c070808b2ae210fc0a9d57722524494236819b08fe2982045c195207a022c00780d5098a44ac89484170aaa3f2407d81530f221e346af87b50a0e06740b9970b06710506007912b225204862aa8a6881ab0654007912b03360674a5580d52252155458940d58aa640f47e480fb2256054c7af9129082e036c23893af159a1e6c21f87a301aa02ec0908a612e2e047eabb847e81ab0b4c99c801b023d003e007806f8aba44b2007c195207a01bc2709125098a44a4205819b02823d7c06d952f1c3e003c3cc91230766280489694230a6a3f247858e452d0501be0ae8143032a40f41098f0b0116040c7e490ef01ee066c7af80d500dd08ae5b9912480df29a453285410a7601ba109c0ef02ba070a036d10d042608741108219020a432c872912f214601b48914229832a40f2082d10d0432041485141f5a9ee09ba0c9c0e5225104e609c96e2820b44341098221219621dc897404984ea1842004c41f089a138480784c502d60aec73581b9131a3c2c07591291ebe11c4ab2879b0f5a22b41e38fc8800b44a478580e102d203cc002912f09b607d40f49125224644ac22185a6800b20948948f0b01c204ec0b4800921460414002912b1f92546ca7a900e80133c2c894813b046201241148008809320943c9879d22523c2c070813b080e44940c984232246110c1da83cd0aee16dc7e495870091064e892823103263f24114c2f725d5064e895879d22523c2c070803502a6064c865822b009340f4024822884571e74a9784331ebd08a60cb95651ebd012623781971ebd002641280e11f92101c20f841d2256448cb8b815308860f4415a85770012543c83f82152195001641280e10276101c079821b020a44ac0a9951b1bde094c293900f1ebe012489290cb04fe0012082c407083e108c8929123076a110cb70406d8b060f0c1158e6b01e6)) (q (ReplayFast.packedGroup 6 0x51e0178adb0c82145428b815b05ba3e8c4e4402f805e14da09bc3fb00c213aa078c3fb00c202c623f84eb03361592027c2b3009d002e36192592be2002a031cc4d1b1d005e058801700c6071c3ad864126ae0e4c3898c67195630945808455074e00549fc8cd50caa196c6648c7b12ae01842af40b1802e071c3ad860d26ae0df41c9871325c603c409b80b115d2308460e8c2b0ad64fe40698b3a81631c4c9ab8393038e1d6c3068641002e03c409b80b1190a2bd4649845503d600549568c8281631c4c9ab839306fa071c3ad860d0c82005c0788137028602c42cf41438ea22c1c9fc825e826f31b4957835881e34d5c1be83930e261d94058813701e22bc209bd2e326ae0e4c0588137183230846188c1d0d2a309a09bc64f002e04dc64283a715e904de97193570726005c058864f0eca119c1d3817115fa518458140f19bd6193c60a9775178102c600b80630aa64d5c1c989450035005e058935706fa0e4c5148a530476005c53a864f11b228fa00bc765002d02c60e3875b0c8229ba00bc1c714ea006400b406380c6071c3ad864126ae1c4c9718745016203c409b8143028e0274383805b0e5e0b9c17a86752a4a5cc4642853f1aad051e309860d189a4ff44e841438162071c6ee40f181e204de58980b10e264d5c0e392e30e8a0274383805b0e5e0b9c17a86752a4a5cc464340f1826e02c403181c70eb6184c30687130e8a03c4626819927124ff44e887070a8a3b42078c0f1016104de05881c70eb6183495781c70eb61904537935707260df453a8a29147e5bbc52940b180c6071c3ad86410c2a18349ab83930e264b8c05883b1026e050c6268b1282872504625800108f2050629f831a826f23749c493fb1966067c2fa829320fe0f7c24e40b180c6071c3ad86412606363c62688dd264232cc0cf819d27f20824485409b85660c840034063838e1d6c32080630bda050c8f487132cae201c9eb970680c704dc9ab839300c6050c0e3875b0c2a18349ab83930e2602c414a814101364fec0758b13244a0a2c6c7409b900e5c1c04d8330828729a40a0cc4d038e1d6c3208713026e4d5c1c988dd196644e48b281b3147a1a0a09bc1c70eb618343b84133920a4534204915881b304cc06c95b682673d3c06f8ea6825b1acc4b14129838e096a091c27b193904660f0859c821f0e8c503410d801e081a01dc6b10075012e26f804a820b165c08c40758b4601d2081c237162503f617d83f281f71c1c2898081027e5c42073c1c7057903563a0836281a71d0412c40bd804a16a2057c64308bd02a66ff916481230c7c13e408ba616114a03fc1e90abd01be88791370e2a44ea036d137202244cc43d904080cb0edc0574063836644e2007d431209a003c403405f82ce5842007c19f001d014635a86bf09d9003e89c8ed1100e3c940c4800f01760b4c17e82f5215a446c0cd901f062a446c10c80eb0262040409995b9100a1ec43eb87cf00a222d486d892903f6098415b916e80b71c1c04e873280ab14340ee40518056508a01dc6b905f100de76281892019007677881851f55001659685328007000c0028f5f01b644a2002d43100063c2c0709128800700748958065003a000c557801d2256000c807800f1f9203e401d88bd006e015401d8051108600748958003201e003c7e480f92e2e03344f787af15961594894805b000a3d7a02dc01d2256003c7e48003201e1604ae895dd22490016a099431225e001410f8006806f00ec00e912b0006403c0078fc901f2051c01b804700b5015601d801d2256000c807800f1f9203e40a38037008e015402dc7750f52033202ad10d003a44ac001900f001e3f240a3810522465c5c282885710b21ea43d08137065250a201dc01d007644aa028c01d225600ec001900f001e3f243d68137003a44ac6af8147006e57cc07e8507041a0cbc388910d2642159201dc41722510076001900f001e3f2407c81471cd239940048553007641c40c9801d00a254440da87bf0f821ea43d088ad1aa6233426284a70dbe0afc1949487221a1fd4abe82e1043644ba028c05500a2449202ac0090076003c89482e9003a018c83881930aa6000c8078fc901f2051c23684d50af604d47af87af2abe2114ad24051801e00ec13782e92bc600740038211043e085c865912f00fe428a00ec009007641c40c985530006403c0078fc9028e00dc0239129003a1e143e181fc803b002401d90710326154c001900f001e3f240a3840b08321044892912f22460edc02881b50f7e1ea44568d53098a0072028c03b001e0ba4a9d878a807701bc004c003201e003c7e480090846107c892803b09aa22b201dd1232252000c80787af10625572004d1290006403c0078fc901f2051c01b8047007605ac2268523098a1c4409a87b10f5e203402d910d00aa01448658225000e039c10e92510816449446e800880b7000c807800f1f92051c01b804702761cb4003912f01ce1064294405585a6000c807800f1f92051c01b8047221a20441a4800701ce087492895ab0832448c600912e807744a483880e50006403c0078fc901f2051c4be8b13098a5632007d129001e00ec02d903d01a603ac7af80552256000c8078101155e11c4aab80cc80ab003c01d807d1cd6015201dc03b001e44b40b18dd28077000c807805b207a0404023912b029a) (q (ReplayFast.packedGroup 6 0x1914349852d06b100ae9718015036e010432286930a5a2f84971804100e600540db86450d2600ac322869306d900ae65880751855005608f8073236a0104322869306fa4b8c2968015005631b46588143185500ae66a8015808201cc08f8161002a00ac3228693028e115a015c02b0c9e46d4322869306fa1ef460e402b8c8a1a4c0a3802b038b152c1a8401582c2047c03980410c8a1a4c971852d0566024c00a800713da0a743a88b3a802b024c02082b30c8a1a4c971852d000e27b400a8c24828f191434981e50aa6051c00d416182c2024c02092e302c22c9c59291b50a5a2c24322869315da0df40158ae31622122c1614161960e2c0402086450d262ba40398171236a0df40878adc823f01cc8da80410c8a1a4c1be92e30a5a316c642811f02c22c7458d8aeb02e2043c56f41618c8a01043498c190c8a4b8c020869300e614b462d8c85023e1b9c1d381611926195432785d11aa1058603992e3190a14b462d83a70c8a0104349811f1926193c148411f95ea306403ac455074e0a6c325868e80e70104322869325c601cc04d81b706e501ce971804100e6191434986e70e8a29bca3781b70cce1a242f085df0cce080413580cb0aca51b40b0870f0c3e465a015c6450d264b8c29686e70e8a033c339923f00ea11fc312843b2aee071495c94a100561084ac7826b0bee1594a0c861f0ade465a039d1b500824b8c29686e70c8a1d1433b81df14be0b240678673247e01d423f8625037610ecabb81c525725284015842104d6563c2b280730bee095ca0c86210bda189c8cb404180824b8c29691b5072a02ec0ef83a914be0b2436480cf023e5bda0efc67705663fdc00341479b02289c2f1826a80830ae40a380bb0082299c2a581df027a29820a3c0bb14dd0106971852d028e01020dbc5dd028e06da0efc0bb161d06e661387fb17a5044e0a385648023004455040ff896624843208112815702ac54985471551034e33b86a308d2034c5148af515d205c40a1946106fa1b2a069d3030d4603fc52993f9186230646118b3b0d2a15b4610978b01a503fe280864d074e03fa0c5d07303163f2a09fd59d0b350466271858c818316740fd40a781760dca02cc50d2cc500d601a813e809b0b442aa8fb0806b11fc1fd8d230176154c9fd88dd009a046493380a700b209842a98053086a186c31288dd27f632cc9c485f7000e48248e0839b241a12040608f1f22c2459c7b98035203503064b4855519a211e40ef832a814f5bf421e861b0c4a4e9423f83fb07ea300c46e93fb0176029c10086890b9217c4060830903c60ac41398199053104fe91f8483275a19bc02cc55327de085c003404d88fe0fd40e384e5027e01642738195009a06e40dd82288233046411580a88233300c21a84830c3a000c50181188457154c29842298906187493d41238246001a110c0bb1afd074e179932703a5087e213856484370b1c374405d838e017210bc42f0a7e358a0fcd383033259b206fc0010a3102ae53e80ab156900d610f803501be0cb43b141cb862a052c17f4187830e13a20d1c67300e9063681f8f110312447a01ecb5b245e2d4c59786fb055a483c32d8b470c662d3c0788a33017600f4092d491003504261ec858f23d50086010810903f100860108109058e24841bc86912a9e0c1c3f8958a8213008416386910e920424390872d02490426010892123be0b1c1bc86910ba6179c0d281a312260efc1034021804204241638749031a0de430e83e31586072c12a8304831b0084084818d2a9e081a0c6c2c7038e1d2438384bf031a183c23d410980420b1c10881c703f2553c1bc8109146e3e140c684e3035107e62b2816d8b82363a084c2c7042203b49cb8a3723bd0086163830704220084b7d81092ce20d2a084d5fd00430b1c1858307042200841bc861d0486072cb38810880430b1c1858307042200848ef96252ce218740e5810995860d2a010c0210b821594163830b2c9a29a42b383aa8043085c26282c7060e068c0d28211038e1d240b680570cfa1ae4ac58d81004207e4002810880af015c25f4217840e0694163830b060e0844b2685672b160eac3968987275a2a2a0e8c74903a2092401842158ce2113a109c5432771084611889d8840f15942e08b1283bb2c1c2a58af2809356640e3875d0c821c443b29291236a0c9c04d9693274202cc024839f2c9a0772024c1c70eba190404d86150c1a46d4b21966d009107763b2871108ee081c26181dc8413026c0fec169068a4c84a7382c7044e07f2103ca5b11ee29720fed4fb0752065c14741e183ea07841cf8d8502d207acb1282f503fa03cc74a823f069605d401741fd800e29d4244829b2412123a0fdc39b000507860f081ea83eb0c7453a41eb891229d20f0c169073e55ac965852b068a5cd4147819b00aa2a2a0eeca51149e23dc52541bd83b61a420dbc02f0e6d06d620b8300832711ac1ff8716831f1b0488b4185ac9a4f820b9cabd158e33420b3c0ab14bd0576321846282271d1c089415782ae348429d8d1682af150429e8d5c8193032479b4155805e1cdc2f385e904d500be2b2855f28c605a40ed8691027600bc0ed86910c8257c4344414982b6154c172814911cd054e00e902e82a3011c77c414fad06157a0a3c15b0aa657f401788e7029e00bc0a39190829f2a2c0a4c6e30035) (ReplayFast.packedGroup 6 0x14c2063c04101f902ae05580c70082002c00c81030b8200140118156818f031c10a807e81bb002c4e840c7818e170403f40c78156001600a8017038e002c04e80048157031c07f80410016031c06e80ab01be0504020847881ff002c4a040fd80ee14fc04940dd801605b2063c00b1b1e170400580ab0302031a06bc041085e14f47ce40c78082115a055c015038e002c59c407f80820044005810315f6307c65b8ca5197a0e140b8810f179501163a280b3238619242c5404180fe0114388804128d6002c6c780ab0a7a14ec63840ab808a1c44020946b0016363c1268c9480ff0064020c07f008a1c440058d8f0a7e02ac020846681571904008935f017501fe214804480e306ec12b4045808a01c466c800b28d6147403f80ff075e098c103407f80160114a358518808b1d14008804500fe198c045800d002a1c0c09488e707a6071c320876d0c4202fa03fc00b002a239c02280a700fe035c4e840a78e0e0274094407f802a011400589d1018e02acb38404581fa01e400a88e7066a19040058531008a01fc08a811723d20374812869122fe22dc05389d0822f002c47380450b81045600580fd00e232f207ec07911ce00540e3864100221d14331800d0e061db43108571067a17ec05f40d7866a002c9508530818f19044e5866500161d14127808503b61cdc345812d0bfe3a52055c3350c82002c3a280cf018e01e405680aa818f272c332822d018e49e2055c53121da212c11c40718eca002c36c807100160cd429886652e5224cc0ff40738a96305a038c00b249632e200ac0bb002328a453180110dc201cc32480ab0eba0df400a8a65147202740c88393064e294c51f823b01fa035c956930300e228ca07eca3f015629943838a6709522b6ca35928714da29d4535856d0a4903768f484b32651035e039809b2cb2002c616401181ae29c40088a3900e61924349868700320dca06bc00b14d214f453340d58566048a039c07301a7002c29880168157299c00580d6814f1d143708707097d028e00586d880ff0b9c1074073802a28e2024c1eb2dae07d2020c01507260fda00ac2d30176002c71b800b002a01245348a6723660102024c2d30175005600882d3017629c2008c2d3001602ec00880150206294c0f88a67008314f4530401585a60c4405d82888023004416980bb001629a429f8a6680230b4c15c400b802a002c020852d009246cc16080112bfa02aa024c00b008214b400a804928d6499c0394049809201fc041807d00161904331868f27f20ac203fc04900161904331868f27f259c428f8565077a09aa024c00b002a4fe404d40418016010497180150016158c006930302e617ac00b8221068a4462020cb6f2e81005605d8015001651ac2a98124802b0054bd180ba802b010400a801100161d949fc80e90566001c06989ec802b0054005855308ae0b0400d4041802a00ae1ca84c70005005600586a301750046151800b802214b408b80a30056005402086ef00fe28e45358a290016075c537855f09ea1f4a020c0110a5a0354051802b14e204747f24011805602ec05380d5002a00ac05180fd022e01043a08a3914c6297c5358a71095215ac31a83c90dde01240018011022a0b54b5684c08023000c51c80fd023e0b7c84e83dd2222004437780dc823f3f0ca6d804907be00447ea40dd9c9e0b5c16f9631213a22cc1ee97090e35029e1be80a30056005405380dd023e0fdc05d8a2914d628fc110826c823f02ec52f40a78056028c0534117814637aa06ac02b05b5028e03f802b161e289c34c82350a1a15940e087dd00a901fe05d802b808200542a997a3005601fc2b29389038206fc0fc801b01aa056c513869900aa16c414284db033611fc0ee869f014631b462d8c1518ce193c0b889e10549028e05181171a6a0e9c0f38f1e822f323408b8cc081ab154c015807f0aca07e400d97a3008200546f58fa906b20d4c06a8457027a104a06ac0a30c9e1d440dc8695184101fe27a80d500565e8c020801518da331c64983c900fd035600b855d00565e8c02085490a96047c06a814318ba31646c082e306b1050e00a97a30b8a00ac02083c9193231dc0788cbf0caa0e9c1718c20823f152c2a48c5b15ea03746418c6f183203c41d386551915035600b855d09ea5e8c0208015095203545788c6318ba316436d86371b0203c425e8c6918ca213c2da92fe81ab010425480170aba13d4015801500fe2bf464c83811b0220dc661884d0da212f203fc4a90db62eac25e816f02e2213c9c18ae910720e02015d7a30082005453a8a5f14d6298c36d84a9079200ac27a8e1b097a16c42a58b0f109e289c53080f10f8e29c49628a6c80571594bd18a63002a29ac36d856b14be28a431e8a75008207e4529823b005629bc06a8a3e805715940fc802b06e5002e3a2852d084a002c48640758ac612cc03f898680e7059c5374041996201cc02097a32cda0e4c9c185cf29220ea40bc81990aca026c159842f2a2e3ad2039c01500825e8c6428a67194e01cc0a4846680e7317c57c8c1d070a1de40518cab0892469cb028bc8808302ec533402b82aa159200ac02b25c6005432280410d2601d40db811f00e6154c60e801b027a071203ad2e3002a06dc02086450d263ea49718015036e1914039814300ea0104349846682874b8c00a81b70082)))) (q (q (ReplayFast.packedGroup 6 0x53e2c3804e828f099c0274143864a013a052c0a5009d050633b8cb2827b07cc027413bab76013a096d5fd009d04ae2c7804e825351bc0274125872e013a091d2a1009d02b6056804e824319dc2f9410f8bae013a083c5d5009d0416157804e81eb199c02740e98cc2013a063c643009d02e633b85f4816f1a3c02740b18d22013a01ec0e9016e02c43028b5b018e23048b8803d0a7e02e2063c0c714664e4456a40e9946602c405b8149169d02c605880af16b502c651980bb038e031c39e80b70eca03a45ab86ef0d9a03d42a9838f068e02e458a854b1192231c9308b49168e2cbc25480f10ece2d4c162933b16a20c64187863f0d3a48b427a83e1016103d60748d8f0a7e0e62074ca33018e1d945ab8ad50d9a2c543bd803c816f02bc5198b5b016e084c1c740b781ea1adc0578b5b169a152c29f8b47169e02dc5a9870d054204dc0ca81d4816f1adc07a8b4d018e013c0578b5b165e14fc5a782c705a6012405b80e881eb02bc027839f1466031c5b6803c816f164c02794a30fde1adc07a80b70016012459740f5848e0b3407a931b137a078c1178d73127e17bc4ae821f032a57a207ac1c703a61142074c0e906f61adc0bd8297016d03a612480b7052e0fda073c555036900ee35f803a814704141c740618c46039a027cc8d1956018466a853f009d018602780f507d1013e65b8061009e3352030ccab00c2152c63d4061996e29bc3b28cab09520e3c05186d70e7a2f4437d80e919a2041c27a806119922c0431d937b2466231c439933b061e1c6a083ca6f17a203a422b80a30dae518c25b8b0101e22d5431d84f1199103a605d80178a1a1c1c6c081c1002e0a1a072c2c70609038e33096f8816747040e4870d07f2061a057c0b32345026e05780ed12410196032894e80fb154c135850b071d002603e80090a1a0d140e3816b0a164e844af813b01d2038c2ae80150e920b1c33e85ad213e0a04664407d801205ac03e809b2742539c074819901ca082400a409b80121cb428a813b0d2201f400a81170752026a03ec0090046154c1c780090aba01f489c40e98d2206f4071407d8012008c0f040098012004cb7e8725013a381c0d0801480af1cb4071400980ae5bf4004809d2356500a02bd4031c0e071c1be816b00fa01ec0cc80710e920b1c02b83790d7205fc28d40d5858e0084108867e8103035c2c6804480f3020403c85130515013e0278022805f00bc396833f0a2a057c34840878682308a033c0d5010e085403340d5810e2c3a05bc67701d1017e1d68023a5565c2c3b7805f0a3a008c2a9801b14dd008eb8580230aa64d2c3b7805f003629945298a711b3244dc27c8a6281670eb402f40af92420adc1f1405fa49a555402f89af01260acc00385471f3a31ea032d5c309b1017e385805f249a2d2a02fc70b04c226bc06a404b808a043c00140498d9a5e04bb99602808702740544019a03225648094005800a07048d5400582c657946ea80192c1605d428a855d0242058c8ee942329ae00b4083824f00be053c021807510b6076c0de95fd0e620124108822d0dda012c1be8a3316f2298c0028a970dae4edcb9c40439baa00642ae9423005a14540ba816323ba535c083805f029e183c090806503d20894021870500960a0408d8a8280cb049484f8e9f09ed017e30784611cfe02dc27b95b28033017c6ea855d0242048c00c806516ba123a032c41f00ca10041fe88672862188c601866b0cd10066011930327f20064a728403015e0eec54940af80ea02bc059412582362a12091cdd50aba017c230906102434894b0580e58aa61574248407f80fe048c843916b0e221314625916501ca105c34d407f80fe048c383901f032a0674b85812103aa45ac89c91650aaa0bb2090c07f017645ac090916480ff01fc80f4123a03e02a46c7807f8ac2065403f904c80ab070402a4005800a1442034c00500d1047e0028b36823b00142254117800a0b9208ac00516fd043e00285aa820700147ec40ff800a092a07ec0051ff9037e00287b881bb00143d340db800a5b9206bc0050735034e0028bd4818f00145ac40c1800a29ca05ec005185102ae0028c7e814700146694095800a14da03fc19b1eee13142a991650abe036c238881309c21e6c3cf915b103a211c20595af1c3e126c1d9914f087e053a038c0050b39013e1d68014809b248404a929e808b00141ce4041800a32ba01ac2db2846071c2794031a71e4d8456f40178a160fbc428883a802b00140604011800a306c1c48ca0801b0014299400b809e001600280d30029001600a8603001602ac002800d002e4fec063819d00321c2c9818606800b031c1d88005002202ac063819f002e00c4051803501fd00c605580c7002a067c00b81c70e8a028c038923e800b005c00280d70016004405580c7002a071c00b87070e8a06742a2819f03324fec01883bf1806068c37e9579009900c600b80ab00160044063819d2cc612b400a81c70e0e1d142a2819909d64e9405e80d7033e010446e8cb3025619b40188045048a0136298804d00fd035e1d880c78016031c02080ab11ba32cc00340c78082002c05588dd1966031c00c975f042e2872063c0172e16028a022c0ef0089005e00b800b01562c4c02088dd1966031c9fc815701ae001a063c0dd002f002c58980150032005c06380cf0dfa) (q (ReplayFast.packedGroup 6 0x3dc0c9801904ba04d495d87af0f3a00acab280e11ee100ae7698eab10263c7200ccfe91e66406400c8acc804753dc0d8401b819a02ea002c0bb05ea0bbc17e81630006002c01d84c5001e0b4c002805d0e1a035c1a794fb007a006c081819d00460aa410540239bbe1fdc0118fff216a43740a58679062e0cda011c0230056094475582691de100ae7a08269211d008e132800100a22b7458380231e963ccc18b8f588047023413490c11ff2052c08086790f561ebc3db879d02ee152c9d7401b86ce0e0c1ab40058e92035a001c00502c6070c01d91e9003642fc001401b8176071c00082ef0c2e050c36c400596260014054400183420002008c3b1036600d2005c553002100060008553001600461c780a30045002e05d81c700220004a36802b007e0004a36801100364f5c05d8deb001602f45dd8c2700e6012409b86ae80175b5c005803d04f200d4003829d068d006e01f80110002006c0578553071e01546c0403fa9ee0042015c7470e160be200dc5530036250c02c401180220052009c02b0aa6006c2b28d81076201843234011807e00040088565015e154c05d8013071e0b1c2858095001601042c684dd035e50c40b880c100ae1fc405c830903c612bc2c28138808302ec00580010a16143c009833b1a9650c40b880c10fe20482008c0af007e00042a980bb03820e3c163800b02fe0104b6b81d501b61c1c386861526160e0c48c8011012a05bc1464041815e00042a9838f098a02ec16381c102fe002c0df803f0aba06540cb95c300aa13ac04a843f00824c840fe8227003f007c01e4041800e0b4c1848b751e4e039c81090b118ae3d6a01fc0010ac6157c05d801500be01f400081c1058e05fc3f8909e8027143408b4011adae00f413c801e8003000400880af01ad00460098001015e363c015803f00225bf49fd88dd0332067c0ce83af00064c0ca008a0b0242001c47f808f27da25a2008c001015e004c0088069000500460018001016a004c6c780410156150400080af2e160042020c001015e0e2460b80011132004c00080af1b1e0e2404340018002005405d803f2dae50046628006800302ec0e38013007e065c00a8749058e01049f9949b04ae19f4000964d034501060098d8f002a004c01f81970332065405d82d32dfa23740c7814101ce014c020866d240d010605780930a7e01da01fc00d00c6004e00980bb038e0104000800d00b60bd402140138016004c020806701ad004e03f8b13001a00fc0098c4c807f00fc006807f18962c4a01fc00d00ca06547f2916b203e00fc8b2407f80ca0104000800d0087131438880431fca01fc8b580f913de105c8b240658082472caa780652b9e02043838b13015e0852032c041239600ac0e3954f00b6582c103404180ca010403c816529de04bc005933880f301c40014041808203ac0069086808303f4001809101ba02ec032818300821524008807927ae033a020c4050081024605d806529ee593407293e101a6002c04840d38006034c1c88adc81fb0194057802b038e1c0c3a383c7136503ae07e806502c6070c07591e90006002c038801f051e00f207ec0bb01fa002c001807123be59340e740fd80ca058c05d91dd01fa00143838571001a3a7a07ec20f0e661cdc2d0830480cb0194006878a80cb003403240f18a3205b2073c0b1000e408424681ed099e072a066d6d701ad03060e680b0811f29ec0c48f26802f0304533808f151e299c00b853f011d005e534801702b6023c3b28a7114521b3431d854b14c203c45369233073e04f40f5408f802e014453a4017802e00540578b0e802f077c53392ad14ea03340ef92ad01ce023c00b802a811f039c0ef808f015e03f404a9659091d03f604e804300fe29a409880550ac1023e057808e802f005c24740e7848202bc6f5824114ce0304025800b03be58941be8a710d9a1b14448854b1192231c9308873147e2984bb7879714d9033629f8a68811f023c24740c980a237aa042c04b002a01be07e802080db3a543f880b080a3064400a4047821e041c0424039a06e03248184035a27206ac01a8055001900d60d59139034e06c46c7855d274a014427581bf098a4104808913700da44cc0238101029a033407387ab0f5e1ea404a8a01108a10fc01a8fcf097221fc89884591e2500d604a843f2266157489b802329ae00d438680ff23160bf4887806f214a10847d18039043257dc00340ff8da2000c1ba80dd0a0203fc233854b1c2212620d3c553001a44e202cc03b00b1068e1dd8f9d000d066e4ea80b0819f0034826400b8336002c0d183b1007a09e4316839f00ee001c14e8add2932234c3bb8803050501ce615807318390186067867300c1068e1d4801480c311fc26f80608017068400583a9017906861a78014833702bc00a404f8c0a013a06ac0d5009d026e04d804e832326bc02741138226013a071c0e3009d00be017804e801719dc005404d809a013a053c0a7009d024e33b809280eb01d402741498292013a084c109009d061e0e8804e82bb057402740218042013a0c0c3e3009d05fe33b823e82eb07bc02741738402013a03bc67700ed014e33b805282b7056c02740cb8196013a0b8c67707a905be33b837682d7119402741679226013a0b0c1a7009d057e490804e82af261c027408b8116013a0aac23d009d) (ReplayFast.packedGroup 5 0x116c0868269003a088c0a9401d80064c84101801d0fed00ae0df81c10006000404f806d12ba02c2008c00d002100663a686f70031008e00180bf0046000c8454023a862003c02280d706ca0034005856509ba0462007c00501764d0403c4005800201340078001000a0524015802301ad00ae0018005017600040a4802b23ce03cca4d830706062314b69402b8002057a011c0010486098c0af401180063b42002c00501ae090c1b580450c3a18540018001002202dc00dce9505610046008800101e6057a002c00501764ce403c401180020134007c003017d0016001804b000a09bc10d8014800b0d9c06b40038002001402880bb0016003c001815f0036008c0d980108047057c0c08233146e026c07981ac8037000402883b106ce0352008d4f70069000e007800500160004028800329ee0042001c005003615940e0800b28da579400280030036159405d80db033a027c0cf82c706f20bf4005946d00761634386800f0e9207040e3800100460ac41198157027604240ae8094804700140018565013e002ca36803b000202c40b3842101424f4200dc00f000a000c005946d007600040a480bb09ea1574a8b850b29ee025401281a900361d2401e858d004204ac0ac86ed0e1a0df4068807b01da05cc0cd864b0b62008c63e8a4d0155008e011819b0b6206ac1cf800f241e235c469802b24c21ddc3538031023900ae3e6854b1951008e00080050292032200dc00500061574a7b81ab0002003c02883b0803311743a6811f04ee00645268c3d024e34ca00cc11f15ba01ac5de400f81765b5c00a4005801a000e00781f7100e0004002800300ea05aa002c005001f003c5124005801e02ec169800102c6000c0a480510016070426280050036006401180d91e123d74871802b05ee4eac1a5895f214208342398251006500ae81d8f5d0002229445f818d033a00dc0a586790f5e1e7440991268047058c05d800100463b4c79b9031011200ac4528039043a0634155819d04c21fdc00893e101c900ae81880bb05d64eac4af8071005640ba011c0bb03123bf4755808d00460bac9d5895f00e23bc4015d4fb04d200f2011c0bb0002229410e81d905560634130826907623bc40c280e4803739846fc81891b65006605d8003001600140b180010292539c2af81c70a160d24a2a8544800b000c0e0800b0002154c00780bb038e0bf417780050036035c3a482b1046604ec00c867d2baa0c8c38b8f7722ca413408d8acc8033003c001816300160704002801b0176071c00082fd05ea035c01d858d056208cc011819d02a204ec10680830e1a13142a984eb07b2287c37f9423005a))) (q (ReplayFast.packedGroup 4 0x2c04a8001000a031ca3685650a16032c05d80032a9e352c0d7810b09ba1634b52874e800b158c000800b012a031ca3685650a16032c05d81c70006553c27a8113013200140be811100da3ac461980b7016205d405286190b6216142bf820506121bb41be8327000e0e9443281150d9a18ec09f40078006158c2b2954f0132000408980bb001651b404a850b034a00140be811100da3ac461980a5016205d42c2820506fa031c05b82d9283616c4074864b0246032c27a8ed7031611b400c40058006553c00082c7004250c4036958b1866037c05880e32b260292001c003002202fc05d800f01ae0b1ca7d80050206071c000800702924fec0ce8263003a0274053815502860efa00ec001000e0524589800f01ae013c10a4011800e003c001800101760524011812d271203bcabc972f018e00a4013802501ae23740e182c729f6061c101812501f62742003c00f000a000c0008023008a035c0818749058e02bc0089431271203bcabc808b015a10fc063812b033a006c0148027012e03a41058f2f003a00ac22c81612e5e4fb40e18579026623fc00382cb07760514153401d8002031c00180c5003a5cbc485401d8002002c275806d00f90046008800f01ae011416380050206008c001800b29f606740cf81c1059e00f400d802b0006) (q (ReplayFast.packedGroup 3 0x1ec0aa81d301ea04140614009802a02bc10a838e800f000c0cc8015000600040038009001e03cc005819711ba02ec51b82b1058e0c2407a8299238204a483f400b801e03cc0048007002a000c000805100960b1c48f801b061201b41b780f502f605e40cb800b00fa02cc14c400f801e00040588009000e000c0ca8015017606fc0e0814900160b1c0238147061201b4a5c8b7509d5003e0008009000e0054001819711ba053c0074009800e000c0ca8015000202ec0b48009038e0b1c0cb80af00da4c84017815527f647a40b383bf13a1003e05d8203003d001eb058002800b000c00080bb000a01bc00980058ac6) (ReplayFast.packedGroup 2 0xb80bb000e00540578005001203c400a8007015e0014004816d000250c40018015000e02bc002800c8003000c00380150002021401081af001613746a58080801700540038009015e002a006c00d2a9e5c1a005c00502d9002600a800302f60b1c0e38007000200841b7836900120a5c053805b013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36243 : (runProg 6 (evenMask 217) (s36243,get4 s36243 0) p36243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h79 h86 h91 h96 h104 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36243 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,(R (R Z7237 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z956,(R Z4644 u109 109),Z956,Z956⟩,⟨Z1815,(R Z5491 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6310,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3784,(R (R Z7473 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1162,(R Z4843 u78 78),Z1162,Z1162⟩,⟨(R Z2026 u104 104),(R (R Z5607 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2881 u64 64),(R (R Z6650 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4036 u78 78),(R (R Z7687 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1334,(R (R (R Z5123 u32 32) u86 86) u96 96),Z1334,Z1334⟩,⟨Z2258,Z5705,Z2258,Z2258⟩,⟨(R u57 Z3015 57),Z6829,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z654,Z4386,Z654,Z654⟩,⟨Z1506,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1506,Z1506⟩,⟨Z2600,Z5843,Z2600,Z2600⟩,⟨Z3351,(R (R Z7052 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7292 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4726,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6416,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,Z3830,(R Z7527 u46 46),Z228⟩,⟨Z1192,(R (R Z4865 u78 78) u106 106),Z1192,Z1192⟩,⟨Z2055,(R (R Z5623 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u57 Z2925 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z462,(R (R Z4204 u32 32) u96 96),(R (R Z7740 u64 64) u128 128),Z462⟩,⟨Z1364,(R Z5163 u86 86),Z1364,Z1364⟩,⟨Z2293,(R Z5728 u109 109),Z2293,Z2293⟩,⟨Z3086,(R Z6874 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4443 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1564,(R Z5376 u106 106),Z1564,Z1564⟩,⟨Z2648,Z5966,Z2648,Z2648⟩,⟨Z3413,Z7087,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R (R Z7369 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4801 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z5541,Z1928,Z1928⟩,⟨(R u117 Z2781 117),Z6493,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z310,Z3873,(R Z7584 u46 46),Z310⟩,⟨(R u57 Z1242 57),(R Z4891 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R (R Z5639 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4278,Z7801,(R u79 Z532 79)⟩,⟨Z1436,Z5233,Z1436,Z1436⟩,⟨(R u47 Z2406 47),(R Z5758 u106 106),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6955 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z793 79),Z4502,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1706,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1706,Z1706⟩,⟨Z2678,Z6062,Z2678,Z2678⟩,⟨Z3470,(R Z7124 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,Z7424,(R u4 Z154 4)⟩,⟨Z1129,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨(R Z1972 u104 104),(R (R Z5591 u32 32) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2833 117),(R Z6556 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3984 u78 78),(R (R Z7642 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1310,(R (R Z5093 u86 86) u91 91),Z1310,Z1310⟩,⟨Z2224,Z5661,Z2224,Z2224⟩,⟨(R u121 Z2973 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4328 u91 91),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 Z581 68)⟩,⟨Z1472,Z5261,Z1472,Z1472⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5795 u109 109),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨(R Z3208 u128 128),(R Z7005 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z894,(R Z4586 u106 106),Z894,Z894⟩,⟨Z1765,(R Z5453 u91 91),Z1765,Z1765⟩,⟨Z2705,Z6174,Z2705,Z2705⟩,⟨Z3533,(R (R Z7166 u64 64) u128 128),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3583,(R (R Z7247 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z968 u91 91),Z4674,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5500 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3792,(R (R Z7488 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1172,(R (R Z4849 u78 78) u106 106),Z1172,Z1172⟩,⟨Z2032,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2032,Z2032⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R (R Z6669 u64 64) u104 104) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4122 u86 86),Z7692,(R u65 Z422 65)⟩,⟨Z1338,(R (R Z5130 u86 86) u109 109),Z1338,Z1338⟩,⟨Z2268,(R Z5710 u106 106),Z2268,Z2268⟩,⟨(R u121 Z3036 121),(R Z6844 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z660,Z4410,Z660,Z660⟩,⟨Z1510,(R (R Z5341 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2607,Z5856,Z2607,Z2607⟩,⟨Z3357,Z7058,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7303 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5519 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2753,(R Z6434 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z251,Z3839,(R (R (R Z7556 u64 64) u104 104) u128 128),Z251⟩,⟨Z1205,(R Z4872 u78 78),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2929 57),(R Z6725 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4222 u109 109),(R (R (R Z7758 u64 64) u104 104) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1396,(R Z5191 u86 86),Z1396,Z1396⟩,⟨Z2313,Z5732,Z2313,Z2313⟩,⟨Z3093,Z6889,Z3093,Z3093⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4458 u32 32) u96 96),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u79 Z1593 79),Z5403,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2660,Z5986,Z2660,Z2660⟩,⟨Z3422,Z7096,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,(R (R (R Z7387 u64 64) u104 104) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1946 u46 46),(R Z5551 u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2787 117),(R Z6517 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3877,(R Z7593 u46 46),(R u79 Z321 79)⟩,⟨(R u121 Z1270 121),(R Z4895 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,(R (R Z5643 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u121 Z2945 121),Z6764,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4294,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u4 Z551 4)⟩,⟨(R Z1444 u91 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u47 Z2413 47),(R Z5769 u106 106),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6965 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4520,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1729,Z1729⟩,⟨Z2683,(R (R Z6100 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3489,(R (R Z7136 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R (R Z7433 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1135,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1135,Z1135⟩,⟨(R Z1976 u104 104),(R (R Z5595 u32 32) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2843 117),(R (R Z6567 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3994 u78 78),(R (R Z7659 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1316,(R (R (R Z5102 u32 32) u86 86) u96 96),Z1316,Z1316⟩,⟨(R Z2236 u111 111),(R Z5671 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2979 121),(R Z6800 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4338 u91 91) u109 109),(R Z7844 u46 46),(R u68 Z589 68)⟩,⟨Z1476,(R Z5268 u106 106),Z1476,Z1476⟩,⟨Z2507,Z5813,Z2507,Z2507⟩,⟨(R Z3233 u64 64),Z7014,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4600,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1789,(R Z5457 u91 91),Z1789,Z1789⟩,⟨Z2710,(R Z6218 u46 46),Z2710,Z2710⟩,⟨Z3539,(R Z7184 u46 46),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R (R Z7264 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4686,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5507 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6358,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R (R Z7500 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1177,(R Z4854 u78 78),Z1177,Z1177⟩,⟨Z2040,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2040,Z2040⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z6674 u46 46),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4154 u86 86),(R (R Z7711 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1343,(R (R Z5140 u86 86) u109 109),Z1343,Z1343⟩,⟨Z2276,(R Z5717 u109 109),Z2276,Z2276⟩,⟨Z3052,(R Z6852 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z669,(R (R (R Z4429 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨Z1520,(R (R Z5345 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2611,Z5863,Z2611,Z2611⟩,⟨Z3375,Z7070,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7339 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z4767 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),Z5530,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2757 53),Z6449,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3858,Z7567,(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z4876 u78 78) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R Z5631 u32 32) u96 96) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2933 121),Z6733,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4250,(R (R Z7775 u64 64) u128 128),Z493⟩,⟨Z1404,(R Z5211 u91 91),Z1404,Z1404⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5737,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3100 u128 128),Z6907,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4465 u32 32) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5408,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2666,(R Z6014 u46 46),Z2666,Z2666⟩,⟨Z3428,Z7108,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,Z7399,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z4812 u78 78) u91 91),Z1088,Z1088⟩,⟨Z1955,(R Z5562 u109 109),Z1955,Z1955⟩,⟨(R u53 Z2809 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,Z3881,(R (R Z7604 u64 64) u128 128),Z330⟩,⟨(R Z1282 u91 91),(R (R Z5058 u86 86) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R (R Z5647 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u57 Z2949 57),(R Z6773 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4309,(R (R Z7817 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1448,(R (R Z5241 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u47 (R Z2426 u15 15) 47),(R Z5779 u106 106),(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6976 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4552,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1738,Z1738⟩,⟨Z2694,Z6125,Z2694,Z2694⟩,⟨Z3496,Z7147,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R (R Z7452 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1151,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1151,Z1151⟩,⟨(R u47 Z1986 47),(R (R Z5599 u32 32) u96 96),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2847 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7666 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1322,(R (R (R Z5115 u32 32) u86 86) u96 96),Z1322,Z1322⟩,⟨(R Z2240 u111 111),Z5687,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3001 57),(R Z6814 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z609,(R Z4354 u91 91),Z609,Z609⟩,⟨Z1484,Z5281,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5822 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7023 u46 46) u104 104),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z917,Z4611,Z917,Z917⟩,⟨Z1797,(R (R Z5469 u91 91) u106 106),Z1797,Z1797⟩,⟨Z2716,Z6250,Z2716,Z2716⟩,⟨Z3547,(R (R Z7201 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R (R Z7279 u46 46) u104 104),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4702,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3826,(R (R Z7511 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1181,(R (R Z4859 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2051,(R (R Z5619 u32 32) u96 96),Z2051,Z2051⟩,⟨(R u57 Z2918 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z452,(R Z4188 u86 86),(R Z7728 u46 46),Z452⟩,⟨Z1352,(R Z5147 u86 86),Z1352,Z1352⟩,⟨(R Z2289 u106 106),Z5723,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z6862 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4433 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5349 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2635,Z5869,Z2635,Z2635⟩,⟨Z3384,(R Z7078 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R (R Z7352 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),Z5535,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3862,(R (R Z7577 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R Z1233 u96 96),(R Z4883 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2151,(R (R Z5635 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6738,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4266,(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1418,(R Z5220 u91 91),Z1418,Z1418⟩,⟨(R (R Z2400 u78 78) u106 106),Z5751,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4474 u106 106),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u65 Z1692 65),Z5414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6030,Z2671,Z2671⟩,⟨Z3445,(R (R Z7117 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3726,Z7412,(R u4 Z146 4)⟩,⟨Z1098,(R Z4817 u78 78),Z1098,Z1098⟩,⟨Z1968,(R (R Z5587 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z6538,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R (R Z7626 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1299,(R (R (R Z5075 u32 32) u86 86) u96 96),Z1299,Z1299⟩,⟨Z2213,(R (R Z5651 u32 32) u96 96),Z2213,Z2213⟩,⟨(R u57 Z2953 57),Z6782,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7826 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1459,(R (R Z5245 u32 32) u96 96),Z1459,Z1459⟩,⟨(R u47 Z2463 47),(R Z5786 u106 106),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3204,(R Z6988 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z885,(R Z4570 u106 106),Z885,Z885⟩,⟨Z1761,(R Z5445 u91 91),Z1761,Z1761⟩,⟨Z2700,Z6162,Z2700,Z2700⟩,⟨Z3527,(R (R Z7159 u46 46) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,Z7461,(R u68 Z168 68)⟩,⟨Z1157,(R (R Z4839 u78 78) u106 106),Z1157,Z1157⟩,⟨Z2016,(R (R Z5603 u32 32) u96 96),Z2016,Z2016⟩,⟨Z2865,(R (R Z6626 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z389 1),(R Z4016 u78 78),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z389 1)⟩,⟨Z1329,(R (R (R (R Z5119 u32 32) u86 86) u96 96) u109 109),Z1329,Z1329⟩,⟨Z2245,Z5698,Z2245,Z2245⟩,⟨(R u57 Z3011 57),Z6822,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4370 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1498,Z5305,Z1498,Z1498⟩,⟨Z2576,(R Z5834 u109 109),Z2576,Z2576⟩,⟨Z3333,(R (R Z7036 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z940,(R Z4626 u109 109),Z940,Z940⟩,⟨Z1805,(R Z5478 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R Z6280 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3568,(R Z7223 u46 46),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7238,(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R Z4646 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1816,(R Z5494 u91 91),Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6322,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3786,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u68 Z173 68)⟩,⟨Z1163,(R Z4844 u78 78),Z1163,Z1163⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2883 u64 64),(R (R Z6652 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4038 u78 78),Z7688,(R u65 Z415 65)⟩,⟨Z1335,(R (R (R Z5124 u32 32) u86 86) u96 96),Z1335,Z1335⟩,⟨Z2259,Z5706,Z2259,Z2259⟩,⟨(R u121 Z3026 121),(R Z6833 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z655,(R Z4390 u109 109),Z655,Z655⟩,⟨Z1507,(R Z5318 u91 91),Z1507,Z1507⟩,⟨Z2601,Z5844,Z2601,Z2601⟩,⟨Z3352,Z7053,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,Z7295,(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z6418,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z248,Z3833,(R (R Z7530 u64 64) u128 128),Z248⟩,⟨Z1195,(R (R Z4867 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2056,(R (R Z5624 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u57 Z2926 57),Z6716,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z464,Z4206,(R (R Z7747 u64 64) u128 128),Z464⟩,⟨Z1365,(R (R Z5166 u86 86) u109 109),Z1365,Z1365⟩,⟨(R Z2294 u106 106),(R Z5729 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3087,(R (R Z6877 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4446 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1566,(R Z5379 u106 106),Z1566,Z1566⟩,⟨Z2649,Z5970,Z2649,Z2649⟩,⟨Z3415,(R Z7089 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,Z7372,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4802 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z5544 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z6494,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3874,Z7586,(R u79 Z315 79)⟩,⟨(R u57 Z1248 57),(R Z4892 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2162 u46 46),(R (R Z5640 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2942 121),Z6752,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4282 u109 109),(R (R Z7802 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5234,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2407 47),(R Z5760 u106 106),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6958 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4506,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1712,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1712,Z1712⟩,⟨Z2679,(R Z6077 u104 104),Z2679,Z2679⟩,⟨Z3471,(R (R Z7127 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3735,Z7427,(R u4 Z157 4)⟩,⟨Z1130,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1130,Z1130⟩,⟨(R Z1973 u104 104),(R (R Z5592 u32 32) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2834 117),Z6562,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3986 u78 78),(R Z7648 u46 46),(R u4 Z351 4)⟩,⟨Z1311,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1311,Z1311⟩,⟨Z2225,Z5662,Z2225,Z2225⟩,⟨(R u121 Z2974 121),Z6794,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4330 u91 91) u106 106),(R (R Z7838 u46 46) u104 104),(R u68 Z583 68)⟩,⟨Z1473,Z5263,Z1473,Z1473⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z5799,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3209,(R (R Z7008 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z899,(R Z4590 u109 109),Z899,Z899⟩,⟨Z1782,(R (R Z5454 u91 91) u106 106),Z1782,Z1782⟩,⟨Z2706,Z6194,Z2706,Z2706⟩,⟨Z3534,(R Z7168 u46 46),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7248,(R u1 Z12 1)⟩,⟨(R Z969 u91 91),Z4676,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5503 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3795,Z7490,(R u1 Z180 1)⟩,⟨Z1173,(R Z4850 u78 78),Z1173,Z1173⟩,⟨Z2033,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2033,Z2033⟩,⟨(R Z2907 u128 128),(R (R (R Z6670 u64 64) u104 104) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4134 u86 86),(R Z7693 u46 46),(R u65 Z424 65)⟩,⟨Z1339,(R Z5132 u86 86),Z1339,Z1339⟩,⟨Z2273,(R Z5712 u106 106),Z2273,Z2273⟩,⟨(R u121 Z3037 121),(R (R Z6847 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z663,(R (R Z4422 u32 32) u96 96),Z663,Z663⟩,⟨Z1517,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1517,Z1517⟩,⟨Z2608,Z5859,Z2608,Z2608⟩,⟨Z3359,(R Z7062 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z7306 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z4756 u78 78) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5520 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z6442,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z254,Z3840,(R (R Z7560 u64 64) u128 128),Z254⟩,⟨(R Z1207 u32 32),(R Z4873 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),(R Z6727 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4234,(R (R Z7762 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1397,(R (R Z5195 u32 32) u96 96),Z1397,Z1397⟩,⟨(R Z2320 u46 46),Z5733,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3094,(R Z6897 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4459 u32 32) u96 96),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1594,Z5404,Z1594,Z1594⟩,⟨Z2661,Z5990,Z2661,Z2661⟩,⟨Z3424,(R Z7103 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3708,(R Z7388 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,(R (R Z4807 u78 78) u91 91),Z1077,Z1077⟩,⟨(R Z1948 u46 46),Z5555,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,(R Z6519 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z322 79),Z3878,(R (R Z7596 u64 64) u128 128),(R u79 Z322 79)⟩,⟨(R u121 Z1271 121),(R Z4898 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R (R Z5644 u32 32) u96 96),Z2193,Z2193⟩,⟨Z2946,Z6767,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),Z4298,Z7810,(R u4 Z554 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5238 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2415 47),(R Z5771 u106 106),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3158,(R Z6967 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z843 65),Z4532,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2684,Z6106,Z2684,Z2684⟩,⟨Z3491,Z7138,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,Z7434,(R u68 Z161 68)⟩,⟨Z1137,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1137,Z1137⟩,⟨Z1977,(R (R Z5596 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7662,(R u68 Z365 68)⟩,⟨Z1317,(R (R Z5105 u86 86) u106 106),Z1317,Z1317⟩,⟨(R Z2237 u111 111),Z5676,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2981 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4340 u91 91) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1478,(R Z5274 u106 106),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5814,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z914,Z4604,Z914,Z914⟩,⟨Z1790,(R Z5462 u91 91),Z1790,Z1790⟩,⟨Z2713,(R (R Z6232 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3540,(R (R Z7187 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R Z7268 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),(R Z5508 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6362,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3808,Z7501,(R u65 Z206 65)⟩,⟨Z1178,(R Z4855 u78 78),Z1178,Z1178⟩,⟨Z2042,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2042,Z2042⟩,⟨(R (R Z2911 u104 104) u128 128),Z6682,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4166 u86 86),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z431 65)⟩,⟨Z1346,(R Z5141 u86 86),Z1346,Z1346⟩,⟨Z2278,Z5718,Z2278,Z2278⟩,⟨Z3062,(R (R Z6855 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1533,(R (R Z5346 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2613,Z5865,Z2613,Z2613⟩,⟨Z3376,Z7071,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R (R Z7342 u64 64) u128 128),Z35⟩,⟨(R u68 Z1015 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z5531,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),Z6450,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3859,Z7571,(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z4877 u78 78) u109 109),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2138,(R (R Z5632 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u121 Z2934 121),Z6734,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4254 u91 91),(R (R (R Z7786 u64 64) u104 104) u128 128),(R Z514 u15 15)⟩,⟨Z1409,(R (R Z5214 u91 91) u109 109),Z1409,Z1409⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5744,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R Z6913 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4466 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1659,Z5409,Z1659,Z1659⟩,⟨Z2667,(R Z6016 u46 46),Z2667,Z2667⟩,⟨Z3430,Z7111,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,Z7400,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨Z1957,Z5575,Z1957,Z1957⟩,⟨(R u53 Z2810 53),(R (R Z6531 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z3882,Z7610,Z334⟩,⟨Z1288,(R Z5059 u86 86),Z1288,Z1288⟩,⟨(R u47 Z2202 47),(R (R Z5648 u32 32) u96 96),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z2950 57),(R Z6775 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4310,(R (R Z7819 u46 46) u104 104),(R u4 Z561 4)⟩,⟨Z1450,(R (R Z5242 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2454,(R Z5780 u106 106),Z2454,Z2454⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6978 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z859,(R Z4554 u106 106),Z859,Z859⟩,⟨Z1744,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1744,Z1744⟩,⟨Z2697,Z6126,Z2697,Z2697⟩,⟨Z3501,Z7150,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3757,Z7454,(R u68 Z165 68)⟩,⟨Z1153,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1153,Z1153⟩,⟨Z1990,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1990,Z1990⟩,⟨(R u117 Z2848 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4002 u78 78),Z7671,(R u68 Z377 68)⟩,⟨Z1325,(R (R (R Z5116 u32 32) u86 86) u96 96),Z1325,Z1325⟩,⟨(R Z2241 u111 111),Z5693,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3002 57),Z6819,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4358 u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1495,Z5283,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5823 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3263 u111 111),(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z924,Z4612,Z924,Z924⟩,⟨Z1799,(R (R Z5470 u91 91) u106 106),Z1799,Z1799⟩,⟨Z2717,Z6254,Z2717,Z2717⟩,⟨Z3548,(R (R Z7214 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R (R Z7282 u64 64) u104 104) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4708,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z6402,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3827,(R Z7518 u46 46),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z4861 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2052,(R (R Z5620 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z453,Z4190,(R (R (R Z7729 u46 46) u64 64) u128 128),Z453⟩,⟨Z1353,(R (R Z5153 u86 86) u106 106),Z1353,Z1353⟩,⟨(R Z2290 u106 106),Z5724,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z6868 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4434 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5350 u32 32) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2639,(R (R Z5950 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3385,(R (R Z7081 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,(R Z7358 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4787 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z5536,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z304,Z3863,Z7578,Z304⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z4885 u78 78),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2152,(R (R Z5636 u32 32) u96 96),Z2152,Z2152⟩,⟨(R u121 Z2938 121),Z6740,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4270,(R (R Z7796 u64 64) u128 128),(R Z519 u15 15)⟩,⟨(R Z1419 u32 32),(R (R Z5222 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2402 47),Z5752,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3105,Z6934,Z3105,Z3105⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4478,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,Z6034,Z2673,Z2673⟩,⟨Z3446,Z7118,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3727,Z7416,(R u4 Z147 4)⟩,⟨Z1100,(R Z4820 u78 78),Z1100,Z1100⟩,⟨Z1969,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z6542,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3915 u91 91),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1300,(R (R Z5088 u86 86) u91 91),Z1300,Z1300⟩,⟨Z2217,(R (R Z5652 u32 32) u96 96),Z2217,Z2217⟩,⟨(R u57 Z2954 57),Z6783,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1469,(R (R Z5246 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2472,(R Z5789 u109 109),Z2472,Z2472⟩,⟨(R Z3205 u128 128),(R (R Z6991 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z888,(R Z4574 u106 106),Z888,Z888⟩,⟨(R Z1762 u106 106),(R (R Z5446 u91 91) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2701,(R (R Z6166 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3528,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3778,(R Z7462 u104 104),(R u68 Z169 68)⟩,⟨Z1158,(R Z4840 u78 78),Z1158,Z1158⟩,⟨Z2022,(R (R Z5604 u32 32) u96 96),Z2022,Z2022⟩,⟨Z2869,(R (R Z6628 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4023 u78 78),(R (R Z7681 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1330,(R (R (R Z5120 u32 32) u86 86) u96 96),Z1330,Z1330⟩,⟨Z2248,Z5699,Z2248,Z2248⟩,⟨(R u57 Z3012 57),(R Z6823 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4374,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1499,Z5310,Z1499,Z1499⟩,⟨Z2581,(R Z5837 u109 109),Z2581,Z2581⟩,⟨Z3335,Z7038,Z3335,Z3335⟩⟩,⟨⟨Z941,(R Z4630 u109 109),Z941,Z941⟩,⟨Z1808,(R (R Z5483 u91 91) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2724 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3569,(R (R Z7226 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,(R Z7242 u104 104),(R u1 Z8 1)⟩,⟨Z966,Z4651,Z966,Z966⟩,⟨Z1817,(R Z5497 u91 91),Z1817,Z1817⟩,⟨(R u53 Z2731 53),(R Z6334 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3787,(R (R Z7482 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1164,(R Z4845 u78 78),Z1164,Z1164⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2892,(R Z6654 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z418 65),(R Z4046 u78 78),Z7689,(R u65 Z418 65)⟩,⟨Z1336,(R (R (R Z5125 u32 32) u86 86) u96 96),Z1336,Z1336⟩,⟨Z2264,(R Z5708 u106 106),Z2264,Z2264⟩,⟨(R u121 Z3027 121),(R Z6835 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z657,Z4398,Z657,Z657⟩,⟨Z1508,(R (R Z5327 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2602,Z5847,Z2602,Z2602⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7297,(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6422,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z249,Z3835,(R (R Z7538 u64 64) u128 128),Z249⟩,⟨Z1198,(R (R Z4868 u78 78) u109 109),Z1198,Z1198⟩,⟨Z2083,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z6719,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z466,(R Z4214 u106 106),(R (R Z7753 u64 64) u128 128),Z466⟩,⟨Z1367,(R (R Z5168 u86 86) u109 109),Z1367,Z1367⟩,⟨(R u47 Z2308 47),(R Z5730 u109 109),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3088,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4450 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1568,Z5388,Z1568,Z1568⟩,⟨Z2658,Z5978,Z2658,Z2658⟩,⟨Z3417,(R Z7091 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,(R (R Z7382 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1940,(R Z5547 u106 106),Z1940,Z1940⟩,⟨(R u117 Z2784 117),Z6498,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3875,(R (R Z7587 u64 64) u128 128),(R u79 Z316 79)⟩,⟨(R u57 Z1254 57),(R Z4893 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R (R Z5641 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R Z6760 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4290,(R Z7803 u104 104),Z546⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5235 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u47 Z2409 47),(R (R Z5764 u106 106) u109 109),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6959,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4510,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1724,Z1724⟩,⟨Z2680,Z6082,Z2680,Z2680⟩,⟨Z3472,Z7128,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3737,(R Z7428 u104 104),(R u4 Z158 4)⟩,⟨Z1132,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1132,Z1132⟩,⟨(R Z1974 u104 104),(R (R Z5593 u32 32) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2835 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3988 u78 78),(R (R Z7651 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1313,(R (R Z5097 u86 86) u91 91),Z1313,Z1313⟩,⟨Z2230,(R Z5665 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2976 121),Z6795,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4333 u91 91),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u68 Z586 68)⟩,⟨Z1474,Z5265,Z1474,Z1474⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z5801,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩,⟨⟨Z905,Z4596,Z905,Z905⟩,⟨Z1787,(R Z5455 u91 91),Z1787,Z1787⟩,⟨Z2707,Z6206,Z2707,Z2707⟩,⟨Z3536,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,(R Z7253 u46 46),(R u1 Z13 1)⟩,⟨Z970,Z4682,Z970,Z970⟩,⟨(R u4 Z1827 4),(R Z5505 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3801,Z7492,(R u1 Z186 1)⟩,⟨Z1174,(R (R Z4851 u78 78) u109 109),Z1174,Z1174⟩,⟨Z2036,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2036,Z2036⟩,⟨(R Z2908 u104 104),(R (R (R Z6671 u64 64) u104 104) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4138 u32 32) u86 86) u96 96),(R (R Z7696 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1340,(R Z5135 u86 86),Z1340,Z1340⟩,⟨Z2274,(R Z5714 u106 106),Z2274,Z2274⟩,⟨(R u121 Z3039 121),Z6849,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z664,(R (R Z4426 u32 32) u96 96),Z664,Z664⟩,⟨Z1518,(R (R Z5343 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2609,Z5861,Z2609,Z2609⟩,⟨Z3372,(R Z7064 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z7319 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5526,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3841,(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1215,(R Z4874 u78 78),Z1215,Z1215⟩,⟨(R u121 Z2123 121),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4238,(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1398,(R Z5208 u91 91),Z1398,Z1398⟩,⟨Z2388,Z5735,Z2388,Z2388⟩,⟨Z3098,(R (R Z6900 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4462 u32 32) u96 96),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u79 Z1595 79),Z5405,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2663,Z6002,Z2663,Z2663⟩,⟨Z3425,(R (R Z7106 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R (R Z4809 u78 78) u91 91),Z1082,Z1082⟩,⟨(R Z1949 u46 46),Z5557,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),Z6526,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z323,Z3879,Z7597,Z323⟩,⟨(R u121 Z1279 121),(R Z4900 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2194 47),(R (R Z5645 u32 32) u96 96),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2947 57),Z6768,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4302,(R (R Z7811 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1446 u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2418 47),(R Z5773 u106 106),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4542,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2690,Z6110,Z2690,Z2690⟩,⟨Z3493,(R Z7139 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3750,(R (R Z7443 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1141,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1141,Z1141⟩,⟨(R u47 Z1982 47),(R (R Z5597 u32 32) u96 96),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2845 117),Z6594,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7663 u46 46),(R u68 Z366 68)⟩,⟨Z1319,(R (R Z5107 u86 86) u109 109),Z1319,Z1319⟩,⟨(R Z2238 u111 111),Z5678,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2999,Z6806,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R Z4346 u91 91),(R (R Z7848 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1479,(R Z5277 u109 109),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5816,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3259 u128 128),(R Z7018 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z915 u86 86),Z4606,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1793,(R Z5463 u91 91),Z1793,Z1793⟩,⟨Z2714,Z6234,Z2714,Z2714⟩,⟨Z3545,Z7190,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R (R Z7271 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R Z6378 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3809,Z7503,(R u65 Z207 65)⟩,⟨Z1179,(R Z4857 u78 78),Z1179,Z1179⟩,⟨Z2044,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2044,Z2044⟩,⟨(R u57 Z2914 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z436,(R Z4178 u86 86),(R Z7723 u46 46),Z436⟩,⟨Z1347,(R Z5142 u86 86),Z1347,Z1347⟩,⟨Z2285,Z5719,Z2285,Z2285⟩,⟨Z3072,(R Z6857 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5347 u32 32) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2623,Z5866,Z2623,Z2623⟩,⟨Z3380,Z7072,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,Z7343,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4773 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),Z5533,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),Z6454,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z3860,(R Z7574 u46 46),Z281⟩,⟨(R Z1231 u86 86),(R (R Z4879 u78 78) u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2140,(R (R Z5633 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 Z2935 121),Z6736,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4262 u32 32) u96 96),(R Z7787 u46 46),(R Z515 u15 15)⟩,⟨Z1410,(R Z5218 u91 91),Z1410,Z1410⟩,⟨(R (R Z2398 u78 78) u109 109),Z5746,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3102,(R (R Z6916 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4467 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u1 Z1663 1),Z5411,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R (R Z6026 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3441,(R Z7112 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,(R Z7405 u104 104),(R u4 Z144 4)⟩,⟨Z1093,(R Z4815 u78 78),Z1093,Z1093⟩,⟨Z1959,Z5583,Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,(R (R Z7617 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1289,(R (R (R Z5060 u32 32) u86 86) u96 96),Z1289,Z1289⟩,⟨(R u47 Z2207 47),(R (R Z5649 u32 32) u96 96),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2951 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4314 u91 91),(R Z7821 u104 104),(R u4 Z563 4)⟩,⟨Z1453,(R (R Z5243 u32 32) u96 96),Z1453,Z1453⟩,⟨(R u47 Z2459 47),(R Z5783 u106 106),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3183 u46 46),(R (R Z6981 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z864,(R Z4566 u106 106),Z864,Z864⟩,⟨Z1750,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1750,Z1750⟩,⟨Z2698,Z6130,Z2698,Z2698⟩,⟨Z3503,(R (R Z7151 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R Z7455 u104 104),(R u68 Z166 68)⟩,⟨Z1154,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1154,Z1154⟩,⟨(R u47 Z1995 47),(R (R Z5601 u32 32) u96 96),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2857,Z6602,Z2857,Z2857⟩⟩,⟨⟨(R Z384 u104 104),(R Z4008 u78 78),(R (R Z7672 u64 64) u128 128),(R Z384 u104 104)⟩,⟨Z1326,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),Z1326,Z1326⟩,⟨Z2242,Z5694,Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6820,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4366 u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1496,(R Z5288 u109 109),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5824 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,(R (R Z7030 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z935,Z4616,Z935,Z935⟩,⟨Z1802,(R (R Z5473 u91 91) u109 109),Z1802,Z1802⟩,⟨Z2718,Z6258,Z2718,Z2718⟩,⟨Z3563,Z7217,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7286 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4714,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6410,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3828,(R (R Z7521 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1186,(R (R Z4863 u78 78) u106 106),Z1186,Z1186⟩,⟨Z2053,(R (R Z5621 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u57 Z2921 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z459,Z4198,(R (R Z7732 u64 64) u128 128),Z459⟩,⟨Z1358,(R (R Z5156 u86 86) u106 106),Z1358,Z1358⟩,⟨(R Z2291 u106 106),(R Z5725 u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3076,(R (R Z6870 u46 46) u104 104),Z3076,Z3076⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4435 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5351 u32 32) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2645,Z5958,Z2645,Z2645⟩,⟨Z3386,Z7083,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4794 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),Z5539,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3866,Z7580,(R Z306 u15 15)⟩,⟨Z1235,(R Z4889 u78 78),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R (R Z5637 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2939 121),(R Z6742 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z523,(R Z4274 u106 106),(R Z7797 u104 104),Z523⟩,⟨(R Z1420 u32 32),Z5224,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2403 47),(R (R Z5753 u106 106) u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6940 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4490,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),(R Z5420 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z6038,Z2675,Z2675⟩,⟨Z3451,Z7120,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,(R (R Z7422 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1101,(R Z4822 u78 78),Z1101,Z1101⟩,⟨Z1970,(R (R Z5589 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u53 Z2821 53),(R Z6546 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3963,(R Z7639 u46 46),(R u4 Z345 4)⟩,⟨Z1302,(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),Z1302,Z1302⟩,⟨Z2219,Z5654,Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R Z6787 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4322 u91 91),(R (R Z7832 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1470,Z5256,Z1470,Z1470⟩,⟨Z2493,(R Z5792 u109 109),Z2493,Z2493⟩,⟨(R Z3206 u128 128),(R Z6997 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z889,(R Z4578 u106 106),Z889,Z889⟩,⟨(R Z1763 u106 106),(R Z5450 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2703,(R (R Z6168 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3530,(R Z7163 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3780,(R (R Z7467 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1160,(R (R Z4841 u78 78) u109 109),Z1160,Z1160⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5605 u32 32) u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2878,(R Z6630 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),(R Z4030 u78 78),(R Z7683 u46 46),(R u1 Z395 1)⟩,⟨Z1331,(R (R (R Z5121 u32 32) u86 86) u96 96),Z1331,Z1331⟩,⟨Z2254,Z5700,Z2254,Z2254⟩,⟨(R u57 Z3013 57),(R Z6825 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4378,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1500,Z5311,Z1500,Z1500⟩,⟨Z2582,Z5838,Z2582,Z2582⟩,⟨Z3337,Z7042,Z3337,Z3337⟩⟩,⟨⟨Z944,(R Z4634 u109 109),Z944,Z944⟩,⟨Z1813,(R (R Z5484 u91 91) u109 109),Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3572,Z7227,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,Z7246,(R u1 Z9 1)⟩,⟨(R Z967 u91 91),Z4663,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,(R Z5498 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6342,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,Z3789,(R (R (R Z7485 u46 46) u64 64) u128 128),Z175⟩,⟨Z1166,(R Z4846 u78 78),Z1166,Z1166⟩,⟨(R Z2029 u111 111),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2898,(R Z6666 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z421 65),(R Z4048 u78 78),(R Z7691 u104 104),(R u65 Z421 65)⟩,⟨Z1337,(R (R (R Z5126 u32 32) u86 86) u96 96),Z1337,Z1337⟩,⟨Z2267,(R (R Z5709 u106 106) u109 109),Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R (R Z6838 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z658,Z4406,Z658,Z658⟩,⟨Z1509,(R (R Z5340 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2606,Z5852,Z2606,Z2606⟩,⟨Z3355,Z7057,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7301 u104 104),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R (R Z4754 u78 78) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R (R Z5518 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R Z6425 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z250,Z3837,(R (R Z7551 u64 64) u128 128),Z250⟩,⟨(R Z1203 u32 32),(R Z4871 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),Z6721,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4218,(R (R Z7755 u46 46) u104 104),(R Z487 u78 78)⟩,⟨Z1394,(R (R Z5171 u86 86) u109 109),Z1394,Z1394⟩,⟨(R u47 Z2310 47),(R Z5731 u109 109),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3092,(R (R Z6883 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4454 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1571,(R Z5395 u109 109),Z1571,Z1571⟩,⟨Z2659,Z5981,Z2659,Z2659⟩,⟨Z3420,(R (R Z7094 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R (R Z7384 u46 46) u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4804 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),(R Z5548 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2785 117),Z6501,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z317,Z3876,Z7588,Z317⟩,⟨(R u121 Z1268 121),(R Z4894 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2190 47),(R (R Z5642 u32 32) u96 96),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2944 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4291,(R Z7806 u104 104),(R u4 Z548 4)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5236 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u47 Z2412 47),(R (R Z5767 u106 106) u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6964,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4514 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2681,(R (R Z6098 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3475,(R Z7133 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3738,(R Z7430 u46 46),(R u68 Z159 68)⟩,⟨Z1134,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1134,Z1134⟩,⟨Z1975,(R (R Z5594 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2836 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3990 u78 78) u91 91),(R Z7656 u46 46),(R u4 Z353 4)⟩,⟨Z1315,(R (R Z5101 u86 86) u91 91),Z1315,Z1315⟩,⟨Z2235,(R Z5669 u106 106),Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z6798,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4334 u91 91),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u68 Z587 68)⟩,⟨Z1475,Z5266,Z1475,Z1475⟩,⟨(R (R Z2506 u104 104) u128 128),Z5805,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨(R u47 Z3231 47),(R Z7010 u104 104),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R Z911 u86 86),Z4599,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1788,(R (R Z5456 u91 91) u109 109),Z1788,Z1788⟩,⟨Z2709,Z6214,Z2709,Z2709⟩,⟨Z3538,(R (R Z7172 u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R (R Z7256 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4683,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R Z5506 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6350,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3803,(R Z7497 u46 46),(R u1 Z188 1)⟩,⟨Z1176,(R Z4852 u78 78),Z1176,Z1176⟩,⟨Z2038,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2038,Z2038⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z6672 u64 64) u104 104) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4140 u32 32) u86 86) u96 96),(R (R Z7704 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1342,(R Z5136 u86 86),Z1342,Z1342⟩,⟨Z2275,(R Z5716 u106 106),Z2275,Z2275⟩,⟨(R Z3050 u91 91),(R Z6850 u104 104),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z666,(R (R Z4428 u32 32) u96 96),Z666,Z666⟩,⟨Z1519,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1519,Z1519⟩,⟨Z2610,Z5862,Z2610,Z2610⟩,⟨Z3373,(R (R Z7067 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z7328 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z4765 u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z5528,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3854,(R (R Z7566 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1218,(R Z4875 u78 78),Z1218,Z1218⟩,⟨(R u121 Z2125 121),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6732,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4242,(R (R Z7768 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1403,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1403,Z1403⟩,⟨(R (R Z2395 u106 106) u109 109),Z5736,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3099 u128 128),Z6904,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4464 u32 32) u96 96),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u79 Z1599 79),Z5407,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2665,(R Z6006 u104 104),Z2665,Z2665⟩,⟨Z3427,Z7107,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3712,(R (R Z7397 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R (R Z4810 u78 78) u91 91),Z1087,Z1087⟩,⟨(R Z1950 u46 46),(R Z5560 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2808 53),(R (R Z6529 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3880,(R Z7601 u46 46),(R u79 Z327 79)⟩,⟨(R u121 Z1280 121),(R Z4903 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2196 47),(R (R Z5646 u32 32) u96 96),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2948 57),Z6769,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4303,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1447,(R (R Z5240 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u47 (R Z2425 u15 15) 47),(R Z5776 u106 106),(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨(R Z3180 u64 64),Z6972,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4550,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1736,Z1736⟩,⟨Z2693,Z6114,Z2693,Z2693⟩,⟨Z3495,(R (R Z7144 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3754,(R Z7449 u46 46),(R u68 Z163 68)⟩,⟨Z1146,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1146,Z1146⟩,⟨Z1984,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R (R Z6597 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7665,(R u68 Z371 68)⟩,⟨Z1320,(R Z5114 u86 86),Z1320,Z1320⟩,⟨Z2239,(R Z5683 u109 109),Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z6812 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,(R Z4350 u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),Z599⟩,⟨Z1481,Z5280,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5821 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z916 u86 86),Z4610,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1796,(R (R Z5466 u91 91) u106 106),Z1796,Z1796⟩,⟨Z2715,Z6242,Z2715,Z2715⟩,⟨Z3546,Z7191,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7274 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4694,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6394,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3823,(R Z7508 u46 46),(R u65 Z208 65)⟩,⟨Z1180,(R Z4858 u78 78),Z1180,Z1180⟩,⟨Z2047,(R (R Z5618 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u57 Z2916 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z440,(R Z4186 u86 86),(R (R Z7726 u64 64) u128 128),Z440⟩,⟨Z1349,(R Z5146 u86 86),Z1349,Z1349⟩,⟨Z2287,Z5721,Z2287,Z2287⟩,⟨(R Z3073 u64 64),Z6861,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2634,Z5867,Z2634,Z2634⟩,⟨Z3382,(R Z7076 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3674,(R Z7349 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4775 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z5534 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6458,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3861,Z7576,(R Z302 u15 15)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4882 u78 78) u109 109),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2145,(R (R Z5634 u32 32) u96 96),Z2145,Z2145⟩,⟨(R u121 Z2936 121),Z6737,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R (R Z4263 u32 32) u96 96),(R (R Z7790 u64 64) u128 128),Z517⟩,⟨(R Z1415 u32 32),(R Z5219 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5750,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3103 u128 128),(R Z6928 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4468 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),Z5412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R (R Z6028 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3443,(R Z7114 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3725,(R (R Z7410 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1097,(R (R Z4816 u78 78) u106 106),Z1097,Z1097⟩,⟨Z1967,Z5585,Z1967,Z1967⟩,⟨(R u53 Z2818 53),Z6534,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u4 Z339 4)⟩,⟨Z1294,(R Z5072 u86 86),Z1294,Z1294⟩,⟨(R u47 Z2208 47),(R (R Z5650 u32 32) u96 96),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u57 Z2952 57),Z6781,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4317 u32 32) u91 91) u96 96),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z564 4)⟩,⟨Z1455,(R (R Z5244 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u47 Z2461 47),(R Z5785 u106 106),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3203,Z6982,Z3203,Z3203⟩⟩,⟨⟨Z882,(R Z4567 u106 106),Z882,Z882⟩,⟨(R Z1760 u106 106),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2699,(R Z6154 u46 46),Z2699,Z2699⟩,⟨Z3505,(R (R Z7157 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3775,(R (R Z7460 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1155,(R Z4838 u78 78),Z1155,Z1155⟩,⟨Z2000,(R (R Z5602 u32 32) u96 96),Z2000,Z2000⟩,⟨Z2859,Z6623,Z2859,Z2859⟩⟩,⟨⟨Z387,(R Z4014 u78 78),(R (R Z7674 u46 46) u104 104),Z387⟩,⟨Z1328,(R (R (R Z5118 u32 32) u86 86) u96 96),Z1328,Z1328⟩,⟨Z2243,Z5695,Z2243,Z2243⟩,⟨(R u57 Z3010 57),Z6821,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4368 u91 91),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1497,(R Z5291 u109 109),Z1497,Z1497⟩,⟨Z2560,(R Z5826 u109 109),Z2560,Z2560⟩,⟨Z3331,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z938,Z4620,Z938,Z938⟩,⟨Z1803,(R Z5477 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z6278 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6414,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,Z3829,Z7522,Z225⟩,⟨Z1189,(R (R Z4864 u78 78) u106 106),Z1189,Z1189⟩,⟨Z2054,(R (R Z5622 u32 32) u96 96),Z2054,Z2054⟩,⟨(R u57 Z2922 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z461,(R (R Z4202 u32 32) u96 96),(R Z7737 u46 46),Z461⟩,⟨Z1363,(R Z5159 u86 86),Z1363,Z1363⟩,⟨(R Z2292 u106 106),(R Z5726 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3078 u64 64),(R (R (R Z6873 u64 64) u104 104) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨Z2647,Z5962,Z2647,Z2647⟩,⟨Z3390,Z7085,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R Z7366 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u117 Z2780 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z309 79),Z3868,(R Z7582 u104 104),(R u79 Z309 79)⟩,⟨(R u57 Z1239 57),(R Z4890 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u46 46),(R (R Z5638 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2940 121),(R Z6744 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4275 u106 106),(R Z7799 u46 46),(R u79 Z526 79)⟩,⟨Z1435,Z5232,Z1435,Z1435⟩,⟨(R u47 Z2404 47),(R Z5754 u106 106),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4498,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1700 65),(R Z5428 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z6042,Z2677,Z2677⟩,⟨Z3469,(R Z7122 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,Z7423,(R u4 Z153 4)⟩,⟨Z1102,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1102,Z1102⟩,⟨(R Z1971 u104 104),(R (R (R Z5590 u32 32) u96 96) u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2822 53),(R Z6554 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3982 u78 78),Z7641,(R u4 Z346 4)⟩,⟨Z1305,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1305,Z1305⟩,⟨Z2223,Z5657,Z2223,Z2223⟩,⟨(R u57 Z2956 57),(R Z6789 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4326 u91 91),(R Z7835 u104 104),(R u68 Z580 68)⟩,⟨Z1471,(R Z5258 u106 106),Z1471,Z1471⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z5794 u109 109),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨(R Z3207 u128 128),(R (R Z7000 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z890,(R Z4579 u106 106),Z890,Z890⟩,⟨(R Z1764 u106 106),(R Z5451 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2704,Z6170,Z2704,Z2704⟩,⟨Z3531,Z7165,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3782,(R Z7468 u104 104),(R u68 Z171 68)⟩,⟨Z1161,(R Z4842 u78 78),Z1161,Z1161⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5606 u32 32) u96 96),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2880 u64 64),Z6634,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4034 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1332,(R (R (R Z5122 u32 32) u86 86) u96 96),Z1332,Z1332⟩,⟨Z2256,Z5702,Z2256,Z2256⟩,⟨(R u57 Z3014 57),(R (R Z6828 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z653,(R Z4382 u106 106),Z653,Z653⟩,⟨Z1505,Z5312,Z1505,Z1505⟩,⟨Z2585,Z5839,Z2585,Z2585⟩,⟨Z3341,Z7043,Z3341,Z3341⟩⟩,⟨⟨Z950,(R Z4638 u109 109),Z950,Z950⟩,⟨Z1814,(R (R Z5485 u91 91) u109 109),Z1814,Z1814⟩,⟨(R u53 Z2726 53),Z6298,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3575,(R Z7234 u46 46),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36243 ok36243)
