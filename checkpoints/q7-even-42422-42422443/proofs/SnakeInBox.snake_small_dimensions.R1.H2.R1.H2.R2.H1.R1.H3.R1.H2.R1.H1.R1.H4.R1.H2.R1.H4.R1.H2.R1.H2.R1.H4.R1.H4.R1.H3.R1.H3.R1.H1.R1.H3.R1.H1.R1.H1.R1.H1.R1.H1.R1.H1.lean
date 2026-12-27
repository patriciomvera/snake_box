import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17750 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 84671790792716) (lf 155659) (lf 155659)) (lf 11745468587) (lf 1712209) (lf 3449251)) (node (node (lf 2214731791) (lf 82473304375316) (lf 2214731791) (lf 2214731791)) (lf 132503030833297) (lf 1117015867454570696) (lf 3514795)) (node (node (lf 3825475609) (lf 90170288537626) (lf 3825475609) (lf 3825475609)) (lf 103916399648923) (lf 893003) (lf 95669054717996)) (node (node (lf 6509830175) (lf 107764756545596) (lf 6509830175) (lf 6509830175)) (lf 127008023044291) (lf 1085498367650955440) (lf 123159127523406))) (node (node (node (lf 1646737) (lf 7969840193544191967244) (lf 1646737) (lf 1646737)) (lf 103915728511147) (lf 123709085573265) (lf 3293463)) (node (node (lf 11879587985) (lf 91269397528596) (lf 11879587985) (lf 11879587985)) (lf 12550824083) (lf 15101272225) (lf 3482023)) (node (node (lf 3959644171) (lf 6936768493214165762080) (lf 3959644171) (lf 3959644171)) (lf 139100906021045) (lf 7315693645) (lf 102266258800686)) (node (node (lf 1351717) (lf 118760409858116) (lf 1351717) (lf 1351717)) (lf 13490512069) (lf 1024117) (lf 138553498501216))) (node (node (node (lf 13624369291) (lf 7010438366023221690382) (lf 13624369291) (lf 13624369291)) (lf 34637904994343) (lf 1531287650886631492) (lf 3277113)) (node (node (lf 14161240211) (lf 114359142055956) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424645268) (lf 131407277777063) (lf 3473789)) (node (node (lf 4093911053) (lf 1310752) (lf 4093911053) (lf 4093911053)) (lf 140200551866543) (lf 8523751535) (lf 102266661453876)) (node (lf 11745435815) (lf 1679437) (lf 2039929) (lf 139651667968076))) (node (node (node (lf 87420906365067) (lf 96766553096206) (lf 87420906365067) (lf 87420906365067)) (lf 8781505959783715651726) (lf 118211594469526) (lf 3457357)) (node (node (lf 10671562903) (lf 101165136543766) (lf 10671562903) (lf 10671562903)) (lf 1405189058262794264) (lf 132506789404841) (lf 113260301500446)) (node (node (lf 88521357615247) (lf 8560118009296671146032) (lf 88521357615247) (lf 88521357615247)) (lf 125907840311491) (lf 17114718383) (lf 139650057355316)) (node (lf 3825606697) (lf 8707800064226900869260) (lf 208915598835772) (lf 6493893502061884063756)))) (node (node (node (node (lf 548883) (lf 87970325725196) (lf 548883) (lf 548883)) (lf 11745452195) (lf 62128917192783) (lf 3211529)) (node (node (lf 3288473613) (lf 84672327663636) (lf 3288473613) (lf 3288473613)) (lf 1080961229026295952) (lf 9150593986187843141784) (lf 3457381)) (node (node (lf 10805780631) (lf 103364428267546) (lf 10805780631) (lf 10805780631)) (lf 855787295844221098) (lf 1958125) (lf 113261241024556)) (node (node (lf 123705863954577) (lf 118759872987196) (lf 123705863954577) (lf 123705863954577)) (lf 1035945575462789314) (lf 974899) (lf 131955757547606))) (node (node (node (lf 109962438312080) (lf 104463000387596) (lf 109962438312080) (lf 109962438312080)) (lf 97318390243469) (lf 123709085556881) (lf 3244321)) (node (node (lf 1204243) (lf 101165002326036) (lf 1204243) (lf 1204243)) (lf 93091568025198314593337364) (lf 13134604257418583777348) (lf 3506547)) (node (node (lf 86871821664394) (lf 7231970441589584003104) (lf 86871821664394) (lf 86871821664394)) (lf 138551150198964) (lf 7315497005) (lf 126455514972206)) (node (node (lf 99517413499043) (lf 114362497499206) (lf 99517413499043) (lf 99517413499043)) (lf 14564270277) (lf 16980582645) (lf 136354743648356))) (node (node (node (lf 9887797121270329483274) (lf 7010456380421731205134) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 105015240155307) (lf 48934106488855) (lf 3440955)) (node (node (lf 434197) (lf 127553281785876) (lf 434197) (lf 434197)) (lf 12819308711) (lf 130857454854310) (lf 3441023)) (node (node (lf 1302559) (lf 8560081973902582349860) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 7449927759) (lf 1474612)) (node (lf 127005338427555) (lf 12249124497688531386380) (lf 13872496543863466033208) (lf 139651802185806))) (node (node (node (lf 113810124972175) (lf 104463134605326) (lf 113810124972175) (lf 113810124972175)) (lf 26941189365801) (lf 66526963769431) (lf 3375445)) (node (node (lf 118208171532435) (lf 104463671476246) (lf 118208171532435) (lf 118208171532435)) (lf 16711622825) (lf 132506789388489) (lf 7600977379558972555294)) (node (node (lf 105014166282383) (lf 108863462883376) (lf 105014166282383) (lf 105014166282383)) (lf 125358017413317) (lf 62129454063665) (lf 1523770)) (node (lf 11879653543) (lf 114912858300615) (lf 139104597409980) (lf 5903624713299868942348)))) (node (node (node (node (lf 1597579) (lf 6936723446222775697420) (lf 1597579) (lf 1597579)) (lf 12550758539) (lf 101553901283135817486237712) (lf 3195149)) (node (node (lf 5436219409) (lf 6936696429023057936404) (lf 5436219409) (lf 5436219409)) (lf 1482931) (lf 2064608) (lf 3424615)) (node (node (lf 12416393365) (lf 107762474844186) (lf 12416393365) (lf 12416393365)) (lf 1548349) (lf 1958059) (lf 125355869110316)) (node (node (lf 1008894837821472912) (lf 1556542) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 5973286983) (lf 1728691) (lf 1867876))) (node (node (node (lf 9597722763) (lf 118756651761676) (lf 9597722763) (lf 9597722763)) (lf 103915460010125) (lf 8855378520966094717072) (lf 3309863)) (node (node (lf 10134659219) (lf 8560136008302017871892) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 1099008067021611204) (lf 3449251)) (node (node (lf 2214813717) (lf 103364830920736) (lf 2214813717) (lf 2214813717)) (lf 34638576082975) (lf 16175177901) (lf 113261375242286)) (node (node (lf 125906229502117) (lf 127556637229126) (lf 125906229502117) (lf 125906229502117)) (lf 15638143177) (lf 16980549813) (lf 136355548954736))) (node (node (node (lf 112711552868493) (lf 6493974567954688507918) (lf 112711552868493) (lf 112711552868493)) (lf 105015240155279) (lf 119311441748167) (lf 3350935)) (node (node (lf 12080816274) (lf 6789122477532624715798) (lf 12080816274) (lf 12080816274)) (lf 12013854871) (lf 62129454243941) (lf 94568603549726)) (node (node (lf 18144022421519) (lf 1343524) (lf 18144022421519) (lf 18144022421519)) (lf 14161584323) (lf 16175194343) (lf 131953475846196)) (node (lf 1384489) (lf 13758980293) (lf 136904835801273) (lf 136354743648356))) (node (node (node (lf 113811198828687) (lf 114358739402766) (lf 113811198828687) (lf 113811198828687)) (lf 11215841098488869093392) (lf 103972048137830297584074776) (lf 3408215)) (node (node (lf 1253401) (lf 114359276273686) (lf 1253401) (lf 1253401)) (lf 1116994424494424216) (lf 136905372803273) (lf 8486430102297896402974)) (node (node (lf 105014031999119) (lf 118759067680816) (lf 105014031999119) (lf 105014031999119)) (lf 56630687948871) (lf 132507192074417) (lf 139650460008506)) (node (lf 12416524453) (lf 131405666967695) (lf 210015244697662) (lf 8559955859918876213260)))) (node (node (node (node (lf 106663500726410) (lf 7969786150348663422988) (lf 106663500726410) (lf 106663500726410)) (lf 90673421238059478307651620) (lf 114912858316945) (lf 3162391)) (node (node (lf 14026940559) (lf 87970862596116) (lf 14026940559) (lf 14026940559)) (lf 1532083) (lf 53332287299617) (lf 3457387)) (node (node (lf 14564139161) (lf 1261594) (lf 14564139161) (lf 14564139161)) (lf 4094074925) (lf 8389533805) (lf 131952938975276)) (node (node (lf 11476967587) (lf 114362363281476) (lf 11476967587) (lf 11476967587)) (lf 7047028805) (lf 8121131109) (lf 2064508))) (node (node (node (lf 10403045515) (lf 81373390077966) (lf 10403045515) (lf 10403045515)) (lf 8707655931444491223180) (lf 14430134467) (lf 3506477)) (node (node (lf 10403111059) (lf 107762072190996) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759972) (lf 13208400242012188368966) (lf 3375485)) (node (node (lf 4093861909) (lf 107762877497376) (lf 4093861909) (lf 4093861909)) (lf 12819325103) (lf 16980484301) (lf 136351119769646)) (node (node (lf 1368103) (lf 1704016) (lf 1368103) (lf 1368103)) (lf 13758980235) (lf 8121147479) (lf 139654889193596))) (node (node (node (lf 112161729937549) (lf 87970459942926) (lf 112161729937549) (lf 112161729937549)) (lf 131404458745999) (lf 118761685926086) (lf 3260743)) (node (node (lf 10256777031044749778962) (lf 87970996813846) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 104465954029718) (lf 132506789404901) (lf 98966650126366)) (node (node (lf 34636696870935) (lf 8560118003799113007142) (lf 34636696870935) (lf 34636696870935)) (lf 945866985711370435) (lf 17114718439) (lf 112162266251316)) (node (lf 7046766631) (lf 14027432077) (lf 1121530463204868280) (lf 138554572243056))) (node (node (node (lf 927837191354318991) (lf 5903633724897170210836) (lf 927837191354318991) (lf 927837191354318991)) (lf 132503030849709) (lf 136903762043081) (lf 3277145)) (node (node (lf 5972893719) (lf 7010483408616565243930) (lf 5972893719) (lf 5972893719)) (lf 11584825526706189451290) (lf 8855486620552901755048) (lf 136350046027806)) (node (node (lf 855771900802187406) (lf 118759604551736) (lf 855771900802187406) (lf 855771900802187406)) (lf 127007486189767) (lf 1085498367919587536) (lf 123158993305676)) (node (lf 15637881001) (lf 936862535504150670) (lf 17114710206) (lf 5903651734897633214476))))) (node (node (node (node (node (lf 286731) (lf 6493974566855176880140) (lf 286731) (lf 286731)) (lf 11611234467) (lf 53331750412365) (lf 3514795)) (node (node (lf 3288473615) (lf 5903651739295679725588) (lf 3288473615) (lf 3288473615)) (lf 797232803100295312) (lf 1008925627905540248) (lf 3375461)) (node (node (lf 5972959257) (lf 96767358402586) (lf 5972959257) (lf 5972959257)) (lf 103916399583387) (lf 892971) (lf 98967589650476)) (node (node (lf 6509830169) (lf 108864268189756) (lf 6509830169) (lf 6509830169)) (lf 127008023109831) (lf 1085497268139327664) (lf 131955220676686))) (node (node (node (lf 1384601) (lf 103363488743436) (lf 1384601) (lf 1384601)) (lf 103915460059301) (lf 132505178595473) (lf 3326231)) (node (node (lf 14027071633) (lf 6936768486617095995412) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 15101206689) (lf 3359091)) (node (node (lf 102815008776339) (lf 7674638256163890004000) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021037) (lf 7315693613) (lf 117659421818926)) (node (node (lf 55528894341157) (lf 1605700) (lf 55528894341157) (lf 55528894341157)) (lf 14027399367) (lf 8389566517) (lf 139653010145376))) (node (node (node (lf 7453250302387237781643) (lf 82472901722126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189316623) (lf 1531287650886631444) (lf 3309881)) (node (node (lf 7748434236364146507923) (lf 118757188632596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819308723) (lf 128108608413863) (lf 3359103)) (node (node (lf 4093812749) (lf 127554087092256) (lf 4093812749) (lf 4093812749)) (lf 140200551866527) (lf 7584211023) (lf 112162266251316)) (node (lf 127005338443943) (lf 44535388872717) (lf 66527500640313) (lf 8486466157483194499150))) (node (node (node (lf 96216999387275) (lf 96766553096206) (lf 96216999387275) (lf 96216999387275)) (lf 8781505959783715618958) (lf 1777753) (lf 3490125)) (node (node (lf 118208171548823) (lf 103364159832086) (lf 118208171548823) (lf 118208171548823)) (lf 12416622761) (lf 136904835915977) (lf 1294366)) (node (node (lf 105014166282395) (lf 103365904662576) (lf 105014166282395) (lf 105014166282395)) (lf 112163609419970) (lf 16040714415) (lf 9372026952319524274228)) (node (lf 7046832169) (lf 1695823) (lf 208915598770236) (lf 7674485122781442850828)))) (node (node (node (node (lf 1161964990027153418) (lf 8560009903114404757516) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 12550791339) (lf 62128917192781) (lf 3227913)) (node (node (lf 5435957261) (lf 84672327663636) (lf 5435957261) (lf 5435957261)) (lf 1080961228892078224) (lf 1117015867454455960) (lf 3506533)) (node (node (lf 12416393367) (lf 7969849208440028119066) (lf 12416393367) (lf 12416393367)) (lf 855787295844221082) (lf 1941707) (lf 117659287601196)) (node (node (lf 88521290481808) (lf 1540156) (lf 88521290481808) (lf 88521290481808)) (lf 1035945575865450695) (lf 1666396741098422322) (lf 136353804124246))) (node (node (node (lf 1138699) (lf 107761535320076) (lf 1138699) (lf 1138699)) (lf 103915728511117) (lf 132505178579089) (lf 3195173)) (node (node (lf 1543675923) (lf 7231970434992514236436) (lf 1543675923) (lf 1543675923)) (lf 101716973740197) (lf 13134604257418382180388) (lf 3252619)) (node (node (lf 102265185853586) (lf 7969840204539308245024) (lf 102265185853586) (lf 102265185853586)) (lf 138551150198956) (lf 16175177957) (lf 131953073193006)) (node (node (lf 125905692565667) (lf 118760544075846) (lf 125905692565667) (lf 125905692565667)) (lf 15638012101) (lf 16712114405) (lf 138553766936676))) (node (node (node (lf 95117487743115) (lf 7969687072256372719630) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510351) (lf 12618104419557713788998) (lf 3473723)) (node (node (lf 98966248267922) (lf 5903651740395191353366) (lf 98966248267922) (lf 98966248267922)) (lf 12819308695) (lf 127558852591782) (lf 3473791)) (node (node (lf 18144022454295) (lf 96768029491236) (lf 18144022454295) (lf 18144022454295)) (lf 1144019321196232862) (lf 7449927727) (lf 123157382692916)) (node (lf 15503515811) (lf 12249124496039062568972) (lf 136905641238745) (lf 136353804124246))) (node (node (node (lf 113811198713999) (lf 107761669537806) (lf 113811198713999) (lf 113811198713999)) (lf 26941189365777) (lf 66526426882121) (lf 3391829)) (node (node (lf 14429642899) (lf 107762206408726) (lf 14429642899) (lf 14429642899)) (lf 16711622809) (lf 132506789388457) (lf 112160789856286)) (node (node (lf 87421577519247) (lf 108863462883376) (lf 87421577519247) (lf 87421577519247)) (lf 1630279) (lf 13577312605488510992464) (lf 123157785346106)) (node (lf 12416524455) (lf 114912858300559) (lf 2089087) (lf 6493920523659648335884)))) (node (node (node (node (lf 1335443) (lf 91268860657676) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 101553901350691461298454544) (lf 3244303)) (node (node (lf 9731956877) (lf 7969714097152671875092) (lf 9731956877) (lf 9731956877)) (lf 12550840499) (lf 2064588) (lf 3457383)) (node (node (lf 14563877013) (lf 107762474844186) (lf 14563877013) (lf 14563877013)) (lf 4094124085) (lf 1663147) (lf 126455380754476)) (node (node (lf 123156108083344) (lf 108864805060676) (lf 123156108083344) (lf 123156108083344)) (lf 7047028807) (lf 16376283314) (lf 1884262))) (node (node (node (lf 10403029131) (lf 1146892) (lf 10403029131) (lf 10403029131)) (lf 130304812884133) (lf 8855446076609906933904) (lf 3375405)) (node (node (lf 10403094675) (lf 103364025614356) (lf 10403094675) (lf 10403094675)) (lf 134702591025301) (lf 1099008067021611172) (lf 3473785)) (node (node (lf 2214813709) (lf 7969849211738563002400) (lf 2214813709) (lf 2214813709)) (lf 69823216705583) (lf 16980484325) (lf 9371873826633658515502)) (node (node (lf 810742502202319010) (lf 118761215164496) (lf 810742502202319010) (lf 810742502202319010)) (lf 5302231115) (lf 16443547829) (lf 139654083887216))) (node (node (node (lf 94567664820362) (lf 7010483402019495477262) (lf 94567664820362) (lf 94567664820362)) (lf 131404458762415) (lf 119311441748119) (lf 3547567)) (node (node (lf 12080840853) (lf 7010483406417541988374) (lf 12080840853) (lf 12080840853)) (lf 104465954128038) (lf 66527500755045) (lf 7600833264370896437278)) (node (node (lf 34636831121431) (lf 6789194543922755797030) (lf 34636831121431) (lf 34636831121431)) (lf 13624729795) (lf 17114734831) (lf 136351522422836)) (node (lf 2751782949) (lf 13758980237) (lf 136905574121688) (lf 139653278580836))) (node (node (node (lf 783713206245908618) (lf 118756785979406) (lf 783713206245908618) (lf 783713206245908618)) (lf 11216124826914660876304) (lf 123709622509769) (lf 3424599)) (node (node (lf 1677910037) (lf 1228822) (lf 1677910037) (lf 1677910037)) (lf 11584834534455804051498) (lf 136905372803241) (lf 9371909846634584522782)) (node (node (lf 7010483411371519295630) (lf 1441840) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12027664488512367419458) (lf 132507057856721) (lf 113263388508236)) (node (lf 15637749925) (lf 113813078204559) (lf 1720444884563640382) (lf 81373255860236)))) (node (node (node (node (lf 1188989886728962064) (lf 96766418878476) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 90673421238059478307651596) (lf 123709085573321) (lf 3211543)) (node (node (lf 10805715085) (lf 90169885884436) (lf 10805715085) (lf 10805715085)) (lf 1466531) (lf 193520556769360) (lf 3285391)) (node (node (lf 1269787) (lf 127553684439066) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 7584194637) (lf 136350985551916)) (node (node (lf 12013838499) (lf 8560226106682844512324) (lf 12013838499) (lf 12013838499)) (lf 5973352521) (lf 991349) (lf 2080894))) (node (node (node (lf 11476787339) (lf 81373390077966) (lf 11476787339) (lf 11476787339)) (lf 8707709976289488486540) (lf 14430134419) (lf 3309873)) (node (node (lf 12013723795) (lf 108861583835156) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 13208400242012188368934) (lf 3391869)) (node (node (lf 4093861901) (lf 108862389141536) (lf 4093861901) (lf 4093861901)) (lf 12819325087) (lf 16980484269) (lf 139649654702126)) (node (node (lf 1324083581899038754) (lf 127557308317776) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 13893198019) (lf 8523800679) (lf 126457528238156))) (node (node (node (lf 43433863667727) (lf 87970459942926) (lf 43433863667727) (lf 43433863667727)) (lf 7010555477762724118670) (lf 118761685926038) (lf 3342663)) (node (node (lf 1252047977019793426) (lf 90170020102166) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 104465551376534) (lf 136904835916005) (lf 7600869293167915466782)) (node (node (lf 34636696870927) (lf 104464745218086) (lf 34636696870927) (lf 34636696870927)) (lf 1613893) (lf 16040911055) (lf 125356405981236)) (node (lf 3288670245) (lf 15906480325) (lf 136904768684216) (lf 139654083887216))) (node (node (node (lf 927837191354310794) (lf 6789077440436839301140) (lf 927837191354310794) (lf 927837191354310794)) (lf 132503030849705) (lf 136903762043033) (lf 3318163)) (node (node (lf 2214797333) (lf 7969714100451206758426) (lf 2214797333) (lf 2214797333)) (lf 105016045559987) (lf 9150634525732254580904) (lf 8486529181489698734110)) (node (node (lf 855771900802154638) (lf 127555697705016) (lf 855771900802154638) (lf 855771900802154638)) (lf 127008023060679) (lf 1085498367919587504) (lf 131955086458956)) (node (lf 3154485291) (lf 1071971074416656526) (lf 17114710206) (lf 6936669403027247153164))))) (node (node (node (node (node (lf 548875) (lf 6936696424625011425292) (lf 548875) (lf 548875)) (lf 12550774955) (lf 62127843434573) (lf 3383707)) (node (node (lf 5435957263) (lf 6936669407425293664276) (lf 5435957263) (lf 5435957263)) (lf 1080961229026328744) (lf 1117015867454570648) (lf 3391845)) (node (node (lf 5973155865) (lf 101165404979226) (lf 5973155865) (lf 5973155865)) (lf 105015911276699) (lf 614443) (lf 98967589650476)) (node (node (lf 10625756950164884619280) (lf 114361826410556) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 963883583378350274) (lf 974965) (lf 1753174))) (node (node (node (lf 1646745) (lf 8560136003903971360780) (lf 1646745) (lf 1646745)) (lf 103915460059277) (lf 123709085556937) (lf 3473693)) (node (node (lf 14027202705) (lf 7010555462912068419604) (lf 14027202705) (lf 14027202705)) (lf 31339638579221) (lf 123709622460577) (lf 3391859)) (node (node (lf 102815008776331) (lf 96767761055776) (lf 102815008776331) (lf 102815008776331)) (lf 139100905971885) (lf 8389501005) (lf 1425454)) (node (node (lf 10773132750418941878306) (lf 127556503011396) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14564270279) (lf 958565) (lf 126459138850916))) (node (node (node (lf 1155085) (lf 82472901722126) (lf 1155085) (lf 1155085)) (lf 34637904994319) (lf 1531287650483863572) (lf 3359035)) (node (node (lf 1220629) (lf 118757188632596) (lf 1220629) (lf 1220629)) (lf 12416606375) (lf 131407143297191) (lf 3383707)) (node (node (lf 1279055281669750796) (lf 91270471270436) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 12819226783) (lf 7584210991) (lf 113261777895476)) (node (lf 15503532199) (lf 12249124497688531386436) (lf 13872496543863466164312) (lf 125358150811726))) (node (node (node (lf 113809185431691) (lf 7969849201842958352398) (lf 113809185431691) (lf 113809185431691)) (lf 8781505959233624260750) (lf 6510288983) (lf 3408207)) (node (node (lf 14429659287) (lf 103364159832086) (lf 14429659287) (lf 14429659287)) (lf 12416622745) (lf 136904835915945) (lf 126454441230366)) (node (node (lf 88521357582479) (lf 104465416306736) (lf 88521357582479) (lf 88521357582479)) (lf 125357748953282) (lf 9372026984762097385646) (lf 113262180548666)) (node (lf 7046897705) (lf 44535523106831) (lf 16980549821) (lf 78074720927756)))) (node (node (node (node (lf 1204363) (lf 87970325725196) (lf 1204363) (lf 1204363)) (lf 11745452171) (lf 62128917192777) (lf 3260681)) (node (node (lf 3288604689) (lf 6493974571253223391252) (lf 3288604689) (lf 3288604689)) (lf 3959857203) (lf 16980385997) (lf 3359079)) (node (node (lf 14563877015) (lf 104463939911706) (lf 14563877015) (lf 14563877015)) (lf 846779546229620890) (lf 1941675) (lf 1409068)) (node (node (lf 123156108132504) (lf 107764890763326) (lf 123156108132504) (lf 123156108132504)) (lf 4899528773) (lf 2007251) (lf 139652339056726))) (node (node (node (lf 1006739467) (lf 108861046964236) (lf 1006739467) (lf 1006739467)) (lf 130304812916909) (lf 132506252353737) (lf 3227943)) (node (node (lf 1812111379) (lf 7969840197942238478356) (lf 1812111379) (lf 1812111379)) (lf 103915996995749) (lf 128108474179749) (lf 3375481)) (node (node (lf 102265185853578) (lf 103364830920736) (lf 102265185853578) (lf 102265185853578)) (lf 138551150149804) (lf 16980517101) (lf 139649654702126)) (node (node (lf 125906229436579) (lf 118760544075846) (lf 125906229436579) (lf 125906229436579)) (lf 14564335817) (lf 16712114357) (lf 131956831289446))) (node (node (node (lf 112709673787531) (lf 84671925010446) (lf 112709673787531) (lf 112709673787531)) (lf 105015240155303) (lf 12618104419557713788950) (lf 3506491)) (node (node (lf 10201768082) (lf 7010456384819777716246) (lf 10201768082) (lf 10201768082)) (lf 12819259559) (lf 130857387475110) (lf 3506559)) (node (node (lf 18144022454287) (lf 8560118002699601379364) (lf 18144022454287) (lf 18144022454287)) (lf 4765294659) (lf 8523735119) (lf 125356405981236)) (node (lf 15503581351) (lf 12249124497688531337228) (lf 136905641238713) (lf 139652339056726))) (node (node (node (lf 96217938911371) (lf 107761669537806) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688749) (lf 66526426882073) (lf 3424597)) (node (node (lf 14429708439) (lf 108861718052886) (lf 14429708439) (lf 14429708439)) (lf 136901614280873) (lf 136904835899593) (lf 113260301500446)) (node (node (lf 105014032031895) (lf 114361021104176) (lf 105014032031895) (lf 105014032031895)) (lf 56630687899719) (lf 13577312605488510992432) (lf 131953878499386)) (node (lf 15637749927) (lf 131405666967751) (lf 210015244697710) (lf 6936642381429482881036)))) (node (node (node (node (lf 1597587) (lf 6936768482219049484300) (lf 1597587) (lf 1597587)) (lf 24741897609229) (lf 123709085573325) (lf 3260687)) (node (node (lf 10805715087) (lf 87970862596116) (lf 10805715087) (lf 10805715087)) (lf 12148170915) (lf 16913268940) (lf 3359083)) (node (node (lf 12416458905) (lf 114359544709146) (lf 12416458905) (lf 12416458905)) (lf 4094124077) (lf 130857723052202) (lf 138550008840236)) (node (node (lf 2617548835) (lf 108864805060676) (lf 2617548835) (lf 2617548835)) (lf 5436416069) (lf 2007157) (lf 1966192))) (node (node (node (lf 11476770955) (lf 127552744914956) (lf 11476770955) (lf 11476770955)) (lf 130304812884109) (lf 8855446076609772716176) (lf 3440941)) (node (node (lf 12013707411) (lf 104463537258516) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 1099005867796758692) (lf 3187075)) (node (node (lf 4093911067) (lf 104464342564896) (lf 4093911067) (lf 4093911067)) (lf 69823216705567) (lf 15906676941) (lf 117659421818926)) (node (node (lf 1026915284316102818) (lf 8560262142076933308496) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13893214411) (lf 8523817079) (lf 138555109113976))) (node (node (node (lf 112159850864778) (lf 7674566188674247294990) (lf 112159850864778) (lf 112159850864778)) (lf 131403519221903) (lf 119311441649815) (lf 3195205)) (node (node (lf 1237015) (lf 7969714098252183502870) (lf 1237015) (lf 1237015)) (lf 104465954128022) (lf 66528037642343) (lf 94568603549726)) (node (node (lf 34636831121423) (lf 8560081975002093977638) (lf 34636831121423) (lf 34636831121423)) (lf 14161600707) (lf 16175194319) (lf 138550545711156)) (node (lf 3288670247) (lf 14027432133) (lf 136905574121656) (lf 136354877866086))) (node (node (node (lf 927828394321764490) (lf 1163278) (lf 927828394321764490) (lf 927828394321764490)) (lf 97318524526761) (lf 136904298930391) (lf 3473751)) (node (node (lf 2214797335) (lf 127553416003606) (lf 2214797335) (lf 2214797335)) (lf 11584834534455804051482) (lf 9150666052579048063176) (lf 123155906297886)) (node (node (lf 720663361889681550) (lf 103366441533496) (lf 720663361889681550) (lf 720663361889681550)) (lf 12027736550504451858498) (lf 132507057856689) (lf 117661435084876)) (node (lf 12416589993) (lf 131405532684431) (lf 2089198) (lf 5903633720499123699724)))) (node (node (node (node (lf 1253521) (lf 101164465455116) (lf 1253521) (lf 1253521)) (lf 90673421238057828838834188) (lf 132505178595529) (lf 3227927)) (node (node (lf 11879456909) (lf 6494001592850987663380) (lf 11879456909) (lf 11879456909)) (lf 1466515) (lf 193520556769312) (lf 3408241)) (node (node (lf 3959676955) (lf 90170691190816) (lf 3959676955) (lf 3959676955)) (lf 8389107757) (lf 7584194605) (lf 98967723868206)) (node (node (lf 11476983971) (lf 114362363281476) (lf 11476983971) (lf 11476983971)) (lf 7047094345) (lf 8121131061) (lf 131956428636256))) (node (node (node (lf 13624270987) (lf 5682272792713718054926) (lf 13624270987) (lf 13624270987)) (lf 8707709974640019669132) (lf 117661905731730) (lf 3375413)) (node (node (lf 14161207443) (lf 108861583835156) (lf 14161207443) (lf 14161207443)) (lf 9002839869819446395028) (lf 13208400242012120989734) (lf 3416479)) (node (node (lf 2214764557) (lf 114359947362336) (lf 2214764557) (lf 2214764557)) (lf 17114325179) (lf 15906480301) (lf 8855473078959908634670)) (node (node (lf 10847144907794660253730) (lf 1769560) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 13893197963) (lf 8523800663) (lf 131955086458956))) (node (node (node (lf 9961448981879765196810) (lf 91268994875406) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 8781505959783715651750) (lf 972895731106496662) (lf 3375437)) (node (node (lf 1252047977422454807) (lf 91269531746326) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1515577) (lf 136905372803303) (lf 98966650126366)) (node (node (lf 34636696838159) (lf 108862791794726) (lf 34636696838159) (lf 34636696838159)) (lf 6778626117) (lf 16040911023) (lf 131953475846196)) (node (lf 3825541157) (lf 13758931085) (lf 208915598835820) (lf 139654620758136))) (node (node (node (lf 1187857) (lf 7969669061156398088212) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 136904298930377) (lf 3408225)) (node (node (lf 3825410069) (lf 87971265249306) (lf 3825410069) (lf 3825410069)) (lf 105016045559979) (lf 9150666052579047833768) (lf 9150611968144450551838)) (node (node (lf 855771350710796430) (lf 1507384) (lf 855771350710796430) (lf 855771350710796430)) (lf 118211393151171) (lf 8892402629997261095088) (lf 117661569302606)) (node (lf 3959791659) (lf 1071971074416623758) (lf 3260675) (lf 7969687071156861091852))))) (node (node (node (node (node (lf 286739) (lf 7674566187574735667212) (lf 286739) (lf 286739)) (lf 11611234443) (lf 62127843434569) (lf 3178761)) (node (node (lf 2214731789) (lf 7010456383720266088468) (lf 2214731789) (lf 2214731789)) (lf 1080961229026328720) (lf 1117012018962432152) (lf 3424613)) (node (node (lf 10268893333) (lf 103364428267546) (lf 10268893333) (lf 10268893333)) (lf 105015911211163) (lf 1630363545496010794) (lf 102266124582956)) (node (node (lf 123705863954585) (lf 118759872987196) (lf 123705863954585) (lf 123705863954585)) (lf 1035941177416278210) (lf 958515) (lf 125358687682646))) (node (node (node (lf 1646761) (lf 103363488743436) (lf 1646761) (lf 1646761)) (lf 103915728511141) (lf 132506252353741) (lf 3490077)) (node (node (lf 7674638256168252850316) (lf 96766955749396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339638464533) (lf 123709555343520) (lf 3424627)) (node (node (lf 837756402512576650) (lf 101165807632416) (lf 837756402512576650) (lf 837756402512576650)) (lf 103916332548268) (lf 8389500973) (lf 123156980039726)) (node (node (lf 95119098552483) (lf 114362497499206) (lf 95119098552483) (lf 95119098552483)) (lf 15638012103) (lf 958517) (lf 131956697071716))) (node (node (node (lf 5167751181) (lf 5903651735997144842254) (lf 5167751181) (lf 5167751181)) (lf 34637770711055) (lf 1761367) (lf 3391803)) (node (node (lf 204821) (lf 1212436) (lf 204821) (lf 204821)) (lf 12416606359) (lf 130857454854342) (lf 3408255)) (node (node (lf 1279055281267048460) (lf 6789194542823244169252) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 17114325167) (lf 8523735143) (lf 117659824472116)) (node (lf 11745419427) (lf 12248998395249496195084) (lf 13872496543863466164280) (lf 136353267253326))) (node (node (node (lf 96217938927759) (lf 104463134605326) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 8120901719) (lf 3244369)) (node (node (lf 10671546515) (lf 104463671476246) (lf 10671546515) (lf 10671546515)) (lf 16711622837) (lf 136905372803301) (lf 139648580960286)) (node (node (lf 105014166282391) (lf 107763951239216) (lf 105014166282391) (lf 105014166282391)) (lf 125358017388738) (lf 1974385) (lf 117660227125306)) (node (lf 11342766245) (lf 12322920481182758551622) (lf 16980484285) (lf 5682263784414951669772)))) (node (node (node (node (lf 1335435) (lf 90169349013516) (lf 1335435) (lf 1335435)) (lf 12550758563) (lf 101553310987325458780586000) (lf 3293449)) (node (node (lf 5436088337) (lf 6789122476433113088020) (lf 5436088337) (lf 5436088337)) (lf 3959840803) (lf 1835212) (lf 3408231)) (node (node (lf 10805780629) (lf 104463939911706) (lf 10805780629) (lf 10805780629)) (lf 855786745484361882) (lf 1958091) (lf 123156845821996)) (node (node (lf 123156108132496) (lf 118760007204926) (lf 123156108132496) (lf 123156108132496)) (lf 5436416071) (lf 2007219) (lf 1835104))) (node (node (node (lf 1812062219) (lf 114358605185036) (lf 1812062219) (lf 1812062219)) (lf 130304007577741) (lf 132506252353681) (lf 3260711)) (node (node (lf 1812127763) (lf 103364025614356) (lf 1812127763) (lf 1812127763)) (lf 103916265447589) (lf 134705543946405) (lf 3424633)) (node (node (lf 102264984453258) (lf 8560136014899087638560) (lf 102264984453258) (lf 102264984453258)) (lf 1564735) (lf 16175177933) (lf 112161863598126)) (node (node (lf 125906229469349) (lf 1622086) (lf 125906229469349) (lf 125906229469349)) (lf 15638077641) (lf 16980549861) (lf 136354877866086))) (node (node (node (lf 112711552835723) (lf 84671925010446) (lf 112711552835723) (lf 112711552835723)) (lf 97318524477583) (lf 12618104419007622332438) (lf 3522875)) (node (node (lf 98966248267922) (lf 84672461881366) (lf 98966248267922) (lf 98966248267922)) (lf 12819259543) (lf 1908841) (lf 3539327)) (node (node (lf 34636831121435) (lf 103365099356196) (lf 34636831121435) (lf 34636831121435)) (lf 13356277955) (lf 8523735087) (lf 126455917625396)) (node (lf 1035923583082487970) (lf 14027432139) (lf 136905641107641) (lf 9371981935014948159574))) (node (node (node (lf 113810124955787) (lf 108861181181966) (lf 113810124955787) (lf 113810124955787)) (lf 62125695672337) (lf 8120967257) (lf 3490133)) (node (node (lf 963857191877664914) (lf 114359276273686) (lf 963857191877664914) (lf 963857191877664914)) (lf 136901614280857) (lf 136904835899561) (lf 8412643126002923978782)) (node (node (lf 105014032031887) (lf 114361021104176) (lf 105014032031887) (lf 105014032031887)) (lf 47834057990211) (lf 132507192074449) (lf 138550948364346)) (node (lf 11879653541) (lf 114912858267791) (lf 1720444884563640382) (lf 81373255860236)))) (node (node (node (node (lf 1597603) (lf 7674638245168773726220) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 132505178595533) (lf 3326223)) (node (node (lf 11879456911) (lf 8560009907512451268628) (lf 11879456911) (lf 11879456911)) (lf 12148170899) (lf 1843297) (lf 3391851)) (node (node (lf 14563942553) (lf 118757591285786) (lf 14563942553) (lf 14563942553)) (lf 8389107771) (lf 7584194661) (lf 139649520484396)) (node (node (lf 11208532131) (lf 7969930296323065118788) (lf 11208532131) (lf 11208532131)) (lf 5973286981) (lf 8389599349) (lf 2031736))) (node (node (node (lf 13624254603) (lf 6493920524759159963662) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486564) (lf 712787) (lf 3457325)) (node (node (lf 14161191059) (lf 104463537258516) (lf 14161191059) (lf 14161191059)) (lf 6936804533563976614036) (lf 1099008066820014244) (lf 3219847)) (node (node (lf 1812111373) (lf 104464342564896) (lf 1812111373) (lf 1812111373)) (lf 69823216607263) (lf 15906676909) (lf 125356003328046)) (node (node (lf 1026919682362613922) (lf 118761215164496) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13758980291) (lf 8121147495) (lf 139654620758136))) (node (node (node (lf 112161729912970) (lf 7969714093854136991758) (lf 112161729912970) (lf 112161729912970)) (lf 131404458746023) (lf 118211661586583) (lf 3162439)) (node (node (lf 1252017190694215698) (lf 87970996813846) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 101167016493206) (lf 66528037642341) (lf 95668115193886)) (node (node (lf 17044242358287) (lf 96768163708966) (lf 17044242358287) (lf 17044242358287)) (lf 14161633475) (lf 16175194287) (lf 139650057355316)) (node (lf 3825541159) (lf 15906513101) (lf 136905573990584) (lf 139653412798566))) (node (node (node (lf 927837190414786698) (lf 127552879132686) (lf 927837190414786698) (lf 927837190414786698)) (lf 97318524526737) (lf 123709622509721) (lf 3227993)) (node (node (lf 3825410071) (lf 6936696432321592819738) (lf 3825410071) (lf 3825410071)) (lf 11584834534455803985946) (lf 9150666052579048063144) (lf 125354929586206)) (node (node (lf 855771900802187414) (lf 107764488110136) (lf 855771900802187414) (lf 855771900802187414)) (lf 118211393167559) (lf 132506789224625) (lf 1671244)) (node (lf 15637815465) (lf 1071971074416656582) (lf 2089150) (lf 82472767504396)))) (node (node (node (node (lf 1384593) (lf 7231970430594467725324) (lf 1384593) (lf 1384593)) (lf 97318390292645) (lf 132506252353743) (lf 3277079)) (node (node (lf 14026940557) (lf 6936723450620822208532) (lf 14026940557) (lf 14026940557)) (lf 12550824099) (lf 15101272273) (lf 3457393)) (node (node (lf 3959644179) (lf 6936723457217891975200) (lf 3959644179) (lf 3959644179)) (lf 103916399665325) (lf 8389501029) (lf 98967723868206)) (node (node (lf 801734203301724323) (lf 8560262135479863541828) (lf 801734203301724323) (lf 801734203301724323)) (lf 7047159881) (lf 8389566565) (lf 136354475212896))) (node (node (node (lf 11476885643) (lf 5903633721598635327502) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 5973254165) (lf 3424565)) (node (node (lf 12013756563) (lf 114359142055956) (lf 12013756563) (lf 12013756563)) (lf 9002857884217955877012) (lf 131407277777095) (lf 3441021)) (node (node (lf 4093911061) (lf 118757993938976) (lf 4093911061) (lf 4093911061)) (lf 105015911243935) (lf 7584211047) (lf 9371981913024715604014)) (node (node (lf 11342766243) (lf 1900648) (lf 11342766243) (lf 11342766243)) (lf 927853687049044106) (lf 7986798679) (lf 136353133035596))) (node (node (node (lf 9961593097067841052682) (lf 91268994875406) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 8781442908838841073806) (lf 118761685827734) (lf 3440973)) (node (node (lf 118207768879251) (lf 96767089967126) (lf 118207768879251) (lf 118207768879251)) (lf 1405154423310975000) (lf 132506789404873) (lf 102265185058846)) (node (node (lf 88521357615255) (lf 114360350015526) (lf 88521357615255) (lf 88521357615255)) (lf 11953940561512800755778) (lf 17114718415) (lf 136351522422836)) (node (lf 7046766629) (lf 15906480269) (lf 1711436585663037500) (lf 5903597691702104670220))) (node (node (node (lf 1140973581) (lf 82473304375316) (lf 1140973581) (lf 1140973581)) (lf 132503030833321) (lf 136904298930329) (lf 3490145)) (node (node (lf 5972893717) (lf 87971265249306) (lf 5972893717) (lf 5972893717)) (lf 105016045559963) (lf 9150666052578913616040) (lf 9150620975343705309214)) (node (node (lf 1318945) (lf 104466221613116) (lf 1318945) (lf 1318945)) (lf 127007486173379) (lf 1085498367919390896) (lf 1687630)) (node (lf 3959808043) (lf 1071970524325265550) (lf 3416479) (lf 84671790792716))))))
set_option maxRecDepth 524288 in
private def p17750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176a536c5610be91a2e220866f0d1527de0ff83170bbe29ec17b47fb813201e2362c5390bd11af642d815310891ade2d485d48d6307dc27c4273803618c413946af86ba12a2355c55f0be90fe628783f88d5325f42e189bc8d430d3c1c443e787660f9a34fc29d15411a6e2df8a6c895714a42554699827e1fea346c1f5150d1a1604e89f68cd71af433546818d7a1a1233dc6c50d19002e34d800a8c5f1a6c31746158d36185232cc69b0cb118b6355862c8c3b1aac30e466f8d0219ba313c6810c4d19b635086988cb71a8434f46558d621aba31fc6b10c7d1946358866c8c77194432d46318cf618ea307c67b0c61182635b86548b171aa42c5401b8c1e006a303c609003517f6303801a801717f40054a3d8a7e28f24f8c52913e12ae620b8ab88ca714bc3294673840219ca517c563145d2b8e2a68a369413079c5044a978a562a5a570c07300762b7e01e851495bb0e241aa85928feb1fd443c813711952b6e108820f0b262b6621c843b00312b5e2a384ba95a702641f58ad295ab0d4c1c34ad3807a01d2568c20b06720982567c1cd15612b362d584e70ba50c1e183851492b70a6419d8a4c85d721a4121895a85d30bac17449d58b5627542584acb81ca2ada564c8a902622412563c45b158b16342eb4ac381c611ec5614ac188be2b0422d4ac388be116c1d18ac186aa0e1a55fc3bd00de010a55ec11703252a4e23e8a928217043408585d6957711fc2534ab98aaa0ed41fd4ab788f6117a550c0130172073c16d42e985d200a245fc4f305d2175245dc8bf10720f9445d46538aaa105c2bf40e185d6038416a441d8aaa13c420e85788c9f193c3298aa094eb270434146bb94ea1aea55ac58d08a6175a31bc6a10c6d2ace2aa841f07f9272e0ff89ca9563137454d4aaf84421452556c8991557203409b88fe9553155420f857e954f13742a8857a94430cf42fc48f78bbe19165108644900b1fec402813711ed1fee098813d0ff52a9622885929547128450c4aa18d9e291a54fc5110afd2a762aa841f0af12a6e2a884c8953311d42e94a978b56139c25846898d421a2225cc5470971182e355860b0035104e20986678cce006a315c6d706661b7a0d2c01b0c560692126c24d039d2a5622a817a8d6b2a2454385d68c331ad430c4a9388fe00a2543c115150d1a9635e86a50b1518a6314861c952302ac06c4a8f885e00a2353c6b10d4e162a314c6ab0c51184635b8610951b025c1fd4a8b81da0b5a544c117150f02840144a85814600a2541c669088518ae31586088ccf199c30546778cee199e355866695030264014412d823200a2095c12d001a04aa339c2790aae0982332c2db05a602e408580ee8a0f1ac433943e78a861014283866507cd29fe08c81f5014a00a253ec6530c9d1a4e35086928d870e0c26346458d8619142c4c5ef0b120bca53dc9e70d7129e6052843514ef009c1454a758d7a19f2539c5bb0a8e17b2538c1cd04bd29be04b807494db0dc425c469783ea0bc2306c60d0035199634b86bd0cc9190e33d864294d714bc2bc4a698a8217b2533c5570afd1a6634c850694cb154c2fa4a6386e221ba2ffc5ff0d75298614c8a2c94bf290c28a4341868215842fd4a5d80e20fea52dc205144d29661c1818e8cff06344a045f98aa617e2301c6030cfd295e108812514ab0cec51c4a278532289a529c29906760c2a331c527090b198c2f64481890200942424a5181da05da527c06905050a1e0fb8282850b0a1c00f8284949b03b416d4a4b81da117a524c3bd07760062523c5bb0a8e17ba522c55b0706133234ac3b51465198e51585e28c0b181434a85068c73198c340863894870ee41db801894830054094435780820d5c0608018947f09341444a3d89a212ea51dc6910d9128e614c830e946f16f42f646618d4219821e4c51d080a0ecc02383c8946b15b435d86bd0d3928ce29e8a04946316bc29984b2945f01c4105833f04c128b607682d4945728843614a298b221182348c6b10d21289e19d8308944b10dc2254a238d861b1432e4a218d8a1ae250fc2e100361904306c69b0c19287614e8593017a0b5250dc34f070d0b060f38197036d0ade15b858f058128660508192816b02dc05a8592942f0a4c1844a158aae0164029852f006e083428a4a1385220b52508c5ad01a5283e1d183ed0861283608880289417131428a4a09832e06d2503c2010406073a502c2050a29280e2ad83b50a2928060f58028819702cc06549ff8166044406549fd822a062a4fdc3a7005127e64a18569127927de115828a93eb014c02a853d046d18ae35b862a93e7001400d83730c0e195e35a865693e3068c18c84aa93df14cc2d785e88d470ebc01446878d72197e30286a30b1518d605880d08c030cd44ec89cd0be512ae1ae85a5008e12ac34386010c6a197c10e8505079527b600e848293d710dc232844a93d3158c1ff49e78d8a19124f2c0ed02f9278e1be8018843b14a410e49e181da116a4efc293057d2776232849a93b70684133821893b30cd408e89d7862a07f417b49d58752174a4e9c2990b25274614c8308939f0bd44e6c6c70c8f1af4323421d808e08724e5c28d05e5272614c89c784160c224e2c3ab09f9270e1a783a10b560d924e0c6c50d85063e2ae81cd099906360c6801d031d13de00e8023051513d627a802709ed) (ReplayFast.packedGroup 6 0xb3c2c94c578062024c02a4c558586164a629c1f905e1314601989f4989f02cc61d4a1194220332626c0b50199312e00e8021091531260678a11942202d2623c4f704022d52155c2ab036d00d601a80370a292e2e1d58b8a9803079c600402f82ae00ba622c16f15e9305e2988c16988704345a243f58126014a1f9c09b00510fae1f583f10a290d9e1a8836684ab0fcc1fa85148497092c12a85149883085c02442df83ae0b7a61fc01b0c860b7a61ec021003e0d9400b81b69877044c06649ed804227b261cc3d70ae610c23f3c03b049601da351c0a50d450ace15989ca8d331a643f381350fd930de2d885af036d30d611b823d013a0152619c093006201ca618c113091530be06682ba976700945d94ba9820e2ea20d2c195034930b60888b8e985700340664c29806201da17cc66d0c960be2613c01f003a0bc2612c025004e0bc23d2c4d50f49308e08481670315308608780d2983f189c32647af89a21eba60ec0b301a11d0e3a6835d0e85306e07a80d8983301a41fd4c17850215fa60ac1ed05a5272e08880d28c9f0ccc32789ca97770ea41b24631813e2eea138c63104e1304e08c802903ea07c411c4c1183e206da607c2790af5303600f8192981702942194c098a8216d42f74c078a1214341304c05869e0d92601c4570b2530060cb81b297ff0a6416a4bfd853e083c1844bfb896e07cc25845998226032a254c59909512fe604e80a507c12c760518b1c97db028455e4ab195622a9c5fb81e917d92d262d48b4897ef154426e857897eb14b42efc321167d160e2ef85ec8b03160c284858097e714bc21385788d5b042407745fb8a861354356455f8abe17ea5f8c38308b12bfe4d18aff13792fbe0f7828297db02941414beb818210f226cc4d90aa215e25f4c18708ee129a578c18915e12f9e5848363069e11625f2c4db0bb12f8e16e84630bad1a7614989df0572044406646818d021a72254c4d709512f861738a1297bf16842ee4bdd817604340778453059e2f6a05ec4f3005102ee05d80bd17b7172c2c940df8026003406f8b7897b302d45e44bd7817a02ec2c94bb18062024c029805513ce01cc31dc3b50ac62ec230bc63b0c2d2f560e48bd38aba09725e8c5090a1e0f825e7c4cd09f12f361ef83d30a292f2e14f820f06192f2608780cc978f12fc1fa8386978b0ebc21a85730ade14525e1c52b09f52f0624f857e8c4716cc25b43fd8c76188a1fcc3f907f9126624c89bc977f0d242fb4bbd814a10d25ddc3d908692ee6013802309052d560118b54976f035c00381ba976b04540c9438b874e0e2a5d9c02103252ec629e8b348913045c2444baf8ad226fa5d6c027003e10ca5d5c4d106bd2ea605880cc974f0284144802303252e9604d8abc97472dc4066848b0b5a02d25d0c349031928d628c8a34973f0a441694a2981da28a45264b9d8aba07342644b9b83f20ec42e884fe97330fbc03b4b97817e164a5cac55b09912e4e14885929723066c0db4b8f816603325c6c2c70b250b461688592971712b41b24b89806601525c3c03f02512e1614e801896f72dec30949e78062024c03a45899382279c2c44b838cda192c3658588970317bc179c9cd05e5278e56c8b7908b203a44f14a35946a17725bfc1f103692df61cd8499011e104a017c02f00bd2dee30e80d696f32b6422d4b778b22116a350c3a10d412dd618983190e0d2a361da84170aaa2a325b9c31d0bc7149c2f14b6f840a2dbc5a44b718226034a5b7c58f06192d4e14c8b5296db0a841864b6b88ca03245b4c43708852d9e04d805896cb025403c4b638ab62d860e584cc96bf00cc0944b5d8a9e17ca429c15710a52d6e2d88321052617a4286830c96b303241544b578b2e17825aac01d05112d4e19c820b061d2d462da85f0969f030421e801102512d362d485d296972b6c1844b498a760c8c2f44b47839a0b6a5a2c0b901dd1a7e34f81cf001e04a2572c2e715c92d0e29d85e8967316b459c46c38ab61b0a5a0c3370be12b961488ae4967f16c42f44b3d8b52175a59dc29b039d2ce617385d6966f08041304b3584021452599c1b1057d2cc61808592965f292428a4ae78b662b9a596c5dd145617c2595c66b0d8d2ca61da8b0b8ab62c2a593c5350b6612c2338c66b0ce12bf629385dc8e7b153c39e45a38b462bf2226c46708992c961ed851496470c6c2d185e09643009c011848a963f144c11d4b1d81360f8258dc01d08690bd608e82f496330a4c15d4b1785fe04aa119c2330a29275621b89d4962b06c429b84b68d4f158c28a4667840a0c22152c6510caa1a9c22182a50b91104633384108b3f147c2cf85dc962700ec03d4b11840a285a587c03500a52c3608a8028828b189c0a24b0b87060fda584c35106c515662ac85f48bbf28ac2ef4b078aba131a582c34f070927de08e89f6960711f427185d29603052c4744aff887e231a57ec31b0bbd2bee0c0894093ab119c22546ad8d36171433dc67b0d5913b627689d495f31a943634af784160992543c533150d2bd601c807295e716a435b83b10bad2bc621084a695df04642454aed8b32134c2e34aeb83f213f2318c63100352ba601c807a8d5f14843574ae783620ae2354c6a9137d2b962d682ba81b7036c550c6190bf92a1e2d784b094f712842ed44b98b7e1b2c36486930a0e12e422584cf08c6)) (q (ReplayFast.packedGroup 6 0x33ba6adc26d114d29a62da8a689ab3150451b4d57990604ba663c417198d35564e68c089aa722cc60e89089aa300cc6304cb995b211724e7c54d139d1a26023835d0a461a2433086370d5e0f3467884cf080232e260fc11d13b2307c0a34a838b722a0a6a7c28d0b6a2e06199854f03fe2e024e7c11d066a273c2f74a838b3610dc233865f1505353603885631a9729742898260830b02340c24d498a2208ea6a3c531047135165d482d89a870e041b0c36106b135062698ad69a7f14c411d44bd8a8e12f269ec33316b934ee6708bfd039d34e619e85f6835b16cc0d682bc9a6f0c5c2f04d35812a01d25c2c29b170934ce023881a94eb3254671857e855b0ab42c941078b622e4a058c107016112a602b8b7f042229520d7cc0914ea12a20d6c1af035a073a4f2c34513c934c60388ab89a5f0d145094d2d947612f233dc4d315da19ec56b4d2b82f605dc01c80769a5300b403f80489957155c6554d27874e117a692cc2902e9348e0f48282956b2ad432941279906049a690c3490bf1344e689830e9a3f105c1da83e09a3b0c8c6564d1b85720acc15f4d19990633e23fcc1430ff1199e1918666957b312c55e4681993a0ec43404b358a762cd268bc3a906d1345629984b68d17166c1ae868b095133d6076817a95df309457749db886e33d2226c437089915f6075843b018512ce295857d13b612ca689c205065934462ad84c69a1f158c1fd4d0d872e19e2672c41519c9342e2898238837706ec317861e9a13009c0e74d07832e073a682c351171502d605a80d099770a6c65d41278182049a575c291145a293415781cd15d613d25a3c345168d340e349869a96fb03b40ba400b8016187a337c3b316f9162e337858a9a0315243364cff802e0d8466644a986ba12a267ec033025d24a60e682d6915724a409e88aa99f7058c0c54cf9818204ba67bc0250d03008c27f45178a86135c28b835d080a12a4340856a999f0d14667462383720b741694295852a188a67ac467088532de1d483628c47080c65b43ab8c460eac259444d8b7211321d5c3ab06c52cce2d98b3293930cb44e44cf3984e27f2678c0470a52086a677c5290cd933b60fa828299d70814149831f06192c4618f8b1099d32d5466b47f1827e05043f84c35806a015211ecc35006608f2673c32314b533961da8a5c99c7027402c456d8a8a15b2670c339139114fe666853f06c529060088a40997f0cfc65f44b5896612d41d0834f0a6a0d8a66fc021004a062a1c0c381003133760f581ce99b7027c63b4cd9821a03ba66bc0a1031533560108a7699a7317425883a70b6d3346052828a8ec703243b14a6f84ba29bc1324bfb853e329418745b797f613f4258453f999a009c1d581b3096512ee2db853f09aa12ec33d85c6982b147410d49c58966271425b4aeb896612dc1d589c515d63052066c02303d6033415e45fb8b3617ea667c07102f1333625b8bfb0365332e34984bc999309e45174cc78a5e15541da8ab907ee0fd460283e094bb158c52e4c2f84160cfc1874b7f8066015a4efc293185e02cc4ef8b7f057530be149869d036a008c0f88c2e998b0e9c27f4cc38a6215fa660c1cd173a0b4c26782dd0b8d32fe1058a16997b01a41fc40b1816203ba65dc209038e067a65cc2670b0132de0d4819e996b03b41c18b0b08c22d8c659c43b14912f2e6528bca996307e427f4caf8aae080413c853104ba0b0411b4cad840a2742655c2010a621452654c18f173a0e161d38384994f0a641864ca5801e004c0944a8f885a2a3a17ac28d06260bd205ec4f101792df60818b7c87cf146c1f3402f82ae00ba63ac5b518e931060448c4098730ebc61c4aed8b6e2bb264dc09d1935324e1d38c9299030e9c64049b3877226ca155c1f1055512a628b84a8978f0e9c5e34b9f85ce2e7a34dc5490d35136629584d896df0c8c5b74ad78b762b5a548c0f3152109360f4824c8d0b07d434243f580620fd2651c10f171d30161d08c049853024c614455f8692157a58ac5b316292c161d08b0494370e8450d4ca18ac601c41324c7f852e31fa64fc325167d32761d8848a825b07d40964c9b83de08a41454c9983de06ca159c1110565325e1b18c7306c9325604f805885670acc6264adf804e008414447e7812e01dc3f38ade9927130c1c34c918aaa15f4647c50b07f5323623a845e9917027463b4af5812e2bd2644c0a30325321e04f83d9171132160518abc8d4707dc3514c83808200fc28a4c81897e0fb41c34c7f852a006263ec4bf0a2931ee2aa83b50a5e1452542c10915092dee14a829714912ad629783b51572092c04b8ae08ac3117c55a845884c7158428a40af821e062a017c02f015e2dea12dc2630a22096a439c05b108621cc224886e98f3026c63bc03300a517ee2df84670bf531d62cb85829367013c021c207008526ae43989b307ca26aa5cbc9c115c519e6306867908e103060608b96981b008c6064c738a6a12ca62dc34d18b531c61cc860c832b06540dd4c6f872a18322b9c57309fd31b62508117091531ae0b08bb08c53003402941858c520612634c11918a5319e1d5836498cb0e9c1c44c63823217441d8848698c3026c02a4c5f8136014a62ec34f07420d8a62dc38f06e5190e0fc8028832302540c846218c8618825a2c15f16893166273852b0af52f5e5eb80ee859f) (ReplayFast.packedGroup 6 0x11766258381875a10ca14fc4751699084628685110af506160c28a9083d7155c56841a394ae068c4ad833b14c207ac14f81cb04222b64178833d13a5084619d8a6112b603b408c8211024a048c1c0429f8346256c19d8a6103d60a640768d3b053e0c0c22e832105e2046408a84bb02f6117c2f382548977009425e445d867617dc25d845d0f3512f608c8ac08977068c2d0859b0f691176076895b03720cec53082dd0f2619ec22e84bb097a07ac69d83110bc21f6222ec5bb0d821afc34986550b92118c22e44bd897a19ee0d18796897b1e4c2dd82990676256c53081eb053e049469d831105ba06e4076867b097a17242e384cf08c606e422e868f16f2116c22f85ff032e163425a85e10f5512f63c982990676256c53081eb053e049469d81a3037203b43598693097a2b5c22e836b099e04642308ad9038e27ec2c0869711562c440bd8a53814233b24fdc3ad151e122a455c8ab063e1a5a48ec3ad15011d3e5398a3b0979084619d8a61022204644ad81eb053203b4187829f0afa08441c04713923a203410b89248703072c1c08cb888bb12f41b5845e83470cec14c80e114c2256c0f589fb0676068c68e8490841f187c06e41a392b60a6419d820f01da2f840708c491802117468987490e1a068c3c8445d841e0cec14c895b0372323c0768be11802038462485a913a62b6c52a8439024a10ec00c81c703961e54142845d0e261ca4649874e88bb11745394a3d8e4a09b4386445d8b761b2c3498ad7147a133c5188790841f083c19d80ed17c20cb2107c299067629840768a53144e2d2c107858d0b9e1172691c32d144d068e06481a31135344e2738a30992703246ad4c8f9b3a1e6a14fcc2f053e073a185cd130615083e091812512b60cec53081eb0606083c1c08d3a991b142464749fb81da323423a89e10b1a10e42e989fb15e2324a550c399154131ce2678c729a372e142c94d0f937226bc1f28874999720bc48a8137118128a62a68a28949f2974527458594ba16146c44cc18aba07345968b34898f13742634c2d8b52274a5c1c29b0b25283e22488f293af015402c853100690fa61d18a0f08620fa428a4145862a011c0a289d696db03243f74b33984e2ed2179c54f05e505b6169816d05ad23de5268a6e8be7053443345ef876a343a2c2c3a3071114062de85f2879b0ef403783fe878f0f3428083c685e723dc2c2858705e516162f7858511ed2cb626684c906a60e1214fc29f041e0c3a2d1c0d1183a2db2292c5250b452b9e18f8ceb05262ccc6168ae695db0cd42f949f782ee00e40bd45b1883230622d6c33d1a3503360f380cc8b2b2efc2d644d3876a362a1a3c4d709a61eb219ec5b10b5a2bb41a38349067a368428f85950e4a1b8c4fb876894d7154c5354aed8bee16b251ac12b05fe2ffa4fbc33113ed16b62d6879a93ab16e44ea48ab812e093c691454589ae15141368a34903f22ac40f46238aaa0fda2f6c46f0f1d16b62d685b18b621e622d6c5ed0b5a16d46d0851f0b2a167c59686bf065e188c3c945ed8b5a16d46d0851f0b2a17b41978b2c8bdb36842f686bf0b3d17b62c785ad0b6a36842ca865519822bb46b185ec95db153c39246238caa1a442d68da10b1e35043118aec8a430ecc2904b6988ca2da2282c12b1712081411d42158a0a085233ec3831aee2c2c5b180eb149119ae335867c888313ec2c0435b86b610dc22049dd8b1a1182220c465088118962a683b31705113e330862481ab03540dc8ccb089d1bfe26886fe8b5b16b43cb46bb88122f7c35d89dc9b53331c2494da78a9e17b2322c54f03fe0ccc18b864519fd36962c689e09b470df42304c758a4a31d26d0c5b30f21367e04a80729b3b0d0c2fb47338a8615143994d9b8f2e135c3c84a7f89ce160210ac215079513b629584e718b22b34276857914fe17526ccc0a10515190e1d786429a9721d40a888f2945316d42f643a581da158c038834513ca05ec6a58a29038e07041d28b791496116c01f83770b22098434682d4874b045c01483a51b2f0eb41fc4a29868a28a45268ca106fa08345c24d4b80e2158c05180a11a952ede1bb83f88c5b003c009812e834b074c0d2461d8c3a18b45db4d95805a01726c9c5cf08a6164a065c10f0195364604e828a9b1b0d743e94d7580ae2dfc108830c819f003400e80ce9a6f105c2aa8a6a8d4f082c3534d1f8a5e363267fc5a11a6d2fee29a8cfe8def083c5fd46eb8b7a35d225ec5bb09791abe2978d1e85571694357419b83360aaa152c59d054913fe00f84fe8dab1bac37b89f10da9363e3a48c9f0e193636213857e9b17105c1fb4d87804a361a6c4c07113d1361e00e84309b0b0d6c2678a869b071d4438e826d0e051c6638c8c9f0eb9303e2988557181d360603480a69aff15042b54b2f8aaa2cba290c5210cdb153c0ff866c993f14ec64f4d7d89aa1a6a6bdc2791af314b45544d77870611826bac54d0be535ce4598899026a05044458b890fe505160a2864c9ae304ec4064d6f884e16026a1cad91486350c00c4d6d9656276a6b5c05b10cd334e66983f89ad307ec1368cf09acf08141414d658ac62cd26b1ca2b0b3d0aa6064831305512ad62aa8ab493b7166c4ed45dd8a321772506c1f514191a7614982bf01661a726b0c37d06b1332e66586749abf0c8450b850d0bbd35760fe8cef8766))) (q (q (ReplayFast.packedGroup 6 0x21ea4a9c09300511f8604380810fc106b616b8a0909b606b247cc0f7110121f607d887c91ab10143c048cd810602243ef487d81fe03cc46a410381ea040c43e434f869e0062424c5ab0961083e637820e83b321240ec81e303aa25620ecc84912a607644b0484983ae07940f0895490830a6456d46998fda050434c4805880a0f123f4c18f19522c1400b8ccc827704e409d87e88fdb20143f6483f919a23e40a888488487090c0ad814f02b220fa121c853029a052c42040038486000a47ec5d505ae17840cb84b6859f114c1674859826604c43f946338296210a2f4c8fd0c6621622bac6d903021d2a170c0f705c10f0e0b48b64858715d429d828a805f2efc5d0848d0d5616a425184a10bea17dc2ac85d70a1227f415985e9004201f404d809505860b2c58b8ac10b262b745848d0f0ee6244c1e1802f087e2a6a489c99d136e10fc460402f90da244c45c88eb01fe00ba1e1c83107862682617c19f15b12e865d085f6929707740f0894a982b30bc40d44ed8b5613b21e2c3c50d952cd623a84a6878b146c32d8661078a36142b54a33948628ca595c1150146190a156c33d055922462ae8b348d07088411682548cbb0f745c4419b895a066c67d85928907045c2414633829a2242155cd5916562da206bc2f5139a1402005c00b01ad08561ae86830c66197415583c7042a15a460a4cbd997a00a26cac899111604cc3f94d8b93ee04ba6c4c17d02ee02540144d7783da00a22c5c8c702622502222c4370b1611126b5c5a91a4f1b14247492d8286050444a48af8842106c0144499893226e2411c823115e04f449648c3920624542b4891a8cbf349c2e942a98cbe0aa2082c0fd020a230a5c0c3131701358e5cf8a091789358619e82e70ba9341e20f84a685ef07fc19982f698c3041c1934c19802e004c21e4be38b5a0cf401181f1189a0aea5e2c29105ce0af258dc13f101929be059812884cb15741058339039a2d4c0e98a6f00720992565c02516352a6e3f983c3118107e60f981f9057916162c283450a2629240e38ca0841b0734106473d8a8e150439e43e786e20f9a30ec16508bd06ee285850f07a600d4630405d8b56164a001c1d50c3a184c02e8001000606ea106c55b099a0dfc038834504ca08341048b850032039c5a34a8d83de0ae2334c4db0b56175231ec5a909ba2a9c5fb86b70ba60eb408c86a28897131c26e836b0ba6118c2254443864634dc32981f7151a0a0a154c6690c7a169c06482a917c6110a0f3c1e71a0d15ce2a8852d0a2913864fb8b848847108c60c43ff838a138454d43cd8ab629141c186c3039607b41e6867d15b20ef458583ff075e026401d802915c22f1456585350ae519f63618a4503da072c1c1855b0cfa11646bb80eb021a292448e83fe879b03b41e68ad908c115b6136856c9ab7139c2bc4d4188ea2b32227c44f028d34ee21782810b01344e5d482bc830f061c0c4802894771a6c51d8ae29a13128459c4c3785fe0ca21dfc041077d2cb60c38aba8d7b30dc2f445458d7a05740aa88d88a07165c2a242158a060852066c33d01991c8619b8720961b143c5964aed8a9a2bb22d8c3b50b610aa62d382a895a302645864665871a2b42039c09700e5074e19c8664832b074c0ca4b1988723582399c5410e652bae03f8d948afb0a742be4689867a2c6215cc33d05710afe19e82be85770cf415d41118222044c2ed45a58b4a1a222cac59515d5277e19e89de983f0c5460f469d867a1a725acc3371ad50aa614682a88b67169c5ac43ab8b660eaa67dc35118cd322e1148c8a997325044c8815510e92dae18e831b0e0523be2d38b6a91db23b41f288ee94c7016c5314ba382262e8a52fc32b065a0c0415ec33d057928765c28a4c86e7287452f40058c2a196402f800506e52c361f78074958b174c56281f916192cee16c8b3b05a92bde0388563067e2bda649c5b50b761f524c9c11313251886173833d05322b9415e831f14110b860eb82e10c42037210cc51d03f609b410c4c8f88ea0a7c1d280ed1a4e2d32632c011002a04ba5ccc0991731229629e8207009e08e244ec029025a07dc2ea46a3814a1a8c09685d486a70d4c632424d85aa093416b4837906e227412388a4990b144c1f04c4597a2123a435c46f118905c60b8886a97270cf45c94c2f826e240a5c0c28d170130ae2968c018b5217a2179c33305e5131e2a884c685e707fc17948d794561772469c5410a32160a332c20b16a60a6452c81cd19421992448c15711ad214e47c885311a51aee28c86ba910b14f411c47ed8fda22440998884944b0dc45124b4d81da116c5608591168d2b5e04c8ad6969707b41d384c309f12d1603b8011001e00ec01e8a0b1a120e1a150c123054230ba56bc3a307de10c24ccc72d0e430cd4390499396e20cf4626417193320f944c9407382e209440394ad1869a0dca0ddc1bb01ad295604b8a54888b10dc22244a5894a3212320c109168918be317864095470f6464a4a819856014a530c10f191106460b2819094ab09446224a19813627ee08a8cfa92b702544fe48ab822a335a3ecc023031502be04a80ae8f67045c55145c98b921eca3dac11514311eae22486788e2f0ac44e546b3813a00a2347c1ed039d19ee084818a8bc3008400f84f88b931cb413687168af707bc0da44bd8942063225dc3b109f1) (ReplayFast.packedGroup 6 0x2a61f68d18803700044ce80070ace11740a483ad189610d41ea83d7091604341f18c6d186218c422383f107de006c1f583031aae02a404487f70202306c30f8659118e199409e882a8113022446c401b8ffe02243fa4007933a159c1d68001189610d41ea848b021a11743618c6d186218c400d80c309222a1c58b80ff000d030e2b3899d075a18c40008c6d1862312c22e848b021a006c21a83d50d8612445438151000f1354003894280370eb421a801b07e20f5458c83d7076a0fac570803b0c761a9c1048ad900320c9c14b80c280030004252899c800b2a44002861e800300044a040d983be07940ec82c1128d000600080f501b100b609380fb103625ac4b3802d10c5049e41a89b1134a00b443b40fb8726078c080812701f61fcc45c883b005b1994016861700bd049e30589f30bfa184c32b805f0cca21b207ac99d00021154319844707820f544d780f5137e25cc1c981e3011a17f430386570c12049c4d141bd905604f445c4127869a2eac1ba4101917a04f441640f588a604042e78b8c81b3125459886b6800318cc23c8567088e2ab4000885111b218c424783d501b2022640688991286249449c80f31522078c0448aa080032ab42b3899d091e000406cc149175e006e1eb838107e200e41f58ad1060611842c68126800326742b3848f08f218c43198bbb0002002646088a680030f5c1ea884908f218cc22385670c620004003c835027a2322000c08d01ea159c31883d50782078c5fd87f311720e6400d86070bfa183c30886090c320364000800700120124620835f042609b444d84d1141206f44504bfb81ea2a4409e861f18e220aa5ddc6330fed2ab631984791776159c428863115592eee319856708f2267431887fe8c6718cc5b844cb899615921acc45308aa0d645c24baf9a96250251fc1e9147d0b0e0fb82c28c7b010409744238aaa108a2b6c52d0c79147628e856c8a8b07842a24ba18ba231a2081c0fb02050d861db836089a715542694b1987762c622cac3450b291a8e1d686a29203044c50842179002085c48049519066085c4a84b31858e364a4cccb3102551c860df82d68663266439083310ee12e162298d1a911b164416a4035806a22325b2c453020d2c7e0bc82cb02e92c160bd80b900312a6e54d817496032ea40ba49fd87f211540ba49c3938617542778cfb13f92bae11c87af0a220fea56dcbbb180a10e42304aaf961231742304aab814610ca17dc2fb18c109766bb825c9537038c22a8d97091527f6602846093f304941818301185e2f6a4e1c58d138611820d6c345052206b45e249f589b62fec1c3438181320e024f4c32319f1279e55283f893772a4430d861f0c221854694826d15d515a64d2856912cd26a6060803318ee0c8c097488d911a014a4cec9b9175e25ca3bcc9e71866315c1fa83b51ac90b4e5c282d284eb09dc13a80288817102c3bc43bd877a010a0cec00f033a27d20a5c9411232052c4794959818204a2370cd0f0dc1214e429892492ab163c16b4085810a02444314949971205d2490c92110a11fde3fb813d110125160ee81d7128923360b78ae880ff233403f492f827e1fca1c9c39907262652080c0fb020222a242cc5a909251ffe42c87ff027a222a491c315062e1c52490c8b1027a225a48acb1713dd230609e881a905f24f4417813d118115a62b4899c91eb04c409f8908911b14f4112851490d32144461886902622232466c08d119923a66ca88e9155523c609b8139104d08ee29e823a91d33654098813d1001237e47a88df0ad223c246ac53d040608e23bcc8d50ef1234662a85d49197027444e48a3914623fc46c8159126d22c640d88350ad220ba451c8a3121e054c46748a3829e2c0244bc8a7119215a44604633867a0ac42ea45e98456338a0a8c5e90c66213c0a888ce8c670534319488f812e2272446c8a70ad22322441c2e9170a17546bb82d690f724f44608131122921a646188510262230242ac4e50051214e4538131120521464fc8924902b130c16b48038b220b5a3f5c803102a1fac0a088a29007248440181431119205609e813f102920f62868c8484c309846038c848fe30a4c6ba42338fe208ca412c2ff06551fe614882ba890f008400e848687530ea41a88c968fdb08b45574699821a2f5a09dc6990fda04ec3fc88828fe31fc4412813d1161202e189831b0edd201e06082ff1aad14262858b1e854f14246a44233925e225c0a1880a81ef20f407b4223844608ca0d2c2a703491f8e05380288fc30a4415e47af8a16342a3d4c22705091e962998ccc8dfb2e442c94087810e1bf207bc7e310f203dc44747738f5e1e943d446ff94920fda043c08d010d1bf604380910112201a37dc15311691b4636b826d0da1102e204840b0ee5135637f86fd09aa1bea121c7e104851bfe26b86fe8f5f135c3d7484789fa13d40f98d14907f0fe41dd83888487214c121884702ba232a41ec0fb10f5205e17d85928a8b07740f2894881ff1514434893702a223a207ec0fd01fe25e23f1c0fd01f603cc46847e1848620fc0aa815310790ade15b89bb072626a215bc39d071e26c2045c1ef03ea0ada043c08b010e023c40b408b9006022c49147df949227a203fc7e110a201fc401408181021f8c04580850fbd1f8e403807f10a90206043808f01021f8a43dc10101ea)) (q (ReplayFast.packedGroup 6 0xae0008bed092211ec4c9803508f21794447806307f211542b385e701761ea41be88cb076a0f8464b85d101ee0f04142821301020f8c223814913fa27a4015804901ba1fdc46c40498c36187c30886150092017c3f240bb891e0ed412585ee810f021c4544063817612442b38001009a0c945b8822b17da00d4031840b105d018e05d856700020134248832516e20c8c1158bed01ea159c00084910bce02ec0618bed01fe33d4127824b00da018a07fc4910bca00042f38bed04a2094c4038b7c81872d5456f848a817712442f280350002159c06186b70d0a02ec53685f50bee1ea446883a9188902ee24780c31ac212442f2856700022fb423d8479111e030c07f80bb0bce043444e8275064e1bdc4e98b5319320d5c1d48bf8821b124406186b70ace00045f6847b08f21794447868501fe264c142832301e903fe2f286b70bce33d416588d105920d140ba84510996201a07ac12b11d1030e00081f708f611e44c98bed0d66006e00d8940817700044c98bed162e02a62c5891880c70edc50e404d89ee312c53b848a806b159c00083ad18162ef41da849100c60eb401a804d0915023612482530a29018e27b8d6516a9013623d86a2806b16a4245400385d60904122885e8003123c01a80010006045c64e85cb032603040c681631202174424885e7145a0c040978c650c7a2c740268b8b01e900161c78004809b14f44528b8b163900d6001818d091e000c0008117032600d400f83b101da362201ac0030922000408b8c9d006a159c0c985e1012a2e94252802f0bce24040b3808d08c210ec031811703260ec4252801f197a16440b38567193a172c2e8804d07a223f4521408d812a0ec42288bdb05f6023458e83b515a9023650d84ad15d5018e4d98ad903562352026c591163a341415e8327067e0bf42b28b24806b123c02680010006045c64e8193012a2e9425284e50ba219a448083b10ace2ca4031850f076e0ee4046845115b2343c5e78197006a1ebc4a88708811b172c68d404d80060106076818c806b30544534007800e05640ad8844800f213c0ae88ce8007001c01a8001000632740868119146900d624780030ace00041d88c9d004613f408681190d02312c00385350922179406080350a6a27dc0978d430606280c5ea8d2a806b201c25f84c10175001e24785670002000c1d88c9d004613f40038041021a2ec4318815118960f7c1e98035097e156c37040418002000c2b380070762312c64e848f004604341ef83d309fa00d42ae855b1a49001e0018001076230c44744003800e03b400180410002001c2e5804d02f60bfc0198cf88113220447088eb11b623741ca81a4809b000c02080010b96024c4d484908007123c2b38001000e010402680890782313c0a484470006030a044c0890701000e02680010ba2010462780f7000e172c2e08567088e1fdc054838102f6159c1c08c4f00120f5c0a4880700060d2412b84c10ac9000e046800281530f5c2e585d108f60ec420c80891aee05ec17f80a9017711842c8816c800702ec09e881300061f92044c3b108f610646bb83d70b9624741f881f313f23462026c04d091d021e09e881c809b00041d8847b0ba2001c0208c4f009a021c07b8149088e022449e89251132249c46c8a9103c2187c306840d080e1e0205dc8a905c22282044c041189e006a026c3b51b0200a40f989c307c2179c29e8a5e8083001c020804d18ae05d2026c001076201042e5800708f60f741ef83d302ee05d40498031006a09646148b19110500b665c86df0db21b9c372864f0dad001e24780010b9617441d88567000e00b41eb80bb09f201344ac8c83098212fc0448453133102ee00085cb120200b41eb85670ba207cc5d6804d12b2229464183ed0176114c4e980f5978a0c9a05dc1ed0113200c230404d805a159c0008901076218c4474402d8002172c23d83b1005a013400380010ace0ec401684f90b9611ec032845308aa00a42488b2916ca274c2c98b91064e063c02888a500f6029a032c14b0dc5010648088e8805b00042e5804108a6266400085cb0082114c0f9849116ca02ec4e98593064e0a6c4528a4306b20f7401640418002172c020806517620544371406580662562020c0010b96240400388e912b22b6c02083e10bce1242031c49115b6179c1f0402d805a2502026c959006603fa003c00109de172c23d83b1000e254c014804d12b2018c229845506c20192031c0010b96001c27783b108f614d41ee84b7046200a4026895907b2254c0a8806301121b82031c9930bde1b4442940078a6a000426d84ef0b96174423d83b10ace03d42298455000e00a41b08063123a10640328959059e320c168825b0ac90196229849116ca274c5c289b3064d018e23d8029014e2e14032806281eb00042e583b109b603d44c985d111d2256400883870922118448a888c81ff256401c87e281eb0004277847b076203d420c802881eb000427780f501f7264c47440f58b9611ec1d880290182029c03281288187249444c880d11b226ec42d40898b960ec422882ad13e9018e22982cf170a2e0c031803b0aca0dca016c8330266246200dc8c7027a20ca003c2cf0bed0006000899d075a30c42b38631088e312c22e8c6d091610d41f1810d07ae0f54003814900362a6c03f817b05fe022424885e5005a) (ReplayFast.packedGroup 6 0x31c08f8747193e1c2a08fc3330dd61b2c3bb85210f21031e3a28c9f0e11002e3bf87850016153c19985bd086e1bac5c086cb018e1d7c3df8c9f1aba1c6a063c3330dd61b2c2a785a9018e14846ae87191856047c64f871109ce358208fc3270eb622fc25640c78d92141c2de87bd0eb2112c17384850f75002e2cd85b5066610dc20186eb0242047c36486c70ca2141c35289db13aa113414780c706de002a0d7c48d09d606bc39d87330e5e1ce439885170766101451483c50e6d06be0d7879a89db18e41e441af8e661ddc19987970efe06bc60483b3100906be28d8333035e0ecc2768c090dd61f2a276c66d0d9506be3e381af0f8913ae3cd87250b5213ac188831516861c32275c33303fe1dfc3bb851b0c4913a6498882702662422219cd730866208a05dc33d01750bbe2b182ef0386061a0ecc1d90f3113962aa89d689c30f4c0c384c986f2138c68844b79526129a1e9c4e507a50bce1a2807102f212dc0bd41c38386139426441d983b2157c17944d386a62aca179c79b05e61da2268c4d309250bce26882f289ab107c0388c8d165a0bec20e81ac89a307642688d310925134e2aa85b1083e2cb405e8d3689a31914392445d89be117225cc5970b8902ee05d85d685e70bcc3b8876d0a82146425c84cb8d8e17fc5ef44b9946e1d9a23cc4790f2d12de63280b90b090bce0ec82f30f1d126e2ad833d1ac22ce458184e508fe0ede01485b109250bce3cd82f319ca124a179c795062e1464179872483b30edc69083b70f1e126c3cc87690f361e143bf831703b212dc033c291068a2f846b080e11752139c27880671ac507661a2877f062e0ca425b8557159e1e4c25c877703b22fca25cc54d0aae1d242768525195e1b046ae870c89371e6424d87690f361dfc18b84b7892a1e5a24dc78f076e1da424d879a895b139c5668d3b1525126e24d86450e69126e3bf85bd092614bc2138bf70932358426787250b7a34f43658d030f2512663928b810e9112565148a2b16ad0b7616e85b288070ccc201448586e212e21dbcbbf076d11be2dd85190a8e1212236c46d187d03563c9874906e203521dbc7850f361e641db876d0eca2b8c2d088d6876f0c5c2de83b70a3215042c1858708dd0ede1db878281ab16fc5cf80d517c1122e35786a109a5101e19984068887110c61542db99ba0b6a0ecc4cf1475019e1a2827900ce076223dc5bd0a3e160a23cc5190b2e15042c142f78666355417b446f8b4210dc3438cfe88bb0de468844518b562f92220cbcd00b110d61058d6683cb07942bf443382862c6a215c55704f2330a098c8b3126204c4484440b88161e72201c4030dd510665b888e8881b313c00d43df87be208a203cb5d0807273417b43f1868a05e2004c00912490fae463813f12810f7e496892f10110f4e0e28b9487a3142c2878578876f2b8c5158cfe875b301c53340d98a8a03644a681db12c10e4e081887d1125075e0eb81e112ad078e205878308061dea06cc1e301b10d1e3b987a7068e1ec20d9c1f103650dd61c9840906e90ea6012801d08650e4e2328788871f12644a0437386620dca1c0c4eb09d200a217ec1990af5056e17e815b12650dd6232877c82b70bf447d815b10ad0bee1ba82fb19210dd62aa83fb1922137441f437390ce24340ab88e686c31374347435f8b221c821acc9550bad0d361a6814f0be50d36486815510990c9647f885b02b624da17ec2fd1216053443242fd829e055442541539322054c47942fb874e0fe2177c4e306f22c1a176c62d0369027e04f8b8885d7008427f42e185360172168c46508de1e2a167cb75062a1c0a156c66b09350a5e3d0831b0e9502ee17780ba84ff2dac38a83190ea909ee4918707063a1dba136c0bd0ba50976101801884b706a42d6425995ba32f212bc50b0a1e15fa128c3f500ae325401b83fa84972f4468c4249975223a2121c919106604dc46342418e4e1d2c3d18d4f0ed50826028842b005907962a880490881077e0078cbb00ed046608c869683b30804607855704b905b637d887e8187078c0f0897a80930ec41d68580805b14bc061402b82da00ac23d8479005a12442d48bed009207644478baf0de905b601684910b5200ac5f6847b08f2223c0b6810d19ea114c40b41d988a6274a024c1a3005b00b45328048805b00ac23d8479009206ac016802b009212443d9812b064e16a45b2847b08f2223c371889d048609f41a5402d88f211ec01580490356264c01641ad84f609f401441ab84fe0a0401441a589c20b52015c02b031a1e3c0b6cafb0dc5049e2ab834a8057068c015410d82f60bfc0ba40ff8b762be453940678aae019c59b40f5879e15fa061cbd10afd02ee176802880c703243a1402b8092124424789930b5214b423d8479005a0c940158581042217541ec842b182500ae29684e7017a10ac028802b182d00b6016832680bf0324463404980021e5201acc9f005b03b41738d61035a2f82015cbd10a2230f411c400180c61aac03180010ace00ac02680c30c76123a015c00108f611e424885e5111e179c5f68063006a159c18880bb13ce0fe43d482850b220e0c1be8325064600ac1b184b70d62234454a802c8057124423c847b0bca000401a888f00c60fe444e801f0ace179c05d828506460df41c184550f52232c1da83e1192e1744015834b1675)))) (q (q (q (ReplayFast.packedGroup 6 0x70403882190f0a0c9c615874902261e6210cc7850b7a14bc1da86a7088609fc11987030eaa086438e42338f3216f459186b91382369c392407182e607043cd8251046601c43c242518aaa0ed461587ed0ca501c603887488467155434a41c183821e1210cc54f0cc50706063879b0f2a1d246ac80d581aa1b220d3c27f065a262a0bcc52b1ab505ce0638497091d04964058741062e1d52038c7990b7a2c8c35c89c10ed217c424c832f00e219ca08fc11f0e821d5418b898a823f0ca4405898a82272c8c35f80d58ca223ba05bc0d50eed01de06381c900161e3c673848d024a01dc5bf8c1d023e1dda03bc1c90bca179c3c7848d001602dc0bc8173091a179c2f2817911d218d406980d1003a00341508077022505e602b8059192a17a453a8011001e008400f85810aa214fc27d40b783921e3c2468179016d047e3868749008e2db205bc1c900161e3c246811f01a202dc61640d58e1a03543a4417996ce05ce6108242824b17942468ce70622049408d87950efe1c343a487770792011c064844e824b02d40928b670485049605a811f895223a2089c33b02e5031e0e4800b018e0cec6af40c78f1e002c06381c881c30a1c2bc40c781c2044c20f852d0aaa35e40638579023e07dc092830b0505049620f85550a5a15e468e8b6f140a05bc269411381c2044c2468a5700ae07040bc4113864608145a48d1d16de12344f785a302c6047c27a8347171208ca070c55b01c2049420f852d1af215e408f81f709be10d40c3802918f6129c0898c35034e074c14141a7864610ca092c0e10ab604942468251041a05e614287950e1a1ddc51e8d32824b156c19182050a762dbc24689ef0a2a048c092823d05820eec00c8b95099a069c66240e18ab612345a4856d099205e4128828506760a6407083d309c222bc6c08028839303fc2af81d881ff03fc3cc41c1945e0a141508af70382071c668825883430a144b940ff81fe1e3c0ec800b03921e6c0d0841f0616002c0ec878f04d20bbc19d8b1104321c92134c33b1622107c26c8da884331c340fd854f0a4e0c742aa841f067a0a8c3c2879705e61ddc2cb847b0d821afc02387910c6e195410d84b304d609a426782d28343072419d8b11051e0cec588833d0e1a0c742f186b9138206843958d590e45068618e85e30d722704360865b0c6e153c51b878b0f12140c10c8d690a3a1e1c0d08c730ee90c2e10582a100e22bdc0e38c8d165d0b4e2dc85970972171c235846c851f0a845178af70382071c27b88af04b3292452e41c986760a4c0708b9f067a358459c849b03da0ec4457825881ff03fc3cc4119802e0e2207fc1c90f1e0764005879b01fe107c2aa835307fe117419d829914ae0a3c0c3830b15520de425381230776292408c81cb05a503fe3c2879501fe16f423c437987f6281452741c98f1e0764268879b06f207243ca437983b2002c2ad84c906760a6407083d3076d0d4e07f835305de1c943c987970eee152c63a4353867e33244e442ef8aaa2ae4245869507e9072607f846f0f2505e6150833f00e22bdc17781c902f20494582837f0fbd0c6e45786fe83b32efc0ec428f8a1a14c469141d98f321e6c00581d90efe1e1457185a10d8e17fc1478afd0e190a3e573828e85e72dcc386428f8b3e1e420ecc79b0f0a1dfc3a48ae30d8e17fc591412184f2155c68f40ff86361d22005c00b0ed1031e07f8d788017002c2af878f03b2031c00540ff953a07dc20f841d01fe2cb40d540c78f36031c20f852d0aaa35e454e81f7024203fc08f828300e2339452e8ab304a2144c1a983790986061c65084a7132610cc47485e5100d04866bc8c9f04f20a3c3c240c7818e1e5207fca9d083e135420e8ab1165a02f465e83530845031e2468121018e0cf42b387970f0a119c21b87770d161e4429982f300e203fc10684a319a50bce17981210f2e1e142338567147a0a1408f897100b2128440d8925001204cc627890286df0c5438642f3993e031a090c48d018e327c0908b39041a128417942a998ca2faa090c567147a0a1459c84a11326214c5bf8008818f031c3c240d593e21e42063c1210f3610dc3cb80d5018d04863cd848d0b520484193828f180201c42b180b5191a094421084a3086504862de85a90a762d0c1888121051e359466780710942128c177883f07f20e9c2e9428f8b7a1262090c11b080e1c942b18d18823f121c57840ff841a0bca06ac749051a167407f40c7818e16e43cd874917021e4c1068724818f1f743af87d50b7a2e04106873880cf3584193400b8ed22efc0ec878f0f361e1400580c701aa019c3bf848d193e1e5c3bb870d0766047c0fe85290f260dc4680867513a9019e033879481ab031c00580d50efe1e1457186cb0d26048206ac77f0f0a10dc2a082a3068a047c06a41af89da33c2063c7850e92002c06381af051a03245418796835f12340d787cd035e1d840d7828d0192169c3ed87c10aae30ac2b683270fae09e42df8c591b1a1112063c79b00161dfc3c281af0f2e17ec063848d05521c143ac828f0ebd0aa606482a91ada29a2154c7bf0e3607f44f883e70fa21f5429985af0fd10a3e5348a23079106be3c287490b52169c21b828d0b7a0aa2090c7971afa1e4c08fc18f19520d545c940c799821e4a005c7250f3612340d7814900160c44189831513de) (ReplayFast.packedGroup 6 0x14f403740558c5a2de200cc32907bd00260ce81ce800b155c0d68bc0800301c400080050012058c250828e8013000400284a100e2047c00080ed04b2001400480550afa068c525834f051e116c1bb803702d2061c19383bd06be006202ac4a1089a14ec1f1849701da111c525834f08b60ddc037848d1686128c2c88b09030e17a454581d103da0a9c168805500d2230c44b88df015a0242034c0691225021e21f89b680d30214209400980e20964004824280ab03f447c40379686113a004c0710002001408f84a103122efc076834f08be0a3c22d848d068a164421c805516ce2a2c01b853b16860d1c11a84a3045607742b2400580e203b40008259023e110c0d18447029203dc0448c650c5a06941a2816f000a12340478473196e027c1ef8087093e00c419385e70bca20bc4f38081196a084c68c82cd00121554034884701b9027e0d1862d19fa2e2404f80bf003e32d40e78a8a811f123407684a714962bc45bc809f083e10cc01f85e707d10016044807101da00040d18c65034a05bc12c80f7023e111c0a4808f07be021c19385e7091a17941098d1901b211cc24f8cb7105e02040188005154a0e1c1668009097e01a406ec22712410016040882f000a343c3fb810101ba0ff462d40d981da129c22f845b07460e1c2c884c51515023e0008071034602243168c65023603b412c80f7092e047c22381490066112c67e8b79017e10ec2398477151611841c384c5038a00a404e8051077e08d41f58184811301c40768001023e05d4222845c800301c4000808902c60a3c08f81e31579022603880ed000230345d98bbf0346047c22381e301120e941e68b3b065e05a46108abd14960d3c22d836b06fa349c2c883270bce2a2c24781b9039e281c0cb83b5157214544e28ba709fa0fb41b288d501b20b441f980f1011e225c46f80ab0123036c042840312dd023e3d887ad0f1e0d243b1886a811300046108071023e090c0768bb303462e941a7845f08b62b046938591064e179c1128a8b0376282a004c031072a084c04383df01ee05241668069044e00240eb827280d325141078088806306f449c400180e203b40008031003601c408f81e3023e0004019807101da00c407b81a3088e05243168cfd16f203045908c4b0b5e06dc1f585e5011e25d2018c2470b32116a000c071034603b408f817702ea0d1422e828706fe024c62b83e30a760f040f183cd04b215f407b840f00620f6414d820300d221ec5458255033e065c0df845f13ba214c11b894b138a000404884bb056e104222ec07104b223a2227c1c102e511362468b66889712345bf444985fe0c9a222c48d18ad110e23a8b3c884716a4600802b0bad078e2d485d70056349a0a0c1c103c6261209ac1351ae223fa09ac135028220021bfc32703820dfc0984421924e2414099881c83bb16042bf83a70aa20e1a047c3df026224c447288b3129e321c32e8a9103ba26144c0861f011e31ba20ec989116610fc4c042a7915225e421f8976810f021c493403182ea00c400c41859262258c47281851aa5047e03882a700e2068c08f440f9592249a205c13f1261102664383de880f23d409c88fe827f231c09f898a827b04f44624405826a222a201c08310e10f9e551838e800b24f444c893b10b623646878004848f163405a4003800625944ab824710c50f26625838e878b11d456343bb808e20621dbc50d153d0e7e2aa8c8d0afd0e5e1c8839713290e7648b813310610e661a782d2872709e43f3406981da0a1c0ba8c7b00d213921c4c4c30d1d0906120879e86ff034c068801d0c510de62a882d286b7204444f813d123d0b4e0d18d188207040c1694235844a08d428a4353902a176200cc01915b2368a037c06f04aa080c4f1434f8b1a116a1a4c73d148e16ec696434786f607140c3431d96fa01c218bc0ed01d10c2e0198c4b00a50b4e43e839301f221e2168c2d305a226d41cc899685a70e6c16942f38f5e14f445288d5069e0f82177c493114a235456c40e993ee03a2130cbd104c1094e04e825318690b4e1ca839d133d0b461cb839f133509461cd840f0cee09420cfcc9b147e067a167c897027e2142135c26b125503a63168b7901d204ba156c4db10910aae09d82a783460ca2150c4e310a90a1e076828702ed0a3e0768b7714590a1e07683451a4906760cb819c850731941c383a31436092a135c8ad027a2082134c20315b1078e0f1840a84b3034c0688b7101bd09461cd84708467081429d82a70a12145210cc9870892238a0b9c173121107660878c4882e723c445941379596322206ac5bf144901c6038878480ef04dc48b40718e92035403b8071069217e43ca8409043103563a4807700e2035423485b90f362b8c21b817281ab01c403b81d901aa1eda0ecc07700e21e6c2de85a7019208cc155836b06e21e54263879281ab0354571407180e21dfa03bc1d900ee27bc3c7848d0016339c05b421988ca09420eccbbf04321d1c10c8755043201c40ec87570e8a2b8c36486c70d9a19442ff86030b3e1d3435d875104b21d4c2cb8469092a127409f8b6884b32a5c2d0835a84a30ab4477423391de19c44f5421980e21e6c3c2879916461ae45cb877e80e3157c03841c196ea0b3c3a04173854a1b22063ca3d0f2901c603880c7092e1204089c2d1137901c6063879b02e6)) (q (ReplayFast.packedGroup 6 0x2ce43a48313051a0bd404f86490f0a18fc16e844281a3008c06880fd891a1dda05ac323016901fe1908bcb00fd0346011848d02020c8c2f283210bce1c343a480b7008e03242538075891a01d407e801301a21fba07ecccd01fa1fba080cbcb13de02d403f80b6816b2f2c29d820516de08f435e801f03de141203fc9ef13be2d6a03acc8716de325201dc40900e1008e0808bbf004500de10c8982804704f425381010ab2008c05a812b09260f5421483cf084e0f5c1ec803b02221be4081807f00321084194832b0b862c5427a803680771fec03a803b04c5044612481508047129c080855914ca02d40958b390652124c21283d9004604ea05acd390201008e05a80d30b56008c27c8110827b1aac080c1010f31040e4748717003104062538141094e040424983d9029e0f54081800104b223a409e86e28207168420a840102061e542d085190bba1b0432d8d7f099e2c9c6cd41038fb61f243ee85190a861774360865b0ad6133c26b810282ab0ba42ed414f8852109405d8259082a000417485610bb60f1407282a1070e2904474410182021e6a09ecc87029e2ea405c813d07bd053e5d78039025202cc00d4141884e124a09ec129162e04d601c8cb881d703ac5bc411f868a0c5c528410d8a5e2fda081cb270fa504063ca85190f0a132c6ac40fd81a2034c00a802506c5022604486e281df2dfc62b805700b20544006801d01dd03de37786d313e21b6a07ac497039103a603885e911d1037e0b6889480f701ec1a6893481bb338c117825281b7163c2eb40d993a617341ac40d78886108a067c0ed1a5d02fe1408208815b15740e140ab843e0bf2052c58d1589027e19a80d6812f2ee4145402b88ea00aa048c1f30975023e1148bee80ef20c403b88c4811304743b44087921e24dc0998828810b2ffc19540818a5e03d428a407f873a24fa03dc32502aa053c427407985b60b52038c131080e101444c406980f6033c03c40438b022f0c2bf403d8aa213ea01bc835128604cc48d4019826a13a2000c071003200dc01e800100322ed4038809b006e028c08f85a90346010c193802b091e179c2e980ed08b610ec3da845f05e6066c12582590485010e08f803700e2000400c81a3176a025405185a9180230ac3628b43191a050201ec475031203b41a7845b0cbe2b1201bc03d00e200640008b33022a309434b80ed184e28044e582f103e2068c03484a113c20d3c2c88a4d13f605a401b85e7064e08e43d7804304062de2034c01900022ccc251811518a612840388c2501da00f42468aaf05a2272c1788c5703a21a5c2238069112e15a446f80f30156036c042808680d3000400c8b33022a1a5c2518c5300ab16043ca403d80e2000400c8b33022a0bc40f889cb0346314c194812501da12841a7845f096a301420e4019807a000400c807100d211d4239848d184e03b40d1805500fe179c2f2832718261444101820705a62b6462a817680ff01c4000801900d211d401e8b71091a309c076805507bd01a600c803d000201c4034800115de0062034c02b0b9e349a02acc57129100f603881a3024a0ca400c8b71081500660008071007a07d4076834f08be01fc25380a5074600a400c848d00aa174c1618577188e0fa202ac0ed08be0e8c052805507de2b042188b4d0a5a15441c98cec80ab03b458f805502f500660008071007a03b422f807f094e02941d18a0d00d2068c00c407f80e2000401e80ed069e01fc04b80810cbe0ba2040c491007a01fc04b8071000207d4076845f069e309434b81a301be349c193822704421a0c24781df15822d345218573051101fe0388001007a03b422f834f00d2111c58f817b13fe040c03f80550b82197c2e9845b0872349c224822d021a34642478c81097e0f041c7808115820f8c4178251106204f449f405581da0d3c6128c270d2e068c02a834516aa037c316803f19da14c41bc8b2f158101fe0008b1f13fe01c4076817b00d2027a01ec00100e200f404484a700fe0264047848d053e0ebc32180ed156e0fbc561843118722a9a047c07f0112129c038803d00d202440b7803902d62de40748bfd011e0cb2048c07104b201a4155408f869e117c22d8a99092610e417783cf178e088a03fc089094e125c0388001007a09642e08069088e023c2d4848d053e0ebc0768b1f17ce117c22d84391902068c081807f1a3214b429d85e70a6607043f58b4b04d60d6c40f81d51a19023e0448071007a0c7407684a7069e117c22d817b1532124c21c8c8107ae0f3c1838d18811301c4047808900d21172047c071007a01a4000831d092216a42e980ed08be116c0bd84390876349c17f8449025e14ec24788a51a32066c6408bd0807b01a40008071184a309c07681a308be116c1238091094e023c1f78b4d15822e6401c803b007a04ec19485e7091a15cc1f4408f812201c400080ed08b6091c6138c2500d205d40bd80ad0926068c31684a701da0f7c04785e7158210c42a88398815b123404fcc3707bd024603880ed08b6091c0d18069012223a40b78316812301c400080ed08b60d3c0d1824700d22efc00c8d27091e179c19383110872117c0ba817b00aa18b41cc8345114a3044048838f048102461ea8c810961022601c805480d301c4034806f8066015607681a300a901a603880ed050e05d422f83f518ae) (ReplayFast.packedGroup 6 0x202cc38302e2117a01ec08d0509008664a8ce300b229d42c08021003e00f20edc34b05220b9c6b08b3913262bcc5ee81f9125213e20eccb391326358a0e9c39713420e344d64025867a00920d6c1d30359075e2c68c4c831f0a440c741d18bd6066a011c49f0045064624f819080f30a7400980b900f107360fb80bd0515072658784408273243c09c88b682b3238c483815912fd02b605682a11526176a0e2cc7f02d6096c56c41c3876235da0b2c09502ca19ea0dfc01f0fb106f6693849083772e1c184419585be18bc0ca41b9849e2bd2079c0f307221eaa0c8c4a300e9063e5c98b9d031e06441068355070906ce1158b0f0d0a33b42ab8440835f36740aa40238946008a070c4170aaa14bc0708652835b15741058339039a23dc65441a59abe0d0c03f405f80be1d720d0c98b118e050c41940bb96e2308403a402581760094136419f8a5a0b9c06b419d8192222a0cdc3310c561b9a0c8c0ed168d061614a8ad882f70edc595821082ef031c0d0409f870605c404f845e82e30e0c0b840998a22143404c8ae081ef03dc3744175937a283c4d741318aae04c20b9c85d07ca257a0b8c6c3148a07b42ad8b630cfa049c21d84770635027e3618a4503da0394457809e82df21841f2896c82db362c0bb416b867a31fc2c9415b8a7a14541038268827b14d42db412f8166355a096c151175204f2093ca5907990486625802b13d904661d3838909860462086c1090321036e00580ff1abe000206cc8ed108502962ab8a8f035a15fa029c0a508ea014c6d28a98814b11d402985db017e04540528cd70b01029623a8053024d023e00a849280a7005442c808f002a3504278836909e6137453284750bae014c21d8439017e2cac35a8bc9014a124c04a852d1af215fc56083870aae0b2c06c811f0f91036608f81030dda0cdc39840bf88ea01d2047c4f109e6137423a81871a0e129c5618a8e80a711d42c982c708b5005602984f109e6109c2468015030e2cd407a4015811e014c27884f3084e04342978015096e129c00e84750b9617444c98bd7000a2cec016c8e9162e0f7a00ac08f00a613c427984e7084e04342508b3903b2005401482e902120d6406d802d049a3294121402d884e347c016855718ce005c347401589422ce40ec8ab5011e014c2738427021a14bc24680a11a3e0edc01685571436319c67d8c3d08b2005400b8a4104721ab41b0832d01b209ec0b9408f80a61234213808f09e612dc2538475003a027468f85530aae043407a80be811f014c27884f309ce109c086809b011e2a4c01482e90176076408483590d1e005c6338afe823f05c445d843f1355023e04d81211429021604e808e80a7014c2ed8085022a01d2042c0531ade109c0b58281010a2a642c689e103160112042cd6f00a6109c0b5828114d6123424b80ff0316129a029c4a108fa11fc23a84271ade29ac086848d092e021404e80ff035604b45408053023e003c0068cd905320932042c47f010a35840694085884e29ac23a848d092e03fc250847d08fe35bc1ef88e9162e310c0d5808508fa11fc23a8d6f0a5e15e42ab815b091a07d42e78a110d662f440b68011002a0d442c98d61065a0a64097813a82db325c1b28d610366004c21e82e082d735bc29785790aae129c0adca5314f5042e0858bd682ab123405a414f864200020a6c16319d5051e000800b05222a2a0a0c20704b904f644a8839029a2222098c3b704bd049e217842d02a9047e095832b04f604c205fca110b020edc53f84f30b96174405e8bd716760d2c14c811f13a62d3c67d830d017e0cb208fc299067a0b9c3108bd705ad046e5a78998822314ac1c085788207263c4c6843f116903462158cab15a619ca05bc3330e49027e2ad8b0b17e20e0c5b08cb2810f0a9435f4075808a2efc011c045004601d4683852d092e000419e8bf50016129c217842d052203b408f845f15820de41ff8175151e2d141728a8a80eb0114011848d010e000459c8497001603b422f811f05220cf424684a700ea2b5c0ba811b0f361e543b4879705ee1c92043c0010522021c0d1833b0642199c25489c7050a1ddc3cb870d018e1e1423383ba810f000464f832116b61fc465f8285094e021c6c38b8f018e1faa043caf1083602ea03ac311094e2d0c4f78ad7038205d42d68be305d90116011804501a2299424687770dc61da408e86ab14da1e543bf87250a36150c1d981ff00ea327c3a48313051a0be203ac72503fe1e54063870d06de06ba022c023013e01d4371812b0f3602dc3b48335023a327c3a480c906260a3417a864d14fa189c3678147008a040c3cb85b5010e273c1a58d7b0efd040e2b68a470f2502de246879b0a5a040c3b483350e1a276405b8a7d0d9e2d4452387bf0ada1eea05bc335023a04ac2b389d9008e14a40fe81450c96307c05b86610c6e10fc678821d07960f1c0ed866e82070c4459f81c0816f1ff462b8a75024e056a03ac023013e12343bb86e30f360444081848d016a1c3418c804701922fd429680b70f2e16bc080807509b216d43c98547027a2d4c392413d8a522d040fd86cb19de18dc3bf821b04ce35e2088c48d016a040c38689f1159a1e42081cbf50e9104065208ca50a7d027e01180d10f361b8c3b48795066a027c3cb8c090d8e191c4ec82f51b1d027e2a08769066a))) (q (q (ReplayFast.packedGroup 6 0x337c1b48afe800f08ac13b80dd01d2262c0c586e3027204240034047804610ac01bcc9f0176002c0aa812b06961d24044819b0192221a010c1150bad002e3cd800b0002327c2468d5f06422d6c3f88bf5067e048c0b18075050a031c61d87ea801701f40008c9f091a1e443868777008e0d74005852d006e00845c983671055002e3bb870d0ed20c54255804703fa148c24b800b0f2a150410a860507661dfc1d280b70b1101f6299807d0bbe1da403e8c9f0e1a008c07a84d901ee1e6c64987930a8e030430086e28183008c07a84d90a6601f42ef848d13de125c0058be91726030421c83ab055e079c0a340c18a66155c060827d0afd03d603e80f90a66177c07a81018256022448c40f980fa327c0bb40f58a66177c4f784970016323c067859501e901f607c848d0a6616bc0498149020202ec03e870d008e1dda03ec749019201f207cc093029202ec4f78323025603e40a48089033a1d0207cc093029227bc191812b01761d2408e819c817b042405e407d8fde01f41fa812c81ef139c002801481eb0abc51840f399be06fc27e40e782a62502071c3f9067a0b9c1488add09060d4a065c33d021204340b38a8507f2038c14880e7173e2b740e584c50195038e1fc837d067a115c0718c0302be05ac1f98b7b07f6144455f40f18526344a069c4531725032e1e98a49005202541fd40ab87ce23a2042c1990a29012607880cb010a012414980f1076e0c3450b858104ae0cf462782bb18c62a9431181a3067a315467080c3087623345af80a6810b0214069829301e203cc186851102f202ac15982b881e702140788c4f0195034e042829301a60cf40798c4f061a10d4420848681e703c4065408585260afc670808507bd03c6510833d004606f206dc2930d3a0c3206cc0c305ad034e0fa8a8c819701d41c7878e81870b8c1728028814b09ec05240c18aae0442052c32b131501f65b3883280bb045402e405f85fe262a00ac0150bb5016e25183e080af000466b8cdf037e062c1f980a3011e034c03e805b00ae27bc175806700bd015e02d807d01a6023c000818b0146337c0df83f3031a017466b84bd091a17942f3805705d6090c0008b1702563474080405b80fa00040c5809519be06fc0c68cd70a5a029402d809380021b8a02dcd790efe21d402d872480fb034c000818b19be06fc1f9805d19ae25f41218973012a028c03e800103c221d425e89bd012626e4082839b065a30dc10980c11321024e049898a8183091413840bd96ee0b5205aca710695026e00084bc812709fc0298124811f000402e808f0b52026a047c0d30002062c66f81bf07e6017466b80930926000404785ab013712f42eb408f8002028c0df8cdf0002023c65281b7110a069a049c0010107337c0df83f3048501760008cdf037e0fcc02e89cb0485017600081bf05e2024c00f8cdf07e6335c04180011482063404d83010606337c1b18365091a0f6c2d5805d065a08e468285d2810700046528093031a06fc178809b05fe0c0c0658cd70316028c041809519be0fcc25e80b5091a09845e8832d146614f44428079055a06da05ac2ff0bee00046528303092616a405a8c2d0f4a179c2e983570a2a17842ad855d098212fc05e87010e5e1c7c4f88736817b02f400080c1023e03da060c337020502f62e4883701921d8200fc02b0b9e007a04dc0010255024e000812b0002335c0df82f119be0fcc0c580a3031a020c6708053018e25ca047c83d14820d92041c01517421602033c8971162050c4c54009840a329c10280531aa232b40b1809b0316045c0788a19194606fc611830518d60b5c6708bcd0d12314401982c10012065c26284c116f2007c4b984af12fa21d406186a90106074c50f40578d5226743d84053840a08ec1198492803f04ac5a789d2802b01d40298015083e007c050809505f5007e2aa841f022a02f40c583d114ba019a00ac075022a005400f84930b5209b201bc053092e03d402b8c2a803f01d40508189012a007c02980750946160426e838b0dc1007e01b807501420254251801f026216042e6818900a6042c2e084dd071601f453282b3011e133c24b89ab01b222ec07c80930182036c0b780f303aa05ca06dc969134e25740ea839b0cf103062a483710d3621bc348815d0d921402049c78d14c61cb2047c0750142128c2c085cd0312014c08584dd071605d43be403780ea028404a84a3003e04c42c085cd0312014c08584dd071629fc53282b3002a023c01b81750f8500de01b873f10e61f3a01bc03718aa0d9c08f403796b21ca200fc075094602842c0818900a613741c580950136007c01b408f9a1e1bc201bc58109ba0b142e6810b14fe0edc53282e705920b041d68d470d3e0c3c19381c1006e25fc0ac81d10de5019e2c085790a62294a02bc14f0015001623f847d011e14b40028c2b0b52299424f84a1002a014c24b80671af2160405e80570236030404980a7119a036a049cb7f064633f202bc47f142223a404981711692015c008800d087a30b20b8c5a902e2327c000834b02160dcc3714171864e015c008800d01d710f40834067811e11fc23e852d185616a453284a1002a014c24b81ab01d6338c0b880670b520bfc06d811a82e3019c190841881d706ac6718a650ae22844474811b100e036a009c00d002603aa046c0ed1426) (ReplayFast.packedGroup 6 0x132048c2051726036c0d48ad881170cf462a82c90309022621d8a4302b502160358ae9061d01660158047808e262a01bc059006e262a03fc14d162101de48c88f302ae21d2035c20b1625018e04f8126800f001c14b4059800e0492026c00701fd011e003827e8083001c412403f800e0caa01ec0070f7100de0038328806b001c2494033859602c43fc4031800e1242017c00704f500ae003832c8053001c3cc402580660bfc029401788e60ddc30e8bb680230294003c0170062001c190833d0d89001e0148007004a303401b8d9912e6031c0038029031a0d1401a8011005e00940038029181a00dc6cc818d006200ac6a68059007a05f431681cf0522293201ec011000e00a40c68095176a0232015c0070052063401b802b07ea02540b08193021e090a015c0070052063401a817d18ca00dc0148c79006a0044017800717660634018833d00560a442478a2d19f214e436283b907c22ed41578c4b1a32325c22f84bf158100ae018862d0022001c0148bb3067a00ac22d85d316f235ac22f8ac106ae00fc2f38c7c806b00440038041005100460038029181a2ecc0c68011007a00d4084864107e601fc0234035802200d45f08030807b00f4008c029006a00bc0038bb3031a00c40b3816901c600a4018833d17b2001c014818d02c6011c01b8c5f001a00440758030808f001c014878f005e2ecc0128ccb09060dd403b403d805200d4003818d181a2ecc01880cb17c100d6003802917661224089878e805f001c01484a5005e1e3c089800700620cf40128137006e2ecc55583d501462ed41da8539181a2a1453084a500b22ddc22f813d057a0fb404281b4805f00a400380a3176a30345d98a8514c212940c68031006e0a445e28be105ae065c504834508a2073a014c02f006a00a40598c3b016900d601a8029008e00c201ac02f005204ac01a8030805700c419e8007005606f2017c029005e00f401b8007061500f6014840d005f00bc01285e7005200dc01e804d025e158c0bb404d800e1e3c01b838f1546006a01ec007004a1e3c01b838f15460ea45c7801a805f00c419e80071a4d00a6014802f007a00c401280370276022c6c8403d806e009401484f70062075c083402f80c600940148037000e00f4017804d015500be01e8029005e23a201ec031056200940148097006e001c5d185e7071e29e466883cf03d200f46a2402992e62464048808900d600a2048c025006e031a035c03707ea0fc2014c029004a1e54018801911d20ad4158842112960a8c0128037000e05dc386878f047e29b4137806b01221e6c0c18133101e30fc0c780cf0f261e140ca836d0e9d024601888e9056a1c4a014c007006e00a437181810e1e0224035c03111d2006415a8216805f16a4012803709ee338c04e81cd0a721b140d985db01ae0242012c025015a00bc01b8919128202a409980931065009601285c1000e02b40a4878f005e00dc05b806b0176006c66d83c918ed02ee0568001005e00942968c4f056202cc1c786a90ade355a05bc52d015a2cfc00040ad805e1b8c57d806281270fd4580402f804a001c2e08abd0bda26f2012c093004a29943db4025806e02b405b8553039200bc01880251856240419e852d0bf2201c47440b781261e6a05acb39006102b60188c2b000e02d2049c031000e17ac3cb8c2b015a024c05ac1211671024e61583210256001c0c6803701260d2c59c8a1501f502b601887970ada1e4c05a877f016e02b452340b780621e5c2b687930d92141c59c819f08c603543c240b5800e123c2aa80371a6216c407040ad865e024a04bc03719a9024601b80070121024e01b8d6109ce0762023c2a9172500de64f8001193e011c01b4017800e123a007c017001e0712048c9ed012d01fe0878ba91946362203ec18d1971011e00380470ae901ae190809280c7001c3c74047854600c6000800700621e3a01bc0070cfd00c63718007031a2bea014c08911fd001e0148a65000d00a60038031035e0d040d28285017625cc01488c6806304045df8006805303246c1400b801600a2010c189030e002e06680d8800f0084003800b00fa01d424687910eee345c01b835d02560224488402180421e5c005879b0dc6001c005807d00621e443b480fd006f1c3403f89f10e9100c62da8031065e001c03e87910e1a0dbc0fe89d90c9629f43678c0915da1e543bf8cc70b4a1dda018c17f0042002c018800700161e6c371870d0ed20cd42468089028a1dda018cd5f005b33cc02b810917fd00860168d09005a16a4010402d801616a403a847508fe2f5c003807d000a00b403f81db0256228c371402d800e01d423a800b0b5211fc5eb848d00fa345c05d803701de00b4018806301bd00de36a86dc800f008c0058c9f02aa04ac00385a900422aec59a80370696024c5eb88a2806f001c29d807d0016008c64f85a9004201d423e8b35157605541008275008e042c03580370ef208e2035c5a90d6e07c46088c190df9011e003853b00fa002c0118c9f0b52011c010807508fa2aec13a8201166a05545cd810b006e1de411c82c1012202b4448806b161900de0958151012500862508021011d001e246800b02aa04ac64f802300fa02ec0238795006e08041218779000e02dc03a886909ea33dc17581c30aba02d45e940b78016327c05d807d0942)) (q (ReplayFast.packedGroup 6 0x26002800900560ac401f8001056a03c4001818d0dc600a402080e6801300045d48003031a1b8c4c58019175d000e00080090006001425e804480130004001800b000a02fc5a78b9300b1000e0008029001e001400182ff001231e465181a08013000c00480050065000e00782990002001400180750022015c05c802b0375004600080850007003c69c80230012000452086e3037e337c001809d007234d44ad8d9f011e158c16c81b90085000e00081bf194a0a6406d86410212059419e818b19ae03046018035012a02040e78d0f00061cc2004c00f1a7200040028007001a0ce41328009037e031c06a802313390026371807500ae039a003c0d7000b00040088007000a00040808ce1002606fc66f8009005a2f2c02988ab1512036c00a4013800204041028005195a004c2d1803c800f004c0028001031a001c3714013800a00940074011803a0402005c00100510016002801d001d001600580010052001417f8013007204a405980108027000403e4011800206343718cb91762006a002c18d0009002e008800b000200a408082ff0c820c7c02e8bfe8023002c000800f00520bfc03a8c43003e2ffa007c0010201002e000800b006e00c401482ff0119002e000831f020100060078031177e125c049803f009a03b40008291172610ec21c81410016117c03a81890042009c00b83a3074e0dec1d0803500262f440448010802700c45df8497009a03b422f800105222e4c21d807500420e8c01a837b074e005c0078093007e10e40a0822b00de2f3402a806d015900460078031177e125c049803f0a7a000419e828317a2221403680ab0175002e0078031177e125c049803f009a00045c9843b002203b4148847308ee0084005816d00261f84045804b0035004e0188bbf092e01340008b93087603b4049829108e6008423b800b001e00fc118822703522b640308023014d004619e899317b201d2007c063001e004c008803b0f1d0046027800f00020a4403182bb17661a3400880d1144d0046000829100c60aec00782e5057e07c45d983f30d1a013c0508010809f004c00780010522018c15f82bb03e20b94572805f0f1e00440d8803b17661a345da83f3017a028c033403b80760e3a009c0010522018c15f82bb012e004c02f80110076262c1ef81b1045202d4167401380020a4403182bb012e0afc0f88ae5131601c41ef8049007600bc64580b10362032a007c0010522018c15d8497177e0134049800f08e6030c00082bb012e0f7c00880510069003e5df8497009a03b404980010522018c15f801313c2117c21c801100ea06c400781c5180a00d4521853d009e016a031c031092e2efc026899300262f2403a405f8002296c65f80d680af034c62140459672016200ac0a5002a03241ac4033801a00440208048800b04ac002400d801a00da014c005005204245d48082805300a403b86e2805300145d880af048500163718005025a031401e807a801b007402c4005800a2ea40324005806201d4002800d006e1b8c069814a801b00c40c8800500622cd400e806500ea034c14c8455005600a4186400580ca01140198bb1027600dc018802b003a081451c8075000a33645ee800d00e62672022c191006100ce371814b006201d419e869880531444289806b041602641fb401d808a00cc03f8029003a307401a88c7007a050c04d883307ba2bfa022c02900be007600e8029067201fc3718033008a018c02b810900ed018e019807f00520ce400e80450dc6054431a80a8808b2ec41e1806911d1001e4c58afb000d00b606c8008803b08140168031032200a419c807f053200cc0228cf300ae036400e8109133a0354066855b00c614dc16b8ae102320fe2022c031005201fc019807516e200f64a080a9162e04fa016c0b7006900a603f86e3006600a40c6807d01ce2ec431a801a805300f4014823f05320814187807f0dc600b4022809f00f204d40944045805a0a64102830f00fe021c6218044810f00b403f808581ce1b8a016c07f006600b201ec07f00521b8c01e8337132101f603e86e2807b01fc14c8029047e02143718033007a32e4679805701ca0b5201ecd39007a00cc69c87b70f1a16e43ab8b2308ce10dc043402981221c9410289d1062201fc13280290b42324c469807f019d024669c879a80ff0004019c31f004b009403f803300a722ac66b810f0d1100ce18f8009004b009418f820519d6285c52a8a270dc62ebc1658ba90d110096102831f142e33ac012805319c2289c0488c330dc600cc5d740db8212015a050c0a10f29025604a8794810302043ca40d98ace33a206bc56702ed03562b380f281a305ec3ca404980921e5200ac0150f2900160028794819f03443ca404380861e52066c56719ed032e0f2879481930d843ca40c78ace3662060c1eb0f2902f62b38cb081772fcc3ca40b798f61e5205ac567173502c62988794815b159c2b240ab8ace0a22052c2790f29005e20d801680db0d140364091863e0242047c2990359023623a808f00e901b62fb8497000201341488a51011a2794526809700da071c56c89e0814305ec69f4081876e1544040401997620c4405080af0031028601c8a6e813b264443a815d11e5025e250818d157a0b9c00040958146028404a839e811306a4044408f80ba02f404740938346) (ReplayFast.packedGroup 1 0x50012002c0008ae5008d0006005800100060634002898b001a00bc67080070091002e00480010006063400286e30052010465c83f50035)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17750 : (runProg 6 (evenMask 217) (s17750,get4 s17750 0) p17750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h45 h46 h47 h64 h78 h91 h96 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4437 u32 32) u45 45) u96 96) u109 109)
  have u66 := (R (R (R (R Z4438 u32 32) u45 45) u96 96) u109 109)
  have u3 := (R (R (R (R Z4439 u32 32) u45 45) u96 96) u109 109)
  have u67 := (R (R (R (R Z4440 u32 32) u45 45) u96 96) u109 109)
  have u14 := (R (R (R (R (R Z4830 u32 32) u45 45) u78 78) u96 96) u109 109)
  have u42 := (R (R (R (R (R Z5609 u32 32) u45 45) u96 96) u106 106) u109 109)
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s17750 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6778 u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u117 Z1053 117),Z2030,Z3333⟩,⟨⟨(R u4 Z339 4),(R (R Z7052 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1224,(R Z2289 u106 106),Z3763⟩,⟨⟨(R u4 Z563 4),(R (R Z7319 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1479,(R u53 Z2724 53),(R (R Z5065 u45 45) u109 109)⟩,⟨⟨(R u14 Z762 14),(R (R Z7747 u64 64) u128 128),(R u14 Z762 14),(R u14 Z762 14)⟩,Z1805,(R Z2910 u128 128),(R (R Z5601 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6843,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1104,Z2065,Z3428⟩,⟨⟨(R u68 Z377 68),(R (R Z7106 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u121 Z1280 121),(R u110 Z2493 110),Z3830⟩,⟨⟨(R u14 Z607 14),Z7424,(R u14 Z607 14),(R u14 Z607 14)⟩,Z1533,(R u53 Z2759 53),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z864,(R (R Z7811 u64 64) u128 128),Z864,Z864⟩,(R u68 Z1848 68),(R u57 (R u42 Z2952 42) 57),(R (R Z5636 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6908,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1134,(R (R u42 Z2157 42) u46 46),Z3585⟩,⟨⟨(R u65 Z431 65),(R (R Z7162 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1340,Z2646,Z3877⟩,⟨⟨(R u14 Z666 14),(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R u14 Z666 14),(R u14 Z666 14)⟩,Z1594,(R u53 Z2808 53),(R (R Z5327 u32 32) u96 96)⟩,⟨(R u91 Z948 91),Z1924,Z3052,(R (R Z5686 u45 45) u109 109)⟩⟩,⟨⟨⟨Z309,(R (R Z6979 u47 47) u111 111),Z309,Z309⟩,Z1179,(R (R Z2241 u111 111) u123 123),Z3675⟩,⟨⟨(R u91 Z525 91),(R (R Z7247 u64 64) u128 128),(R u91 Z525 91),(R u91 Z525 91)⟩,(R (R Z1419 u27 27) u32 32),Z2699,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z733,Z7641,Z733,Z733⟩,Z1744,(R u117 Z2847 117),(R (R Z5396 u45 45) u109 109)⟩,⟨(R u4 Z987 4),Z1973,(R (R (R Z3181 u46 46) u61 61) u64 64),Z6719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6790 u47 47) u111 111),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1062 117),Z2038,Z3352⟩,⟨⟨(R u4 Z346 4),(R (R Z7065 u47 47) u111 111),(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1233 u96 96),Z2293,Z3780⟩,⟨⟨(R u68 Z577 68),(R (R Z7361 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1495 u125 125),(R u117 Z2737 117),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z793,(R (R Z7762 u64 64) u128 128),Z793,Z793⟩,(R Z1815 u67 67),(R u57 Z2922 57),(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z6855 u64 64) u128 128),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1114,Z2071,Z3471⟩,⟨⟨Z387,(R (R Z7127 u64 64) u128 128),Z387,Z387⟩,Z1311,(R Z2581 u49 49),Z3840⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z7445,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2763 53),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z895,(R (R Z7822 u64 64) u128 128),Z895,Z895⟩,(R u68 Z1859 68),(R u121 Z2973 121),(R (R Z5640 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6923,(R Z251 u2 2),(R Z251 u2 2)⟩,Z1157,Z2198,Z3593⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R (R Z7172 u64 64) u128 128),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,(R u91 Z1372 91),(R (R Z2661 u113 113) u123 123),Z3883⟩,⟨⟨Z705,Z7510,Z705,Z705⟩,(R u91 Z1598 91),(R u53 Z2818 53),(R (R (R (R Z5344 u32 32) u45 45) u96 96) u109 109)⟩,⟨Z956,(R Z1948 u46 46),(R Z3075 u64 64),(R (R Z5731 u45 45) u109 109)⟩⟩,⟨⟨⟨Z316,(R (R Z7008 u64 64) u128 128),Z316,Z316⟩,Z1183,Z2248,Z3707⟩,⟨⟨Z532,(R (R Z7264 u64 64) u128 128),Z532,Z532⟩,(R u91 Z1429 91),Z2704,Z4991⟩,⟨⟨Z739,(R (R Z7670 u47 47) u111 111),Z739,Z739⟩,(R (R Z1764 u66 66) u106 106),Z2878,(R (R (R (R Z5513 u32 32) u45 45) u96 96) u109 109)⟩,⟨(R u68 Z1002 68),Z2004,(R (R Z3206 u125 125) u128 128),Z6733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6808,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u117 Z1069 117),Z2053,Z3373⟩,⟨⟨(R u4 Z353 4),Z7072,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u121 (R u91 Z1265 91) 121),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),Z3787⟩,⟨⟨(R u68 Z586 68),(R (R Z7374 u47 47) u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1500,(R u117 Z2745 117),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R Z809 u96 96),(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u4 Z1827 4),(R u121 Z2944 121),(R (R (R (R Z5626 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6877 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1119,Z2079,Z3505⟩,⟨⟨(R u65 Z415 65),Z7135,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1326,(R Z2607 u113 113),Z3861⟩,⟨⟨(R u14 Z653 14),(R (R Z7452 u64 64) u128 128),(R u14 Z653 14),(R u14 Z653 14)⟩,Z1567,(R u117 Z2783 117),(R (R Z5260 u45 45) u109 109)⟩,⟨⟨Z908,(R (R Z7832 u64 64) u128 128),Z908,Z908⟩,(R u68 Z1864 68),(R u121 Z2979 121),(R (R Z5647 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z6934,Z270,Z270⟩,Z1163,Z2217,Z3613⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z7191,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,(R u91 Z1381 91),Z2667,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z710,(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),Z710,Z710⟩,(R u65 Z1694 65),(R u117 Z2833 117),(R (R Z5348 u32 32) u96 96)⟩,⟨Z970,(R u110 Z1955 110),Z3098,(R (R Z5825 u45 45) u109 109)⟩⟩,⟨⟨⟨Z327,(R (R Z7026 u64 64) u128 128),Z327,Z327⟩,(R Z1203 u32 32),Z2267,Z3718⟩,⟨⟨Z546,(R (R Z7282 u64 64) u128 128),Z546,Z546⟩,(R Z1446 u96 96),Z2709,Z5007⟩,⟨⟨Z748,(R (R Z7681 u64 64) u128 128),Z748,Z748⟩,Z1782,Z2892,(R (R Z5520 u32 32) u96 96)⟩,⟨(R u68 Z1010 68),Z2013,(R (R (R Z3234 u47 47) u61 61) u64 64),Z6746⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6824,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1098,Z2060,Z3422⟩,⟨⟨(R u68 Z367 68),(R (R Z7081 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u121 (R u91 Z1274 91) 121),Z2472,Z3806⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u14 Z1517 14),(R u53 Z2755 53),(R (R Z5168 u45 45) u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R Z7805 u47 47) u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1834 4),(R u57 Z2948 57),(R (R (R (R Z5630 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z6898 u47 47) u111 111),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1125,(R u121 Z2123 121),Z3533⟩,⟨⟨(R u65 Z424 65),(R (R Z7151 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1336,(R Z2634 u49 49),Z3873⟩,⟨⟨(R u14 Z658 14),(R (R Z7467 u64 64) u128 128),(R u14 Z658 14),(R u14 Z658 14)⟩,(R u91 Z1590 91),(R u117 Z2787 117),(R (R Z5289 u45 45) u109 109)⟩,⟨⟨Z917,(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),Z917,Z917⟩,(R u117 Z1907 117),(R u57 Z3002 57),(R (R Z5652 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z6943 u47 47) u111 111),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,Z1175,(R (R Z2236 u111 111) u123 123),Z3647⟩,⟨⟨(R Z515 u3 3),(R (R Z7201 u64 64) u128 128),(R Z515 u3 3),(R Z515 u3 3)⟩,(R (R u91 Z1392 91) u123 123),Z2693,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z717,Z7586,Z717,Z717⟩,(R Z1706 u113 113),(R u117 Z2843 117),(R (R Z5355 u45 45) u109 109)⟩,⟨(R u4 Z980 4),(R u110 Z1965 110),(R Z3102 u123 123),(R (R Z5833 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z332 u67 67),Z7038,(R Z332 u67 67),(R Z332 u67 67)⟩,Z1212,Z2276,Z3729⟩,⟨⟨(R u4 Z555 4),Z7298,(R u4 Z555 4),(R u4 Z555 4)⟩,(R Z1472 u61 61),Z2715,(R (R Z5033 u45 45) u109 109)⟩,⟨⟨(R Z755 u111 111),(R (R Z7726 u64 64) u128 128),(R Z755 u111 111),(R Z755 u111 111)⟩,Z1797,(R Z2906 u128 128),(R (R Z5591 u32 32) u96 96)⟩,⟨(R u68 Z1016 68),(R Z2025 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),Z6764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6781,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u117 Z1056 117),Z2032,Z3337⟩,⟨⟨(R u4 Z340 4),Z7053,(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1229 u96 96),(R Z2290 u106 106),Z3775⟩,⟨⟨(R u4 Z564 4),(R (R Z7342 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1481,(R u53 Z2725 53),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u14 Z771 14),(R (R Z7751 u47 47) u111 111),(R u14 Z771 14),(R u14 Z771 14)⟩,Z1808,(R Z2911 u128 128),(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6845 u47 47) u111 111),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1107,Z2066,Z3430⟩,⟨⟨(R u68 Z378 68),Z7108,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1288,(R u110 Z2495 110),Z3833⟩,⟨⟨Z637,Z7428,Z637,Z637⟩,Z1535,(R u53 Z2760 53),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z882,(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),Z882,Z882⟩,(R u68 Z1851 68),(R u57 Z2953 57),(R (R Z5637 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z6914 u47 47) u111 111),Z225,Z225⟩,Z1135,(R (R u42 Z2159 42) u46 46),Z3586⟩,⟨⟨Z436,(R (R Z7164 u47 47) u111 111),Z436,Z436⟩,(R u91 Z1368 91),Z2649,Z3880⟩,⟨⟨(R u14 Z669 14),(R (R Z7488 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,Z1595,(R u53 Z2809 53),(R (R Z5340 u32 32) u96 96)⟩,⟨Z950,Z1937,Z3072,Z5720⟩⟩,⟨⟨⟨Z310,(R (R Z6981 u64 64) u128 128),Z310,Z310⟩,Z1180,Z2242,Z3677⟩,⟨⟨Z526,(R (R Z7254 u47 47) u111 111),Z526,Z526⟩,(R u91 Z1422 91),Z2700,(R (R (R (R Z4983 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨Z734,(R (R Z7651 u64 64) u128 128),Z734,Z734⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2848 117),Z5414⟩,⟨(R u4 Z989 4),Z1977,(R (R (R Z3182 u46 46) u61 61) u64 64),Z6725⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6791,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u117 Z1064 117),Z2044,Z3353⟩,⟨⟨(R u4 Z347 4),(R (R Z7067 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1234 u96 96),(R Z2294 u106 106),Z3782⟩,⟨⟨(R u68 Z580 68),Z7365,(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1496 u125 125),(R u117 Z2740 117),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R Z1816 u67 67),(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R Z6862 u64 64) u128 128),Z175,Z175⟩,Z1116,Z2072,Z3489⟩,⟨⟨(R u1 Z389 1),Z7129,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1316,(R Z2585 u49 49),Z3854⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z7448,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2780 117),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z897,(R (R Z7824 u47 47) u111 111),Z897,Z897⟩,(R u68 Z1860 68),(R u121 Z2974 121),(R (R Z5641 u32 32) u96 96)⟩⟩,⟨⟨⟨Z257,Z6927,Z257,Z257⟩,Z1158,(R Z2210 u47 47),Z3594⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z7173,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R u91 Z1373 91),(R (R Z2663 u113 113) u123 123),Z3884⟩,⟨⟨Z706,(R (R Z7511 u64 64) u128 128),Z706,Z706⟩,(R Z1603 u96 96),(R u53 Z2819 53),(R (R Z5345 u32 32) u96 96)⟩,⟨(R u91 Z958 91),(R Z1949 u46 46),Z3092,(R (R Z5793 u45 45) u109 109)⟩⟩,⟨⟨⟨Z317,(R (R Z7013 u47 47) u111 111),Z317,Z317⟩,Z1185,Z2250,Z3708⟩,⟨⟨(R u91 Z535 91),(R (R Z7271 u64 64) u128 128),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u91 Z1430 91),Z2705,(R (R Z4994 u45 45) u109 109)⟩,⟨⟨Z742,(R (R Z7672 u64 64) u128 128),Z742,Z742⟩,Z1765,(R Z2880 u64 64),(R (R Z5514 u32 32) u96 96)⟩,⟨(R u68 Z1004 68),Z2007,Z3211,Z6736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6817 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2055,Z3385⟩,⟨⟨(R u68 Z361 68),Z7077,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u121 Z1268 121),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),Z3789⟩,⟨⟨(R u68 Z587 68),(R (R Z7376 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u14 Z1506 14),(R u117 Z2751 117),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z7800 u47 47) u111 111),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u4 Z1828 4),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R (R (R Z5627 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1120,Z2081,Z3527⟩,⟨⟨(R u65 Z418 65),(R (R Z7136 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1330,(R Z2608 u113 113),Z3862⟩,⟨⟨(R u14 Z654 14),Z7456,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1568,(R u117 Z2784 117),Z5267⟩,⟨⟨(R Z911 u66 66),(R (R Z7834 u47 47) u111 111),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u53 Z1874 53),(R u121 Z2981 121),(R (R Z5649 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6937,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1164,Z2219,Z3620⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z7193,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,(R (R u91 Z1389 91) u123 123),Z2668,Z4910⟩,⟨⟨Z711,Z7567,Z711,Z711⟩,(R u65 Z1698 65),(R u117 Z2834 117),(R (R Z5349 u32 32) u96 96)⟩,⟨(R u4 Z973 4),(R u110 Z1959 110),(R (R Z3099 u123 123) u128 128),(R (R Z5827 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z7028 u47 47) u111 111),(R Z328 u67 67),(R Z328 u67 67)⟩,(R Z1208 u32 32),Z2273,Z3719⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1469 u61 61),Z2710,Z5028⟩,⟨⟨Z752,(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),Z752,Z752⟩,(R Z1787 u3 3),Z2897,(R (R Z5587 u32 32) u96 96)⟩,⟨(R u68 Z1012 68),Z2016,(R (R Z3237 u47 47) u61 61),(R (R Z6747 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z6828 u64 64) u128 128),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,Z1100,Z2061,Z3424⟩,⟨⟨(R u68 Z371 68),(R (R Z7094 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u121 (R u91 Z1276 91) 121),(R (R (R Z2475 u46 46) u47 47) u64 64),Z3823⟩,⟨⟨Z599,(R (R Z7397 u64 64) u128 128),Z599,Z599⟩,(R u14 Z1519 14),(R u53 Z2756 53),(R (R Z5169 u45 45) u109 109)⟩,⟨⟨(R u65 Z845 65),Z7806,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1836 4),(R u57 (R u42 Z2949 42) 57),(R (R (R (R Z5631 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z6900 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1126,(R u121 Z2125 121),Z3550⟩,⟨⟨(R u65 Z427 65),(R (R Z7155 u47 47) u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1337,(R Z2635 u49 49),Z3874⟩,⟨⟨(R u14 Z660 14),(R (R Z7473 u64 64) u128 128),(R u14 Z660 14),(R u14 Z660 14)⟩,(R u91 Z1591 91),(R u117 Z2788 117),(R (R Z5291 u45 45) u109 109)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R Z7842 u64 64) u128 128),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,(R u117 Z1909 117),(R u57 Z3010 57),(R (R Z5682 u45 45) u109 109)⟩⟩,⟨⟨⟨Z301,(R (R Z6945 u64 64) u128 128),Z301,Z301⟩,Z1176,(R (R Z2238 u111 111) u123 123),Z3651⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z7214 u64 64) u128 128),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,(R (R u91 Z1393 91) u123 123),Z2694,Z4941⟩,⟨⟨Z719,(R (R Z7604 u64 64) u128 128),Z719,Z719⟩,Z1712,(R u117 Z2844 117),(R (R Z5391 u45 45) u109 109)⟩,⟨(R u4 Z982 4),(R u110 Z1967 110),(R (R Z3103 u123 123) u128 128),(R (R Z5834 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z333 u67 67),Z7042,(R Z333 u67 67),(R Z333 u67 67)⟩,Z1215,Z2278,Z3756⟩,⟨⟨(R u4 Z557 4),Z7302,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1474,Z2716,Z5042⟩,⟨⟨(R Z756 u111 111),(R (R Z7730 u47 47) u111 111),(R Z756 u111 111),(R Z756 u111 111)⟩,Z1799,(R Z2907 u128 128),(R (R Z5594 u32 32) u96 96)⟩,⟨(R u53 Z1027 53),(R Z2027 u111 111),(R (R (R Z3263 u111 111) u123 123) u125 125),Z6769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6783,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u117 Z1058 117),Z2033,Z3341⟩,⟨⟨(R u4 Z341 4),Z7058,(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1230 u96 96),(R Z2291 u106 106),Z3776⟩,⟨⟨(R u4 Z566 4),(R (R Z7352 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1485,(R u53 Z2735 53),(R (R Z5080 u45 45) u109 109)⟩,⟨⟨(R Z783 u32 32),(R (R Z7758 u64 64) u128 128),(R Z783 u32 32),(R Z783 u32 32)⟩,(R Z1813 u67 67),(R u57 Z2914 57),(R (R (R (R Z5617 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6846,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1110,Z2067,Z3455⟩,⟨⟨(R u68 Z379 68),Z7109,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1291,Z2498,Z3835⟩,⟨⟨Z639,(R (R Z7433 u64 64) u128 128),Z639,Z639⟩,Z1544,(R u53 Z2761 53),(R (R (R (R Z5239 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨(R Z885 u2 2),(R (R Z7817 u64 64) u128 128),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u68 Z1853 68),(R u57 (R u42 Z2954 42) 57),(R (R Z5638 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R Z6916 u64 64) u128 128),Z228,Z228⟩,Z1137,(R (R u42 Z2161 42) u46 46),Z3589⟩,⟨⟨Z440,(R (R Z7166 u64 64) u128 128),Z440,Z440⟩,(R u91 Z1369 91),Z2658,Z3881⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z7500 u64 64) u128 128),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,(R u91 Z1596 91),(R u53 Z2810 53),(R (R Z5341 u32 32) u96 96)⟩,⟨(R u91 Z952 91),(R Z1945 u46 46),(R Z3073 u64 64),(R (R Z5726 u45 45) u109 109)⟩⟩,⟨⟨⟨Z311,Z7004,Z311,Z311⟩,Z1181,(R u42 Z2243 42),Z3682⟩,⟨⟨(R u91 Z529 91),(R (R Z7256 u64 64) u128 128),(R u91 Z529 91),(R u91 Z529 91)⟩,(R u91 Z1423 91),Z2701,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z736,(R (R Z7659 u64 64) u128 128),Z736,Z736⟩,(R (R Z1762 u66 66) u106 106),Z2857,(R (R Z5510 u32 32) u96 96)⟩,⟨(R u4 Z990 4),Z1984,(R u110 Z3203 110),(R (R Z6730 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6792 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1065 117),Z2047,Z3355⟩,⟨⟨(R u4 Z351 4),Z7070,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u57 Z1242 57),(R u110 Z2388 110),Z3784⟩,⟨⟨(R u68 Z581 68),(R (R Z7367 u47 47) u111 111),(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1498 u125 125),(R u117 Z2741 117),(R (R (R (R Z5119 u32 32) u45 45) u96 96) u109 109)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z7773 u47 47) u111 111),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R u4 Z1822 4),(R u121 Z2933 121),(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z6868 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1117,Z2073,Z3501⟩,⟨⟨(R u1 Z392 1),Z7132,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1319,Z2602,Z3858⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z7450 u47 47) u111 111),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2781 117),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z899,(R (R Z7826 u64 64) u128 128),Z899,Z899⟩,(R u68 Z1862 68),(R u121 Z2976 121),(R (R Z5643 u32 32) u96 96)⟩⟩,⟨⟨⟨Z258,(R (R Z6929 u47 47) u111 111),Z258,Z258⟩,Z1160,(R Z2212 u47 47),Z3595⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z7179,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,(R u91 Z1378 91),(R (R Z2665 u113 113) u123 123),Z3885⟩,⟨⟨Z707,Z7520,Z707,Z707⟩,(R u1 Z1663 1),(R u53 Z2820 53),(R (R Z5346 u32 32) u96 96)⟩,⟨(R u91 Z961 91),(R Z1950 u46 46),Z3093,(R (R Z5795 u45 45) u109 109)⟩⟩,⟨⟨⟨Z321,(R (R Z7015 u64 64) u128 128),Z321,Z321⟩,Z1186,Z2252,Z3710⟩,⟨⟨(R u91 Z538 91),(R (R Z7275 u47 47) u111 111),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1435,Z2706,(R (R Z5004 u45 45) u109 109)⟩,⟨⟨Z743,(R (R Z7675 u47 47) u111 111),Z743,Z743⟩,Z1773,(R Z2881 u64 64),(R (R Z5517 u32 32) u96 96)⟩,⟨(R u68 Z1006 68),Z2009,(R (R (R Z3232 u47 47) u61 61) u64 64),Z6738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6819,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1082,Z2058,Z3386⟩,⟨⟨(R u68 Z365 68),(R (R Z7079 u47 47) u111 111),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u121 Z1270 121),(R u110 (R (R Z2400 u78 78) u106 106) 110),Z3801⟩,⟨⟨(R u68 Z589 68),(R (R Z7387 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u14 Z1508 14),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z7802 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1831 4),Z2946,(R (R (R (R Z5628 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z6883 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1122,Z2082,Z3530⟩,⟨⟨(R u65 Z421 65),(R (R Z7142 u47 47) u111 111),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1331,(R Z2610 u113 113),Z3866⟩,⟨⟨(R u14 Z655 14),(R (R Z7458 u47 47) u111 111),(R u14 Z655 14),(R u14 Z655 14)⟩,Z1569,(R u117 Z2785 117),(R (R Z5277 u45 45) u109 109)⟩,⟨⟨(R Z913 u66 66),Z7835,(R Z913 u66 66),(R Z913 u66 66)⟩,(R u117 Z1900 117),(R u57 Z3000 57),(R (R Z5650 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6940,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1165,Z2224,Z3633⟩,⟨⟨Z493,Z7197,Z493,Z493⟩,(R (R u91 Z1390 91) u123 123),Z2671,(R (R Z4913 u45 45) u109 109)⟩,⟨⟨Z713,Z7576,Z713,Z713⟩,(R u65 Z1700 65),(R u117 Z2835 117),(R (R Z5350 u32 32) u96 96)⟩,⟨(R u4 Z976 4),(R u110 Z1961 110),(R (R Z3100 u123 123) u128 128),(R (R Z5829 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R Z329 u67 67),(R Z329 u67 67)⟩,Z1209,Z2274,Z3721⟩,⟨⟨(R u4 Z551 4),(R (R Z7292 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1470 u61 61),Z2713,(R (R Z5029 u45 45) u109 109)⟩,⟨⟨(R Z753 u111 111),(R (R Z7696 u64 64) u128 128),(R Z753 u111 111),(R Z753 u111 111)⟩,(R Z1789 u3 3),Z2898,(R (R Z5589 u32 32) u96 96)⟩,⟨(R u68 Z1013 68),Z2022,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z6749⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z6838 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1101,Z2062,Z3425⟩,⟨⟨(R u68 Z372 68),Z7095,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2477 u46 46) u47 47) u64 64),Z3827⟩,⟨⟨(R u14 Z602 14),(R (R Z7410 u64 64) u128 128),(R u14 Z602 14),(R u14 Z602 14)⟩,(R u14 Z1520 14),(R u53 Z2757 53),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z7807 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1837 4),(R u57 Z2950 57),(R (R Z5634 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6901,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1127,(R (R Z2131 u106 106) u109 109),Z3563⟩,⟨⟨(R u65 Z428 65),(R (R Z7157 u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1338,(R Z2639 u49 49),Z3875⟩,⟨⟨(R u14 Z663 14),(R (R Z7478 u64 64) u128 128),(R u14 Z663 14),(R u14 Z663 14)⟩,(R u91 Z1592 91),(R u117 Z2789 117),Z5303⟩,⟨⟨(R Z940 u3 3),(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),(R Z940 u3 3),(R Z940 u3 3)⟩,(R u117 Z1913 117),(R u57 Z3011 57),(R (R Z5683 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z6968 u47 47) u111 111),(R Z302 u3 3),(R Z302 u3 3)⟩,Z1177,(R Z2239 u123 123),Z3671⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R (R Z7226 u64 64) u128 128),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,Z1394,Z2697,(R (R Z4944 u45 45) u109 109)⟩,⟨⟨Z722,(R (R Z7615 u47 47) u111 111),Z722,Z722⟩,(R u42 Z1729 42),(R u117 Z2845 117),(R (R Z5393 u45 45) u109 109)⟩,⟨(R u4 Z984 4),(R u110 Z1968 110),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z5836 u45 45) u109 109)⟩⟩,⟨⟨⟨Z334,Z7048,Z334,Z334⟩,Z1218,Z2285,Z3759⟩,⟨⟨(R u4 Z560 4),(R (R Z7304 u47 47) u111 111),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1475,Z2717,Z5044⟩,⟨⟨(R Z757 u111 111),(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R Z757 u111 111),(R Z757 u111 111)⟩,Z1802,Z2908,(R (R Z5599 u32 32) u96 96)⟩,⟨(R u53 Z1032 53),(R Z2028 u111 111),Z3323,Z6774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6787,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1059 117),Z2036,Z3351⟩,⟨⟨(R u4 Z345 4),Z7059,(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1232 u96 96),(R Z2292 u106 106),Z3778⟩,⟨⟨(R u68 Z574 68),(R (R Z7359 u47 47) u111 111),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1487,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z791,(R (R Z7760 u47 47) u111 111),Z791,Z791⟩,(R Z1814 u67 67),(R u57 Z2918 57),(R (R Z5619 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6847 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1113,Z2070,Z3456⟩,⟨⟨Z384,(R (R Z7117 u64 64) u128 128),Z384,Z384⟩,Z1302,(R (R Z2505 u111 111) u128 128),Z3837⟩,⟨⟨(R Z646 u78 78),(R (R Z7443 u64 64) u128 128),(R Z646 u78 78),(R Z646 u78 78)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2762 53),(R (R Z5240 u32 32) u96 96)⟩,⟨⟨Z891,(R (R Z7820 u47 47) u111 111),Z891,Z891⟩,(R u68 Z1854 68),(R u57 (R u42 Z2956 42) 57),(R (R Z5639 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),Z6917,(R u14 Z248 14),(R u14 Z248 14)⟩,Z1146,Z2189,Z3591⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,(R u91 Z1370 91),(R (R Z2660 u113 113) u123 123),Z3882⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z7501,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,(R u91 Z1597 91),(R u53 Z2817 53),(R (R Z5343 u32 32) u96 96)⟩,⟨(R u91 Z954 91),(R Z1946 u46 46),(R Z3074 u64 64),(R (R Z5729 u45 45) u109 109)⟩⟩,⟨⟨⟨Z315,(R (R Z7006 u47 47) u111 111),Z315,Z315⟩,Z1182,(R u42 Z2245 42),Z3691⟩,⟨⟨(R u91 Z531 91),(R (R Z7262 u47 47) u111 111),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u91 Z1424 91),Z2703,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z737,(R (R Z7666 u64 64) u128 128),Z737,Z737⟩,(R (R Z1763 u66 66) u106 106),Z2859,(R (R Z5512 u32 32) u96 96)⟩,⟨(R u68 Z999 68),(R Z1998 u47 47),(R u110 Z3204 110),Z6732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6805 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1067 117),Z2052,Z3357⟩,⟨⟨(R u4 Z352 4),Z7071,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u57 Z1253 57),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),Z3786⟩,⟨⟨(R u68 Z583 68),(R (R Z7369 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z1499 u125 125),(R u117 Z2744 117),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z7788 u47 47) u111 111),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R u4 Z1825 4),(R u121 Z2934 121),(R (R (R (R Z5625 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z6873 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1118,Z2076,Z3503⟩,⟨⟨(R u1 Z398 1),(R (R Z7134 u47 47) u111 111),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1325,Z2606,Z3860⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z7451,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1553,(R u117 Z2782 117),(R (R Z5250 u45 45) u109 109)⟩,⟨⟨Z905,(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),Z905,Z905⟩,(R u68 Z1863 68),(R u121 Z2977 121),(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R (R Z6931 u64 64) u128 128),Z264,Z264⟩,Z1161,(R Z2215 u47 47),Z3596⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z7187 u64 64) u128 128),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R u91 Z1379 91),Z2666,Z3886⟩,⟨⟨Z708,(R (R Z7530 u64 64) u128 128),Z708,Z708⟩,(R u65 Z1689 65),(R u53 Z2821 53),(R (R Z5347 u32 32) u96 96)⟩,⟨(R Z966 u67 67),(R u110 Z1952 110),Z3094,Z5810⟩⟩,⟨⟨⟨Z322,(R (R Z7019 u47 47) u111 111),Z322,Z322⟩,Z1198,(R u42 Z2254 42),Z3713⟩,⟨⟨(R Z541 u67 67),(R (R Z7280 u47 47) u111 111),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1436,Z2707,Z5006⟩,⟨⟨Z745,(R (R Z7677 u64 64) u128 128),Z745,Z745⟩,Z1776,Z2891,(R (R Z5519 u32 32) u96 96)⟩,⟨(R u68 Z1008 68),Z2010,(R (R Z3233 u61 61) u64 64),(R (R Z6745 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6823,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1088,Z2059,Z3390⟩,⟨⟨(R u68 Z366 68),Z7080,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u121 Z1271 121),Z2454,Z3803⟩,⟨⟨(R u68 Z590 68),(R (R Z7391 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u14 Z1510 14),(R u53 Z2754 53),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z7803,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1833 4),(R u57 Z2947 57),(R (R (R (R Z5629 u32 32) u45 45) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6889,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1124,(R u57 (R u42 Z2086 42) 57),Z3531⟩,⟨⟨(R u65 Z422 65),(R (R Z7144 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1335,(R Z2611 u113 113),Z3868⟩,⟨⟨(R u14 Z657 14),(R (R Z7460 u64 64) u128 128),(R u14 Z657 14),(R u14 Z657 14)⟩,Z1573,(R u117 Z2786 117),(R (R Z5286 u45 45) u109 109)⟩,⟨⟨(R Z914 u66 66),(R (R Z7836 u64 64) u128 128),(R Z914 u66 66),(R Z914 u66 66)⟩,(R u117 Z1903 117),(R u57 Z3001 57),(R (R Z5651 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6941,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,Z1173,Z2230,Z3642⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z7199 u47 47) u111 111),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R (R u91 Z1391 91) u123 123),Z2677,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z716,(R (R Z7577 u64 64) u128 128),Z716,Z716⟩,(R u65 Z1703 65),(R u117 Z2836 117),(R (R Z5351 u32 32) u96 96)⟩,⟨(R u4 Z978 4),(R u110 Z1964 110),(R (R Z3101 u123 123) u128 128),(R (R Z5831 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z7036 u64 64) u128 128),(R Z330 u67 67),(R Z330 u67 67)⟩,Z1211,Z2275,Z3727⟩,⟨⟨(R u4 Z554 4),Z7297,(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z1471 u61 61),Z2714,(R (R Z5030 u45 45) u109 109)⟩,⟨⟨(R Z754 u111 111),(R (R Z7711 u64 64) u128 128),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1796,Z2904,(R (R (R (R Z5590 u32 32) u45 45) u96 96) u109 109)⟩,⟨(R u68 Z1015 68),(R Z2024 u111 111),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z6763 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6840,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1103,Z2064,Z3427⟩,⟨⟨(R u68 Z373 68),Z7097,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u121 Z1279 121),(R u110 Z2491 110),Z3829⟩,⟨⟨(R u14 Z605 14),Z7413,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1531,(R u53 Z2758 53),(R (R Z5200 u45 45) u109 109)⟩,⟨⟨(R Z859 u113 113),Z7810,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u4 Z1838 4),(R u57 Z2951 57),(R (R Z5635 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6902,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1129,(R u42 Z2151 42),Z3566⟩,⟨⟨(R u65 Z430 65),(R (R Z7160 u47 47) u111 111),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1339,Z2645,Z3876⟩,⟨⟨(R u14 Z664 14),(R (R Z7482 u64 64) u128 128),(R u14 Z664 14),(R u14 Z664 14)⟩,Z1593,(R u53 Z2807 53),Z5306⟩,⟨⟨(R u91 Z945 91),(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),(R u91 Z945 91),(R u91 Z945 91)⟩,(R Z1919 u109 109),(R u57 Z3013 57),(R (R Z5684 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z6970 u64 64) u128 128),(R Z303 u3 3),(R Z303 u3 3)⟩,Z1178,(R (R Z2240 u111 111) u123 123),Z3674⟩,⟨⟨Z523,(R (R Z7237 u64 64) u128 128),Z523,Z523⟩,(R (R Z1415 u27 27) u32 32),Z2698,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z732,(R (R Z7620 u47 47) u111 111),Z732,Z732⟩,(R Z1735 u2 2),(R u117 Z2846 117),(R (R Z5394 u45 45) u109 109)⟩,⟨(R u4 Z986 4),(R u110 Z1970 110),(R (R Z3180 u61 61) u64 64),Z6716⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z7050 u47 47) u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1221,Z2287,Z3762⟩,⟨⟨(R u4 Z561 4),(R (R Z7306 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1476,Z2718,Z5048⟩,⟨⟨Z758,(R (R Z7738 u47 47) u111 111),Z758,Z758⟩,Z1803,(R Z2909 u128 128),(R (R (R (R Z5600 u32 32) u45 45) u96 96) u109 109)⟩,⟨(R u53 Z1038 53),(R Z2029 u111 111),Z3331,(R (R Z6776 u47 47) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17750 ok17750)
