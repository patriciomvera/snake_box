import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 7969849211738563002400) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1035947767908483100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 1144034160575987796) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579047833768) (lf 1022438076188426328) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1006739467) (lf 100064618266652) (lf 8560280145480326545468) (lf 1006739467)) (node (lf 103915460059277) (lf 8265069182209072152622) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551622) (lf 137998105182220) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175186152) (lf 8117414146134136815628) (lf 16175186152) (lf 16175186152))) (node (node (lf 12013756563) (lf 16107044871) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 9298140900131284402234) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043081) (lf 1022438071759241238) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852565098911132447113276) (lf 7969714097152671875092) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569883) (lf 1144040758250029158) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 131956831289446) (lf 105016045559963) (lf 105016045559963)) (node (lf 2089185) (lf 1022418282294476848) (lf 2089185) (lf 2089185)) (node (lf 3277089) (lf 6125039693076896153626) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138823) (lf 3375461) (lf 8117396144929766834212) (lf 1138823)) (node (lf 3825541159) (lf 1144050653250650140) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1144052852273938516) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 6789068428839538032652) (lf 1958059) (lf 1958059))) (node (node (lf 81000833945388945089052676) (lf 136348502523932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 12214501430) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298487312) (lf 1130504671069667342) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056403) (lf 8117243010447808053262) (lf 2056403) (lf 2056403))) (node (node (lf 12282159251) (lf 981896877879017548) (lf 12282159251) (lf 12282159251)) (node (lf 101167016476820) (lf 136353133035596) (lf 101167016476820) (lf 101167016476820)) (node (lf 14832853203) (lf 1022438072027676698) (lf 14832853203) (lf 14832853203)) (node (lf 8389599345) (lf 7010591491709087449108) (lf 8389599345) (lf 8389599345))) (node (node (lf 12819112091) (lf 12482723868) (lf 12819112091) (lf 12819112091)) (node (lf 16980091067) (lf 1035940071327039564) (lf 16980091067) (lf 16980091067)) (node (lf 53332555735073) (lf 1130512370469748792) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506479) (lf 7010555466210603302938) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1351813) (lf 3285391) (lf 8117396151526836600880) (lf 1351813)) (node (lf 15637815465) (lf 126455380754476) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 9298240000213807661152) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 6936669403027247153164) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892968591) (lf 12214902838) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715651750) (lf 8855446061760190873654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1022401787740766228) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 7969786151448175050766) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 126452763508820) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 819284) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 1130512368859136032) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227913) (lf 5903651740395191353366) (lf 3227913) (lf 3227913))) (node (node (lf 1564823) (lf 16912449564) (lf 1564823) (lf 1564823)) (node (lf 12819292335) (lf 8855473095452583051340) (lf 12819292335) (lf 12819292335)) (node (lf 1859747) (lf 1130524465366270012) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 882790194729222170) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1106053) (lf 3473789) (lf 7010609525898806263864) (lf 1106053)) (node (lf 12550758539) (lf 102266258800686) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1130481581190922252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 7010510422517748121612) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 1106004) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 138550948364346) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134471) (lf 1044959918052671508) (lf 14430134471) (lf 14430134471)) (node (lf 136904768684216) (lf 5903651739295679725588) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14698111123) (lf 119855693725786) (lf 14698111123) (lf 14698111123)) (node (lf 16711622825) (lf 126458467762266) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766861) (lf 1022438072698765348) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277077) (lf 7010555464011580047382) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 1117005965339246620) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 1080977167783592014) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 1022438074846249028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 7010555469509138186272) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3227993) (lf 7969876233336327274528) (lf 155655)) (node (lf 100617059360931) (lf 1080987063388209180) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486430125394151096454) (lf 1135030259721961556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 5903597691702104670220) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 112159246352412) (lf 8117540274411494113342) (lf 9597722763)) (node (lf 103915460010125) (lf 1135002771931168814) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893165199) (lf 1130524462145044492) (lf 13893165199) (lf 13893165199)) (node (lf 16175136944) (lf 972854491232206860) (lf 16175136944) (lf 16175136944))) (node (node (lf 46731190542357) (lf 16912449541) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685090995) (lf 9371954898024021098554) (lf 12685090995) (lf 12685090995)) (node (lf 1117015867454570696) (lf 1130491477735243802) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089087) (lf 6494001592850987663380) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477261) (lf 1144052852877934716) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911211163) (lf 136355548954736) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794255) (lf 1022425978875985968) (lf 1794255) (lf 1794255)) (node (lf 3195173) (lf 7010483408616565243930) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3359079) (lf 6936804525309719674918) (lf 1335435)) (node (lf 7046766629) (lf 9371729710346070769708) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9298167937122211463254) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 666609716033650700) (lf 2056363) (lf 2056363))) (node (node (lf 774698310208405636) (lf 11543814188) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155307) (lf 12214632502) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 1022424877082640398) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7010456380421731205134) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1117004866700378188) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 117661569302606) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733373595) (lf 1022408385615937568) (lf 121510733373595) (lf 121510733373595)) (node (lf 14167666970339759226976) (lf 846758099175309332) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 1319063) (lf 1080966172666970140) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 1144026463994544204) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1022438074040942648) (lf 6510288929) (lf 6510288929)) (node (lf 3260721) (lf 8117360110635189665818) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 3424627) (lf 855780691592855600) (lf 319495)) (node (lf 3959791659) (lf 139649520484396) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1135039055815114852) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 8117261023746805940236) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 981884783385329718) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 9150620988537844842550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726246480931749908) (lf 1022408384810631188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798647) (lf 8117423154432903200782) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 136347495596039) (lf 12416393365) (lf 12416393365)) (node (lf 828762948696850582) (lf 16912449620) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555767885) (lf 1130522264463933472) (lf 53332555767885) (lf 53332555767885)) (node (lf 3195149) (lf 693636811356061718) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 963882476215304220) (lf 53328528777241) (lf 53328528777241)) (node (lf 1144019321196298414) (lf 9372026965513663807564) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076771388835266596) (lf 138001460625470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 990876586591518746) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 3383707) (lf 8117423177522647384120) (lf 1646727)) (node (lf 26941055082509) (lf 113261375242286) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1130488178260787212) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718383) (lf 7231916387398939181068) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (node (lf 1080961229026295952) (lf 9371864826031473524794) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777753) (lf 1022407285433204758) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 6789095454835348815892) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868947) (lf 1135026961925505114) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638710399027) (lf 139652607492186) (lf 34638710399027) (lf 34638710399027)) (node (lf 1135030266232520908) (lf 1022420480646676518) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211543) (lf 6936804516513626652694) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 123151745450012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9372062995410194464846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 138001997496390) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457359) (lf 8117360113933724549152) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 972865486348484640) (lf 286739)) (node (lf 6715398561535624495238) (lf 136347495727132) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 136347495727188) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 639588118269378572) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 117656804573212) (lf 8560262135479863541828) (lf 10403045515)) (node (lf 846771849111306380) (lf 8486511175887282241582) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434573) (lf 1130485979371716622) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 5903624714399380570126) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 17046683653) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685041813) (lf 113263388508236) (lf 12685041813) (lf 12685041813)) (node (lf 9150593986187843141784) (lf 1022418280818081818) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114718399) (lf 6789194534027151147028) (lf 17114718399) (lf 17114718399))) (node (node (lf 51129237020685) (lf 1080959575597105180) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224218816401005428890) (lf 139654620758136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089175) (lf 1130524464560963632) (lf 2089175) (lf 2089175)) (node (lf 3211559) (lf 7969732114849716273178) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3506535) (lf 8117414160427787976742) (lf 1597603)) (node (lf 11342766245) (lf 9371783753541599313964) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 8855446081551400173658) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 6789077436038792790028) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 11678031918) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 139650191573046) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 124804099866638) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 6493974567954688507918) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972893719) (lf 981897977390645326) (lf 5972893719) (lf 5972893719)) (node (lf 34638307680279) (lf 126457662455886) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224362949183415074970) (lf 1130504672277626912) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 8117423157731438084116) (lf 3195139) (lf 3195139))) (node (node (lf 10403111055) (lf 688156) (lf 10403111055) (lf 10403111055)) (node (lf 69823216672815) (lf 8855419052257054507084) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101304993) (lf 1022424880169648188) (lf 15101304993) (lf 15101304993)) (node (lf 3473719) (lf 8117396139432208695322) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1368199) (lf 3424633) (lf 8117450194722365145136) (lf 1368199)) (node (lf 11745468587) (lf 9150566939844758159404) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1144052852273938532) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 6936696424625011425292) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 1144014369970962486) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 12482936890) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419557713788998) (lf 1022424877485293588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121032761) (lf 5903633724897170210836) (lf 8121032761) (lf 8121032761))) (node (node (lf 14564139161) (lf 1008923973335646294) (lf 14564139161) (lf 14564139161)) (node (lf 1405154423445192728) (lf 14362116182) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555702301) (lf 1022408385884373028) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211535) (lf 6789122477532624715798) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455658008) (lf 1035940071326973980) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13624713411) (lf 981897974504915022) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1130524465500487742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 6789140497428692369440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646725) (lf 3506559) (lf 855787288662622268) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 123156980039726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120960038027404) (lf 1022408384273760268) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856716849) (lf 8560081960708442816524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422740499) (lf 15033491552) (lf 3422740499) (lf 3422740499)) (node (lf 3691405331) (lf 9298086856935755857978) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603545) (lf 1130506870629826582) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089211) (lf 7969687075554907602964) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236557) (lf 1135030259721961477) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115755) (lf 136354475212896) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101288655) (lf 1022424878693253158) (lf 15101288655) (lf 15101288655)) (node (lf 3326231) (lf 7010609507207108591638) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 136347495596060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112163408068740) (lf 117654455763028) (lf 112163408068740) (lf 112163408068740)) (node (lf 136905372803303) (lf 1130524466037358662) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260753) (lf 8117396142730743578656) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 7010510435711887654948) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1135033558256893980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 1144040757645852756) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 5903624713299868942348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 9060515868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 102266795671606) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 1022407284896333838) (lf 62127843434513) (lf 62127843434513)) (node (lf 811059) (lf 666610815545278478) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 927853682350473292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416491669) (lf 123158993305676) (lf 12416491669) (lf 12416491669)) (node (lf 12765696388745191374874) (lf 1022424877887946778) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8523849825) (lf 792714903646765076) (lf 8523849825) (lf 8523849825))) (node (node (lf 85837127663780156267462668) (lf 927841584031383580) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 963882476215369804) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800657) (lf 1022421581366280248) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375405) (lf 747682205907861530) (lf 3375405) (lf 3375405)))) (node (node (node (lf 303109) (lf 3441003) (lf 8117423167627042734118) (lf 303109)) (node (lf 11879653541) (lf 117659287601196) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1080987063388242016) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 5903651734897633214476) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593105863934074886) (lf 981880385204600878) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 96218744414351) (lf 1135007169977679926) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 1022438071222370318) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 7305658328797149446158) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 123151745449989) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 139651802185806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057755) (lf 1130507970812559392) (lf 68725987057755) (lf 68725987057755)) (node (lf 3514795) (lf 972858889278717972) (lf 3514795) (lf 3514795))) (node (node (lf 1269903) (lf 819228) (lf 1269903) (lf 1269903)) (node (lf 140200551866551) (lf 8855446073854818779212) (lf 140200551866551) (lf 140200551866551)) (node (lf 827491) (lf 138001326407740) (lf 827491) (lf 827491)) (node (lf 3227961) (lf 8117414153830718210074) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335897) (lf 3375485) (lf 990888681219424304) (lf 335897)) (node (lf 11745452195) (lf 8264961095818015064110) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 9298276037806919712880) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 7969714092754625363980) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 13691297868) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 12483067962) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384979) (lf 137998642053140) (lf 14564384979) (lf 14564384979)) (node (lf 136904835801273) (lf 7010438369321756573716) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 32437539397643) (lf 1117010363385823237) (lf 32437539397643) (lf 32437539397643)) (node (lf 1405189058262794264) (lf 138552827412566) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 68725718556701) (lf 1022424878559035428) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326223) (lf 8117288050842128351254) (lf 3326223) (lf 3326223))) (node (node (lf 15100813465) (lf 1144026463994478620) (lf 15100813465) (lf 15100813465)) (node (lf 14161633475) (lf 9371927887421373104206) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999238) (lf 124807723745348) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3162439) (lf 7969741125347505913888) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384601) (lf 3342721) (lf 8117459208518689669180) (lf 1384601)) (node (lf 103915728511147) (lf 136351119769646) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523139655) (lf 1022424876948422668) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584161841) (lf 7010609501709550452748) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161191059) (lf 1106020) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 1144016568389894202) (lf 1532083) (lf 1532083)) (node (lf 103971162662587912732344344) (lf 1130512368188047382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566573) (lf 6789122476433113088020) (lf 8389566573) (lf 8389566573))) (node (node (lf 33537051025429) (lf 139647037456484) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178115550791936065562) (lf 16107044964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114603735) (lf 137999850012710) (lf 17114603735) (lf 17114603735)) (node (lf 3522845) (lf 8117423158830949711894) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 1080981565829988380) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 1144031961552699476) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465800) (lf 124809334456400) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473749) (lf 7969840204539308245024) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 8117423164328507850784) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1135026961187029020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 123152013983828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621220008) (lf 1044959922616074328) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1812045835) (lf 1089564) (lf 8117450202418946539582) (lf 1812045835)) (node (lf 103915728511141) (lf 9298086850338686091310) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920480632667160590) (lf 1022435872064864268) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507124957360) (lf 855760900383555596) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 9371927876426256826426) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043033) (lf 1130524462816133142) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980590812) (lf 8117288049742616723476) (lf 16980590812) (lf 16980590812))) (node (node (lf 18143888187405) (lf 1135043454599921784) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648939) (lf 136354877866086) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698602703) (lf 1022421580829409328) (lf 14698602703) (lf 14698602703)) (node (lf 3293473) (lf 6493974574551758274586) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1204359) (lf 3424613) (lf 8117414159328276348964) (lf 1204359)) (node (lf 7046766631) (lf 1144052852273938460) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 9298140915524447191126) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 6936642381429482881036) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017446539126980612) (lf 138547525812252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 117659958689846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298454544) (lf 1022420479036063758) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056371) (lf 5903651735997144842254) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 1035940073407561804) (lf 14429642899) (lf 14429642899)) (node (lf 103366039732372) (lf 138552156323916) (lf 103366039732372) (lf 103366039732372)) (node (lf 14832853195) (lf 1130524463084568602) (lf 14832853195) (lf 14832853195)) (node (lf 8389599329) (lf 828743700665794580) (lf 8389599329) (lf 8389599329))) (node (node (lf 1319067) (lf 918836583665713180) (lf 1319067) (lf 1319067)) (node (lf 139100906021037) (lf 1080976068271833164) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321697) (lf 124806918438968) (lf 6510321697) (lf 6510321697)) (node (lf 3178801) (lf 7305703371390492999706) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1613957) (lf 3482023) (lf 7010609521500759752752) (lf 1613957)) (node (lf 15637881001) (lf 131952938975276) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 9372081019704308629600) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 7010456379322219577356) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 12214919222) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 9298167919530025418806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132995510293) (lf 1022405086275698708) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 7010609502809062080526) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 131950321729620) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841255) (lf 15435874388) (lf 105015642841255) (lf 105015642841255)) (node (lf 68725718605901) (lf 124805307826208) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 6493947550754970746902) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 17046683676) (lf 1564815) (lf 1564815)) (node (lf 140200551833775) (lf 9150621000632472748108) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 1044959920737026108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7969876230037792391194) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3506557) (lf 8117414170323392626744) (lf 1187975)) (node (lf 6862972516324592599178) (lf 7600896323561772761134) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 1022398488668962828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 6789194529629104635916) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 14362386518) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328744) (lf 139650460008506) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134423) (lf 1022401787874983958) (lf 14430134423) (lf 14430134423)) (node (lf 136904768684216) (lf 6051225691885624573972) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12550627467) (lf 1035947769988956250) (lf 12550627467) (lf 12550627467)) (node (lf 16711622809) (lf 131956025983066) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 1044959919126413348) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293461) (lf 792716003158392854) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 1144027563506122780) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 9298194954321929224270) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 1130524465903140932) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 7305703374689027883040) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 8117450185926272122912) (lf 155659)) (node (lf 127005338427555) (lf 1135030259721961500) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 1144037459110920276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 6124958620587021942796) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 113258757996572) (lf 8560280146579838173246) (lf 10403029131)) (node (lf 846773498580123812) (lf 9371909855430677545006) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714383) (lf 1044959917515800588) (lf 16040714383) (lf 16040714383)) (node (lf 958563) (lf 990868890010124300) (lf 958563) (lf 958563))) (node (node (lf 10182728842672787832836) (lf 16912523388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606373) (lf 1116994970223149114) (lf 12416606373) (lf 12416606373)) (node (lf 1008925627905540248) (lf 1022407285701640218) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800687) (lf 6789149498030877360148) (lf 8523800687) (lf 8523800687))) (node (node (lf 51129505521677) (lf 11543085084) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029098) (lf 138554572243056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089179) (lf 124806381568048) (lf 2089179) (lf 2089179)) (node (lf 3260709) (lf 720660608143589402) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3408231) (lf 828753596270444582) (lf 1597579)) (node (lf 3825606697) (lf 100067101294636) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1135024762163855446) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7969660049559096819724) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 11543830572) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 131953610063926) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 1130511268139532302) (lf 6107603027) (lf 6107603027)) (node (lf 137454121795762) (lf 693632413309550606) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1677910037) (lf 1144026464464650316) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 119860592590926) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569883) (lf 1130494776672829472) (lf 14698569883) (lf 14698569883)) (node (lf 1729451534465302640) (lf 8117414150532183326740) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 12819112079) (lf 1116994970222805020) (lf 12819112079) (lf 12819112079)) (node (lf 34638576148527) (lf 8265123241897275113548) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 1130524465097834552) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 8560081968405024210970) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3473779) (lf 7969849220534656024624) (lf 581639)) (node (lf 3020251147) (lf 9371873825534146887724) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 1144046255204073572) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 6125039685380314759180) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 1008906381149601846) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 9298194941127789690934) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022413882368851988) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 972855590743834638) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 138547525812308) (lf 14563877013) (lf 14563877013)) (node (lf 855784546461073558) (lf 17046683732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057749) (lf 1022438072430329888) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244301) (lf 7969687076654419230742) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 981896874993221660) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 9298276018015710412876) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 972881979761164350) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 1044919782925271066) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187973) (lf 3408255) (lf 972878680488017976) (lf 1187973)) (node (lf 33538124849165) (lf 11677630510) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1022405085738827788) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 792710505600253964) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 15033171973) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 927843783457488954) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 1022413882503069718) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 6936669407425293664276) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868939) (lf 1144034161046044762) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638710399003) (lf 15033204832) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553297944780) (lf 1130506871703568422) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227927) (lf 828744800177422358) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 6711574556) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 9372081009808703979598) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243881) (lf 1022435875957178438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178833) (lf 8560081971703559094304) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 990879885126402080) (lf 548883)) (node (lf 8486285992611741450374) (lf 139646433263644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1080990361923141716) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 7969633027961332547596) (lf 811083) (lf 811083))) (node (node (lf 11476787339) (lf 119855827861532) (lf 1044943972181082182) (lf 11476787339)) (node (lf 846773498580074636) (lf 8855446057362144362542) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523155985) (lf 1022401787338113038) (lf 44535523155985) (lf 44535523155985)) (node (lf 974931) (lf 6124985643284297842702) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (node (lf 12013838485) (lf 13690896460) (lf 12013838485) (lf 12013838485)) (node (lf 1117015867454455960) (lf 1022420479841370138) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 140204511707326) (lf 6936768486617095995412) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 51131384569877) (lf 837769590141796380) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 139654889193596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089167) (lf 1044959919931719728) (lf 2089167) (lf 2089167)) (node (lf 3227943) (lf 8117306067439661121562) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7231979452087373643814) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 112161729380396) (lf 11879653543) (lf 11879653543)) (node (lf 1044953874296258756) (lf 9298167939321234718810) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194637) (lf 7010438364923710062604) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961448974183116652550) (lf 11678048302) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458762415) (lf 8043699250522946633782) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 137998239399950) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 720654011073822734) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 1135020364855738446) (lf 2214797333) (lf 2214797333)) (node (lf 30239992635415) (lf 131955220676686) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1022420480244023328) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 882786896194338836) (lf 3227907) (lf 3227907))) (node (node (lf 12819062935) (lf 14362001436) (lf 12819062935) (lf 12819062935)) (node (lf 1432179320012849198) (lf 9150566957436944203852) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101272225) (lf 1022425979681292348) (lf 15101272225) (lf 15101272225)) (node (lf 3506487) (lf 7010609509406131847194) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1630343) (lf 3449251) (lf 8560172052492199690288) (lf 1630343)) (node (lf 11611234467) (lf 8855446056262632734764) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 9298240003512342544486) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 7010483400919983849484) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 12483338298) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 117660227125306) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788950) (lf 1022425976996937748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8120901689) (lf 6124994653782087483412) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 1405189058262908952) (lf 126458199326806) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725987057693) (lf 1022413883442593828) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244303) (lf 7010483406417541988374) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455658000) (lf 1080976068271767580) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14161584323) (lf 1080977167783460942) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1044959920871243838) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227973) (lf 8117306070738196004896) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253521) (lf 3539327) (lf 7969849227131725791292) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 11677761582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 1022418279878557708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695761) (lf 7010591487311040937996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 819205) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 9371873833230728282170) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 1130507970141470742) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 8117261028144852451348) (lf 2056411) (lf 2056411))) (node (node (lf 33537319477275) (lf 126452897726564) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 138553498501216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603739) (lf 1022425978204897318) (lf 17114603739) (lf 17114603739)) (node (lf 3277083) (lf 8117414151631694954518) (lf 3277083) (lf 3277083))) (node (node (lf 11611185315) (lf 138546787287068) (lf 11611185315) (lf 11611185315)) (node (lf 112163609419908) (lf 1035945568885194836) (lf 112163609419908) (lf 112163609419908)) (node (lf 136904835915945) (lf 1044959921408114758) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342673) (lf 7010609512704666730528) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 792723699739787300) (lf 1204357)) (node (lf 1384489) (lf 1117024657037197340) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1117024657037197396) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 6051198665889813790732) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 126452897726492) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 8264979114614571089974) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1022408384407977998) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7969660050658608447502) (lf 679987) (lf 679987))) (node (node (lf 10256777044238889312262) (lf 112159112200268) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12684927125) (lf 13691027532) (lf 12684927125) (lf 12684927125)) (node (lf 12765696388745191309338) (lf 1022425977399590938) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8523817073) (lf 7969786154746709934100) (lf 8523817073) (lf 8523817073))) (node (node (lf 85837127663781805736230924) (lf 963870381587218460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 981896874993287244) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321753) (lf 1130507972423172152) (lf 6510321753) (lf 6510321753)) (node (lf 3457325) (lf 8117315074638915878938) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3457387) (lf 972868784883367974) (lf 565253)) (node (lf 12416524453) (lf 119858310889516) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1135030259721994336) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 6125012663782550487052) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745239183) (lf 1080959577006932014) (lf 11745239183) (lf 11745239183)) (node (lf 105015105872015) (lf 1144014369366638646) (lf 105015105872015) (lf 105015105872015)) (node (lf 981902380672499858) (lf 1130524462279262222) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 7969741115451901263886) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 123154228576340) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091763) (lf 14362001492) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332555816989) (lf 1022424878290599968) (lf 53332555816989) (lf 53332555816989)) (node (lf 3383707) (lf 990873288056635412) (lf 3383707) (lf 3383707))) (node (node (lf 1564827) (lf 15435874332) (lf 1564827) (lf 1564827)) (node (lf 12819325103) (lf 9298167931624653324364) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 1022435875286089788) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 855768596964950042) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598041) (lf 3391869) (lf 1044931877553176624) (lf 598041)) (node (lf 12550791339) (lf 8855256906177794457646) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 9372081028500401651824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 8117288045344570212364) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956877) (lf 13825515598) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849681) (lf 126456320278586) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384967) (lf 1022435872601735188) (lf 14564384967) (lf 14564384967)) (node (lf 16712007896) (lf 675621313334919188) (lf 16712007896) (lf 16712007896))) (node (node (lf 50031738724379) (lf 1135024762163740677) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 139652339056726) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 1022425978070679588) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178773) (lf 6936723451720333836310) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 113256409186332) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 8855446074954330406990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999206) (lf 138001863278660) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260743) (lf 8117315077937450762272) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646745) (lf 139647037456389) (lf 972880879511273532) (lf 1646745)) (node (lf 97318390292621) (lf 138550143057966) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028331806791) (lf 1022425976460066828) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129454063665) (lf 7231970430594467725324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 8265105217603160948794) (lf 1466531) (lf 1466531)) (node (lf 103972048137830297584074776) (lf 124804636737558) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566525) (lf 6936696429023057936404) (lf 8389566525) (lf 8389566525))) (node (node (lf 51129237069845) (lf 1080990363332509798) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124557991190806554) (lf 16643981412) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843415) (lf 1022435873809694758) (lf 1843415) (lf 1843415)) (node (lf 3178785) (lf 972859988790345750) (lf 3178785) (lf 3178785))) (node (node (lf 56628003282983) (lf 1117010363385823260) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 1008926169741606996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465768) (lf 138003473989712) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490133) (lf 8117414157129253093408) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 7305793446681575456800) (lf 286725)) (node (lf 88859811120682653817520134) (lf 123152013983772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 1035951066443415636) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 1044959922884509788) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 1105948) (lf 8117459209618201296958) (lf 1812062219)) (node (lf 97318390243469) (lf 9371873826633658515502) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1130522263121756172) (lf 13893198023) (lf 13893198023)) (node (lf 132507124957360) (lf 7969849200743446724620) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7748434236364146507923) (lf 16643981317) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8855446063959214129210) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 1044959918186889238) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980590780) (lf 7231862348601457147924) (lf 16980590780) (lf 16980590780))) (node (node (lf 33537319477269) (lf 1144050653720461432) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648923) (lf 138553901154406) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114554583) (lf 1130507971886301232) (lf 17114554583) (lf 17114554583)) (node (lf 3326241) (lf 6789122479731647971354) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 3457381) (lf 8117423166527531106340) (lf 1597575)) (node (lf 3288670245) (lf 6715398563727063498796) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 8486511197877514797142) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 7010429357724455305228) (lf 1859755) (lf 1859755))) (node (node (lf 112711552835723) (lf 139647037456412) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 119858981978166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461164236816) (lf 1130506870092955662) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 6125012664882062114830) (lf 1859795) (lf 1859795))) (node (node (lf 14429905047) (lf 1080976069681348684) (lf 14429905047) (lf 14429905047)) (node (lf 103366442385556) (lf 139651667968076) (lf 103366442385556) (lf 103366442385556)) (node (lf 14832853147) (lf 1044959918455324698) (lf 14832853147) (lf 14832853147)) (node (lf 8389533793) (lf 7010609506107596963860) (lf 8389533793) (lf 8389533793))) (node (node (lf 10805764239) (lf 927843783054671900) (lf 10805764239) (lf 10805764239)) (node (lf 16980091053) (lf 1117004865827668044) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 138001057972280) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 792718202181648410) (lf 3211569) (lf 3211569)))) (node (node (node (lf 122887) (lf 3359091) (lf 8117414165925346115632) (lf 122887)) (node (lf 3154485291) (lf 136350985551916) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 1135033558256894052) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 693631313797922828) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 927841587856785462) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 9371954895824997842998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 1130491477332590612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 8117414147233648443406) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 131950455947348) (lf 14563877015) (lf 14563877015)) (node (lf 855785096552530086) (lf 16107044948) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51133398229021) (lf 137999447359520) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293449) (lf 6789095455934860443670) (lf 3293449) (lf 3293449))) (node (node (lf 855771900466610318) (lf 927853678659469340) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325175) (lf 9150666036628746534988) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280644) (lf 1022424880303865918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 891797393983979546) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3539325) (lf 855785089639366712) (lf 1253511)) (node (lf 1417261) (lf 8264979110216524578862) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1022399588180606988) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 6936768482219049484300) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 7600977394952135344186) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430036119) (lf 1022405086409916438) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 6125012668180596998164) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1080983766262743130) (lf 14698111115) (lf 14698111115)) (node (lf 1116994424628641944) (lf 136354072559706) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123160135155916) (lf 1022413883576811558) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326229) (lf 8117360108436166410262) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 117653516222492) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 9371981930616901648462) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 1044959921273897028) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408207) (lf 792721500716531744) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 891800692518862880) (lf 286731)) (node (lf 127005875298467) (lf 1144037459110920220) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489772093574) (lf 126450683117652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 6493893502061884063756) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 9060384796) (lf 8117459212916736180292) (lf 11476770955)) (node (lf 792728653582860428) (lf 9298140893534214635566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071970524325265550) (lf 1022398488803180558) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958547) (lf 1044912086343876620) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 16912449543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606357) (lf 1144016568390025274) (lf 12416606357) (lf 12416606357)) (node (lf 1117015867454570648) (lf 1022408385213284378) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523735103) (lf 7010510426915794632724) (lf 8523735103) (lf 8523735103))) (node (node (lf 51131384602653) (lf 1080958476085461020) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 139654083887216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114521807) (lf 1022435874480783408) (lf 17114521807) (lf 17114521807)) (node (lf 3309861) (lf 7969714100451206758426) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3424615) (lf 8117396146029278461990) (lf 1335443)) (node (lf 7046832169) (lf 102266124582956) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 9150621006130030886998) (lf 14564270277) (lf 14564270277)) (node (lf 1126030763894587562) (lf 8117234002149041668108) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 918828891447050372) (lf 963864887183458348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 136351656640566) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 1022425976594284558) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 7969687072256372719630) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 113258623828046) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 123159127523406) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698504347) (lf 1022413883174158368) (lf 14698504347) (lf 14698504347)) (node (lf 1729451534196801632) (lf 855765298430066708) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 1319055) (lf 13690830876) (lf 1319055) (lf 1319055)) (node (lf 69823216705591) (lf 981896875664425036) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944727638820388896) (lf 1044959920468590648) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408183) (lf 7010591495007622332442) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171591) (lf 3506547) (lf 8117423173124600873008) (lf 1171591)) (node (lf 3959808043) (lf 1116987273641623596) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1135043453861691492) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 1035927978913873974) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688749) (lf 112162668904506) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 1022420479438716948) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 990869989521752078) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 139646903238740) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 1130524463487221792) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326221) (lf 8117261029244364079126) (lf 3326221) (lf 3326221))) (node (node (lf 1297054836503805968) (lf 1008918473160097820) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4765294659) (lf 9372081008709192351820) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1022435875420307518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 8117540254620284813338) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3441023) (lf 990893079265935416) (lf 1253509)) (node (lf 59926403915789) (lf 117659421818926) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960038027460) (lf 1130491476795719692) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974385) (lf 7969786150348663422988) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 15033475168) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 927843784531230778) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1022418280549646358) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 7010456383720266088468) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 123154362826848) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064487979) (lf 126458870415456) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295948) (lf 1022421580158320678) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277079) (lf 7969822184643240591382) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 126450682986524) (lf 55528357437477) (lf 55528357437477)) (node (lf 918844288368394372) (lf 981902372551442516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 1130522267014070342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211601) (lf 828750297735561248) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 1044923081460154400) (lf 548899)) (node (lf 8486322021408760414342) (lf 1080990361923141660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 1117019159478976596) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 8117206980551277395980) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 123151744991239) (lf 990910671452045392) (lf 11476885643)) (node (lf 1433647) (lf 9371954891426951331886) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1022405085873045518) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 6493920524759159963662) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 17046683655) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685090981) (lf 117661435084876) (lf 12685090981) (lf 12685090981)) (node (lf 1794139) (lf 1130506870898262042) (lf 1794139) (lf 1794139)) (node (lf 8523849849) (lf 7010555462912068419604) (lf 8523849849) (lf 8523849849))) (node (node (lf 51131384569869) (lf 12214255644) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 8855365009061525962828) (lf 1548349) (lf 1548349)) (node (lf 1144037465285902542) (lf 1022420481854636088) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3260711) (lf 6494001596149522546714) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3359083) (lf 855775194034716710) (lf 106501)) (node (lf 12416524455) (lf 113261241024556) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 675616915288408076) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961593089371192508422) (lf 918829990421299246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131403519221903) (lf 9371873831031705026614) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1022435872199081998) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 7969714093854136991758) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 1144027564110495822) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 136353267253326) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555817045) (lf 1130506871300915232) (lf 53332555817045) (lf 53332555817045)) (node (lf 3260675) (lf 8560172037099036901396) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 14630469660) (lf 1269911) (lf 1269911)) (node (lf 105015911309487) (lf 9298140910026889052236) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890961569) (lf 1130512370738184252) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178809) (lf 846761397710192666) (lf 3178809) (lf 3178809)))) (node (node (node (lf 204817) (lf 3187075) (lf 891809488611885104) (lf 204817)) (node (lf 12550774955) (lf 100067235512366) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 9298276032309361573990) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 7231844329804901122060) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 12483354682) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 119859250413626) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511405016791359471638) (lf 1130512368053829652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 6493929535256949604372) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 32437539397651) (lf 1080981567239487574) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308765289750265880) (lf 131955757547606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556749) (lf 1022418281489170468) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260687) (lf 720658409120333846) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455625232) (lf 1117004865827602460) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 1135020364117213262) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1022425980218163268) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 6494001599448057430048) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384593) (lf 3244417) (lf 8117423179721670639676) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 126455514972206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960037978252) (lf 1022420478901846028) (lf 120960037978252) (lf 120960037978252)) (node (lf 7584194609) (lf 828739302619283468) (lf 7584194609) (lf 7584194609))) (node (node (lf 10403094675) (lf 1089636) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 1008908577555513402) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 1022424877619511318) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 6125039689778361270292) (lf 2056379) (lf 2056379))) (node (node (lf 51129505521691) (lf 131948912345095) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 139653010145376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843419) (lf 1130512369261789222) (lf 1843419) (lf 1843419)) (node (lf 3375389) (lf 855766397941694486) (lf 3375389) (lf 3375389))) (node (node (lf 774711505958748292) (lf 139646433132572) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 1117010363385823316) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 124809065988176) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375445) (lf 7231970441589584003104) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 8117360116132747804708) (lf 1335429)) (node (lf 2751782949) (lf 1135039055815114780) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1135043453861691476) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 6124985642184786214924) (lf 2056431) (lf 2056431))) (node (node (lf 42334217805837) (lf 131950321729564) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770743847) (lf 112162400469046) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843418129) (lf 1130494775464869902) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 8117234003248553295886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282175639) (lf 112159246417996) (lf 12282175639) (lf 12282175639)) (node (lf 103366442500260) (lf 126457528238156) (lf 103366442500260) (lf 103366442500260)) (node (lf 104576584816600607743361050) (lf 124804905173018) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523817057) (lf 8117360107336654782484) (lf 8523817057) (lf 8523817057))) (node (node (lf 10805797015) (lf 100062269456412) (lf 10805797015) (lf 10805797015)) (node (lf 68723570745373) (lf 1008918473160163404) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555800609) (lf 1022424879901212728) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359023) (lf 6789194537325686030362) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155205) (lf 3506539) (lf 7010591507102250238000) (lf 1155205)) (node (lf 15637749925) (lf 123156845821996) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 8855473106447699329120) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 6493947545257412608012) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892722831) (lf 1116988374025961518) (lf 13892722831) (lf 13892722831)) (node (lf 131403384938639) (lf 8265105215404137693238) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076869) (lf 1044959917650018318) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 7010555459613533536270) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 123151745449991) (lf 5973155865) (lf 5973155865)) (node (lf 105015777091751) (lf 14630469716) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398294605) (lf 1130511269347491872) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178761) (lf 1044916484390387732) (lf 3178761) (lf 3178761))) (node (node (lf 12819030159) (lf 16107044892) (lf 12819030159) (lf 12819030159)) (node (lf 140200551866543) (lf 1117004865827799116) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1130522266342981692) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 7969849208440028119066) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598057) (lf 3416479) (lf 8560262124484747264048) (lf 598057)) (node (lf 11745452171) (lf 9297978763947629002798) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 124807858315334) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194319) (lf 6493992581253686394892) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715087) (lf 13825531982) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384919) (lf 1022438071625023508) (lf 14564384919) (lf 14564384919)) (node (lf 16712007864) (lf 7969669061156398088212) (lf 16712007864) (lf 16712007864))) (node (node (lf 10404368996933625331722) (lf 1135024762902249558) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 136901614297257) (lf 123159932829786) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890977997) (lf 124805576261668) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195157) (lf 747680006884605974) (lf 3195157) (lf 3195157))) (node (node (lf 123156108083344) (lf 1035941170838618140) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 9298167932724164952142) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 1022435875822960708) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342663) (lf 6789194540624220913696) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646761) (lf 95666437472284) (lf 990895278289190972) (lf 1646761)) (node (lf 103915460059301) (lf 139649654702126) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523106831) (lf 1130512367516958732) (lf 44535523106831) (lf 44535523106831)) (node (lf 7583965233) (lf 846753701128798220) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 9298122885732774887482) (lf 1466515) (lf 1466515)) (node (lf 103972048137830297449857048) (lf 137998776270870) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389500989) (lf 7010483405318030360596) (lf 8389500989) (lf 8389500989))) (node (node (lf 33537051025421) (lf 1080990363466727526) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559987) (lf 16912449636) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114603727) (lf 1022438072832983078) (lf 17114603727) (lf 17114603727)) (node (lf 3211553) (lf 1044917583902015510) (lf 3211553) (lf 3211553))) (node (node (lf 56628540153895) (lf 1144031961552699420) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821732469624815622) (lf 1035947767908483156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 127558583386192) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408215) (lf 7305766425083811184672) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 882793493264105504) (lf 90119)) (node (lf 127005875314855) (lf 1035951066443415580) (lf 127005875314855) (lf 127005875314855)) (node (lf 7896134315035445444742) (lf 1080987063388209236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007725) (lf 5460875833932270125068) (lf 1007725) (lf 1007725))) (node (node (lf 2885804043) (lf 112159112134684) (lf 972881979022901310) (lf 2885804043)) (node (lf 103915728511117) (lf 1008901980485746734) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197967) (lf 1022438071088152588) (lf 13893197967) (lf 13893197967)) (node (lf 16175186096) (lf 8117423153333391573004) (lf 16175186096) (lf 16175186096))) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 9298167921729048674362) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930329) (lf 1022405086678351898) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104999932092) (lf 8117306064141126238228) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 51129505521685) (lf 1144050653854679160) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399583387) (lf 139653412798566) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794263) (lf 1022424879364341808) (lf 1794263) (lf 1794263)) (node (lf 3178789) (lf 6936696432321592819738) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3506533) (lf 7010555472807673069606) (lf 1204363)) (node (lf 3825541157) (lf 95669054717996) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 8855446079352376918102) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 7231790286609372577804) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 11543085061) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510375) (lf 123157516910646) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 1130507969604599822) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 6493947546356924235790) (lf 1859763) (lf 1859763))) (node (node (lf 7896026202252887867526) (lf 1080976069815566412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 13825114190) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1022407286104293408) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121098337) (lf 7231970434992514236436) (lf 8121098337) (lf 8121098337))) (node (node (lf 12819112087) (lf 963872580610506780) (lf 12819112087) (lf 12819112087)) (node (lf 138551150198956) (lf 1135019264605585484) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332287299617) (lf 1022435875017654328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 7969786158045244817434) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3391859) (lf 7305766433879904206896) (lf 188423)) (node (lf 3020251171) (lf 138550008840236) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 1144040757645852772) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 7969687071156861091852) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 963870384875814966) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1116992771199893558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 1022407285298987028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 7969849201842958352398) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 136348368306260) (lf 10805780629) (lf 10805780629)) (node (lf 855785096552530070) (lf 16643981396) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 68725718605853) (lf 1022435873407041568) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 7010456384819777716246) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 112155823800348) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9298239989218691383372) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 124807321092158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 972862187813601306) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384583) (lf 3359103) (lf 7969849224932702535736) (lf 1384583)) (node (lf 24741897609229) (lf 112161863598126) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1022401787203895308) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 7010555458514021908492) (lf 17114718415) (lf 17114718415))) (node (node (lf 792721505079378060) (lf 14630821978) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1080961229026328720) (lf 9150503897146556252218) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 972895731106496662) (lf 1130491477466808342) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1024123) (lf 6493947549655459119124) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 1117012563281772634) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 1022418281623388198) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162391) (lf 8560081966206000955414) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 119852807913500) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 9372026966613175435342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498665) (lf 124807857963078) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440975) (lf 7969786161343779700768) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 7969885240535582031904) (lf 548875)) (node (lf 127005875364007) (lf 131948912345116) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 131948912345172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 7010402336126691033100) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 117656670355484) (lf 1044942872669454404) (lf 13624254603)) (node (lf 846773498580123788) (lf 9371927869829187059758) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412365) (lf 1022399588314824718) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 8117540246923703418892) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 16912539772) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685041829) (lf 9298239979323086733370) (lf 12685041829) (lf 12685041829)) (node (lf 1117012018962432152) (lf 1022413882771505178) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902529086) (lf 747678907372978196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537050976269) (lf 11677319196) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 138555109113976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1761487) (lf 1022438073504071728) (lf 1761487) (lf 1761487)) (node (lf 3162407) (lf 8117288053041151606810) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3457383) (lf 7010609516003201613862) (lf 1597587)) (node (lf 7046897705) (lf 9150422824656682041388) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 9298194958719975735382) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 5903633720499123699724) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828891648401540) (lf 1116987274514333740) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 138550679928886) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 1130512367651176462) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 6125039686479826386958) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 963883579015348302) (lf 3825410071) (lf 3825410071)) (node (lf 34638307680295) (lf 13825245262) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 1022418281220735008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 7969849205141493235732) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 13825064988) (lf 1564833) (lf 1564833)) (node (lf 69823216705583) (lf 8486484170782192386124) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305049) (lf 1022421581634715708) (lf 15101305049) (lf 15101305049)) (node (lf 3424567) (lf 828746999200677914) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3252619) (lf 882802289357127728) (lf 1237127)) (node (lf 3959775243) (lf 1144008871808499756) (lf 3959775243) (lf 3959775243)) (node (lf 14698504331) (lf 1144050653250650212) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 6789122472035066576908) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 1135007170716205110) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 113262180548666) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1022421578950361108) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 8117540248023215046670) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563942553) (lf 981902375437156438) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136281) (lf 123159664394326) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 1044959918857977888) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162383) (lf 6493974572352735019030) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164750401552) (lf 112156897542172) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 963883575726997582) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022438074443595838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 6493992592248802672672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3473791) (lf 7305766440476973973564) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 119858445107246) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713499443340) (lf 1022407284762116108) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584210993) (lf 8117360102938608271372) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 9150512904345811009594) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1022420479572934678) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072827) (lf 693635711844433940) (lf 2072827) (lf 2072827))) (node (node (lf 18143888236565) (lf 1035951068658057312) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064422427) (lf 131956428636256) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101288663) (lf 1130507971215212582) (lf 15101288663) (lf 15101288663)) (node (lf 3293463) (lf 8117396137233185439766) (lf 3293463) (lf 3293463))) (node (node (lf 10773096719422698307588) (lf 131948912214044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 109964384813188) (lf 1008923970718318676) (lf 109964384813188) (lf 109964384813188)) (node (lf 108807751488355205487591464) (lf 1022438074980466758) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244369) (lf 7969822190140798730272) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 8117540257918819696672) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 1117019159478976540) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286983) (lf 1135033558256894036) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 5682263784414951669772) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 123154362794012) (lf 1044956066809086032) (lf 13624369291)) (node (lf 34637904994343) (lf 9372026949020989390894) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 1130491476929937422) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 7010429358823966933006) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 17046757502) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685090965) (lf 119860458373196) (lf 12685090965) (lf 12685090965)) (node (lf 12765696388745191374922) (lf 1022421579353014298) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8523849841) (lf 7305703368091958116372) (lf 8523849841) (lf 8523849841))) (node (node (lf 85837127663781805736280076) (lf 918834384642424860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 9371873843126332932172) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1130506872911527992) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 7010510430214329516058) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3391851) (lf 7969849215037097885734) (lf 172037)) (node (lf 15637749927) (lf 11543412780) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1035951066443448416) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 7969669056758351577100) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 95666437783598) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 1008906378532257846) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698569923) (lf 1130522263255973902) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 8117288046444081840142) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893717) (lf 117656670355540) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 138552290541646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817037) (lf 1022421579755667488) (lf 53332555817037) (lf 53332555817037)) (node (lf 3416479) (lf 891794095449096212) (lf 3416479) (lf 3416479))) (node (node (lf 12819062927) (lf 15033171996) (lf 12819062927) (lf 12819062927)) (node (lf 12819325111) (lf 9371927886321861476428) (lf 12819325111) (lf 12819325111)) (node (lf 123709823844512) (lf 124807186874428) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211577) (lf 7969840201240773361690) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335889) (lf 3219847) (lf 972874282441506864) (lf 335889)) (node (lf 11611234443) (lf 7527091332868290822190) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 9372063008604333998182) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 720652911562194956) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 1135009369739460666) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 123157785346106) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419007622332438) (lf 124804502519828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 113643491687329514818043960) (lf 6789077440436839301140) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 50029725442067) (lf 1080981567373705302) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511308765289750265880) (lf 136353804124246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51132995575837) (lf 1022420480512458788) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293455) (lf 7969714098252183502870) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164750401552) (lf 1135019264605519900) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161600707) (lf 1144027563506171982) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1130512371275055172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 747685504442744864) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 3309953) (lf 8117450201319434911804) (lf 1646737)) (node (lf 97318390292645) (lf 131953073193006) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1022421578413490188) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 8117396131735627300876) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 819207) (lf 12013707411) (lf 12013707411)) (node (lf 1499315) (lf 1080966172667183162) (lf 1499315) (lf 1499315)) (node (lf 66526963769429) (lf 1022425977131155478) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 6493974571253223391252) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 131950455947364) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 15435874404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101255887) (lf 124805710479398) (lf 15101255887) (lf 15101255887)) (node (lf 3490077) (lf 7969849206241004863510) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 1008923970718318620) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 1135024762163740756) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803241) (lf 138003205521488) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424597) (lf 846764696245076000) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8560081973902582349860) (lf 1597573)) (node (lf 3288670247) (lf 1135043453861691420) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1144050653250650196) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 6493920523659648335884) (lf 1958091) (lf 1958091))) (node (node (lf 80999653353768227677749252) (lf 136348368306204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 113261912113206) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553310987325458780586000) (lf 1022413881966198798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7305586271203111387150) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 963882479369502796) (lf 14429659287) (lf 14429659287)) (node (lf 103366442500244) (lf 131955086458956) (lf 103366442500244) (lf 103366442500244)) (node (lf 12765696388194831515674) (lf 1022435873004388378) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523751521) (lf 8560081965106489327636) (lf 8523751521) (lf 8523751521))) (node (node (lf 10805797007) (lf 1116992771199516700) (lf 10805797007) (lf 10805797007)) (node (lf 12685107373) (lf 112156897607756) (lf 12685107373) (lf 12685107373)) (node (lf 6510321745) (lf 1022425979412856888) (lf 6510321745) (lf 6510321745)) (node (lf 3457327) (lf 6936768489915630878746) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1220741) (lf 3539307) (lf 828759093828583472) (lf 1220741)) (node (lf 12416589993) (lf 11543543852) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 9298194964217533874272) (lf 6107521035) (lf 6107521035)) (node (lf 8389500973) (lf 6789095450437302304780) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198697611) (lf 1144009971790233646) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 8486466144289054965814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076821) (lf 1022399588717477908) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 792711605111881742) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 123154362794068) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 15033172052) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605909) (lf 1022425977802244128) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 8117540251321749930004) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 16643981340) (lf 1237135) (lf 1237135)) (node (lf 17114325179) (lf 1135019264605716556) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 1022438074309378108) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 8117423161029972967450) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 8560280138883256778800) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 9371765740242601426990) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 1022395190134030348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 6494001588452941152268) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 1089620) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833297) (lf 136351925076026) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 1130524462681915412) (lf 119311441649815) (lf 119311441649815)) (node (lf 16711876792) (lf 8117243013746342936596) (lf 16711876792) (lf 16711876792))) (node (node (lf 12550627475) (lf 1144031962157006934) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 14630551642) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 1022435873675477028) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227925) (lf 8117315072439892623382) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 1080977167783411740) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 9371954909019137376334) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 1130522266879852612) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 6936768493214165762080) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7379454317793767374980) (lf 95666571690012) (lf 8117540273311982485564) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 9371864819434403758126) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 124803965648908) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192074417) (lf 7969840193544191967244) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 16107217008) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 9371909862027747311674) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 1022435872735952918) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389369917) (lf 720657309608706068) (lf 8389369917) (lf 8389369917))) (node (node (lf 51129237069837) (lf 1135033558995271782) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559979) (lf 17046683748) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843407) (lf 1044959919260631078) (lf 1843407) (lf 1843407)) (node (lf 3244321) (lf 6051252716781923729434) (lf 3244321) (lf 3244321))) (node (node (lf 56628540203047) (lf 1008926169741606940) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 1135026961187029076) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129196200) (lf 138004279394384) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424599) (lf 855771895499833376) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p32817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x331469e8221008a03341968037083644328dbc07f05b60f228dac50300fe142c16d83c9236704941a451af829e46ae072807ea34b1a8c1d483ad068a2aba8cac6a30c4e187424680df00fe053c0a283490386030469c83ad075e297269ccdc90b5634e2467c04f009a014402988d712fe0d24246864d0d82233c49983ad08761c3c435885d102246544a5511f86b62d0637889170dea235445983af0792230c0ff8d6e91e723e430e91b311e608fc2fb868291f3187447bc5f50d0123ce8d791ab236a2df437a91a516821b6c2f88dbd1b7210842d282cb0de61bc437286f511ea2dfc5af8ad911ee23cc47c8b77018a0b7c07282db0c9a1b0451f8d3514e6092409d83af223e44440eb81fb22c146968d282df15b20e6451f51b3a36646ac36f8b7d16831bcc3788b5f235a2d0429f85af1b8146d630e8686a36746cc37a8ad8a3672df41cd89b8a363054436e51af96fa0d8c36f85070de246b65bf871916d51fd63fa84c6a35746ac36e85f10bea17dc36f8b7d072a1bcc372861d0dea46b438c8b6b11ea2d7c56c8b770a0e19343608b4111f21ad429f868705b60b7c5399189075e219e38088670e1d46b63788b7ea3571bc430e9199048617d42f883630d0e46ac5bf51a783fe469a8d5c2cb0dca1bd447a8ad916ee23e432686c105b629cc12683af06b644440ff8aa8a34f1bc437a83c9234d46a63c4873ea34f085c6b747ada15a1eb28d2c8f511f323e403f474380be1d0c405519da33a1d028d1c4210276169c27e91a1894a467e404919d909e1fba8cdc2df00fd466630e8680a1cb18a430e90e500fe465e02682c8a32b12ac29a8516a32745048b1519190de45d48b6518f82a201fa40bc6c3095a146440b881f0f8e21c41bb86110e1d463632a86c3223d462e14383a6a3132df431f8a3ea30f0b5c8c2c65f0589460e1bb917d0a3d46068b785310c5a12e425b825704a600ca8bfc307060a44ea1dec6f10cd20ef28bec7c90f9e20628bdc6f10cc21c4a3ffc8530ffd42de376815b0a8a42da8bcc7cf0f9145de3d89175908620ba891c61922461f1288ec6ed075a4472202c4050bb145ce85f8858a2e301f4175512b8b7644aa8b7c6230d4a14c28b6c3f90b9d45ae0ba81871dd945a604e83e508c1459e798818520054526217807ea27b204441b9148a1431bd484f839121420c14183913ca2cb10ec8b1c4ad0a2d45863c0915f8e86017a84fc6f50c56097c130909ea2bb213c3dc47bd90361ef28adc4ad09a545662eb85fe8e771cec3cc485b8cbe1a1a41dc83b0c311cde39b885aa2af096c3165155a27618b28a9c869101d448632e8680a217017c88583588a1b1bd417f91208a13142403d850c85cf090417042e385ce01d41715151824a0d2a224c44b089200ca8a7c5bb0ba5453622090ea877b0ef438943c387861c4a8a5c5bd0b82084a8a4c5170d2e18628a3c73b106a18628a2c7012287186442c886910691ce639c8816a2832174408513d889e44f289fc09702d244f62268032a277111c2218032a17b42f440851398bc2174289bd12f10d944d62df85c100651f8642187e0a26718d42488437013a117a898c4ab0a7a145a889c125068d219e8898866a25f214c416512d849a0a8a854d0a90c3144ae1fc85d2a25320bc4218800a24f038c17451118e1e444415151258c322054891c843107544861db838aa23f1bac12683af02b642e685c870ea23b0bbc1b9511b849a0bbc1bd51198952134288bc51708be203c43487dea22b203c889c86910b11e7e421879ea2231e7c421886ea21f08443328214a21b0d5c02f910b8f761d0e4208742a2130c0c35580ff068d441e1e78408a20b03940ee510380a208cc1568210815300f414380a8a203215c3be50ff819e073207bc0f901ee1aaa87ec2f9071543ee32f80a9011e097431650f985ee0d1a87bc4d90d554036806900f082a404287ac1030a5612ea806c41708424032879c03f029201fa878c1e103e943be02983d50882101a876c23304620a2a802d005082a104c8035005a01a106c8024485890a0f54203509ba13643b420583cf08d943b6213846ca137121484d50eb8dea095431650e98cc6439e220862c8003003c00084c107cd4396028823500fd438e1158350a1c3094486fc4450c59138627086aaa1bb014c215807ea02b19e433e9014a1b70a1c17550d98b7a1bc435550d78512434a86ac28b21a700f405450d190ba20aa3c4c8570f111f6602887d8a19f08c402881e104291f6610a801d00fd001e00780070002017c1fd873d10aa1f62866c6e70f7e1f1c39d873910b2205c28c851b0d1a182438047758dda10e40ad87750e761efc40790b786f21a6c28e47758eea1f7c85b81968e0b1bbc38250cb8c0a1c0442c873b0f7e21141b986150d391816302860b0d3a0dcc864c84910a61f0a863c0730a1543163f186190e7220f2861c4a909d61342860c16102ca00ca85fc8690f7d42f639b886aa17710dc22f50ab8c8242aa85cd0af06ed42de2d5845ea16b0be419150b38ed6213c3a950b18de6111429847078dde1c1a857c86b215b21743e050ab813a09ca854c85d106d429e1778378a14b1bac255853f0a2d428e4348866a14314c43548390a13f14c425b84b9006542762de8665041e177284dc3d5081d426621b83f9090117ee039807905d517e62fc807d0bf5) (ReplayFast.packedGroup 6 0x1a8437a8b7516da2b5c4ae83ad07520ebc5538a7106be0b6c872447ba35e20b436f436d86da136c36f436d89961bcc37a86cd0db220b46a485a5084213946738047026213ec40288550ece045c077816d1a110da64799199119e231430e86870c6e17c42fb85b911f21b341b4804b08f61b7c41684fd082a11f41b68d49192e169406f807f21e606fc0948cc50e92339a46ec805106f21543b3436d8dbe13f423e882d0dea19b436680d711ba0b7c07180df106e0fe41b683a71949237636f880986c601fa27ec82d00961b346fb8d45082e04ec2d484fd00fe43cc0a18cd919fa1d2626784fb100a21543b391c289fb04ec20b80c505be038c06f8c81196600d404088cd039e1df43bf8857109e1d2440480a109fa11441f283f31bb5233637a8189074e36e2465c8f9233217dc30e868711e6233c462882d03ae351241bc41508fa32dc64b8c610b4a04ec27d8809109e1fbc252845108aa0fcc655447b8be217dc37986e50dea1b648d7883709fe140c03f80df05b6232c23e847b08f2325c2d58ad7167e29c45ae90a5049a4492465c6f31a8a47042b38dfa906f46bc23b86f30de220dc6d28d45027216548d78d450c4e165c283807f018a038c06f8c81196600d404085af1bf611c40ea818b07e61df46ed885708b21d240504837a35e11dc37986f108fa20dc64b80df0b2a211e283807e906f16ac41b8b4f07f22db241bc47d0c4e141c03f80e301be31842d78cbb08e2115c58a847f87f22c721b4c47711e6466446788c50c3a1a1c2f885f70bbe16e447c86f30de2189c6f4836909d246bc6a085ab106e4724283807f01c6037c63e8caf08fe16bc6f8847108ae2c5458e8b17095a235a41bc4ff16da2dd45ae8b3f0c9e1b0421d90a50b9e45d440a43699bd223cc8cc88cf118a187434385f711f21a8433686cd0dbe37b42d28421105a350406b813b06d2132c27384fb0286202403f884f01c61fbc63e84a508aa11441f98dd686d337b447c91990bee187434388f3119e231436f882d1a8204ec6f480d70842169423b85f10bbe1b348e485b70a660da4408d1d309f50da637a836906da2042416c14d235520466da8ded0d6618dc2dc86f30dca1c0418b886110b233544218869104a203c2e284c122ca2ff21b6cadb073229041b1919a86d337b46f486b30c6e16e437286270c9e1b1c8b68829105620b4434885d10a6208442c8811106e211c43685c70b8a0f74465870106d233e40a1807f05be038c2378c7d08aa09ac51943698de61bc437286f5099a1a741b6843b16d22b541b4870e86db186428b836d15a9232e1ee86270a66114c25e846d1625231630e86870d6618dc2f885df0b721b943508627009e0134029848d125e0e5446286d909ce237447e864f11ca0fe46f48ded0d8e45b44148869104221642e2870107ba14cc22984bd08da2472464c64f0d9245b44158333118f2174423869c918b189c026861d00a61234028804f0de61bc435186df069223144638cfd192233e423e88dc918f189c026861d00a6123446e88c700a20134464832d1af211f464e48c99b4a11f465048c780a601446d0832d1ae9231627488d111922334462864d119613fc46384ad07f2235a497c627009a1874029848d00a2013c2f886a3125e0d245a08db91b2e32946b58db519e20cb46dec47d11892d0602786a300a20d246de839911fa22ac16b8b409b7b1bd446a492f8be21bd436c892f11aa01441cc88fd223e0b5c455492f8d42013c02984e70c4e013430e848d1b7236f46528db519e211f4267892ea3b3073c499c9330ed5475e14b8a54a39f473c08691d5900e1d7642b875ca3a7202442791d18efe07528e7c41d09f9473669c873ea3971dfc0eb51c58a7247128e4c6f30de21652465c8cb0e3223428e3cbfb0aaa2eaa8e2c5430a7e2e728e1c0eb022d47062d18b5d0a7e2cfa467c61d119e1a1a8ded1bd237f46fc5dd853d181146fe29a8537174d46f66198bb50a922ffa8ddd15d0f4d44068808748a37344a45c947af90a61eba8d3c6f5074d212642988490d3946963bd919590aa1d3a8c8c1cf101224ce427877e919f466447988f9119e1b7c1b18932a2532b841d68aae92bb1b04326895d09cd25a6360864d091a25761fa870f226e173a499c5f70be21b7c4b485df0b721b9435086270c3a44a416d90e500fe43741d482b1009e25fc273848d0c9a1b04499895ca25317dc2f886df12d21bd41ad8ae1121e46e45c28aaf075e469a4b4c6f11725235e36384d12252173a467c6f11726466436c85f10bee177c47985b911f21bcc467850709fe2d6446b896916cd235e36186e50c4e187437a804d00a2014c46b897f234a123432689338e1e464449949698c4e01fc07185af08e20fcc4b44de38fda34e642b874892d32d2459183e50a7a378a467c6f30dea233c6198b0112d234e2467cb73233217c437a861d0c4e1a8c37286d9119e2b8469cd19911f217dc8d786d90d46465469c83ad075e46e40a28347155d46e603f82db14f5465647c91990bee46540fb82cb0be21bcc37886e50c4e18741d482ad042600c48dc850309b601fc06f848d166e29ec5c28653049a1b0488851b98b2a102c0e1848ca32b17dc8d786d90be21bcc37886a30dea469469c91b50b2a46540e0840b069200c48db814b07920b5c0fa83209a7b34c464b8ce71a56)) (q (ReplayFast.packedGroup 6 0x20d609a910c8f7f0b2c344473b8e761efa407c34d0db914be2de83ec80c3242c373805b00c220d447a88a90c6e1acc3f888c10a5e234c1248399101e1b944898c7d2239203e177883511520e6412488f50d6618dc37383a919011f66473857311d914be3f888f50d6618dc32f86e700da01ac037807104b60be464b8395110623e4380885910d2203c1dd83930a5e16f43ec81b9059114be31681530d56217429788e690bb18b43558435094e1472417c2cb0d051e6e421879a8ba700f4021847480c3242c373803f0082174c2de86a700c223d445888d311f620bc31b86b30fe20c8c19088c1072a0d341d582ef03fe1b2438083370f5e217a417c623007a010c299847311b2155446f47c188764292030c06100de174c8a585bd00d600f402088b111f61fc464b839f11820b8445481ff1aca31c41348d508f6305dc68345d39216010c01f8061003a0104037805b0ba61c2443388f51162234c2dc8655049a0ebc3f8821111820f241f686c505de23ec0ff90332032170c2e8882b105e217442187c10f62447419b8395069a0c92433c5d30dce23d445886370d6619543f88c9711820e5436283b110cd327632e8682992f00fc02090b48ba71b9c030801d00de1fc410883ed192e23d4458891311a6230447d85b90c6e093432886c903fe16442c085930b16238c47688db11ce0fe421d8539227a43442e94c9780c201bc00e87f104220fb4373803f008223d4458891311f616e431b86b30cb61b9432882f906460e541cf837f1152220c316824511f210d48a24c919f063bdc0bb8e4c990b3e0472581771de90fb62f883ec99030dcc63ec7bf10d2216438088f9110509e613c862c98c317c432c868097fb25740fb82cb05452d0632e868692bb17c4497c6590d0524761dc86e491fb12b428c47e990861fa2433c88310ce23e601e80430a66156c23a88d891e7233c72881771f0d233e0b781831c81233626091ce918b1bb412683ab06e521de2da9104906b00f402082d704a20a32412c6210d0d208e3cf87c49013432434e47f1807e01043dcc2f70f711e76434879c8f730d6c1904783843a35fa3b3d1cd00bd1d3e15582b107251d26035806f05c11b9632d871287db19642ed436f89fe1b6a1b4c6c32231047e421882480b7016c01e8043233217c42ef88f30c4e11bc48586b30c6e16e437986f10dca1bd4473891311a623ec46c864d0872150c46f83e509561714410882310d2214c407883510be147430c836f0e01016e47c91990bee187434388f3119e231423d811f1a8a0da433686cd07da1b7c698874900fe031407180df18da325c0228081016a1d4c3a7884f10aa1ee43f587670946017402d83588ecf0b7c37886f50e322b8c5248399074e34d23a4cd310d461b340398129028a052c673874905ae0c840fa90f1006234ac1a483ef065a34f40608a9e8e931a8c170872d863e0a0c19043ed8bee19b436c8d490b4a202406280e301be0fb46368c970fd60204250c04511f9047e1b488f32332233c462861d0d0e16e447c84a10e921cb409c86d909d217c42ef86f30de21b94313861d023e1c642d18b8716d22ce42c78b5b0d8e12b43b3848d07ea235c268860f23261ff23b3c6f10d46070c0df8dc9068e33f41958ab0823f17dc378811f01be1e0c03f850716e9047e2f885f70bbe1bc437286270c3a1bd465980c903aa1dec42a874f0fe2011405c8de9052a047c2bf87668fe332cc313861d00960fd42468b2d0a0e01fc071891d19011e0e37a80df00fe141c5968ad70182070c53883af1b911cb606b85ab11f223cc2dc9199119e1acc30e8687118a0da42508749027218dc2f885df0cda1b340ea877f0f021e0c427884110361ee43f8887709461cb402e841508360d5c2e286c5104221a441488cb16da15fc59848cb8c9a173a250c36911f246642fb861d0d0e23cc46788c50cda1b7c2508809018a038c06f88cb07da1fac3f8885510821d3c3c088cd190a32dc022891d810202d2466c13b03a9232e30e868711f223cc8cc85f7119e23141b486df0942202406f80e305be03146fb8c81196604ec46680450102232c3bd88fd90aa1d3c05a44a18b5616a46fb43ed894612842108415083611446f68ddf079e0fb23a0c84f0e82017a3c2c7f3039e1f343c248118946467402f47498be217dc2ef86d91b4a16ac3a4807f01be0b6c37886e50c4e187437a87670afe1bcc5938b2b0a7e16bc6d5476794e22cb45ba8b6d15ae0ebc4b447499b4a16ac27486f10dca189c30e86f50a06141c3a48a71165a2dd45b68ad7075e366c0e189688e9336942d586f30de2189c30e8b4f165a2dd45ae8b6d095a193446b80c107ea123227ec05f235207ba1b6c82310a6217a1b4c47711f2466430e868711e6233c462836906da047e2f891071bb617dc23d8d45081a132c204803100561bc435186f50d9a13f41568d7900921d2436f8df7027616a420e84fb100a21543b38811236e047c0a48cfd23863362408c327067e046c67e47498bee1b6427f91b4855b0ab410944fd9a8a132c36684fd196603243a484db1bed1d2609d85a9083a204227ecdc90d46037c061807f055e140c08f8d79069637dc67e83350b5215ec553436d91f223cc2dc9199119e187434388c506d217dc23b85f1081a1024015802f06da16ac2ef84db09ca15ec36f86f10dca) (ReplayFast.packedGroup 6 0x1a54387520b85ee0c7a1e1c6690785482635d8848a40f0d6c36f520585ee0d6c18e520384a20a3a900c251058947fe128862ca3fb14542b351fb895614628fcc2f91a6235e28fbc43b0cae120a8fac3850d5547ce3918b88a3e3112431651ef8f4e45741ac51cf8736056c8e751ed811200ca8f5c15b102d47a627784d2a3cf13bc26251e58c7a43228f1c2f9072145de8bb8336871b0be41c64ddf8cae377a8b0d161039947863a08752a3bf01f403c8512a3bb185488b51db85de0dd28e7d0cd06e94736070846ea39308d410b51c380ee0faa8ddc14d06c90b568dd82d4a26312a489851c180e6144a8dbc24906ed46d6335862ca35712a426251a984aa0e2a8d1c2f90d55467612a8d78a3330234869519383e60a2a8c3c6db0bb213a41fa84d0a307177c36d51818e7214628b7c3cf080d45b631c84eb0d6e12a42a483e5098a116c3f087f8a2cb1abc25684ef1c5d458e2b18702a297198421484310bb1451611b8210a27b0e54382513983ce0842898c4ef09a1447e214911b88561b6a88bc7390d3938be1f28e2ea2231b74887c4310dbd441e0a88510a1fb090c2fe50fb858a0b1c12c8214a1eb13443ff8812a1e31eac39f50e584b60e2a86dc5ab0b4a403a868c73f0f560b4a865c5e31be318e46f84e2f8a7a38bc42050c9a22a1c0285cc63f0e0142de41b8734a14f1b1c437886d22ea1ffc42684d10bbe13a437150a58a6e10e4422509b898a42663fd8826a0f7159438150338ac21c0a42bc48f10ad40663f488149f0312b42a184390a2d3d0612085fc9deb12ac725c43b0a2d38be26287d7102537ee21c851a9bef1cfc3d582d49be30f942e24ded8c6e1c026f4c24d06f51f9e3f387ff09a1377e122883a9bb70f3c205484188722102464c5bb119125a637489688eeb15143ba4dd78de646026e4c6ed230532ee3749110923b1bac88b48fd8dce432a46bc5bb11ad233e21c90b6902f1bb440b4607807a43ea302c6070c09232e06b91a290f31b1c8b6486980a6426a42bc64f213117462dd85d090ab1bc448e43c38de20f0a429c18719751d3e37a874e90a30614467484f808e470a426c5bb11950ab602882ac905b08fc416484b8dd223f2422c6eb22c5210e1d5911a90831bac8984001883a000241fc4d921e920e607190da86ef1bb41bb45c58b721712085c0370215173e2dd85ce83e300e40f841ef807207ba1f4c03b07d10f9e01d83e6814700d4051409f806a027a050c035014104660238118822f011c08b411b808e046a08ac0470229043e01b810e8167011405940b7808a02da05ac045016902e602280b884070124101420580920812100c0490401043601b810c90531bb485343fd80960ff21fdc04b07f5207e43488388fb721a441440179082005a3eac8410fa91e5642087948f1721043c547a990821ea23aac8410ea91f4e42087da8e67213c39947cf909e1f4a3c9c84f0f251dae427876a8ebf213c3af47798f9e1de2401c81f10051fee40f87fa8fc7207c3f14777903e1dda41dc84310751fde42988508faf214c3fb47cd8f9a1f5a406c7cd10191fce3e687f290371f3443c47dd8f9a1f723e5c81b0f951eae40d87aa8f2f206c3cb478d90361e32398c8570e611f4642b87d08e5f2154397478f90aa1e3a34ec84d0d3920f6425869c9073211434e4619907e18623a3c83d0c311d1641c861880bf1d1c02f473f8e8a017a39ec73f00bd1cd639e805e802f1cd400b47338e66005a398c731002d36e61d786550dd2056c12690b88f931f243e788730e1d36d632285bb22710dce376837286f71bb41bd43758dda0dd21bcc6ed06f11c0637387008e1f1ba4387451b8dd6146a28fc6eb0a3d145e37585168a331bac28c451d8dd614722e3c5b90b8d17262dc85c898fb16fc63e46e58de21b9202dc6ef00b5369612891869b43014488740a981c602a26cbc053220d35e637a90fc890b014c2424d75846243c26b5c08b21ad0846028821084270144109421580a2085210cc0510431102e029840a881f014c207440980a61022203c053080d1036029840c8e271bc4389421780a2085a0fac04103e90e4e37a83928a631bcc29840ad807a02b2055c03d015507a62e081e887b716fc1ed4111807e0442061c04d018517762de85dc824f013c09340af807a02ba2edc5bd0bb517662de85d887d7010c1f543f180860fc21f7c04307dd0fce02183f287171bd41c5438d8dea0e321c7c6f5071d0e4637a83908e071bbc3814ce78dce339a202c6e708093526379916e9a8b01448a5472f8e5e005a6a0ce2f1da205dc7a04d3d8d56041467c4d318c4a098412f86ab1a5712cc25a803299fb33f47fb85a51ff133f62d585a920f533e63128cf8919b04dc01d88cc99f3188c04c913499e30d140e083488ba319342e843ed8b7a083c1f64ce78dd61bb45804c3585fe0edc8a844058dd61ba461a435f8cba16f42f8840486bb0d7c1ae4cd9908e16da66ace871e62060c8014cc5829e077263ec429085a0f6a423c505108d275e63e89d7174e15045da4cbb82de060c7244cb7828a050c36f435d86ba01fa659cb8507f22d62657c5f706ba1b72655ce531dfa06448014ca5834616da650c04f00a20d2a640cea31c1205dc7484c7d98fa155c2a28bfe98fb27cc29e8a0291f30d7c08e834690cf197447b485d8b76194436481ff0ba1))) (q (q (ReplayFast.packedGroup 6 0x133c68250eda1da0ab41a38214a71b2dac2f08b6ca717133c5a74a07812244d2502ca0714094e2668f85a71a394ba69aa92e8a70f013c0289252a70b2b5c9c1c3ad154d4e062d38da6a6ff0324658530389824c0a9beccc3026e351a606c5e918194d9609580eb02294cf635381ab034a0d2a5e2c32906a12f0e2f48b76978316f45e0933d07ca2f142f08bc2978317b42f18bc107ca304a3c1d3611bca106c6fe41efa6ca1e0c6b14011802207ba9bdc13b0266336a9bccd1302e231d29bbc0cf26eb020c04f53738296144a9b8c0d9019632c29b7c42d07dd4db609f80f302214dae0ad8adea6d3051c0ee5367835a0b2291fd23f06c94d9611482231aa14d8e01d80391ab14d86211841f1bb113f60ef84fca6bf4d7c0c2817319814d7e666816f1a254d7606780d718fd4d6e3a0873d0e96499e3ae9266939f27442f189cea6b311ac1f85357806e00ec668534ba69631d40c18ccca69706149a553558042018c0555353942a34929a8cdfd0b4e380a9a7c049008a326a9a6c08901854d2e0c48c62a6934d246c9821f1afd4d2611682231ac94c262149308a68f16bc3814be19a7605bc68c4bd39a8605bc68e4b9597c22e541f28bd2997f334c2678cbea68b03b446653438cda43f29a0c29919794cfe66784c11b894cf62de8c1b267730442f08c14a6732e945d085e3173d4cde30d8680942f17845c14a15942e28542f689b8a66b26b44d883e513714cce8ca80b2a20344040e75331a53e1dea997cb6d0bc62daa61ecda90daa380261bd32f186e17b461e532f8bc617a461c532d8b7a4bf42fc532b804e02aa97bcad725ee2dd2994c5c31a754c9e0968116a64b012c0238cf697e714ec59e49eb93da178c4f54bf18b7a2fcc2f18bf0a6474c8c36786d11b4d4c8e6d686d31c0528562de8a150bc6283a983d3211a964c1c6a35321a642169c2d08e00a64337e42ce8df4a61721fc985531f8c2e147298ed3131a754c6e69d84c11a8d4c662d48cdaa62f12b428c531585be1a1a989c5ab1bb14c462d58dfca61f16ac6ae530d8b7e0fba985cd430b4a351a984c5bd0b7e136c205487f8b5216ac6fa487d90fa21fc03f53078b32350a975c03f25d54c1635385bd0b820d1c1a483c10425286e035806d03b9285e2de8a111436178450b53038b7a27bc4f685e113d54c062de806900ce17f297fd2ff190e060c66e52ff830e062c6314a07940e178450452ed9c0a05d497652fd8c361a1a8e8c74123a14bee87882cea5f337f433e8d92a5ef16f45b68a71154e0ebc0ff8d6ca5eb16fc2b283ef25e7188c23752f182ca058489a52ef85ae1a0a976cd251c0a061c0c58ce119164bae07a92e9811644d2973c5bd00f601e42fe4375903245e41ba52e58876146a8acc42b22b11d0e3a184f8a2b308dc8ac47d58faa202a971c77d0eba042a970c2350429175e2eb86daa5bf038c86952dd860a097c1c552db8bba45142ec52b98d5e4ae296cc0e308dd4b5e0728cc4a5ab06ec1c852d38be21a028f2cf810a86479243cc5bb10f14b4635485210a56427c1c952cf8cee1202942d28500ee33128e5c741239543a62de90e8a59b0f742e252cb820612ea964c11f10291f8e3f1882687e710bc1f952c7862e1b7a962c7e909014b0e1fc88d6a5831bc495fc2f70d554af60f08210a5770be485a831d0292044295cc5ed0b894ade1ad90f8a3f31bd48fc45f38be644e42ee52b58bee018403f52b381ee4a92331c2a1040103fe205840721de198a07ec12701fe03f435547dd8026002c23e80b507f61d663ee8758a5634a7c39a52af898203ac08752ad8c3e11ba955c4690c594aa606b8785093d4a9e182825f07211d8e08583510f7a1d8a952c14702214a8e15e91fea5431734101529f906e045294ec03501a61cd2000c00101414a6e076816f02194a6602e805908fa0fec08d92978fba1dc294ac4c1079a0f9a3e6c3e70f9a1d32949c0790a214a4636d8364a51f01cc288528d822a0044100528b829a0772944c42b08194a1e30f84708ecb1f343b25285829e1442941c6d90c01128604284a0a5030394174807903b949fe0708cc4a4fb10643a0527b80fa0ba293cc2f7068949de332820f0bb549d6315828aa4e7089c01c8047025e457a938c10101160e140b6483da2ea20f2937c67d16dd49b608086aaa4d703ac086526981ee0442933c10b0016027a932c0f50221498e04580aaa4c30f3c1f7525f810202d40508d390ea149765ba8b250a9e2e4a92dc7150e3a2dca92cc7231725495e59a8b2d0e3a2ce292ac081016d494e3538348a4a308ec0fa514980864522927c4210b4e035c408524d81820f22925c4ad09522ffa924c2ef11f9491e06580c91fc9491604280b4a487035c0668eb0a48310846fe523f82920c8a91ec4ad0952300291dc33f02860d926edc4271bb548e60ef81eea46f0a140fa52358562037c17052338e322e2a90bc6f5242d0e3e12a838ea42b48545c5522985fe48a2918c719143948be07080ae8cc7198c316522d8caa1c3a915c22922bd48761ce90b98d6a42e290dc2ff0772486c90e5229876a096c1c9522788721182912c5b91bbd488e1d18704a443083c1a5521f86b6482a90ec3b90e25486e3108392a4330e84382521785fe1aaa8c1c4e92305485638c8b6ea42701cc0884cbb8caa32ea908c61706f5483e2dc8848a41b) (ReplayFast.packedGroup 6 0x51e6081816c8f971f2c3b75407a80e512aa3bc7c328eb14743098848a8e712ac0ad946b289551c60bb84c8a84f1b1c42446bb8b761aeca13541585f65052a37c6610bb551b627784c6a8d71bb44098819109245e430a837aa89714f4a25546988761472a2ec53d08725172a0ac2532829519e12c820b03d147a635e91e8977f18cc3178bbea8cb110423854638d3220eaa30c09d0c8209c2a2fc07900e60b82a2ed1252895516e78a8fa102ee399aa2ccf2b1d02060c7fd54578c8220eaa2ac23f05c1514e0c781911ff551461968fd4a89f0524932544d84aa0be41cf8390a33b0e7c8ce4c598876147a629c07500e60d92624cc591892178c6294c558bda3152233c4670c59172635b83e50b92512e25594489ceb3ebc73a81711fd939de7d88ff102e239daa24c4390a39511e9d280aaa7234e440458290a87314f4a1c45c9a5921722a22c0e3015d510e30f846ca87708fc1b254398d6e18bc2f684ab07ca10e42e292c90a393356a1c943b030e33529f6c3b527d950f6a1e8fdea8830eeca0c543f9f0605f4726543d9cca05c47cf4cd5a87605ec7c14cab99aa32ac0c3818b1c4950ee77381751ded50e67f48f1d02de3ea2a1bc053080600caa1ac235042550ce892851ca86309041754c478bd2311aa17c07722e12ede2ab8541176d50b6255851ca8570a3c9d9920087b30f6425d43858d520e1429854298c6a09c2a13c6eb0956231aa12c079046a0444190542381be0baaa10d175229d507e17f83b70725082617c941d02c6057c89a8c35041234ac8d1541d84b60eec1c946198872186441d9179102a233aa0dc08b0159464e1299192a833096c6bc428b8cbe0b5c341828b0bbe07aca0b4a4d93e22e9404e8a4ca82f18dc35985c6a82b07cc0f454138bc621725fecbfd0a5d49de84e927725ef10ac20351778d9207fc8bb85e110b930362f68c0c895f0f2497b40f1895e03c295ac5f5256925a62dd896887cf10741f35411825e4eea3b1c1350ec5493e09d924e9a631bd4698491d887224728d5c6b523554eb637a93aca3b303bc8ec5399825a4e62936c12d24d91f7606687dca39f151c8e74e2f8d6e38baa04c2ef2811503e33092daa7ff04c49ff4bc5826a2f1294bc0cd252d4e8606693a0a7a708dc9e9539f82624e7a974c03d25d1497e063925ea52b105c94a52af82624aba950c22325414a0e1219282a4671c7c9195261885e49829bbc3a10e0d095e2238256a473087491c52b98c5e4ae2999c17126ed49e61ad927890f3193c43c5255818e495290ec559243948de11c9236a48f0334923524381b2490a2e8c6c10ba1213e095884e909b1b0442642ad84660ab2421c6ed108520fe1e9883e907308fc41c47a381960b4c99987a2a38f02248e352bd84624af2a06c14724c9024e06f8092884f109c930534d81b64d32a05c42d261945be213916e9b2f109c6cb4d75808235d2a04c249075a0dca3eac2fd0fa9043609b810ca4070b5c901451b82b6146aa03d17d06f1501685e870ea80710c4289518f847e463aa00c14924d14ffe26780ef02314ff602381310e814fee03e807705c2197c17553f98cd612329fbc0e327d14fd601283eea7e7188414547a98f521e024f3d3e313fe279c2a58a02a7e3025c04a862ca7df052c93447d585f600ca3d6c65d21cd0ce617783390f5a0dca1f3c7d507cd468e37a91a28b9f185c30887e922ea120433b85cea7af19a41e38712a35715548d5445b886e116a947d24501de4f5a163c077251d0afe1638621057d4fb617f90e4a7d7051c088926501f214c29f4c08b21a54f8e9f185350a7614e44f94bfb93fe2fec2ac8c3284af029412b8098a7cf4f9c4f4855513994f9e2ad85591739235e1fc85e111ad4f960d18530a7c74f8c505853f13d14f8e2a38541181149ae095926aa7c3457c40584faa7bf4a7c3da427f810209fa9eec07900ea077213fc0c7014107c613f862c802b00540f853db8076106c8af5101a20202829ecc42900fd4a5e04293a0a2c304b48b0526d82de073a081c10324d90ff694b83fca7af42cc08a53d58a4a159a9e9c5d50426197c30047d58faa13e2971d2e3039d4f460a88364a79f05dc9de53cd8856102a9e5c67709494f2623580aaa78f054436c84310a1d4cc699881cca78b038405553c381c2434a1e7c3cf084e0faa9e0c42d0a154efe069845501414ef604180a0a3b304b48ec8116a77704541ab93b98f7a1dba9dbc429080d4ed63be81d6a767022406d80aa86770cec35553b1847a43729d7c0f5272d49f6025927ca75b0be487b53ab8036008c03f53a98032008403f52679a72499a8b0c04722c10f461e883eaa74f090c2ff529b82664a6a9d2c08d011e18b29d1c42f07dd4e8623e80b4a38f036c86951bd807a038403f4b9b874a1c1a2a1c543237a471c4ebc54b0a9e2e6a2a1d1c523790ad64eb82b50a8615642aa89ca8a870ad44f3855b17350ad62a3853f0a86271a155c2ab056a18b29cfc4cf022d2f16076810a84eb08845e2426f84de182c13a539d8e7e1ef41a8539b825a03bc8ec8114a3ab03b40bd8137097e043608691d509f14e66113832b06a14e5e0a58110a18f01dc86351d181aa4742078c0ef01e2445c28e409381260aac0615395810a02ca428c8511c2e05cc7115393874a1c129bcd379031205cc633539185160a4407180aaa71f)) (q (ReplayFast.packedGroup 6 0x486492446bba4921aec92d83bf16e951ae12a82e0a4931afc35d83a90d622b5c37682ef24920e544db94e916ba12ac2a0815b28d651dca4152498e0a4922a74c58b29d154361268397013a0b341b9873b28514926a748ad70d760ea43588b73136e15641cd9249293e12ac5a7858516b953a656b86bb06e22dd41e4950b2a1a0e544db951116ba12aca745511a0662c6438d8b6f0cbe5444a7882490f8a1e6ca3082cb0d0d544651e950f85ae1a1aa7fd4f1049253fc3e2550d8e0a542e92d8b74aa031104a8047f98a8251aca3b87f88feb093417786bf0d6212a442487c310860dcc0c081790fe945ce1b991730e0151b6358946ca5770be419180f525755426320945caa0f191c3298bdaaa0b013c02681c4a9eb1aa4298509b89de426aa78c39728111ebe0ff87c30f5e0cda865c3ad05de432aa5bc07503a702ec87d41d183a201540e95421a842200298fc7c906f547e62ac839b293d372e12691468ff3056c98f837a8d771aec90c87f88d772b5c1b88aa70d762dd41d682ef0dda1fe435f86b10d9a47e42848b4f095213bc6e588490f8652daa77c6ed0492515e21b9456a9d30dc455382ef0dda1afc35894b70f8621242dc8b6aa96f44f41b88aa728124e4c51e51f9a3f248862c38b5ca3f31fe456b86bb09560dc45538b75075a0bbc35f86b10d9a47e42848b4f09de53d40ad89b6a3f3432c2c78b2ca19712ac329870f10d645044638ef5072a14cc38348ef8d62432a35dcad70d7623ae2c58b5c8d770dc455382ef095645ec5b686bb0ffa0dc455386bf0b22164c5a794b716591fe65b987f90e2a2dd23fccb730e4253ba136c26704da20ea1b8c37129d11cc61d091f88ba318ec3a344c790921ce4309851c87c34fc40b643718ba253c43fc89b7169e056c2a0837107520f145ba913d102d0dc62e88b4f0d7a13bc3fc89b70a82056c47788eb05ee12ac37594f1064e1ac45b585b92a0a2dd4425881510261f5c3ff8849098e13148ad82f505e60f840898705072a0e94a6b8db9147a0dc453893650c7648843b48b6d0e62193421f883aaa0b1fe44db854105ee12ac35886e516de18bc2f694db102a204c08f87d70fee171c26386d703d6041c1a68320a9b715048fd45d1a9e21fe425589b702b615042e883a90e0a4e4c1ca8a3d0492536a2e8c7f9136e15045b584ab29e254145ba86b9136e056c17b8705072a04948a881f72a0e20ac2e88b6d244236e45385507a2821462a82c7f9136e15040ad85b90dd61b942c68b6f165a18bca3486490876205441d824d078629c2a6dd4db06ed518e1cb82490c6a518a3fcd4f12a0a2dac5ae87f9136e2d3c25484ef20662c642ab909aaa0b1fe438d8b5d0b0a2dd29e2c08b2789540e38d8b748ff32dac5ae87f929d353a456b55018cba51c4213846ca9d34864a7847f9a9e22dbc9c994f1136e1ac451e8397049240cc3818b190a660f9404e94e929c62d3c25484ef098a1fe4a7fc11f0f3637c4a3085df0f7d53a62df861b07e253a240fc86b0e1d1fd635884a909de207c3fa54fd9092204c28b54fb8c560b12a7cc0b1059153de85f8820a9eb1bb46e5946b1092147c3e19210a9e353c45b951aba24a51a284cc3e51be242648d551478cae10dc8a354f1a9e21c541e28b74a9e70e6c4db54a188765282a78c7210e2a2dd4a77c6e516dd53b6310828e8ba3178c2e854858b765212a75c6ab06070c04181428b84a20a2aa74cc79288a1a1a8a1c5bb0c9e450aa73c30f0d5553962ab8a0aa9c71bcc25892bea9c3010401f8322a9bf098c31654dd8cb6210440a811f1be2177c34054dba2fa1462a15c25105ae50aaa6cc1672839453e0ff914e918f1bb485688c6a9233524a488530a9af056c2a08816a8e351c4a3254d58462084a540c65515014386379865f21c1534e85e8e4aa9a345f428f4a818ca62a028abc65f22ad533e32f91fea99b16ec21d948482d74fec344416982d605a489a527b80ee49eaa65c15b1b9153261e28712a98f0f1437254c5a15a52b2463d4ad118d524625b84b9292218b2a61c44108dd52de27794b6a9834fc4a3c54bf831e38e2a5ecc53251550dea1b92da89a7044c26954bb8a6a3bd2a5cc6610bb14ae687b8508a1371ac41f2909b257138be2558e2ea8db12a4a3654b787f213428f4c4a923d152d62dd864f087620ea904c5bb241152ce17f83b7283e058c650815f226951c68e3848ca8974e94056522790b2454ca2584ab10be1f5c43087e128e2489aa4fc2ef0d6a527aa31d46306f152c63ea86aaa95f1ad437384a9284d52b630a869906e5527e254949ea9570d6c37054a985f20e4a1f4c5c307d1529e29f91faa85b14fca1654a582ee396a22dc3e508b54cfe99f8dcca9470be4a0e54a18cae20eaa4fc6cb11f952760ad9468a937014402985dca93318ac146549784021e543b652498d7e4922a34c4ab28d1378e6f1849e83c307841095495a34a073a880c083019e05c48805493806e00ec26454278b76509aa48c25d04b200caa47d17510f1523631d85c4802f005c3b647e38fc6489a34ec4c50ff61a72a45c5bb0c9e20eaa44d17d06ed521e25886aaa90b193c8a352278a7a489a181c3030065520e28e861706ed479e25491e68d771ac435d52b987ca4ae2a40c08b02d951fe1f784749feb056ca254f279fea060c793547d804e0442a3dc0d723b1) (q (ReplayFast.packedGroup 6 0x156c1ce809d2a5a2d2aa98c153283954b6356863d0e0221843f08437284e1182a4ec4ad1c9509c6a9686ad0d9a533457182712a1d48963d68b388f3b504c5bf427194920e7431f92250c42190c32e865f0cb22ce453e8b87048a07fca4e82710d12177c42e882b0e6e48745a542718136091416593f704e252a43cc83a90f3a0a8aa4ed2872a6215743808b69293a2162912ca49073a18fc37a83270d021a1c91282db2a66188c22284410c0e2da459c95310e0221648a98ef5169554ce343868104820be48ab85c10b7a07d42ff807b085e50ec237832128fa4b7a912c2410bbe29241ce863f0dce29f417080e32a621c04430811f244a18ac96c83dd291a2dfaa98c5330a8e11c42228b68a44b177c8ba885d170e16f4874862d16722dfc21a9224aa5b5334571951ba33a06eca26551180f60772a87c72316e95336263857716954cce0ad853b25c91d9e3b39332a967197c12882d72a220a3aa4ec6eb2999455e37a9156a90b1bbc95f43e9883e0fa2a29c18328a5437e37990de8fbb10543ee52b18d865452941c625296537c635b8df0977f18c45df47f988624a0a3e1c0492561131e3fc87c3098d47763908b8c898f131c3fcc58b0ff11ebe17787af1189131ea4e91dd098d1aeea4287de898f15dc26386bb0a9a13dc3fc86b10d7e0bbc376950f0952161c5ad51dd8aee1fe48ee8b92a84f0f945bf5209872e2e4c8fdd393149147762af87028ff347743fc872306e2131c37b82b50d6215dc17786ed16d226d458b839b0af218f43808b4d10be12a4a4f9209075245ec5b051dd8ff20bbc35f85770d62131ca1389c3164a0e6c8ee47f9a3f61fe45b351fb898e47ec83d5123849a448c46251fb8b02546a3fcc6b10d7e0bbc37684ab0ff254c42a0815b2a5a47eaa98d51b1382131c38185810ac91fe61ca84ab2a361ac435f82ef0dda54c4a9987f91fea0e5c1d4881322f64824a9acb8527262902a99c705138154c62639531072e28cc2639393164554c626389aca3bb12ac376815b1fea4774a03551baa62131c2bb82ef16d22e4c59293931386056ca8d8a48aa6315dc1ca952f8e0a2e4aa95c53f0aaa2ec2a91c727171954862388475250e110c9d18680a93b15dc4e144c7898e1c8c1b885810f85509e391858106e118564098819109245e430a83788f871c8c1b8857713861f0c3fac57516d11f0e2bb8721171a1c8c1b885590d7e0bbc3fc83ab14fa15fc32f8b390d0e527416b87391492218c90e44c7898e54ac35d86b10d7e0bbc37687c3138216442a68b592a4612a442488132a42162c5b347c38dda40cc38187050a660e543e189b50b222d349eb8a6f07561fd42dc8b5e8f871ac435f82ef0dda12ac2c893d70f861fe41d483ab22f629b453a94272a411f0e17786ed1366263c46287c30f8e212439c8613108954b64098819109245e430a8828a84f509c40944c7aa5615dc2638b9320662da2263c6bb0a6a12ac35885770d7e0bbc3768b9313864e4c382815b14920e5412488290f86131c3e3552b8b02458c2bb8b92aa5315042ab8b16aa4f14d42a689b4aa4b2d9c2a089c0aa4716e45be552182b647ea26ac04b008e1352a8ed51d0ab215544d6551d9646155c4e051c180ee4702a8dc249280d546624b8b2a918b0bbc462550f96fe1a7459254ff85ae0f22a69c2c30791094e1298210a3b742b48a091daa6cf06bc9b352ef8cbe4bbaa2bc65d09194b363299456a4231a1423685df259947c632e91f08933126424051dba422147a6fdc5b90c721bb432a824d107521ce37682490c6a20ea3fcc15b0ff11cee39d8195031a394a39dd00303123a1a2bbc73b0e2a476c5b3871d16e60eb435f947529a645e4a6b887316b215dc6fd54d38e761c548ed947513821c6c5c594f11086291c53d94738cbe543a3fcc6ed0d6212ac3fc51db8e2a1cec38e857516e5432ea6995148e771c1439d925b0e2a1cec1ca83ad28e615c48ed94730e2a1cec35f857116ce0eb44e0815b2196535e8bc88730f8e1ce4256870f0c1e147aa39c7150e760e541d686bf0aea51cc8edd1db28eb2d9c0ad89c0a8e71c54a3950bb813a190485d5473a2f221cc6fdd515166d207e32f82c28e771c7439d881f167e1cec9c98395167a28dca0487c722c61c0c4d88739162614cc0ad8dfaa893056c2a29448903f1c7439d8575167d1cee39d83950d621c541d686bf05de496c40f8b670956231c4359515166e2704a6b90cb8aee2d6240fc73b0aea496a39dc81f0e761ac41d686bf05de1c7438d837116c6458c4de9473163d207e40f871d0ae20dc240fd0cb0e761ac41ca83ad0d7e0bbc38d8b3316c612ac40f50cb8aea546239dc395074a432ca7f86b10d7e5464890916316821c0c2ef82cb0a661cec4c589ad28121f1408f8df113711cee1d682ef0e7628eca398a328e770bbc37694090e761f0c3e38b170e7212ac0ad9474a9ff1c0c2af9518a1970e941ca95190d621afc38191630abe5474a8d94090f8e1ce4a9090cb162e53fc5af552196223fd4595551f8c221c3aa8ec9b5219626baa8dca3b219628d2a8cc71d0d75207e4638653103d545e2a0949caa2b194c387473b84921ceca7854e98caa53a2a89c251058554469d982c28e771ceca3054e98ca62a0a34ec5b907ca1a72a41c7a7059d51de77e818d1e49492609f812686e30dc455386bb8d76) (ReplayFast.packedGroup 6 0x1a9c2de8c4f0bf24b9c36f950908620d2484c84dd0a154d1e3928b92a13316f42fc86df268e16f42df85f90dbe13fc9d185df0b5e13a4311846d16fe2e4c5a58b5b164a1acc84c5599846e3512acbc5bd2a8f01dc03a85fca84f16f42df9546989f2e3462786dd188e559c5c88b752646458ca058b4b164a509c6f24c478b7a311aacac5bd16fe17845c34c5794fa0b345244c47988e17b42f08c56988f16f46234c4f8dba505a623cc47189d564e35385bd0b82084cab155678e4e559aac8c5c10506563e11c81f4ab1b2e443908b92ab170d140d38348ab1335842e18de0ab0f188c2df958588e20fc23b3cd3b18f2346406781330ecd560e36f84311e8155ee9918b88940f03ec50355098b7a17e411b910ea9c310c42fe510fa21e17f29a0d3411afd32866508b70a4b349645ba5095a9c216ac2d49094a9c3405c2d29012a83f1884341541797262e343908b90a4b717845bf52258e2a505a8c4cb711a631c7c5c44ca186e2302a61ac71d2b01083692c950b16e10826ab594e1076e1644abf9283186a0bfc65085870dea0824398919d1a62485c202941f1a56054c1068c4d23122e3c5228b8316ca2e445a38a790e2e091431f85bb0c9a2e24898945d2af5462620291890e2a1c845b48b8714922d2c53e8b8d0b76091431f8651226251749125189880a2d245b38a47170a2e4c53d82450b76193438d8b8b2a122c8c3d68b37226218ec8c45259a4b22e3c38c8b90a4b3496c92c558186e22cfaabfc26102c6507aabec43908762c42912d225164944c62dd864f226155ee59a87ad16415526072945497ff55249f189e70a9a2ffaabccfd31fd209a472d557786e22dc28eecb490e322cfa626cc4d23b955d6a9389b117e72fcc59f5527aa4e26dc2a08b5caae729bc1668a3aaae32dbc38b8b72aadf1c5c47f556d8e2a241a49dc71d06e224eaa70c59105fe55aca7083a1120e244c38a890aaad70edcab4c125256d4ec62fa85f700fd20c632e8053009a110424645d98be21762415c4ad105620c48a08803293a166c26848e180824ec246fc8df11c201fa9ecc05327b1559e38f8b90a36f0e5c8db54f983ee53e2151c6510545559631f839d0e01527e1d6949eaac70d140d98348a9af10eca4e9019090552c60c18e78a3b712b4a6b91db06f621aca8f4c59895a3162895c6c7225523f63798623089e52c23d7c6c10e1d182636487ae88c71a5c34586910d3223f222ec4630c12117297bc5bd0bfd208e8bd82128e8f0e6431f82490f8e218c2a3815b0e021a3c1bc45d18b721bb412485d08bb716e431c84370e8d0f562ee85db07aa4bda151c3ab118a07fc41182a2aac34af410882350639557e11e81f4aabb0c1412f8392aab74e9405455598886455aa43c323063e08ec8dd512b8c9e44aa897c08b006542a637994868fcb1a6c34983af0f9237a23a2c64f07f216ec3a290a9225e1f94967d2cf10f1555e020803f0641066e0cd8ab0aaab17b42f18b80aaa35544555555395a6131c5515551898e2b72aa7cae1098e2aba27ec04909f9553632d8680aa970e6c2a99172aa93154c4f3554788561022a97c5b92a5d372e3768dcaaa8b11142ae846caa87188404680a90d0d550613d92deaa7f2b8ca9ec39b138554ee1b68b24a35709ac5245131887646aa793c6bd226139ee7938e7a909b178c4265539875e0ec454c4af5813a1afa55bcaf50aee2adaa9bc4f706e154ce4208e2f102a1b3ca98c11f1be154be31d8dde94c7194c32a8a629bf710dc6fd552d849220a2a92c5b10a61099e30b8266a80b50144f8855b1749543e12694a0a9671f0429f90c8a91b17fc344542189525082264c4ab07ca14f426453f3a7e61a1aa10c4eb098948363748653086e20ec3e2886f241a0dca089c11303ee508426b48098dd20bbc404911ca82f1c5c5c454138d8a432a847c5e1211d50162aa855913a90db62aa8df106da1c029c8c72516e132ee1658cbaa677197c86f528d82ce5132103c5dd0bb24b6c1038602a4db13742844c1ba80a212a609c6490c962a12607cc0f1836178c6094c0d981a4cea8eecb491362151c59e4c4daa4a156429f89b48bd317a42f08c4c84cf099c23051b5891e10dc8b651a58852102a89fc0e505d51fde2a28641013a24723f1c54729391f6e014802d02d90a9e11981e5054e084227ec21d09f91e4e3b5879325191efe04080b28a4f1aac081852702d91e7614393f68daf032493691a527291afe6f883e50fc51726220846c833717240cd952e8b93066c5c994cd07422b8a1f1c0ad283609841c8434f83fe2e1a0cdc19b138509c6a0e86a722fe455a0cdc19b23b909be12d91b483371ab4a668ae304e22c9431e855b03362e1c1a78a49073a1c04430811f0fc21e6c1378b7f1be22d2a137cb7f0bbe027413785c308c2185c3df946084df02743df826e869f19642de8b250ab618f448b8913073e513412a90eb02a64e440f581f316fe44fc5b485c91695066e13894cd15c60c9c2e5819b14920e7ca268255272207ac8678b7f2966178ca0b8a7d10421f6ca09419b84e22c942ad863d2a1e165ca668ae305f219b4356891512220e7404e870110c2217c431811f0fc245d43fb87772a5a2ce43ce8a7d16fe178ca0b81ed291a0f8c2b88b690872117c0cd881101ae54c40cb419b8d7e0d3c36b813b026e066aa96c271164a))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c9d88d7e995b245c48984cc98bb0a5409085bd06da16f409085c1052a08646b68c5d070204842de85c1052a08646b2861b289a1a1c0fe4c5d8c4a1a9c2e085bf0722058c0af8917122600ca62dc6b30c6e552a62bc07b00fa0d920fecc57171907b60fe930d03fa04840f6807b00fa10b49484c5198a2379a625cc4b1a7d109662d8425084637d262dd2411c0531466fe85cd1aed312e69485cd1a9d2f3620f84251bb92f262de85c125c12efe2de85bf0816160c2044abb957627d4511854b14192aee55d8c0b0ab2310a55dc5530a9a30824c0c4091ba9257e266941c83fb07b499b81fc926b2aeca668c1e83fb07b42e081fd063208ec0fa9393282e245436d8b4b126a379467084c30b5e381249ac5bd170e496c5c64915971a4d1c5ba48c9a636330a0fec8c903fa07b431185bd16fe2e1c5c685e11bca370c41c8b4b08de0f9459248c983da16f45bf8b87171a178497c44fda132353a266c15f02c644d20cdc19b17210db61a78a7c83fb0e5435387050c4a127495d839083db1894353836d0e0a07f40f6944f07221276571953d172507b60f686d9099a16f487e911f06da07f46dd8db30d4a4db42738cef099e2d6a0fec1ed06da090c09084cd25ce16f487e84112602565c8a486d90b820854353832303ea2d2c13285c1126a232446892370c4611bc9ab81210b7a2ac45bf8b87122a2e3459283e51bb237746b88cd118f212740fe84fc919323245c649359b7636c42608ccc919319f449a44fd826e063c9ad436d8486048426692e70b7a43f420893012b2e45240f686d90b8208542ef8623072a0c5c18a88c905d620e4132939308de2d2c4c08bbf09fa257c1b68bcc9303312c62d8bc912f31adcad444fd977e257c6288bcd07ca377427e8dd892bf1ad4a9d8b7e89fb4d5c6288bcd093a0f946b88cd1026e13f2464c4cd2602565c12192e7229207b418b86d9119224d433e88d1169524d66fa8dd92b6a335a468d59b1b1923262668b8c90f711bc2b544cdab26165c0f686d90d9a16f409085c1048608542ef866d2356048430d86230d4a16f4027804d00a621ec468897913021234273893512be0fe462e8de71ae632b46f58cf7084207f406684cd27fa232443a86b30e5146ae97e81ed0bea1b642de81210b82090c10a861b2b6e35ecadc814921e6466c18b931501c635446b491ab18e156e62df8cc9274656d46b855b7ab6e244c0f68a7d2b620d8c9d855b7824256da1a7c34f156156deadb81ff156156de2de8b86ab6b13045a555b18c3656b616d8686ab27564c5ba559f81ca4a2aac9d59303da1b642de81210b82090c10a861b0c4a4d9c985559d95c60eac558559396ea07b436c930b0c3616f4ac990fd0d0e16f487e81ed06c655240729393122e4ad2ac9c0772515563612185bd21fa11ec97e4c4f82422ac20f6c5bd048604842ff807b06c90486627861b0d0e313c0f681212726170465781f50d4e0d6c190953fa6da4ca29f6c0e32752434a982c431249d1ec63d89259830605c4660524f84824bda8a1c5c12b1d355e94581dd028201e4982436d9aba31bc22a8d5883f731e422b8dd883db567cada8b7f02424e4c524863b0b7a564c12085ff00f610c438181ed22c656720f6cb75220a4c2a090cc4f0c36188c2de958d024256d41218b7f172618dc35981ed072a07ec2ff95ad00ee2d2c1b68b2508de56c434341fb86b604820f6c12106b6313c30d868703da2e4c312850d2a7d07b62de95b50242090c2ff842b170e313c6d9925903da0b5c53e95991ad207ec6ab83f90af62d6a6abd5b50242090c2de85ff086236ec6db842b12222454627866d0c36188c59c924f091a4cf469941ed8b7a56d409082430bfe10ac03b862328aa07b459c847981824fe20f6cc4f0cda2e4c2de8b87122a24445bf86370d6656d409082430bfe10442188db71b7610ac6d992590b4a29242e0955f1aae07b403b945527da2b8c12484791a6611f465182af267911e637381c701ae04ec92785b7239611e429991432ac956d699b8c4eab67245c31286a725d60e44a9f55ad8b7a090cad655b1850e1e74914d45524520e9aad7cc751b6211546db55ad885e17faad4c63706d9558e0fa8315051d04860908c4f0c36558c9299305046e1a12ab1c913270e558c353832101e644d44e1810717262dfc35986370b7a2e1c09095a9072a5634312957f024a0e9c5718b5b051a029404d8b250ab61c04430886322ea1ddc43c81991672056c2c48b68ab5708dc1094121aac60484ad4c6a706391ec63d88cc2ab4f10c497b41218d4e313cad395632aae0482ad3c3a70d4e555c94155a580ee01d497b55a39b0235541348c72ab43089c1158d52aac7010462786a70b82567c11c81f505ae3514ab18344ab3f4bf4627519b8b82010411c919b03e9137e2de85bf09be102aab1c5bd0b820ab499493870d4e564491b831f01e606f4ab18cf8ab2b35442e18d7082434e1c35382d705ba0a1c6a281210689564e5c385e31721563662785df266d4ca635385bd0b820d1c1569252a1334ca469341218c4a1a9c146909905ae0b741a49593024206f467c50998c4a0a3416b82dd1a892f96322864917c9313e84c8c4f171a2dfcaca862f06b656349c98a4922c61c0cacecb250abe2d2c4e1809d0d7e2da2acdcccb0982361a84ccc4f171a2dd41ad9566989f) (ReplayFast.packedGroup 6 0x1e4401b85c103ae1df46f28bcd040a198c0ef8d59008208ec0fa8315233a36c42448ca90196031c3cb4489809e16f42df8a071a320dac56d85cd1baa1224272840e8efb1df419f8dc50286013c19380490f22201c6ac81df0cc7198c0df8ca8900f090c2e0804100fe10446ec873d01a603643cbcc79246e361a0ebc5c100ae087410f82231ab2361c6f29591246e075c63c477d8286013c2de80770efa087410f82231ab2361c6f2919b21f91df60628077009216f439e8bcd1bca4e9c36c8ddd0e7f10846ec4355864e1da41aa45e5847e16f42e0821509bf0d041938355a6ca33d2102c04904461cf2100c049008e35c41a08cf483af041c6d8818f04021fb43be81d71a7603940a68dd90d4e16f41ad8323274e17e492d914311c210c433682d71baa3774acc85a5094611f499e8ca884033764403877d0d4e075c69d814d01ca0c8ca1d88e104021b3436c8dd51bba169427d84cf035233d2100c5c1047607d430d85bd08224d846f290fd262a3764470935683af071c98e81d6836706cc1008327065a081467a42019b6a0802102c1a7034a37141a78ca884030d340fb86a704021b74ac58aac84030904100807b00da019423d92f684030d3430d86230402137c0268053270e3764654848d1b7a3752100c34d06aa08046ac81df26c608842de842b086237646ea8ddd0dbe16942fc866d040a03340d68ca8840b012439f93e110221e5c1fc820489bf090407285bd25ee3d0436f92b510ee1c0a1aac2410b7a16fc20892f70dbe053c6ec84151baa4f3427f910484030394110834d03ee01242e08041047248dc95d8c79028e00d4100910d0822137c03f9253118508060698dd883674a440d98db5158e080469d80e5028e0d52100c1b3158e36d42f28221009217041ab87b50f761e3c100800503be457c6ac80cf246e31e2563c129027204f469d8ddd0b6644120d9c5e5252200fc11080490c4618942e0832d065233d46e2804f01e644d492081bd0366026469d8ca91a3248dc09c9431272a4d8c8f043559bb20d3435385c106aa034c0668c79195248dc6cc831c8bcb0d340fb85bd1b6a137c67a9253065a4c6c6f286dd158e1794564531b869a104492786df1bb210549848dd4a5230d3495d9291065a33d498d84df88222f346f2924f0dbe137c6ec9357882a375298dc34d25764a441968cf50652371498d8d3b2862334409a9357044201248af87bb1b6a0d62a18c0c926b706f46544bcd88222f3420c934789be375298dc34d2576490494852bb8d4e564418f529199a204d41108d5903be08043c787b506a136d66da86cd249e10c43698ddca4b71044927878286ab3764110804906aa1ed43dd878f040200140ef915f1ab21e0c20a8041047243746ea5241865a0ca467a81a71b8946ae14491c69ba7022496f4db58da237926ccc08901513176099810a989f56448a18db104ca062404f474f84420cb4100436d859233ac162434f8b7a170414a82a1043235c20f6d5090db906ae2f185e11711048662781ab075207b431286a72aae04841d58ae3122e13341c9412194fa0db40d583a90242186c31285bd069e433c160874f22850d3e1b681ab0752048430d8625069e31746da82c098bb0db43a7c2d71ba50d3e1b68121069e33bc6758d98869f07b43538321063a0db40d583a90c36189416082c9009a36541a7436d989e06ac1d481ed0242186c31286a70b824e4c90c8ae30756555c48b819b14fa1b74677955f05820b241908d6901be1b7436f814b27610d3e3a783a683570484558812103360d3c53e836d0356317448b8dd32b6207b436e86df2b221a9c95a814b0641465e31192d908de4ea40544dd383da505c6b2c5bd2b061b72675c5bd0b8208cc10a495f92be014430d86250776465c4af436d82420db40d5861b0c4a33ac6da82c299d70db40908dd3038633aa623cc471ac9374e0d585df1b31257e353895e9b6b33bc6ccc1ed0c361b7434194169b2b00fc2e085bf012203d40194ceb8c3618941608cef1ba5311e1968cea86db0d3c53e41ab98ba04849c983a11b3206ac1e481fd05c6360a0d5cd951b32311c62e83a127260e540f685bd170e2dfc52489c315c62e34364824905de0dcc3e291751b6a07dc19691ab03da186c31282c10586471c0db81bd035631941b6817119c946ae6b486dc9b334e4c1a781ed0d4e17046ca86dd22221b7c2fb955f0642052c9cb93ab2b6229f2623cc5d03da186c6cc8c470d020e8409083c9272607b435385c12abe0c84ad88d9522221b7c2fb8daf82964eac9cb4d958242066a623cc5d03da36648fd83a102420f240f68121188e33bc6ca4c4783da36b46238b8c9b2b4e4c30d86250b7a1704aaf85f922223d04ad191c7058535b60de8104988f1b746234d69ab2e50c269fc14f10ed33de0c18c6e99df16f42e08cad846e085262ecc5d1b5e32b40e08cee995b07b46ca81210d4e16f41968d69219e0c7262ec34f03da048431286a70b7a170418e831f14fa066c62e955f27262e4cad9828f2406560a62ec121033607b436e436d9a1a338c1968d10869f04842de85c1052a08641a783c906da35b21a7c121052a18943538cad18ba0e442de85c1043207b45bf89171226066c1a78d0d138633dc69480e5289a517c17193b10db933deac885bf02ea05c46be8c7126b2038c143959528be)) (q (ReplayFast.packedGroup 6 0x37640a18d8701aa02e46ce8135006e06cc6ee9309036a37549928cf5082a457c07581190f76043c1ac931306e106ce0d8819f1a7637640a18d870c36169c343926e8363041c004819f1a76061c6f08dd90286361c05c8d9d0c3616bc0d8419f8366067c63c80e1020e002431185b11bc211b419f41b38286361c0d78dc5033e31e4070861b0c4a16f42e081dd1aae01e40a0821519ea35c4160833523ad067e083800902ee060c68c8d3b034202e40838009028605dc68c81831a76067c6b88d871b3a186c31286a71b8a0b041a28297065229520cfc61b0c4a1a9c2de85c10342067c0ce82c5068e08620d8cddd0dbe1a1c33e86d31711050e08380090172367409a85bd0b82050c63c8183032234ec6f080e5036635c411982150b62355a0a1c0b91b3a04d42de85c1036206cc6b88233028608520d8c107001234ec5f081850f3a36c20d3c049008a0b42083c0b91b3a041c11582271b0e4aec6ac40099bb202e46ce8135001233d4075810b0ec204643c580d90402361c6b8932919d5046607580471bb202e46ce8135006e16f42df875b0ec220dc8af84110f0610546ea840b09960464193832d19de35c2004c0b9020e1a9c0048320813f17042df803d225d00266ec823b006e069c05c8d9d026a06c465480450e7a34e40048761009e041c30d86250b8216fc02092bb1b0e042c074800b01da00cc68c808b18f2027c132955f1aea37943428d71058619ec14c8990836300243b080b91b3a2f140d88d18801337643c5800901b203341008d8705a332a46b881d784660abc6a241bd8d0a19ec5c44009806e37640d380b91b3a04d48af80491ae2002405c8d9d020e1a9c2de83210ec60c9c86741a78822108420a93471bb9050e0d493288173050c3c48107006e1a9435385c10b7e37640de80b91ae2012410081a71b0e087c1688d3b02660b4c6e2834f053232a4026835503ae00f40448d6d0065075e1aa82d1017235c40d38d87043e01240de803718f2075c3b34355834e361c05c8d71006e01240a187890402087c1688d3b026637640de82d31b8a0d3c14c81b719510d3e6ec867d037a4342169c21f00921d043d3829705a50b4616881a71b0e02e46b881af1b8a0a5c30d86250582053431181dd0b623784236898f067f05ec0c88d1924c631e2168c1a71b0e02e46b881430f12080469c80e101ba31e465481d70102027c0bb81a31a31075e2e0826504d249446ac41a782861e2405c8d71040206f469c803703ae32a41688c7901020cfc69d814d069e0d5413f809f03f609946f091432a92356414a821d220a069c2da87bf19ea37749fe875286ab05dc0d08d18869f0cfc69d80e5029a075c65482d118f202040a18789017235c41008d390c361894164954904ca027c0c881dd0b62378219fc1d719520b4463c808102861e2405c8d71040201240de8dd91a7200dc0998c4f0306356413f821d0e821dfc3a980b5091e073a168c1d7195208fc0a18789017235c41008049037a00dc30d86250b8248dc0718d59043a0b44143879d05c2346414a82c9010a0cfc69d81330e821d4c059433f829a077491783bb22c60e9a168c5c1246e041c11ac6a70645080e0768c5c83af050c3c480b91ae208043ae804d0406075c69d8133046a00f4044913501d236646d88185021508d601b80b91ae2050c3c482010406356410e81bd0092075c69d81330e821dfc63c818321fd080e026823f028634e42e0804103ea48dc18a826518f236c40c7926726ea04ac68c8a0719e9075e11f81430f1202e46b88201037a356410e81d7246a371401b819f034a346467a80ed02560cd43e141d783ae35c2100cdd90b82036406680d31b0e32a463c92371ba6075e6ac8265247102e60de8dd9046a351405c80d9019a361c1578ca8817302e45e4834119ea04ac11a8d45052a080401b874122be1e9c3b685e505a6361a05cc2351a8a0a542e081d70ede1db43d587550406361c1578ca90f7e02e463c847708fa48dc6ea8d59284e08161148de4840708d46a28295179216f42e08225045a35646f2835b03ea17e4132866d05a1050e3b4814303af137c5e44143820e00dc6b88049028633d409581d7037a1cf46ec80d318f21a9c2e080d9019a361c65492371b320c8a0dec4110b7a12246ec4143869e37140a18c790cc64d6a0a1c751069e371419f83551b0e06f4208807109ca050c102943b009e35c40248791020e00dc35385c1246e356419181df043a20e410193b11bca17346ea84291bba376409b823b0e79198e3a8833f0bdf031c3df41bd89ca08fc0a1804f00fe069c0de803d1a7632a463c94310f7d13962de85bf00ee037c0718ca91bb231e492a847708fa26021aac34f1b8a0d5406a84e486ab35c410f833f069e371402487a5006e0d542f7873c86ab16f42088bcd06aa37922f7c13309cb069c69d433f869e37146b8833f1b0e0a649ad448988421e0c6ee86d9274d0d3e1028d71075212241a782971952361c06f84e502420a541d49455233a54e2272c61b0e2512266b887a5067e361c10f8dd905a7036433e82d286ab4d0c169433f847e050c1028d71009220cc01b83651bb208ec19f8ddd026e10840eb873c867f376436693090db237546f287830b9a088c33b85ee8477035c0668d3b034a32a2102cd7106aa081409981a91a75081619f8dc5064e) (ReplayFast.packedGroup 6 0x4e8a087c003020f4c342178d4f1a8e350c30d8156810b03d4004d30d00f60442001c00919a2043c68c80f5020e000c6f080850c4616cc69d846d034a4ba40d3410f82ba32a408380031bc202142cb85b3261234ec6ec8dd502ea4a5c8ca810e834f31e40ae8ca9020e000c6f093091bb207ec6ea847d24bd057608380031bc202142cb800919a201346ca8d19037e33d42d98d3b025a057463c81fb22010576001862308da4eca087c77b03a1041e00181070b6e0212083c0030c4611b46f0800919a24fac38182b48007021400185b11a75000e0048cd1020e34649d78ddd0e7e37640048cd1020e34649d7810f001233440d88ca90192377430d81b519ea000c0d38de502af1b6c34081438d9e055a001c00919a206c4654815d100a050c41b8003022d05760048cd102ba513c6ce4143808a16f42e088051016465441b915f0236045c10d83270016085405981f91ae1041e0878085001233442d78dd91bba108406b814302ba3674083800919a20c649b18d59040a0c5c6d84205810a165c0b991d922c2069c102415d9bba376421080850b2e0024668861b069a1b4c36f84fb26da33d40d38de50d02055e33b8b88828702142cb91d2821f00240878cd0827f1a94027805309cd046602691ec810b16f42df81190a2a050c16985251a3204fc69d81570b1206b40d4840f195233d46ea808501de05743b98755252e37620abc587023104fe08c85870012334410e8cf5069e055c079813f240e049a10ec34f1bba04640a18587055a2efc6ea84cf043a27da156c411069e377408c82d30a4a34642de85bf1bb2169c1568589081e10ca1a7c119001233440a585870a16050c0ab861b0b7a10c46f2931311ee2812169cde1069e34ec2d1800919a2046435286230a62050c01f85c10b7e225c86041a5801233440c6818b1b6231e418b92eb1b3a013c028938719ea35c419688c28287002466882d31a76051c0a1811906aa149468c800919a20b4c69d81471bb2055c3668c79034a00d4069817d19ea36c40239105258e4c246ea8317063610546ce95a1025e442a1aac2d31a760d3e08c86230d4a4f92169c1190012334431186a505a63784298846d031603d49748c7885a7376408c800919a2149468c817302e236c463c931305a63774984936d272e37549928cf5062e009c18d8415025a367405493631b0e56848e842d382ae002466884e9258d0ab609d80ef034e02e446e9326834f16f42df84cb099e4f346ea415782ae34ec0d3931316e1069e0ab8d3b0232069c6ea85870a123774a9b800919a24db467a84cf17de08762d38dd8834f055c69d81190c362efc984842b1bba37946ec85a70bc9055e0ab81a7035e37140d68ca9001233440a381210c3618948828d87058a1c7414d8371150d069e0048cd1028e055c30d81a70403441434341a796e234c409041578b1604661698201001233446ec81191bba16945b886df02ae102c19f856882af04641698dd91bba16945b886df00123344311846d067e159a08cc3552726055c169800919a2188c381939702321594013931d08de2dc48699597069d055e0048cd10c36055c6ee814b06aa1c0c38286810d0e10c412091970ac9055e6ec842109d219b416981570e1208040048cd10c3616f42e087130d0e16940d382ad16e235c436f8319035e35649b18d3b043a04ec06b805f0fe6206c252872908a21bdc8e285691bc10b4e0ab861b05a61b446f285e58d021792368c61b0e261b3435285bd0da237743698d9d274e090c2158dd5247633d4273938a8da300243a78cd085a71b340ab800919a21b446f282d31bba1d3e0a584310b221442368c7230402002466886d11b3a0cfc2b38de10cc714ec4e045e58b7a30da0abc157186a04822a7c0f322690d561aa82010c4614cc381846d09cb47148df44df8b7a273a168d47d21a5055e26f856509ca055c0048cd10c36188c352858f266e509c1688b710bee17d434392d91b5e139c36f804f21e50b4616884de89cb137c0ab800919a2186c31186250d4e16f42df85950aca2d0489094c310624f34975848d1a3236640d681c31b620e4498e8dc506d62b5a26fc201081737843818489238a102c29d854517751226311846c8817282c2cf8dd882af04848c4812102ae26dc38f89bc869f0cfc36e4157801233440ab8de50dba0cfc100834f06ab159c6f0434f8b7a14ec2a38c3f18761784620433f862e1c120efd2332ae1055e100800919a216f4980833f1bba10c43fc85fd1e8236740f6821b047a361c6b88d5903be055c6548299020e04bc196874f06ae1e543dd4157801233446ca8d1902ae06fc67a8345825e0cb49dd433fa60208040048cd10b7a13a436f90fd085637646ea85a5067e32a46ca8d1902b606fc6ea84e90d4a18943538cf509ce133c57d81c307250cfe30d8623016211f42468b2c840308046f08b5d05a34c4c69d82d10ac90b4e2d28dd885a300246688623028e47340ee4201836608044ff85330c4630cc2ad846d175508ee2a885531769080629981b30c4608042a8855308da2ed2100c5330366188c501854f08da272a0d9c5330e0506c60268d94834b00fc02780f3034a33e20cfc147028703840ee41198c464a942b38565004e4e4c23791cd21a5043e0968107a6da33d205cc4f92a6e13ea004c1b1020e00240cf8be11a76))) (q (q (ReplayFast.packedGroup 6 0xc21386d11be502160588003030605c467080851a491b4602591ca857707e405886e10f2e109415d80b1019e00d400186d102e2109c2df930d07e201ec22884bf0f02012c992936d19a51e0602f87638fe64f2a25fccd724ca347215dc0b10dc2186c0c18681142907e60588797000610949a881f926320aec6d384bf084e37aa25fc22f0162060c06780350006012c93e874b006a1cf43ae85bf07e21144205c0a10016042a15dc0b100064d440fc93190306033c01a86e10f2e109402186a50b7a169c6d186d5045e12fc3948de7009649f439e874b0eba1d8c275840b261a32c4034807d140e0aec2738c5118591d8e93581b519f51ca62138002897f02c40c18003019e4e2425f84271bcd12fe04180350b7e49f43a5873f014107e605880cf006a1e5c00185bf261a0fc4213807b08a249949c4808302e202843a581f924fa37ac2d38de683f30024117938082af090c8a441438b7a170418c81ef1ab60854267834119d10436637831918e5001600185bf000a188cac24009845e08a46d183191ab9001605880030d4e170400280d701aa1df46fc8d8b011248dc0548db7031a055c19191c72726075c6fc86230d4a16f40d88531084e314439440058162000c99085bd0f86109400281f908a24c3421380690012050c7018e051bfa37cc67084bf13da04343b383f901f6127c69287ef0ebe4a6a086c4bf021a4754074809f1a491ca650c89ed0a7e28020a1c7c30e5200260018005261a01dc03484270f8602c402192ed0012050c23bcd2102de33720a1c175030e3302004c1bd26f61a9421293210b7a03ec9f484e7264a4e4c23b8009028615646158c2f12b6179c2f193e088ef06f465f8187069d06f6700818719b500265f886db17e900160de9265001202c418b8005039f201c0ba81731b7d001600483190f86109405893210c3600143428763039e4db43d341cf8c361a1418b870706321a94311853101621e043c781ef039e4ecc8e3845105ae4d3423b857f2552279c6fc41cf9932073c64d478f847e16f42e081d7042a0c9c1a0939b191d1d8e6928d1f1a1604ec01c8229039e34340eb8c93008a472a0e7c039039d001600483190f86109405893210b7a17040028d251a3e342c50a813b007208a4a558361042a34340e7c049239500160048317063206f400187c3084a02c499080430c4a16f42e08763142a2814a558361042a07bc3c8854f0f4e4c342138077264a43541748295039e1dec3bf878f0e8200e40028d5b254235422a7c04f0a9d1e460f780b1004e02249a787910f4e15ec0934791884a02c43c087ab19311d8e00184250162010c2e085bf1c061fac09d804f01e61e0401980891979002600187c3084a02c499080430b7a17042df86e10f2e1d8c0048805142a013c0798d250066022465e87910f020a5491b8d9329aa4d02004c0030c361a9c2e080088ec71f0c001861b0d4e17043b180098d0a48dc004831c8ec702c43e1876302ea050a3b1c0b10f861b840018d251a3a34843b1818d1712344c33d8d0f001302a40138008900f34840c68d12900b4d4c50a87eb8162000c2de8d050ee647642658dda837b06f400147c382ae000a27cc421093e467c27c47ab8072472a3d4c7a9059d1e9e09d812d19fd1e9602580491ae50d3e1a78dee8f47301c3908c088f2f04ec09c8da68f03011405880030b7a1e440e782950ef61e048ca924508ee365c3ca915f0072357494b8d5a8f2b086c6a281ee8f2352549ca477d81ae4dfa3b9cd251bfa34143b3947a85771a9c2de85c10426085415d83468ecf380c9c78df28ec7347c69286d51a211d6e03281dc8e7f11441f841078d4a1a9c082879d064502c60588003020e000ca0585bf035a4e8c39f47518cee4be20a1c61b0d021b6c6fc8e05028638023a7c5a516e11cfe65e861b0d021b6c65a81431961043e3678b888163043c05880030b7a11dc6cb85bf27461794a058729a66e1b6c50a46d1a66e28522f2cdfd08fa37ca250c0810f450ab60d78712840b070438940b1821e0ab42df8003274602c430d86230b7a109c2468df313ba08144ed440b8b7e12fc1f88df908a211ac13f8c7e86ab0d045e442ad821e0fd405882ac869f38042678d0085a70e6438042ad8c46186c24689ae840b178434089de82bb1a1c2fc410f8006043c083d40b020d043e087800302ba561c102930d0b6201dc9b44205800602c402186a50d4e1a7c0d48d3d00d24c320dec07b2619057600185bd037a05746cb41bd8006043c0de82051bce346c0fc80cd08a211ac6f7940b1bd610842cc849f09421faa102c10f000616fc9ac940b0d4a188c298861b016212340de81f908a2081406684150352139c1568597093e1fbc3f5876b232a4a5c9d08d1f19c6002c9cf42ad835e186c10ec7130b2906f62df81bd07e2081668e846b1bf206040bd8db719ae502c1028dfd085e0c5c36f81fa840b37d430d86250d4e177c36786810e061b6c5c486791b160a1c1d381af072506f62de84771b2e11f468d81f908d637bc0c0817b1b66334c0a381bd261907ee30d85bd0bf2493c34341bda81637ac30d842f1be6044418b80270dc2367c05486d5037a36220fcc5bf07e107462d881dc834f16fc045846b23864f2207dc04f01f6027a0d2ccc31a960644635410f8346000ca05810e82bb163c6ed41578b7e) (ReplayFast.packedGroup 6 0x530c46d8653297610ec39c85d10816234a2b8c7810ae21cfc4604781872a220c1cb8c9711a51cfe3f8873e8ae31e04469824907e223d41f280030d6e16e439f86d50dd201b4035803f007a010c362940910121f1425484ab023e4b3447188e71be2236c2ef857121521b740ee8883061239ea3c0c40b0efb1cfc36a890b00c255ba3b9c64122d11d862f886da8e7f1b54ab6890b0e7e1d8448347638d8a20223a6c03d00861d323b0c8d90daa458c49d474d888a1584239473f92160fc439f890711ea54cc473473f8e061b542af893b120d1ca64b285ed12c11b5e7808e5902ee3e3236ad3d712250dd61ba85188da3162c47344bf9e0652947c7442586121c1220cc3e5013a39a2205c3a1192d0ff67118efb02e23baa1f8c06d00d601bc03888de87d30fe488c434185ee555a15dc491211d0ac6028804f0d520d2a13fc27f08fa378a00ac5c3002a0fa2116c7a903a9084e0af8307283907e614c82ce83df36849008210839b04b499841b7926607320d3d57713d1042e13d9198816306dc00480b119ca042c062800307ba188c67d80cd191e4ecc8e3846d03ba051c0d341b7801202c4672810b00060f743118cfb019a323c9d985b108d906c65ff8119a7c62fea086cd8f019632e2058c0b10216046408680c5020d0466062800307ba188c352846d245e4ecc93193930a620ad46fc80cd19710436058810b018a188c352810d245e498c9c9856d2a4a15aa086c0b10b6202c406281dd021a4ca4675810b023202c40d3861b0c4a4d9ca2f41a780ca1a9c01e86a5272602942b3913502c20412086c1190162042c35286a7028604348e38105272616c49ea41198162042c06286a702324a9401390d303620c7414381a68363042c05885c1246e069e0d68142823302c408c92a482874dc464f80cd1b150466058810b018a000c1ee8623004e02ac23681078b624a2a058c10b001217040838d0701de350c06680d9192a34b48e3923704ca02c2083c0091a86042c00485c1019a036464a8d2d021a06c491b81068163002469381d71a5248e43c380b1038634da086c03d0b8216fc08c410b8216031c06980091a8606b4658410b98fe033462f8009035a31aa004c00926b901561fe884e8013002406b877d03ae35dc02a810d037e042a086c5c1246e357491c826527ed042e06b8cfb00121df40eb8d771b3236dc31286a71a3a0e440b981c31b8e0d2c19a836b1325015606b80090efa075c6bb804d007a022489a80e91b32015406286250d4e1e1c3c58761021633ec94f80b1064e371c15881b70186164c1c8924c821700f407d854f26be042c66b40b180aa0cd494f40a18d8a0bbc8ed4085879a0fea02bd4970229002606b80d51b15001620c915e8007000ca0580030b7e4e8c0024007a61626da002c0b10b7a17040fc8007043600240028e03014208b411482231b1a35ec91b82bb179204341094005800600142df935900ad01662e09349246e07ba02bc007010a088c00480b100ae35dc2d3805880af02c40048007010a08a40fc821b045a069c15d805706aa050a15dd34b2b2233dc66341a78c4a1704ab18d52828716f42e08213052a2f2419381d7021a331c6378ce919321efc8599364821b17040fa959106b6480c50a405980b2015c10d85c1199231c40f781f504ca060c08640858012001c02c8057043607e400280b10b824d44670808503ea0c541328dc3030a1b44645810da4ce4ed2042c0570162000c0f787951ac62f2414a8225064e0d046c98d0503ae4d9465e876d0dae1d5469287bf034e322a004c00703f2000c00280b10b7e4d6418c8149084e07bc9328bc9068202840049351191602143b94009863207bc5e4834100ae086c114800918de050c6748d0b0b4e05c48ec40a19c0608a46af400783f2000c0028425016216fc0038df51c06035c08680a126b205241f88c8324ca114468f87910ec61d32050c0070e5237ac0fc878f0162000c0028df501ae380c21285bf26f6336c01b927d0e7a1d2c3ae83f108a211ac0508c82821b21fc05840078162071c98580030b7e1cfc001800501621e04002842503f21b5439480070f1e02c409d834d0f2e0aec086840b0e7a017c69c87f30f2212fc669944f1a3512fe3d28149279612fa3d2ccd7198211f40dc8c8c88171e3c058813b069a043402f87f308150aee15d80028f2f0014001842503f21b54394878f016204ec2df80370e7a017c69c875d0fe602849ac840ba79631fa050c0b10306102a003c78f016204ec1a68003008616fc98683f100d201ec235935d021a1cf402f8d390fe6127c6f38c7f0f2212fc68e8183014209fc0038cb1099e281c67d479182e24ef2086c037007200d40868c628f1f1e941aa93248f0303143be935d01124f2236ac003084e02c46fe80d726a204ec2128df300961b446458035010a472a368c003000a0aee2df935883f3000c00285bf057607e4368935919151b460018005057607e437080b10f2e10942df83f1084e11442358c7b190631fc639804b0daa169c06b86d126da318c01b87808da331ec0258c830d4a139c63284cf12b24f8215dc6250d4e16f42e0821b057608b41178229044636046aa8d6703ea564495d936d21d90aee10d85bd0b8236b41158221044e364c6bf8d63042a54fc95d41f983f202c43cb84250576021405880cf006a)) (q (ReplayFast.packedGroup 6 0x1b0c60d47c38dd6543a3dfc39b24111ca632e87288f574c0c00146a18d424fba137c6f504dd0b4e31f82d2847714ec11d43d58c3e0f523d3c6550fc91e0635891e689931adc26446bf8c721afa304c3ab0c11112e38e9522810b104c042420382de080a036c2f900d900fe225803e8eab0384945474d8b7e55623a4c64718251cfe0a4814b0dc51a7635b869c8e7b1bb4a314729888251c2368c231284903c637580f08933192424c46ad9782000a317c019086209048d74603850a4fda2f0c6c515561b0c5aa86b92ad62e220b4c01902d235220fcc21f21e207e22eece5b2026115480545d390824b246f8457da14a406442b457185ae471a29ed1211682090432e844128ca11b407183dd000645348ab82e08917433c2f892ef1ae9121e24584870c59102e06a829729060a5c10f879287f705bc5e243b9a32202e21d9c00318ee11546e340b5803244248aa400f8eaa1f4c05a800f07f50dbe20d803b01ae04e439e433d822a1f2c1d940bf8c82056c124945c80e3088419683572772046a037c02b005e05b2036c39f063901ae01c922a80c304dc06b85a7030a4b8a021c2fd064501060988116807f097405f8098807b0e8485a401f803201fc8c782410db900760bb8bc480371ad429f90c92859006620589130b020064483833d0035006647a840b0ae21fc400c801f122622c446082ef075600f41a6917711f6164c00e403d803215c445887f111820eac177824d0816244c00f801b11ea1acc31b806d00d600fc020806f00e20c941ca917311be1c9429f87d8803f018447f40198032234a00ec571003a007c038836f281d006620589130da2006c00c87f1120e1ab42b888b1007e010485a839f1152091431f888307720e54373803d0086151c38088610f36518446c88f50b72528439f43b980320ee401f8041216a0e7c2b8853c803300fc02090b5073e15c400c83bf0a7b1b94458853d115100660378571003a084401f8041216a0e7c3a4806b007a00642c983bf01861b942c08a1b11da22c446d88ff1106125c2be8e6b03063f922bece951e120a8478a453d859a23fa20cc62b08dd0fc639291f2867b1c8c476401b8036242a030c01b00c1081e10385a50b523bfa103cf390b563c0200dc70500360e84469401b872a081c2b8801d003e01c400d85df067a22c446088c50f8a45d442e83f111f50cf62b883a50e92081c03780710fe2180c15dc65b0d0d006e2b883a50e92081c3d488ff00361fc410383a5067a0e841ca8571116222a416682ba8037081c2b883a50e921ea400d4341830605bc71e433d8ae20074037917b28de084419e83408037006c47f43f18cc24b6c2c9836f8b22101a15dc571116223ec46988c105470934151401b8036241c39388ec840f102c489401b8816081c8b188f50e06157c1f8801b12560aec4b542e583fe44aa15dc5af10821b6c40a85df2a61006e00d85710cb61a1c9c98748803723d410391630816007c03780710576253448d89430ae615f400d892d128210242fe84910bc20dbc84983f9126d0aee205891311ea081c8b1857100de01c42b9857d003617f436d84e905ca0aec45a8e2f11710b9648c8e2f12610aee03780710ae6006c2fe916311ea010c32b82e5124225944b183e50575006e2be85710036007400f80710cc245ec2bc84bb080e436496d83430bb90b96255820711ea458c03780710bfa1b6c1b784e91c5e249448f88d71245081e47a857100da01ac0378071040e22f443e82e50c0610648b188b4883315c417288bb081622fc2b988b9116e17b4317803f008650e435f83e502ee3cd2172c571081622fc2b988b90d5e174c45a94dd116d081e2058207130a15cc4b382e50ba624a44a386b729b90b969c98207113e102c4c2857312ce2e244a3854100de01c4301857100d6010402182e5115e0b3420c89290ac61d3482885c32039106601e80430831081e1f8840b1226458c10383e511b1081e9c9806f0f0201c430191630ae601b402185790a1e081c39487a7129d081e2558207113a221c447853d2135081e038806d0a1e01ac2b8806f05ca081c2778955123e22b431785ed15e9081e03780710c06010c84882070f551e069c985730ae201b400d8019008601c4336857924321c0c44188e711c61d2428788d302da1e04277815b1f851eae2f685e312f51e9e27790908c331bac30c47818ac601bc03887a7040e17fc3c087a98cb61a0a103c571003a007c038857d0cc215e42038687040d1e9e205892b07ca25323c0c94307ca24923a6c03f007a39c478f819120bd102e3c0890b0dd215c4036806b007a010c0378071116223d432a85b9272622a4122863b081623643a694c30ba6237c47388db11da1e9621d91252975102e20588f5272622a431d8571116209143a485b911fe1ba4036806b00de01c45a088df11b6451c4108df10bbe1a223cbc3af0f2b0934a6547918a823bd22e9c5630ba5102e2b888b10f02102c485478b9e2a399c0c18fe088171c7c38d9393120e23b4454916308161fc446c88d3118254e444182ef2a1914a6294816c8bb319642ec47878d6a52ca3c0c6f70e2a55bc03089068efb14fc35a863d2192210239fd4c311b510962f884250db91b5631b86b507ca155491345718efa15c49c988a88ae30fc43be88f50daa00f4021857111b21d348b188e711da) (q (ReplayFast.packedGroup 6 0x25aa4e5c9bd132726dc39289c0932326541d5898e930b131c4d849818c5a09743ea497b932a0eac9eb898e92d725ac1d689c292d70bdc4ca49678cd21c4a4b2c4ad21ea5272137c8bd04dd258e2de92be92c314fca53911521710c2e216830b07a61aaa4afc6230c3612324adc091012a0b124acc04723a125560a7850a929f12443fb494d8a4a071200bc017022923d633588f49043056c1bc917d109511767768f890306390a133c3e510421e643ef8df108ba099c33d9428928f400c798816f1f7d250e0f3821486eb056c1ba4941a00e116472b493b9d663f5c14c8fe4926f1b1436086c3157d24ce0e280c10b2924c67e385ab1f1924b674485ab1cb124ae0bb81711df924a606f807e8e7b1cf47f785a51fd91cf62d585a920d519c604e8635049210e47fa815b08bf205440c87e10f3645e422f94610ce21cf2492c051046e01fa47ac0c121f5203e4078e531fe6063c77e480f91ea061440749238d6e171a490c3b1131d09ae13585c3147d247e48f867d0cf23f2a48fcfa50cee3eaa47ec39711f9246e48d8b09158a0eac54a491b923629941d88a9a92370ebc1d68a589233056c972491382b61002209c4130b5216ac8434413a00216947ff41f9882607e2485d3a9275605b2483c07d00f2142a47ec2490c82186247dc64d0d8237c441090a30e1d2306856914102b6146c28c8617118123d6a588f2491c749e46ba87b8916f0bec0fa48af86b61b721bbc24d075e0dda417c44d116d209e328914e901f3bf40c48e248ff71baca1947cd8c321ece34c94068f431b948bd910f0db91cbe11e824306410bc6178872e885f10bc1e9c3d307dd094e128825280af015c89c831c882f011c9ff8417216d02e60988417099e02e2245c32b03aa24cc24547938cfa036425246bf87224a9c3538307115d146e29d851a89931e4c35f857314de1afc264916314cd1afe3938a70899329cc53585ed287237c435f88270ff613240bb898e8f271c6c53e460d8c1e1834a7e470baa7229541d68a608d2b4efc22a87cc8c23092443987c506ed178658f82cd14cd10068c081f687ff174c8c18e2e87d7205440c83b5a2f21cf202bc2f70639003610f87930ea602cc005800d00ad0dee0a593c086bf0cd426b4337875e48b2114c239063907de38c81f711ea48ca0fbc5e111c614bc2f8833703ee23d453d83ed04161a2457091030bc2238c29785f10bb223d41da8871155e1b14a8a8b370a7a08a420083ff16460fac29b8b7d210640942e1908a866f07dc47a88710caa1c3c36286c3155e2b841048b5883ef0d7c47a887103ee1c3c3628aae83ef0dec38588e30a5e07dc2f8835f11ea1ecc55782ef101e0cda1bdc35f11ea21c43d787c715961b14387861106f628621afc8e311ea21c43d7835f11f62e121afc35f0ca6238c3d0824d17fa1a521afc35f11c623d443887af0f422f8c32c85f10a5e0fb40fb8a8329d220bc896435f91ea21c41af88fd0caa1c3c3618b5891fb238c47a88fb0bc323d42f0435f91c623d443887af06be2e1234ac8f510e21ebc3e386550e1e1a546f4815b1431238e47a88e286f70bbc0ad837a91eb1c0c1dac8f511fa31841da88710f5e2d0a47ec3b511f923fe0ad91b691fb1c7c5a248f5876a1c745a348e38b2e1c24106481b8bb217c41fa86db09d213422f0c8710f5e2e121dac8f510e2206c471871f15ba1ebc38f8b81076a29dc2f0922c91cf0e8456e48e39036238c38f815b1379206e47188710e3a1ebc40d88e718c24dac4df48e795b6056c4dd48e38b2e14542b388f511ce0e8447f481b8b2e0e848fe43b5876a23f412d86f5095614cc38f85970a2a206c874856490372ccc2f090ca876b1c7c38e8b890b7a096c37a84ab0a661c742cb85150e120ed42b290cb0f5a495a1dac5670cca1b14361949b16ae16f412d88e3155a159440d820f076a454247fc8710e3a1c7c56f87af15b6318456e48fd8cca4b4a3d7c64d0f5d23ee1f68a7a91cf14cc25588710f8e239c1ca88f58b2e1454476c7050acd239e1ba83770d2a547a118d48928d1078611881e091c71bbc32c862c91c3110496c80df1bb6123246ec44307b5073619681cc91b702b405780272425236601a8039007600dc7838e1b08d63c120ecc1d903b601fa46bc64d2585234e37384ab222e1f02199c7ff095252bc19984d68f470ec43d148c18d360de245fc12f0656122c9dc90e28a9f1b1c1fc864f087612b43f3848089cb139411d8c32803300642a748bd8032257a266c019099922ee00c958c917300649d848b7803223f245ac01927b122c600c94ea84e3006413848af803247c2456c019286d0c0e00c830291530064860473180321cc244fc0192921227600c92828fab00643ea488f8032463a443c01925d9220e00c92f090ff0064968487d803234aa43bc0191a79211e00c8cd886bb00641ae48338032211a23dc01908f520b600c91ae90470064416481b803245fa408c019213d202e00c8dd690130064850444980321122403c0192275201600c91348fe3006486e4033803200ca03fc01900fd1fae32a87ca8f4707fc3d147e5843e08ac81547d98d6637b2182c0190d460c1c182825523e11e8e8959137256118e61e18822891704bc08a422989164af20e6c0ef0399005611480148c170dc43d1445b8c72116a133c60b04cd1f4e1b88ab68f97) (ReplayFast.packedGroup 6 0x431c1748d270b02162c2b28703097f159433684bf139534c633b905e9a53416433c90969a4f160400940df81be007a428cbbf1a520d044ef94511a8119ee57a867b14090c0e1ae83030dba24941a444bf8476349c0e641ed90a212fa0e6cfc91e7605bc80940b1816233ec0f68d771a8634740e68da297a72f4c66b4d2b830e05d47774d298682279c7a7928f1f05349e33e8cd49a3f247c57d8d1b02de19e479e4751a5f21d4433c8d8a92d752a41d3404b809604cc0b7896b1d5520d68028c13106a3bfa68dcfa51e3205bc7f24afba02a2bea68cc187031a05d4775454b8a9626c2689c54b0a6a2d9a686cd131a1a387c0c48f129a273f7c726818f1ded34461d38bc2801b04bc0064d0d830606147324d0b88320b1264dc44701310f8e17c83e29933326464d8e8102e23ee267fc181032a38e264cc173031a326267bd0cf12860c82654c18d031639f2180c30119ee062c0c38e1e868332a41a081711c3d33e60b781831c89098613080c298ab315474e4cf79cde060c78e48b7916e0c7a67ac9bb136a26bc2a789b299d326dc24b89ae916f22dc1924ce3a02641f40c48e8a86db18941b64bab93160b344c744e58a4a15a211dc23b09ca156c2a38baa99b3553c5a448058d4e1a944024cd382f23e3a668c17b1f1533263ea831e998f03cc9244cc1a102170c8114cbf80d2019428541f1863e0c9435381f0801b0cb40064a038542280a549c047152532d617d83208a1f01dc039850e87a710b41e94cb19cd6060c78c48cda29652e4a37840700620842428c8531de605c471645e58bca32f21fec85107fa2334a5f8ee099530d047734c9f9c7e060c7744c6380fa4a4a3d8c7b118d64964631816f18cd326e0c581751c8124a61208928993306247244c979cb605f47c74c959cae06448094c939a9634cc0c08d06991f4c244af4c8d9c52062c79d43019fd20c0477b4c8386360a3263dc13922150a46312829098f3395c0be8f8a98ef040c1c083e084f709ec3164c738c4a0a3a638c46d015531be794816f1f692f0e6388bc318de38640ca8f0298e331c40c48185031a38b2638d459030e062c7114c6f8326514c72d4bc39ca2514c77d4bbf977e2f0a632c6f10206162c1f04c5f8852103213ec27d0c5931760bb8e5698ab060c0c38e148603064472640b5860202d2627ca45145653345164be58c8e2f92622c66921f514de29b8b669877125c59a4c379ed2418419a902883f307e474c4835906a3fb2617ccb3166d17a62f48c551889012e0258049008a3ae25fac037007600d47134bc9979230ba549c04b15252f0e5fa8ed1025e3be22f6c5ed17862dea5e4c0d5179130be5e480d901a2395a24dc49709362c42616cc2d20ca3dd41969034985b30b47b583291eb930b61958335205530ae19583352059285e2c9934c900b041440245ed8bda285a5ffc03b01ae2ffa60dc0d501ae416a584c0d51611304e55b8b08977f04cc5df4be3844a08ac7e84ab781b22ada211cbe30836108c8294bff8836472a5fec0451d412fee2d585a920ad2fd609a813302563d42494c04d12512fc60628bc5009a01fa5f1d05b083e413a3acc0ef0eb1031e06380d31d7d2f8633b8f66979b39c433b8e6a97932f2406780d71cd52f2672680d31fc92b2e5658eb1018e39325e2cbc51792034c0668e089793395c0638eb2978b033c06b80c91c212f0682d800520a92efe09c812d1dad2ed602680db00fd2c2692392431d7d2bee7f286771fd52bd678f86771e3108e611c823f06412b2e06780c91c192b264878717122d26266ba8348930f10c42884983930e260c38d8988958b2b14390c721272122ce33688b2926f24dc38749878cda48943908986952b2a5447845e18bc228ca459d417244a1c6c5c748ab91660b344554ac78cda077e0ef8914958b2dcc3938b8e950704cc5414abf89222cb2167d1ef059d286e7918a1b1db52ade0658eb29537250c8678322952b1c944874a93808a3a7a543c0cb01a23822541c13702563d5a539c12d02763b72002c04b0009299651e82cd14e1286e77788bf1e59286614b829b1d250dbe3ae836e940f19f474648bf81de22fa502c67d1e79280e1d48329057e2952500c70b14f927fe0a793c08eb30caca08408588fa4a5c3ac808493ef39640be8f8c86270c4c35549ed93da4104112902093db089c115901c8f6f089c1ac478984660842008c22706564e643da87b7106e1e24008811493d312ac200485187fa062442848f395820ec454948cd82f205f470c43fd91e60ff2006c2990019020604180811d4501c609780708d2b04b40958ef68027431c662400b919a130400580130d29279e7068e9502ee3a9a4efce631e2205dc7ce49dd9e8a3b5c0bb8e30930b384474c81771d5507e679b8f3303f23c3a4b5cfc11f3207e47e246618cc21c0c2da814f03ba164403b89548cc3160436f814d0db60ab432d866112d3551c0ee444992aa10962c3856486e74e4c4c2837320661c1418486dd0bbe162c17b89950e0a0e544bd898b137226b44d889c31be253dca044373930a25ec376896b05f60bf417b82ed137a1c14212839506121b742ef8995110a262c4da89bb1372092431d83730f8a45d4a5a885d135e263c2c9865d089203044b489c2930b0bdc4ca897b130a26fa4e7c591136525ae4b5897b85f226824b5c2f712f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f52063c6cd0cfa3d547f680711fad01ae9f78d5d018d005626e80151312132c0358587036e470425f80eb1446281442787690eba49fc48f8a0504062bea075d3ef1ace031e379856680d7161c00a91c1097e1bbc9f78cc5099606dc502884f106e1dec09587a115f500564c4842509ba005493f81b7002a01ac2288d45140a132c50380c70346247c9e7874b0ed6213a035c0dd198901762c38566802b137457d89891a8a28140db812d008e03ac265884f0ede1da43b688370f1a1f4458489ff0116017406280d718364fa49318d6b2792005202ecd45140a00dc3bd805d20b616ac0ea405d8cee01ac02e8423079e2f02035c6770e6a01ac11787b5062a40fa4ffc1b709963514502884f106e1dec4ff4b09836e132c4c48d45140a213c41b877b01d627fc33e86791bfe149493890f6879f11ac1e749ff825a1e8650387a121fd03ae57d8d451312132c0db83d5140a213c3b787690f1a1f4407580c501aa035c60d8bc916124ecc8e380892792435c00ac45104ca413c00a87b481d706dc26580ea836f2f344ff40eb81d604cc0db81168c17182c5b84d7bab022dc2182c6a7060909fe20a827e8ee7155c3b949e98a6a27a26bbc6eb29691ede09a87b68a53025c2944d738cbe56b2693c0e11a4d0db630d836c956f035455b4a73826629ca13fc0d304fd337e3759130913f1bcc44f4abf99be2afc6a64d7182ea05c46434a0da74a28326b6c3a5238d359e0a583a505a1357e2c88d149abb1bbc9f74d5b8cda07f438f8a649a3313740e24ca1924a0b024c4c59113111f4e5b887d319413456ab38ce396e230d465049898e062b1a3dcc2f713121ee2214c4290811334e37a91f4995338240c88e90992b0cac1948f5e97c70a647304a238dde040c04593e9074605b2506c7e521a5282e50587250e3e288a505ca0d0e2e282a4a0c66b29f64fe22eecbe31f9e089c7ee44578bba115c4a04abf830e05bc69140ed9dee03b47c149cb957e272c64a8f0302e63bca64acd1903023b824e5cabf139606146694abf957e3bec68c8f2a957f272c7fd816f1f71063655f8173031a348a55fcdc102ea3452443cdbf02e634820cacce31952065224dc49b157d17be9ca85ef1c89214e4438d4e83db07b44298c951c7206447704c9582fe05ec70c4c8d991a325477f4d53938634f638f89b69a773b541958f14991b32340c181871d15304e0bd8c129a5303d40b64d27a6564a92565c3a705120c82063c0d1018d0f4e1e98d3c950f2a1c5654c9f993e05c40b78e209a3f317433e834098bb31747778cf91f15317662e8cf902e238a262ecc5d1dfd32c66588fe488af115c2298e5499a30e5c1cd8a4699231f5419143d1885a0f3c1e8848c8097012c2c08508988b10b423a47a18f422bea4ffcd271ec51e8650381831409012e2c089ff0db2012c0dd89070f412fd64db8b190aae2cfa29bc537164527fe02581bb27ae162c4ff808b0e26186c37890c717ea434c911947897eb19b44839127097d27fe4ff804b03761c4c956842d2362142a4ffd3d70b1619b448390c705d2159438184be8097160402549cb832634640bd8f86919b45ec1e18c4490a32d2429c8b3c906b079410847e5850218b23dad01f0cee406a1a0c341192119ee22093f88097004c483866d27ae431c1748d3b0b16164c37884e927de012c9e381510a16452c1ea87b4897f159c69443d595f6247c68f816f0cf5012e483866d27ae431c1748d3b0de212fc0258013142e162c1ea87110fca4e9486947e5920e34ec37887e50e0a1c0c14092aa8fcb241c69d86f127de19b42b38cd113950f5628481c5028a354a0fccb73165a2d743c38b3e809707e425f85930b16241c336850927ae431c1748d3b13fe32fc37884e927de1f940e081c3078a012c9e388cd123e281c57d81710f69012e1e293d709d2444441a841908de326c22190ef0faa0c8495e83d50f6a1b3427488510cfa55cc02582cd14da29a42a78a74906b44441e293d722de20d4a07803107dd20d636e91110cda17f23f2c509120e1c4c956842d0a1605443d041f9897e162c6ad93930acd012e5498bf5177e2f243da88510cfa07e43f28e75009635047eb832d106921465e48d1b13ce21441a0847d1fc5356e33693d7218e241c174847508e21c0c22193a31a5306c469449ff93fe4ab41564cf58d4e1a9443b485390a607b40ba818b1c2d2a1e06a8a86982706440c98e4096132c246094ce995c21c9456b47b599d233d208ac12f06ae1ed441b9365022a03bc7774d59865a0cd481e4abf957e2c6257ac067003d12fe2c08af50b161594383858b27ae19b486389071ab21bc41748d3b27de12fa6acc5b30025261e0a58986832b395c0ca8ff699a3335433e81cd99a2073264bcc99192e3fea698d4c90c364b025f0c0e3003d2f3633e8be0940f2f3433c8a069a4f19e47be4af595ea349c2d7850895eb1c0c6984a0595ea19e45024d318b0234c2390c721143e1c9c5054d31958a349e6938d310cda1bc49f783171ac935560a585af062e354e888850a9a8b0c5c36e4d319a4e1bc42c089071a764fba694cd311a5134ae6c7867d1bf133466958cd11dfd037e02680de8d2b0a1ca22448b923e3e847a18ee70db21a54075848b1f3934c633e8d309a7b1aac18486dc9a7719b42de94e10ea134ae69581cc9a4f19b49eb8581120e) (ReplayFast.packedGroup 6 0x161c1a283cf0dde4fbc00d85030a0201ac15983d305b20b6c46f406b8596006c1a283cf0e0634fc29985030a02037c37793ef002a128415983d30cbe0b6416d94c100fe34641d490f706e601ac47444a180360d141e785030a021bbc9f788d509410b2e1e783a50595128600f82db05660f4a165c01b068a0b2c1e743d380361c0c69f85030a02037c37783c91a321e7408194c10a52159433f83d308dd0b2e37793ef0596140c2808395122e2b8c00f82db18c229f45c382a305662ac2212c2d905b601fa1e7c5010a06006c1a28425074e0f3c38c890e89170f3c1d34425884a0d121e7c2dd05be01fa1d1c3ad15550d161d183450b0e0f3a224c01516dd006e2c8801a888f187c343442589d2109200dd3ad003502ee32f80bb2401108e956868688331f6431b87c310c1031e1b0807e803710641ca844700362b442c3895d16861b044d88b3d1b72216c535401b8832006c37793ef088e031c2c3895d16da1b0456b87030a662d745a084ab074a2cb415993832195031e2c3841900361bbc9f784471682108c4d78acf018e0eb454f83a50565108e38185330dde4fbc1d2865312ba140c1ca82b3084611245b08a3b154a1b04a0483ad0f91112632994bb08761ce40fb83ad14561744554442392ba235456a8a9909561b1486583a90e16197ca5b84488037111c8ee858708320e540d8856708462dcc4db8b5d15ae2dac35a815b0c6e1f6436a81f90036218458c865d086a047c90844238832108c223c41909d22b8c21286ef27de161c223444991721a0a223cb7513860e545b4815b16822ce41d2933314920acc40c8249156245e4414442596ea2d2c4e1854d15c6245c1ca83a717262dfc3ec8859217e109437984b129c620bc55894cf118a29f2212c85922a6217c3eb8b4b17261ad45ba89c30a9a159c5b484ab0daa4ccc2628b2516720f742e444238e322d9c21181f70e722d04a5d8b3688470ea4ab491288833161c1d1834507420f3e37793ef002a4e4c15983cb968a2b745b189bd16de549c55583ad00d50e8e00a8b8c856704941594345802a0d121becadd075e29da1a2d21512290ace1ad87b884070a6c25040b58ab248743ec8a3e80d712ac489401da7ea22e200ac66d002a007456293930169007600e80150a02140c03582030566161483d42b3802a007428085030406048433685bd0a023d0428180df191e1c7c24d938d1bf9080e00183dd0c464b6457a919680d719b400e80150b7a14047a0800307ba5644563806b0d2a15b42c285431c0a37e4643958908aa2c6a035c00307ba188c035846c803b163c2c88203003a1c0a0f3c24d0c3100762c38d15002a0acc10183a3050e159469f86ef0a02140c06f801d1a325304037936f2559007600a8d3f05660a1c10183a30dde4fbc87b8533072a06ec6a98c5d07520bb400e81e68567080c37790f7002a19b405a83090dba080c37790f709b2137400a8d3f0cda17ec05a850101be0d0c17e82fb05c6159412082eb00c6201c96c805505650d0e669837d03890ace216846507de0aac0378d18845b1994a60421ba70a2dd2058c0b108e1031622380c2816b17ec8e091710a2502c6221947e80e301c4392871f17d501c65ef871717b9015615482b30c59005600a80550ea101ae2c2856680ab0054353866d25ce4c04acb843100fe01549d7872e80ab005410193930cda26242de85f925ce565c3fc84dd03ba01542b280af0b06126c68e8c7f016205c46a14055802a080c26e93930cda10c4acb92e7124a186ca0585bd0ff2189497991c70586164492981211ab61c7c6c08c47154d005603881a30029007638f84971671005600e80150cda01c40a78968803b005403889890862112426e898900e200540a794030406077406e80c500c649fc33086ef0db201ac366834509b643dc05a936f2726354c18790f9079600c4017802b0b96132c11688ad052a015433e8985143617bc3a9875f0ed6213c4ee8f49003a38d202ac9e713be01547738ed51a763c6478b80ef2532504202ac21b1e863e8c7d2841500a9086e9ca83430f7a1d5a05ac419255a02d410d4345835e01c21a1c7b702ee3972181cfbb1d0605dc796422d8cca17546ad89e713be516c5018e5f1e1205dc7ca421ba55a342c2f9420380ba26220dbc62708dd04565b88371173903b64f189e1134a15dc4cc40719abe137403840eb8e16567450040c7964e2b3c5958b2d1672056c4f44071931201c406384d90b0e334c045856724e21bbc29340c7931210944c48071002a13642c393d519a601bc37794c127464ab2038c989084a19b400a8431131206dc03586d90a06132c2c385670dde43dc18780710bba031c11b8bb50bfa07142ea80eb255501c62658989002a10c428186d900d603b40db85870ace11a423586ef09b6163c87b82ed09b20f6c2c88533072a01c468d85ab022a07141d4837d03cf2d7459f8ad709560dd208acd1b01ae16ac26c804d0112070c458848b02de3c4469d8aa680e32efc366867d0406071410d822d045604540388327056e08dc0f342b79e1e05bc7cc422d9f5e05bc791421b9db605bc7a4420381aa19f40268bb501b6471c044934d0386086c11b830304ca0a54616822d0e3e2ac20f3c0eb03ce368495541b7931201ac68f80ed8b22354a075c343056e20d2063c6cd018e3d3c0768fdd068a)) (q (ReplayFast.packedGroup 6 0x15941c390e6860b054c1f6875e82bf13340af86f50cba0c1487583d90d550286441859504de06e403780a10e0631842b291a50882515a050c88302a602845008ad6814306ec13788830372054c6d280a1102e2b5a137cb7513d2220c2ca93af120e431c65f81b90376004c9ea8565088224ac13784cd05d2488c9f488f3088220fc23748f3a42e279c686880f14ca23ca4f3c6ef23e924ae9ea86ef0a66165448390c712560bac0a98b6f16ba2d3c56b86470f96275c33589e692574e4c9ea4883a75e431c65f815300261bcc29281670a5a220c4f48703140624ac5ba4a03a99e181c688492b95ae24ac1cd8b7292572d3c53886c3125527a638181de814306d40dc81bb1b4a4adca8d891b13d202823afcb5d169e2dcc08c884b0e72218c3af4a0196ba2d3c5b98119147a212c39c8746902f0d9c5ae8b4f0232275c40b49ff96e627a61cd8ad693c3278495849e786ce256c162816d0c4a040a495c9e1066d117622e892b1ca605bc71249e39df2393c0bb8f8493c342bc1bb49df969e2dd45ae8ad7043647aa05ac0b50fb2300a250c91f15f605c4503445988b2060c25049dd85de473a006c0cb0019275e56b8b75075e29c224dc49b16dd187e30f868093530fe44b249a59f663c940bb8e7893332d042ca498d80962dba4c4cc8f0b2926166188545177125e6379861f088a511a00fcac5003d25a62d58eca92bb29cc5418f00922b126c46fcb33091e2c7a458c00307ba4bca2f6c87f0a610c4e2f68b792aaa2e22149cc7306260a4a456c319052520262d48808913f08f445b4897a4c2530a0f1c1e32b1d2146381820c906f097464d48358be256aa1e5d56707951a16a768684901316947c547d18de6148c2c480930c591f262d590568f7316ac7e347b5811634a2050cc43186630a45838ac302b602823d7ce5102fe3e1a3d0d3e717765394604478d832651da3b5c131027a3d42064c0c91fce3ad47f78f57001a3f623abc139025a3db239ac29b052e3aea306cecf1d9a169c75b4399935228741cc898c81ab183472d40c98e6a03540648ec08e6b3f9c0658eb48cef04bc7ab45c98cbe227a2c1cbd515122fdc55c87a3182d01f638381df0cee1cd403e87070b0606c41f68dbe8b0719dc39a807d0e0e06c46df85c90b051cd603e87070cee0d146a585a91c0119de03e88831a91186636186c51579152e0c58ff2880312b420044f78a962cec27b8b568bfb18642fe45cb8a9a1544589407d8e0e01f22a5c4f509d62d1a03ec07d03bd14f62e5909487db2dcc4db839d147901f629e867700f9096612c933a80fb152c29e8b730eae1cd41068b7515ae2d3c2c48b2d0ed6086c1d78a710f1a0fb45b683f920f245bc207840d20ee00c403e85f516d607d4660478d96ea2b5c2c4876b075e29c432f83a921c250aa3b5cb2d169e4ac443587370ebf1f645b547578a962dcc4db8559167d1cd65b994f315ad031e1b180c68df71bec6688a2d073a2b8237dc9a113160e644e046d591721b6a35fc3c9038919de0b388088cc71a142f890ce8a97152c84a462794c229ec1cd898e8c1b169c74545cb8b3e168c2cd90108a97152c2a9854d1691152e2a589c08a7b14f40ef45c98c1a165229ec5cb0a7a17241068b4f16ba2dd45b98b191f0212b436188130e721ffc438920710362a9c5b687af07520ec4a0c8a708b97172c84a460d8dea095418286bf037646a22e5c1190c321bfc5c9923306e614f62e4853d0b2917262e58ae10b92172c30685fd16ce2d6424e820d28ea481c2f9401d8bea0072306c5c90b96183230cc59b0b463fe2306c66316cd17ce89480a1155d172e2e485cb0e322b8a2e5c5cb0be617f683f85a91ff517ce1cd8719138517be2f894aa8bab1b1455145cb8a721c645b445c9841a160c5a78b5d15ae2dd408c9207043647ac4db4583841a481c08c8405169e2d7456b8b7516e62a9c10d84ad0d861bec177860d0e1e21b490791ac879f0f3c5c441b7836e4ab4a6045379a4635340b88c888a532b740ad8b628a4f315475b44dd83362b54552857716c913167988fbf02ee3a1a25fc0a7084512c629d85511761122e24584a189420a5c14d8e0a89432f8c707448b88b205dc245829705363a92245cea905323e5a22cca191e1a0a6474b444b88961c743918c208897307c38c8c1c8893000c22c845318fd0f4e30d81fb0d010f3eaa88b448797112c5c443738a6e14e44eb43459a2621421a1c25125de197c65042cb882a106c8464237829610b4289406b88621a2200fc3f11715006e2c382370036007c010806300d64e4c869850125e9007e2c3806b003e1c0a11bc70300d5007e280801b261a186c31185030aca08dc00f8686846f01ac1d0801b0b22048400a8237115e0f2a11bc59102421a9c2de85010db217f411b91b3079501ae16588f1059601ac280801b0a060e54986861b06861a042ef8b3f16e62dac4bc8b188597161c16543438c464bf400fd2d9003d0b2e2b3801b0a024c34001859102421c645a48b7d07ca1224591406b802a2dbc00d85912466048200dc587275a01ac47882cb0686164426c801b0a06140400f82db290a0f4a1a1c2cb00d6006c28185010ace122c0108023112e05b4054811125ae07b2165c44900d7006c281850101be01ac96b86f509b213741a190f68463056c118406b8b2201ac1d283ce80d7) (ReplayFast.packedGroup 6 0xe6c2ba81130e2e2d8c2a383a323d50df61d68a5a82271c5c599865306fa0f045b184ad02262e021becb63170212b41be43bd82262d821bec3f906fa4ac41ad90a682270fe4089420f841e2d6c5ac82678e2e2d52107c0a1041e2e4c24e8b8d167218c42ba8b690f0e2d2a107c0a104ce083c1d5c8b31715083e570857524961b0c59b9475189a2d9c2f990cb07520ebc53d820f24f10da685e853085632cdc2988b6684cf099c14fc71715b9099e1cd80a10e2e2d145998b790c6e1e1c2ba8b6284471adc3b1416b8b721062089c6c724f2044c95b40a1936e021e050816b077e1b94050808702d6162c1df83bd0b26488c8bd87030a662d743758b6f165a2db45388a3d053e10ec31a8245291620520b5c0a10b26028411194c70b161b941e3816b169d088e11185930141088e5a780a104460ac49eb816a84472d3c05082230786162c5ae8b6f15ae2cb45b68a71095a099c0ad843b07f2093428f88150fd245d46bb84810ce621e2111cb4f0142164c050858b04460f141e3816a844745ec050416b95ae2d745968aa714e2056c256843b29a2210a043c0a1010e0c140508593044605ac0504305877e1b9214fcb4f293a2cb20b5c9ff05624f5c0b58ad68447021ca6380a083f312b435e83f91c96259440a91750d9e21e2043c0a1060a162c1df8593010e31046188c0717b61f0439c8863243a4674529408781420c142c581b10b260da40fc8c2912e230cc604924b17ba30fc3248ef508761b1c1fc881510262594a6b87e922ea1ffc2768481093244ac43c84d70ce6088c9fe8d770ea6021c14f80b283f30c14050858b0b260efc318919d07da07e21b4c3ab01410c163058ad7060a4f5c0504305856202844ff84a10b2605ae1b4816a8563162c05042678c96191454840a1936e2dd41339219060a099c050820d0f2a0ac417c85ef240e1d84a0e8a3d16da2a9c538869d048a0ec40ff8cbb16810ac63ca82b116e6054c1f68b5d147a258459f4795aa36099a39bc43b224a5272158c30504ce1cdc2c48c3516e20ac43818c610d3a22f429191568e6f099c18280a10b120be4a6c820d240e1d8434eca71169e2cb455387a316d918661d8870e8bdf1ae430c869d0bde2dc2182c30504cd1446a1a834a85630edc44e9217056221fa133cad716ea1d7c13380a10e6e2cfc51e9527072e481c4ef426796ea2d3c3af82670142144439b87050ec20e549038b3f147a2db455384a9049216ec3b186b716d5099e133875f986a2dc2133c5112066028439b8b3f240e2dbc5538b19147a53c42ab8397049202743e290bf0f3642ac1338b6a8e6f4e4c28847298a42521230ac6ed0c2914c60ad8c58868712b4a2440bb87820b5c05d83428a232dcc56b89ff2a162dc42508b75167e2d3c5538559293d1286050920687e712a441e43ab877e45ea1c2cc9f13c5023e05790d32556119c047846c86d329c41d58aa684e3096ca3540a181421422137cb712a062dba061cc4502961442050c0a10096030c9eb8b6f0dca1c141d483bf072a26dc2c5859302d72cb45ae8b4f15ae29c421d84ad0f29030e050858b01861b94a6383a9077e26dc5ae8b7315ae277455340c3931a028605089b6816b404c7e481711d1502865ba80c32432030c13780a100260da48638907016a05ac0f6814b0a16044410982e100d505ae050826f01860da405a8907218e32fc00980af21a609c4014808f2afe128410889cb0a5e21a43948595070a05ac0fa8320816b004c2b3856d0a46148405a83f306f611ba05ac5670b1232fc2b68271150214cc86384e921a600acabf93b70c32176429883a90e1e0fb405a4531a33252a223bc2f906410fce3d891a286d3546c061c26f0142004c061859506d21bbc3818867272615942858b4108820514a2f847912664c2402a436981861654137856706d2540400980a10362431c05783a7192d0da613780c30b2a159c050801310ce142c0a581ed13960a1c5a0428588ee352a061c26f0142004c3798589197e431c06187032066148c2908c6118be0a1405783690cbe1a041f988b907b6052c3d889810d550da648390c705c2275c03586870a16186c0a5948507921172142d3930187431c65f826f0142004c1428d4901860e9c4e5814b0d4222e430f85308187004c050826f218e0a146a48cbf0b12030c0f689cb12f253d440b4285920e431c65f826f0142004c291856d050a0e9c3af816b8db2031c0b58680859f4d7c69940b590da21ac3ff8737016a30a45ee8c3f07f20da2142c56d0a42431c65f858904de028400980c3059e11ac14242cf8de61ec487082ce850b02946308c5f11ba1f5440b8cc919221b64142868881874db40a581111172009c97788af0185205e565828700d6031a3afc75f06f611ac1fe475f916e052c168846e8d3b1b0c3608c24859f4afc1e4891b08b909be18282cf218e077c38185330e0a0e5413789df07820d6c93c82f7115e444447c892489430dec23642cf859e40cc0ef436998520da460442cf859e0c1690c81de859f162448390c70dd2028400984e9059e02bc17583050296142c21888af0942309c6038b05177230e456086c30952155c177869c8187030c35f430589363172167d39303bd09be5ae8b4f15ae4634538415f84560b3a050c9b716ea32fc441859504de197405086f5099a057c18287050e06))) (q (q (ReplayFast.packedGroup 6 0x20543f0845b15b102ee2ba8ad4802f02842c081130dde028400b8575017e02ec9c99163167205645b49517102a066c592815507d905663768c0117f224d45278ba90a6210ec0aa82490c822054a458c18817702fc2ba801722c64e4c3df815901762d2c5db8b6902b62e345248b2518c209243208cdf170d02ee5ec8be717ae2e5c525815b0176092455a82ef280d05663df939302b219241188b6902b6545c21d83b4846330045fc8a4f175212b44a7415997b22f5c5cb8a4b0a8219c205fc575002e056411880bf16762ca4329939322c62d340ad8541087628e45ab83d7162902fe00b857502b208c437b86ef0d8602fc329835f09524e4c8b183690a82545c8658813075a1ffc1de8705072a093c6278a4502aa3c9c1fc953487af1ac41cb851d11f90ef65908a9d1e4e055423f4369a2c64e4c37786ed16ca2c5c26e8a3b086e0554124864116c20fe4a4588011e4d0d7e329939322c62cf45898a370a8a0e5c127c24911fa1a6441040bf84622c9c8b187030e0a4e4c29983950dda28d45958b35162255f40ad91eb0d62147438680be84634e4c118835f049e2d34a8b881922f22d5451c80bb29e22a8a127c6532726458c36184a9049e056c2a095170f96205440983a9075a1ffc1b4837d14560e5c12487b329dd0df690392b709d2134a1b4cb1f01762a72127d39322c62d8c58b824f147602ec32085bb072e092419b920c86bf0d7c59d92b106d22cf21afc3ad168a02ec550423196661c0c38280bb0a660e5459481b323d62caa0d9c3ad153d05662ba801702b24e4c11891630e360d7ca948b2103662d920acc6ef22c64e4c1be952902b10df60ac837d07ae0e5c1de8b4d0ce22c521dec249072e0ef41f5867122662a943ef90bf28110fae58b8a9d05de20821dec4a9072e191c1e09207115e055427485df077a235c3388b1c87af191c51d8a39114e056c3e580b3075a29040aa8a2a86fb2cac51a81b3162105663238b2716762cf4abe8a3702b605621afc71b1489093e5b18c6116c108c638d8b4683670e5c338415987d614c20aad09d24ee0f5c4b140178aea005c53e8a6b22c629bc89e8a690f2220648bc865302b61bb49c98a67144e092405f869906f1005e2ba801722c6093459c86570f7e2c942ad864123f5005e8b18016821315041184017836612642ba913d0212120425080170caa0ebc12684a9256247ac437886b215a4474a56815517664e4ca778a5082ab0ebc958886f0caa05546fd94ef272628fa0aac86d0ffe1b0c5d88ab310360d6c1278bae82130ebc126837d02122e645f6843702b61e9c6e44109875e47ac59e40178d621ae42bb83af09520d7c27792b102b20554436886b0fae1ffc463946d29263c9c8f484d505e604241fb801686fb0ebc5e8837d179d12668b185750e9212643df85cf150a2a2c53f8a8f092248f43fb93931451173e1268b250c66156e5b48b4b02b61f3224cc49914de299c5348a6b095612443fb9393144d126689e83af049a120425086c3256212644358633298a4832240c4811651156638d8b34876b205440c83b5149113b6345851c883317a462444058e6a41721bec15b0fd5044e050857f02250dde1d68aac856315642ad8b12853b031c36f420f875e0df2089c0a10b02044c0508575053a083c5c98ae116ce2d6459b8653087614c439c9473148e17445be420f8aea083c56a8ad3159e1f8c39c886328e628b490e8ad0841f0ac41078b5b16721f8c39c874728e62922158c7f5041f083c2a382b11652246439c874728e628e2158c15b0a8e0e6c425873910c61d1c3ec9473147d083e2ba82b1169a083c19bc3ad15490ac62ba849501770bdc1e092b7115e23e49b685f50176238a14ec29d15c20a74050857517260ac45ac86c3166e14c439c8871066e29ea158cc23151a1b0c19b886b22820ac214ec0a10aea0a741bb84190809134689582a123ed0dde1bb84ed09a22d6a28ec6970d221a6430a851c89a3151c1cd8b3909a25272276c7f506ef0e6c276854702b61c54866837714f113b62ba84958e2a2d9214ec0a1022615d424a829d080b2c0c57f8af30a8e1f8c39c8863093a1f64586429d892a2b4c24a8a630aea10143618acf15aa12b42a3843b0fc6432c40a917514c22b642dc863710760a748958c6115b512562ba849516b62ce41cd8b690a8e14c4268c73910c61f645bf44958aea12542688b4d0baa0e6c6dc8a6c89a313b42688a6e89db0e6c2a3870b23d51346361839b1b720cdc43590ad118a2a9224ac39b0aea125459484a1969a29b459d843b09561e5a24ac4950d860e6c6268c61115e481c2ef84e9094229bc4d48a7489431b0c19b8db910de523c5b04499962e36e45334495873612063618b2b1b7229a220cc71515bd0fb608f8b91170e23bc5bf43c38e2a2c821afc3af13c1099e38a8b34849f0fe4853411381421604089420f954a47e459e411382262d6c0898b590226099a059c3f90c9e1b1c2dd84ad087614c440a88130fd245d43ff84830902126443c84d109ae19cc24a85eb27fa1f0c6bb8753049e02ca089c113172602841078113171a18c45f286e70aea2ce45c385bb0d8e0fe45b485470fc61cdc2e788148227044c5c580a1041e044c5708be50aea0ac45c28c2f166e2d9c40a843b0fd245d496741138226489214fc35f2255044e14f820f0142) (ReplayFast.packedGroup 6 0x5c4747469d9a82003464046998b5616a40b78fc68d2f1f244b4903b001a3dea346c0e30d191a4661b832b06523d6a2b8c57126991a3608594468d17459c83a4673985632547b74203a0c641147628e810456080a338c18b030e381a22cc4591d5d19968a2892f043119162de86590bfd18fe35c86c5155918ee9ee849901c24bdca2346159dae3c2c19a8f208c1703ac4d2451fa0c2147c82145ff841253020dbc8b119a606da2edca730bb5156e2ad8c8489273a042498fb88be7413476490691ef2003481c45ef992e326467f87ae89a32dc41b88939127a13422f5cf8902f63bf22f4ceb71fb63d647f8800d1fd1176e541895d02623b422eac5d51c5605c477845d5830605bc723455b8ab638740b88ee48ab7060c0b78e3a8a3b14747c144d589aa156a2e8c13b0ed515067fc85411f6d173e79781791f790316a6180c508dd17265678b35299a2a7a2d1ce130b463ad224fc421093e467c26445c7954e2dd45ae9413165908b62de822c8b8b3fcc7d9816f1e49168e0c18e9a8ab731bc7fb4547a6f234ca2a0c1711cfd14c673e8fb502e23fda28fcec31ee2003481745179dfe3d54803884f2022145c3b4451d82f23bda28bc75d255d14560be8e568a1b05cc0c48e44853f0a7c52444fb916206da26ac4d502e6061477744d59f1605e477f44d3a06241d41508ec48937245424d44d188421d0a264c42109f512c6a938bf2894312c44c2449980ee54421bac2ef06e9042e071810b2555124e0bb8f2a8403051c10044838cbe50aa240c4451296172223fc0630eb511860bb8f3e88bf517c8824375895a0dd21f4c6c707d106462cd85a31cb20644780445b8afa2c821f6d1b516fd0fae38e819a87bf3cfc80b81831d1d0eee36383ba87af14ec46043bb87f20ed621d949d12ca20542d292c484cf099c5c943b1872e092404e86410ee90df6ab98b6283cf192c0f343338aa614ec5b3433183964bea178c4310a150b9e34486590bfd0a7e51583b1144d09b61668a6a84ab0954136818b02ea38f2136cfa902e239ba12acf831fd205fc726424b9cee092c0c581751c7d092e7c2817f1c9d091ea1f8173031238f2109c2e70d010556050857f02a907ae38b8a76832f141444741558142160412a8b9304aa2d6414f835f06660954136865f05f250740b1815328820e541dd919d0426096c37a84ad0d862cdc21d86530a3e2054409811f07ae1ffc1988b8502aa243c5238b8f032e2c8c3a686810066177ca338b7d03d618ec35785c6832f151421d851f10321de440a87e10e72204c375890d1212291c5c78aaf013a19043fb819708c206642498b7d07be04cc2dc85db0d5e0754123824b10920bc43bd43318d86206c5c2426d96b20be4a0e815328820e541dd919d0a2a1bac25686c3166e10ec329851f102a204c40c8739023e1fa48ba87ff0ef221c495883ab06fa291c5c583b50c6a2abc33291870bbe2df42dc8b49189a1adc49185c5109209b419881990982456a1decbc70e362f2a1dacb8519664b3a14fc25506660d7c5c983bd053d0df61db837c853f2d64a7483b5053d0ef628a8c4c876b4674a2683a902a61f2a14fcb37293a205453d843b0dd6291ca978b7c84cf29ec1d88aae84ab0ccc1af825504ce510417c941d02a60eec8ce8395149225845a5426786be0be4a0e815328820e541dd919d04ce28e44b08b3a84cf0d7c17c941d02a651041ca83bb04b6151c25686c30e2a212c40a88130e721ffc43187d9165e10ec32982670cbe0f5c5bd881b16ed099e1af82f9283a151c0a9884b0e72218c38b83bb233a0ef212ac33306be09541338b5b14fa2ce43f1873910c60ed45244267aa360d7a12ac54704ce2ca412a8a6d14720a7c1dac43b0a8e1bac31f956507d61a3440a8e4a853f10ec375886110b2454c28b869708b628e212ac255233a0e7ca26850d0752054c972873910e21754a8a42678a8e1bac25686c30e2a1c5c133843b0fc6432c40a88130e720ea43ff8863233a0a7c53c83ed14890a7e8ba83a90d860df41da8a7714aa206c14f8a74876b0ec41f68a2a84cf12b42a38a6904ce0ed451a845f243a2c9a22fc6550d86217c42c87ff21461c3c1d483b106fa2a7a1dad19d289a0ea40a983b488b718fc6ef43f787f213421f6c63f07d70facab2429f87f20a7a1f5c68b1bbd0cce05083330aea2d9a199c0a10fea0d7c05085750e2e2cac24a8b4d16c631845b08333167a487451d8255073e51cc2868a6f0f462a92199cb3d09521b0c430885f10b245d43ff90a310364ac45b083a907f244ac1be833315490f5e1fc87e922ea120ca7c912a877b2d1490e8a42876b2ca43f58a6886d31994162435f814215fc00b43439676554c5ab424f849251843cc9153217e233a118c6350492056c1a185450872027422f4159887223f41cb84ec822701bc96540bf859a29b205dc4c914f1005e0508581002e044c05080bb15e62be42ba8b030876150477a88150fc2458c3828ae9161a1dcc1d28a308177005c56980a10226005c05f815901762b4411891630f22204c3eb88150fc210ec2a09393049e1e0456683e515b1093e5738b0b0ee628ba118caef22c62b948b28aec82b302ec56986c3095a2b3c56887910a82205440991750ffe2b7440d8adb07f221e48c18964817f005c050811322c62b3c5668ad10922155c2ba8ad51082)) (q (ReplayFast.packedGroup 6 0x16442c785870246049435582fb02330c4413788510c32159432f88070c5a550c1bb410b810a4db493680870166042c1d08119206604f42c981910f4e149c27b872718761eba0c8d36d076104f60598191040d046604281c124da4db4085808701660f7c08c858b20f5046613784dd040e02b434a80af28960d0c01580290d12216c03b84130cee1ebc20393d31d6a403c39a847d14d1042e04380b3041a007c27b87a70ba903261b98118810b032405981c507be15041d087030216132c2c8826f19c604f423587870cbe19641e482f721ee13843c0808524d201ec03c945f2919021633b85170b4a021486d413d81920f7c05981c50a82042c2c88ce30b1e1c0c81983a1072a098c18b831106364ae42708a93178a1cf43738781201a04f41f583a9064e0f04934945f0bba04249ce8c351209098e2c88ce304de071462e85a50baa43dc17b83c9106e197c34086870862015423290f709b6136428988dd07c1042e06483df016607142a0870320660e840438509058e11a40c883c5078e1c4495593a5021628341318c5309ee079434b42c781920f7c05981c50a8240cc1d082c7078e1c441d8831101ee1aac25d83d9005600c4a6f42c784de165432e94c30882109c24640c9816607141ef80c90b16164c2c883c5078e1c4404382c727de159429e42c7a89631742d285d50f2a318c16393d105c21a7446f40c987be02cc0e28541074209bc381856519c6161c290850909ba168c0568695015e512c46d80290d1201dc33b865f27a60f2419d80c88b47081c18886aa89bb13dc67142078a12081c67143eb87d613722a0c3a7077e0832020c76d0081149e284854088b74abc3b2929487c301943ea43b18a12081c6bd4377868e11721a1c50904de338c32e944b040f13dc2ea410189c6468a059c0b3062e0c4407a8101037616442c785872226081c1d083e104de197c30c42078dae04060598311275e021c080858b040e0e8408986aa840f4f5429e40c3818614f208cd17b08b61c8c59b8b6716b207e45c24101816603d410683a110a214942ca83e10cba09ba059c1190202164405993d507421f32059c101023214949ea85090742044c0dd81b9036a164c04392c122f6081c1a183cf0e4e24145b28adf170602cc59a4207874201bc8bd840f02261f6c8bd92c12a9a104c1038cad09ee24b42d1818320223f647ab900f066a11f454f430188b61c9c58f8a4311ce0ec45b141018232149410683a10ebe04020c8c5950f3209ba080c26f0232149410683a10fb606d40dd81910b1e0c043e986190cbe040487b8413068f066c61a837715bd0c0617b85ff0c8a197c1a341918232149410683a100de16540c894c3274644820c8c1190a4a159208cc3df037621440dc858b0b22164c04381910e060e9c1c3811883231f2c9f44119874e0be48bd801f10aa196c08c823903220b1c9e882e119ee0b2208cc01f0a4e32ac1809185053604645348a6f14f229b40fc8a748fc338dc7ab81711e951f7e33f862c8d2f1cf406485ab0d2d1f362c586f10ebd1f2e3e580868d3b0d041c2868918ba1f342d5869d0ab51f3695e8cb522891f2617b80fc8f7f18a443b446183ca199209ec13902790cce74784611f990466199811887bf0e941ef82870f921efa3e5c2c70a790f7e1ef87bf074a162c2b343df8f7e1f2c1ef81af0dca4f5c94043df874a0e7c3df83df0de2164404393ef0a79116e5b28b571706116c59a43df83da007c32d8c648323064427b83de8f971efc1d287c98576007a3dfc3a504190406351810107c11ee600183dd0912506a3d9c71304dd1de66a487788f5f40447e3816f1e711e9e32d955b0d0d1e6632e955b16811e1e34686868ce340047de81711d09091e123943c827b04bc09e8f568a234d2c6358d33031e330a1a3c511068d069697f81a48a4f149c3388ca88f03202449844d589aa33f433b82070b4a1e0233cc65b262a511a2a0cb8916aa2dbc29484f51261043e33c810e8a2b150467e86e71012169428a474d87fa14945e146b18f0e3f3435890168da71d5c3a686d306051d5e7de8e8502ee3cba3a7cead1c2605dc74d46d38da61d3a34ccc131c4605fc77546778d32081a28ec6770a3a05cc0c28ee68cef3f7c789816f1f3d17462e887570cee3fba3cbce7d02e23ed23cac0150095021675a8085201115062a089f7031205cc72347919e363e9c0bb8e6c8f0f1e1c723818b1f191e1e0ba817f1cb11e060bc8f8c8ef306c41424775999634b40b78d0e8407080c83a44599b0a329c6cd8d6f001a33ca084cb3914fa2da45a5810915c50a5e14d829708b1102e19a840a899310848d084c88ee73f9c2d28fe48e6b24ec2d287351fcd1dae0db85648ed33c6c2d48ef6845b1f6c15f822d25c11d8e377930b0d551d7e08194808ebb29ec53e871914e11d6e382820c89bb4dac26e474d9e4239cc0bb8fac8c7f18fc0cd474989fe1b7a3a3c6df00361c123a1c71d15be0ebc53c46198336495c3af86530c7e1c743878aad0c3229e2387c86b22821c745b28791168d09be1e5826e8e1b4b541c5417b9e4a3ecc0bd90748a3f03ac28f43aba82e48941d5401f958a007c5b746d78b220832084c24d02111a463488c371ee20cb481745d58baa1b5a373c5ab0b523a240b887b88d7b3ddc7639067206e003482546b798ba16942d586d68d63) (q (ReplayFast.packedGroup 6 0x13920dbc6df007a030c19f81b71a920c5c0dec1b1110e324a0dbc03d067e06da01ec6df007a05a60b4807700c622ec36d416981864a2a01ec03d034a05a43dc800307ba022c3118c710c361b6c98a959682d3030c6a484b1050900f6061800307ba186c35286db007a14949ea93930e0a1dac9f493f702ed00f636d86df2616030c35285bd0b821ec414d8315036e4e4c8e381690b1e0acc2c8803d284e4b8427381c106da12ba0dbd30b018601740b4c0c3010d050e0de8d4682171a9c2e0955f0641030e061814302d216bc104810a82d3093c31286a70dbe05a418b870c82d3050c12780c300060f743528511034a1ec429281b7243215aa0a1c24f00060f740a181690b5e4ebc24482c682d3050c10386df0286093c31286a7062e0e420a1c24f00060f7430d81430b5e4c2428385050e0612249aa93b302d22f8464782b50d0e37e46f78cb91a5611f45ca414381860b3c312824f0d4e0e4436f86db0b2e186c18086870eea565c0a1944d015d050e36f86db0b7a186c31286a707220e4c180868721fa447c3c784110b821144a268315240e471c970814304c60704001803b0bb60b743a087ef0f250c0630d80a901c620e401088f7018d0b3e12786250d4e0b3c38642dd800633ec6f38df508b6335a167c6db049e186c3ce868726021332163d44d11b50a6e167935f1a0e05e46614263844a087c6a84261a6f2151c635817d1a0d042e0858c6b1a9605fc683424f8b2e15ec1af4209834a081e9d7944f0dbd030e00183dd0c461a942d885b30e061b6c36f848904860534061820701c2349c9e293b30fe254944af82b51a4237e47008cdd1bde32e4260847d17a2056c57542078b661b7c06185b100060f742448703040e329431186a52a4a032415a83191b7e0a4437d40c38b62000c1ee84890b66189435380c30e1a081e00183dd09121c0c18b8ca5019105de34395968193188c3529525056a3484643817719b9030e91793c5289902ee1cb824e80db02ec061806d0032196c3788591010e032434689cb2a9a261c29e406d8032010c17c865b10aa1a1c9fb860305ba48fc03640438cb6162c3da94810086180c3434205a69a1afa0c8d32f16e104f60118065022104660c68d4d1a12060469a40bb803202ec2f788ed0b16030a05dc01901761c149ea40c98576030e00c875a817706ec00c80bb0b16164c2c88087003202ec3818bc30186032205dc707041902662e68952810b2dc44b685e312dd00c639d854b1cf1006600c81a9006200640d78085062e43e40a385bd013217e431286a7034644141c98751079d021601880190d4e170404287550175021635286a70d3e068c0424099803200c404c80e126d21d5435385c101770c8414493dd03e9026601880190346186c10086a50d4e1a7c042c47f035a21da00cc031003209bc042861b0409006604280310c3618943538119272602ecac880191ada038c9b6823906420b8491d8355059100663118625036a1ec404c801882330214018862501760464143879d0321046601880850c46189408c8019036a02660df8098823304f408c4191838225aa091c11901f64db43bc4119836a0462042c0850062048c00f826f0c361a9435385912992021c62b91070ec50216091801f272609bc04293d705c502160188085024616f42fc800300760f741898d931b5a34146a7822b0f064c444ac413d80060f74311846f09ca1ec2092c06900ce4bda091c0310c361a9405d868107a64c1421584e72616021a08cc00307ba188c2398d49021608ec6a5410b9ae234840c58c6681774bf401840938c3618940e194d2810b0214697812f19c90216096813919d900c61ef80930062164413783df010a068c01885910b1e161c05d93dd0216039417094a30249042e05d80310b0e163c2c8885b0c3102ee04280310b2206bc0d681a90346082417b90f921ee4acc3aa959f10b635ec05980bb0e862d2ca9b8b9081771e443a7829b023102ce18185a50ead00c604281af035a06a49ee849907be4a1404380b3227e00c48dd810b119a45ec3008217003e0e8409183cf062613dc20280ba824713dc35e4031810a0f7c05981af0352068c085858b0b2643e417b834b0eaa12649ee8087243653248bd8639074e00c41f792ad0601042e05983cb010d02ce04281af0dca0f7c04281a3016603949ee82e12946181c8828147021646ec94281af068e1b4a059c08525660aec0858085035e068c1ef80b301c248bc3cc91990b2a40cc4b540b390b602140d181a9035e21449ee91bb010e4a140d6847f07be02cc5a085950a4204f41d084f7024504f61d3896b05f21efa085d4c7010a042cacf81af03460f7c412896b0e062d04394859482471e443ab848b02331d0c53e410b810a06bc0d490f881674af465a8210810b0f7c04280938dde469a042c10b0b0e163c04281c30b22013405983df01260e8408c90f702460c5c889812599c6066c31f85c9068e1c3ca8a41238b22338c8e386b682330bec17e82f70231042e284808707be02148e381bf038602cc04983a10216162c1d8831721f21e04209873d09ee1f841958a9902b62a92085c3df0166021404983a10a12471c0df81c309ba081c338831721f20d1a049c1c3041a164c00f896b0cb6024c3434101874e25ac17c941d04c102160598085009e0704085810109c6) (ReplayFast.packedGroup 6 0x16f434385f90ea22e24991831501860d5402c805f009225d4aca8d7e80bf002c2de861b0d0e17e43a8827f000600ec02f87f3094a350c5e991ca8187165c01ec57f0af6002c2de85f90b7e05542078a150ece27e2005c00b01be00f400183dd018616c424482348187002c23f80de80170f3c06180df0b6a0524005862f0db9002e00580c301be16d40a486250d4e170493f93dd051e07d418e414981be567c20240c38dbe1b6c06f88bb0bea000c1ee81490912002c383803d0c360ddc15680c3024105260a486db01be126445d41498b62037a083c69f020d002e0a4800b02c21c0c30d868101be05440de41618c361a0406f803d1a7e1d444de41498016006c06f861b0b7a18bc34394e102921c0c06f803d0c36054405082ad076505462d980de8293037c2da93dc80171b6c00586de820f06b40d48cf480170c5c00580df104603940a686d524f620e408380df01ca186c312928b194a075c9b341078dbe037c00580e5029a1b54083400b8db6002c36f4093859e000a005c0df0c461a9497e9597062e041c381809302924f9400541498c3606f2005c00307ba122438182c70b2e0ad4005409380060f7424485bd0b82481c970831701be186c3aa9263015e165c156839f0125041e06f9597020d037e11e80df0d4e0c7c09e826301be1b740a484311aca08f4353831f063a052c8cd40df81be052436c861b0d02087418c823d0e0a00f44c983ca81bf052436c861b0d020fbc00183dd0912087418c823d0e0a0544131803d0b7a16fc2cb84ff0a0a469406f816107aa2f820b0c00307ba1224382829102c209ac37f844916450fbe11e8149043a1c14131823f0db200f400183dd0c36188c340842725b204f41f788331325087611e81490e0a1b64131803d00060f7430d86230d4e1704191923708b611cc3408377132608f43828149007a13fc10e445b84c6170411e86a7064648dc00183dd0c4611bc213c23d02921c142d7856c8837000c1ee848884c708f40a486a708360c7430d85bd0d0e098c36e441b8292101636c92fd0ea20fbe01e89bc8797283c1e58a0887d7000c01d8d4b18f636a2135c0031c0a35841358c8687c31d441bb43df920e0baa1eac3d500962b2211ac235000508761bb804b04390f665d1952b178d0f560018945124e0f944bb423d847a0f3e01e800307ba122419f4377800627bc50783e513a508f60a4823d003713fc00d423d847a35540a4423d86ee1b740a48377079e186c2de92bb047a1a1ca7043cf86ee1a9c19043b38242282c91843b19aa626f21bbc1490db20c5401e861b0d020ddc1d983cb0762283a1e5c00307ba13f498785c326210ece01e8a0907631e546a943778b5e05221b9c221043e36021b6ce050b3a380a1a5c8ab12050d1e1df8594867f4cd400142cf897a130c66d4149a616052401e89b684ff00246a180d91a5908d644c888d07ca22220a4c1490dbd058600183dd2b5e36dc63a8ca304fe36ca0a4c5b702c21c140a4817780060f74311846f02d315d42b5414982d2052436d817702c21c1436d803d027a4ad419f41778c36038c0bb41698db6165c16781610e0a16dc00183dd0c4611bc01e86250d4e17042b585730a4a04841c8823506b6557c0b49203040d0d0e6dd8dc30f56333219fc20705b90b3e0b086a70b820b3c180d23706450b3e16782dd8b020482167c61b0d0e0584382803d040d0b1e001841b083a37d2049c61b0c4a05a404982c082d304841e4870b02d1075e34f805103ae0d5467a422da6f64df2005c03d0d9a000c7008df919ba002c64341618dbe0c5c36f81610db6177c2db803d0d9a186c90383630b0215d409082c722c64e4c1d086951ad219b447b82cf084a0f24385822c859f226444988890ba62232163c00307ba188c180887a8567000c1ee88c8845b000c1ee8dcd267e371c1d988cb1a6d0876103812082c300f436f86db0c361a1c18b920719de18942c08121040e0e84049816105821c2a103c0c3137905a601e86cd0006373466793451a2d058630d868700060f7499f8dc71b0619f44f740c38e2e270201ec161007a030c96b81690e0a0584061861b0d0e06f615681de82d300f4061816125ae186c34381690dba565c66241698c36058401e80c325ae1a1c00d800307ba05a4311846f0b7a16fc8d285c10db20d6c9708751198a2e0406e8c51191e126a0b4c161007a030c93f4161807a030c00183dd02c206f400d93af02d212243838d49040d05a606181bd02c205a430d86810dba0cfc2b3858503bd081e6498543110d06f62de85bf007a46940b081690186186c2e086810dba021c18b88af0e0a4b840de81df00962e020dec1bd18a105860618169007a186c31286a70d3e17040b0801b0b0e164428085030a220a6c386831f0646487c09081bb037252041b0860303ea08b49d586810e0a1d4438580a709424f546e74161807a030c30d8161034a1ec40dd852503721c4c4c44161818600f430d8207037206ec647821d00060f74292816109124ba2103c0c3010e00f49848bd3053605a430d85bd0b821a0436e88af10724b841ea8b81037b16ac6254169807a10c406181690296142c01e86d901861d1c00d8587040e159c0de4263847a53820dbd3b3191d05a601e86d90c361a9c2de872f0642538495d8686807b1b7c0b486df007a513c0db42099162))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2de85f90092321c0018e01083a002401d8053254a50340798d211a0205f49fe8dbf062e0c6c6d482271ac1014e0038c871c021c0c004800319ba03242608137031e001c00585bd0e06165c2df8ba1173e2e945d386af0c6e1c04430917500a60fd49e6884d0af20482029c0071c0200240018def079a0f9c0ce834e8093000c0038e010e0600240058d27278a337469084c1009205e44f889f30e2a0b72024c007276632e40228e010012349c66e8137000648bc132841d0cda00ec6df86950512363c0868d61044a37da004c0070016000c1ee85bd0b820124004806700a2014c09280611a96312c6a7896f12e642640fa939312fe154c44d4061801204f4004806500d20124003800b0a26021406f80930286167449f4009800e000c1ee848900c20024024800b0b7a064404f85510a9204fc087406180120184024800b23be05246a78dfd0016000c22985a102290026003806100060f7400484890092002c2de800723be052470281911bf2000c09180e909be0f94247845513b606dc643412381d2002c00189d507ca2842074c00b0092470400380e91a950026003800307ba122403080090092002c00391df029238148e08d4b027e03a607493af0245002600380610092002c8ef81491c0a16f4001841f23820f7460a8c112b12179c0058949000e352c00489f101d20c641f541498016569a09fc5bd13d5048e003800b0032073a087c00b13e1027e07d854d0133137c00589d480c3001c024800b0b7a0184983819080c3018400380490016214c6a7836d034d0186003800307ba12240038049260e026403087a0813301240058007260e0b1c2de85f90cda16fc6a58e011bf2002409d806101324f3421591590996493c9d38d7d06e6134204cc0070092002c5b883711a96380409d80090d4a02645f784e702460ee204cc04900162dc41b880071a96380409d8def001216f4602834f07f2048c3c284a2810b04fc005812500a6014402780070b7a38146be8def069e0262024c0070e060122030c0070e0501260a4861b010a1a04087800700060f74244800b013e01246fe845307b2018409085790095027e0428149021e001c00183dd0912002c2b98d490ade0484287804d275e498c04f8449034a137a0a4c1070109043e0428007020e042e702800b0c3616f43408312820f002c30d85bd260a057207dc00b0b7a4ce2074c007050a498c0d24049801616f420c80490d5a155429f8bac814b002c2de85f9000e000c7008e0519ba13040244085800e16da026d4051796287c2ab8c1c800f0214026847f000d02162d8804d800e018c01080852726434c02680a5000e0194031806700d2002c31286a70032098438680c281bf04fc005812500a6013c2de88911142226444d85e30ecd0136026805312be002c09285bd1142226444d80fb1115030e292890a810b02940058007024a01a40748019010a4dcc06180de810b002c0928053009e16f409f930b12a202143b340a5800e0194031802100ce01a405293930ac6157c09e90d3046a14443d883a1121503ee2f185e4814b002c00380690b5e0f4c052800b0b02260a052c13f00160494029804f0b7a255c4bb897d03561d9a01ec00b2b49001e0528705007a001c005861b0d02007a074c00b0c361a043908a1514124c446a740c38d4e17041808510814b029401e861b0c4a030c0728d57220a068c675814726ce041c143845e8187002c05280c3062e564401e8019000e000c30d8681142a353c6fe8d631b5a4c4409c82270215030e01e800b0032001c05280030c361a0450a80c31a9e37f46459311116211544e640c3800636643ce95910016285441c8ce11a9e37f46928d63197a36b41fd8045044e0dba003c0a5007a002c927807b220a16f4052800b000e1c14927807b260a17e401e930b018603a498580fb04c226da07dc6a70b8248dc18e8705001650eca63820c8187002c9ea829b034d001e052803d0016493c03d9105260a006400340a5818600f405280fb0e09042e44a8bfe81f7002c30d80190d06285407d8d4f035e1eca07dc00b0c361a0c50a875126222822074c03d25d60822061c03d0016186c05280c281bf002c30d80c38d06007a052c00b2659027e30d86811162002c0018dfd19161154030d225077900f62d7803c8093002c2de8c0d014900f601e8563067e4864127403d8b62012445880c30079017e1cd8ade807b00f4024826111620cfa024c03d00924bac005805f0c4a1a9c1c8824e809300f402486a701f60a6c2e083010016000c30d85bd0d0e17e450a87511c06338426089ee809300f4024809f01d21a9c2e083010016000c1ee861b0b7a1a1c2fc875100c2285405282b311a2043c6dd818519b5029600585bd181d018600585bd0c361a1c2fc8dc31c06353c6fe806119c1012601e86250d4e0a6c1c888050d4e1704180800b0c3616f434380490bf20d0c05287510731030e292856a807b00f40bb405f8b0204844e080598e2a26fa024c00b0c3616f434385f907c100f6005803d062e012414380e305a201ec03c83d305d50126005861b0b7a1a1c2fc87512af500f62cb800b0c3616f40b480490f3a03ec34385f90ea200f2024c61b0d4e0124ac8828701c6016434088390641016600581fb00f6042c914943a8093114411682c70b2e002c00183dd0c36) (ReplayFast.packedGroup 6 0x34c03687050ad2148437985890b0e162c1188407024e17641028215103d010e06987050ada005c9d980d300da010c08c806102c2369432f82d72a2649d41e0866280c3034c03680170086046413c89cb00c208c417b835b240a06ac67886e103e620d2030c01700624ecc1e489cb26da0712021c0d300da005c01893b326aa1c140dd81b524c6010c24192b700ee0b7c8c980610a5e025c28f807d01d6025203ec6f30b12161c454852b0a5a103403e83db039e4fca04bc1bb00624d5424e870b012a161c03e93af0f1a1a2a04ac23b0f6a1a2a018d51b07c5005e069806d0e0a005c04a94412a3600c42b485ef037606d4372873b256e099c1ce829e812b005c069806d0e0a025c2b4823b012a17bc0c481bb036a3a1c37292b70df61274901870a812f005c069806d0e0a162c37d849d240615b42f781bb036a1cec95b870a812b025400b80d300da1c142b4823b0bde2f0c6a681bb036a03d43729003256e05b437d849d012e0584385409581a601b438282f90e1a5104a8d825f006215a411d85ef1cb606ec0dc81b520063adc95b8f592ac23f6c19a82a1144a027452b403181a61c140b3856d0bdd005e06987050ada0254069806d0e0a17bc7fd81bb037206d42a180310dca4adc15985890b0e0a6c00b409581a601b415385ef178606ec0dc81b5256e0acc0ca86e501ea1c1411d87db02da370483a821b012a025c37280eb0cbe256c164800105b60b6410a873f0bfa22d42ec42b3a56e1b9438282f90716096c96e81672ac208ec269903120ea3dcc19a8a5f14ba1c6452c40d3849e486406942a78e0a15a40cac5750e0a15b42ba8587010e16ac0ca429b8aa646e2142d37706bd07ae53d81eb152e1c5c53e400f819a11f400741d7904a0b0a053c23905c100ee02d8689104a17dc36c88b9027e0a14053803b051e0a3421781d6850b0e9c45b427f83c20d2213ecb690efa2c9202ac0550d0d07e61d68aa082170cdc56a40ed998e0c7a052c87d02b1024e04980090abe0a6c4da40938b020a6c00485630a660a142bd827f054e26c4255857f0126268405282b313aa27144e484ef03f2432c4b289d1075e0fd484e898e814b024c255810b04fa03b486580a5075a45944ce427f93b227d413f8a210af627f48b28a128217042c4d142b3936226fc4d9916513710a9e15389ac8557270c4de871b137d0a9e4d883ff13710a6e142824e852318cc3208a42850b4864004427f87fe284a13ec9fb1336279426389a681bf037c1d3427b84560b541ab418f8dbe0c240c7400180021f7a13cc0010cf109de00087c880db0004036426b80021a32047c001011d098e00087d084b3000412c426180024cea11ec001290908d6000827a8463000495f405580020152116c0011419087e00087e4843b000413c40fd800203f2104c00118ed081e000827c83f70004a6041e3800231920ebc00129cd073e000830a837b000423341b78002121a0d5c0010d41069e00094e2834b00049f7419d8002511a0c8c0012ab5063e00090a882ef00049f841698002437a0b0c001299d057600087ac82b300048d1415180024e920a4c0010555040e00081028287000419d413f800249a209bc001256503fe00080fe826300049514125800247fa091c001242d03de00080f682430004303411580021382086c00121ed0216000862c80b30004355400982d2034c004855d136900262c080d31382034c08689b10012016425586b50a66020c630857f135e26844dd87c10d821ce48658863010a0b4c4c7810fa8e6262a004c0d3021a00244d840f192422652004c059040e15fc63084ab0d6a14cc4dd85bb0d8226bc3e090cb0012205440987e922ea1ffc2bd843b0b760d9c255853313660fe41fb912b07d2135c19784f101e20cf2086c0d31385042e4cb857713a9041e11c942281f7056c0ac40f3938201644e140e98caa24da06fc25105ae320c90140d38b2e15ec0aa40c980020c3435540bf8b2e0552052c9ab075a267a04fc0bf14710266000940081271ae436189fa810b0ebc4d04083840e270a030c7890cc9014e1cb8230802304b4008404d843e102a024c2a708c100f63a4874680770b7c25f400b84ee078a004c6b511a5001e0988416800714ec4894001800e1c0c00380010012002c00183dd0c461a9424493e50a85002e003810b0002002c004803d1989002e003800307ba122400380010012000c01d8e050016349c0308c868017001c0268c871c02000c66e84c11c0a002c02486cf149901360038e01000633742608009245e01269c9800b0b7a001c70281910012186c156844a8077001c0008009007a00ec9b48cdc8077001c01d8c87000601240038e010006130401d8c870016271c0c780191b7d00ee005869f0012186c31d40018002001c20d4001801216cc0038703000e0004004800b0c46013415a8d490ae64fac9e281210126112438a8ba68003001c00183dd0002381402984890075014e2d980088077000c003803b190e014c030c049000e0024a068d210016000c1ee809902fa36fc18b831b187a56245de4053800e38040018cdd098203ec024c4551bf100ee0048d2700920292000c00700060f740838489001616f42fc866d0b2e002400380031c0210740248c871bf2115406984a50fde1fb43e78d39007600049df8cdd01065034690403b800e)) (q (ReplayFast.packedGroup 6 0x14c1b3801680a70b440f380fb0522192c32380530c9229f404f858d14d10a4616881e701f629dc32a865703fa164c59941e78a8a10e40ad84ed0522290c0f38a2685a32eac4de42cf850e466441c94550cbe023a164c4b9006504160828032842719741098b40858f1bac3d242b58a6a2112011c0231d96168475a42b381261c0a136c26d146d0a9e6748adc854335cc11b429f852601ec133429d853a16041e3859322f62b6c2c5818915aa15f4567429d8b222b4a14dc94722d617aa101cf8902f23bf20c7c7050036063c83d412580760492010c0210405029601080a48527008414e4285804217b2133c0210da9031e01080c684bf00842124247804233220abc02102ad08de01088b8846b008441741d180421cc20cec0210fa904f601091bc818700848a440ab804221f203fc0211059019e010882280cb008440840638042202a01dc021100d00ce0108032804b008403f40238b3a16647594021818622140ce802300c6008403380650376009417480ab0de208dc9c990d30076091c1a08019062e01a60d286de804b01940ce83c70049019609e819d00ca018c03380692a0a242c2c58024827b06740119219046d030e0ce847e81570674012403b80460d2a012c2351206008e01186f7004a067412f4025922e1b941d494c70b02008c4428189077e162c2c8855311aa239446188e907360dd2011c90f2432221403280630042019c03480230e06157c2b0847f015604f42c38087197e030c35b40238e06018c032806724322214034890b0dde008c01281d101a601b41338705007632fc25d82798dbe013e1848058807722140318021009e034c0368705074a434c09e84510d9a19b4032806700d2132c00d85db0baa2fc401d8c5c84cf2214069856483a3019403181d084bf243c38c88f0846f2a544814235922e1c7c47841d78cbe075a119c6c9104d08be1e18b2480bf26fc02f8b8e840b2a641cd8994805b00b436842038faa01620f9c68f284107be0ec89c2807f054401f41d98e3a26fa0e7c01b031d03ee2a280fa8343108494e4197a382006c8634143846e006c1bd41238a2602fe00d850a800b08bc00240b182065202028c125238d00ee2d284c88007056c00181f70d261a6c39c851b0c2e183c98f401d82b614ec98b40098af61604028801d032e17d42fb8c6122c6016c05f80090a0e01f40588be10d0e024ca21842f02b200ea004c07d0162076400440b18042018c440889b1116229444890d30f4651cc4c7407d888219745a08151046a4b7a028c0512a42458c2d88008803b00748b1807d00a2002203ec5b1003a065c2fa80b080a316bca90401d834200740cb805b00a216dc36f855d0af601940318023004a17d42fb84bb0286048c061950480a30684418805100460094027801d032e177c630916300b613fc9e381a526de0d24aa282ed05fe339ca40807d0b5e510c4e581910d0d01f6451889111362264446888b0d6601f20d0c197003a17dc0d080e30d0e016c0499443085e08c2004c0090b6d06868b18009108d00760cb85f50bee038400e883306ba1b7a00ec5b1032e01940d0868701c20074a2141a1832e17d42fb847b033b034c44241978d12187c0ce847101c6068436d81970db9068630f819d08da01a49fa419da2c600220cac01b0dc100c611980308313164405041278b1e15ec0c4812716e216440ce8b6b0b7226dc596843b16de541c0ad819503be4e4c51e83970c2106762bd9220832b0ea4ab49382831315ec2c88b7482fb1bb489141278b2215ec1b88c35181502be1428154815b0684a2640978032003204ac2f7240e22bc47c82f080fb16ec36383f310f1018609793df06a5010e1c687050df5005e89e86fa801b034c00b81af034606b40d48043012e02b400686f10b161c1432d8591047615a4043928505760b7c882819d028e13dc199400da7ba12640578127001a43e40a6807c801b049c8c993dd0932120c1c691bb01d6084422c800d01c20b9c0ce400d80c202540be8fa11e8e3aa40068f96824f120c1c692d72b3e44140a38325241607cc91b80eb0da502be241838d015e567c8828147064a482c0f992370c1502be9ee849909060e348c980af029a0d948de828f0d0a22b431493a70d32124c4b185210ac902be87c82110a3d02b600b80d308fd025e00b80d3012e053402193dd06ca531c3ad4097802e48bc02181af03460e340d680d30cda1c1437d80ad028e441404b85690476080a056c043002e068c0698699092615a404bc58b041902567338e331c1e003473040619ce605f47d64043802e06a40d681a3035e034c24c93dd08fe010c02b806106c601f2030c017035e068c0d480d3035a010c9ee805708fe1264030831f028e01f68de8825051d018600b81af0dca068c1c681a9256e034c0d68043090603ac9ee8057232607bc22c847f09321aa40308147237a0a4a030c0d3002e4f7402b81af034606b40d48043256e464c0f786e5071a120c28f80eb08fe12643828061237a516c245862680c3053c36f4057a5ae567c36f4043a7ba010cacf9105028e22da021c38d0e0a1bec91792b70dca010c0758e791f6605fc2b6907480874f7432f918521f617c4a0f4031a57a015a00bc0170086506c01888db139500c600b8043015e01cc03a8077015a023401380290056506ca2280312766) (ReplayFast.packedGroup 6 0xf7a097c3090dbd042e819858b164a16245a5858716720fb45ad40fd8e3e4e4c52140cb803207ba047c2b3076101260a280fc804b042c5b44005800a05dc012824d0dee1b942c983a90b22162c1a280cb00920e6c37e89af137226cc32b808e81972a945af89b505de316a024c5910196012454f8375135d032e231865702d610ec5548b5102fa0bbc36584ad0df21812024c5910b262ca2002c71906ce1bdc24e829506ce0094075871912222ac40bb8723049a23143e291790f3e45d44328049170e19440ff86c90c120a8c42e8233054a0ce411580cb025e00143dd83588093066c2cb86f70cb214bc0248b7f0fb214e492e816916d105de3928719171a042639280250b262ccc32b8aab049a16442c58b5516c614e4a4e881922f223145bc86fd011d009601283f1240e1bdc2cb81df1a6213641e28094804b531c01282710e321bdc2cb820d052a0d9c5a5805b0dee12744e1856704fa05dc04a83a9021109c637b8597041a016c133c23109b2481a012c597052a1bdca63820d0de6069c17b835b115e481c65785f50be206948638025064232dc13f424f8b76193c1634243856609ba120c593135d015632f8054847f090c9e8422f8d8e26a2113c497044b1b1c1da859b0a9d0276336809d0e4e04c41598224813b19b4117826f044e089415587032726458c299855f148a2c845a38b650c6a124404e84ab123908be1128581137e08a600c8704844f08a4336826f0afe089a114c5931669089e2ac8be8844b19b400f85810755087e14e8a6083d30c548e481e8841f0be4a43415182a24f0a0f8c37d03fa100404f41c9841e000a076c39707ad02e605c80ec807f19ac01f400b801620940f8400b843e0be437a81c90722002c04c831c8393087c17c81c924ca01cc138870c843f0be4191821f00160e4210fc2f90646087c0058d78843f0e240f8c2f90e19072e2ca83470dc9072611f8228830f270c0c3899481e303c44e1408f8b72023a0e3c4a910ae0fe427587e6837f0d648ae8874822b04545b441bd812601b20dbc22f1645061e1d689a0829b061c0ed8187029a099a0c7c2370d11011e0238bfc831b14cc381818d1692063400482b11361063600485330e0654720c3c0930b6d05de03e94648047008c306417180b601f20afc7251379050e39189be82771c644db4139a0023d4c2678ffc82630624137412d95ba0e8c5c6412b8dde1bc40ef4125a40e0694471411b896e0f6a06bc5a701ad04662bd818e813f027c5aa4115892a2d9a07dc50d0f2d03de07d85c481df061c345403f82ee00fa06dc61309d9036604993d4819f16040c440b98d4609da057c241046e0baa047c6eb0e6d022610f81f080c318540308f0d065a3b62030c32b06523b4a028c673052101368cc808e80631a642494011837e070c00891c7233a014414391ab035a093c00c86cd0062163c2c8801b269a0a540268fbf1ba23de414d9025209a03bc84483170622089405c9068809b00449a680510032006c8e381c317360a1c140808901b64ecc026820306c60c2406380cf022a0af40de8433046e077a026c011238e01441438abf062e0182018c1c300a200448e3919d049e006495b81ad00621bc43798dd1126603aa018c1c30022471c02880af233a093c00c86cd035a0a1c1408265036e4d3414a80ef009a3d347ac8f6502de072c0e48edf02be00c2026c011238e014414093b3036e4d3414a81c301b602bc8ce824f003206b414391ab009a0c5c0638cd511b203641128f931fa605bc78340d98822011c8e3826501b204b419840d98822011c1328f030256404c06c92fa809b00448e38051050206dc9a681c3015e467412780190d9a06b414391ab13da01347d487592081013600891c700a20a1c8d589ed052a0a04132804d025e22fc0af81cb1f1d01360238295238e09949d98ff1204204b40e58039009a4bec8168411057a04c40de90ef059641b2077c011238e014414381c304ca400c7bc829b209a04b40e5831702be41a2067d415058202ac30e805880c3348c6c88d03117e36aa028c05100c200448e381c3071e06b40df8f8f20063fec7ac836b01de033c15e8fdb066a2a62067d1c727660e3c0778139035a272c08c80f7024901460308011238e070c1c793b30112071c0c689cb019e093c077811b0cd20144221813901ee00ca09cd193055e505208dc011238e071c4e5818d173608340d2811781321b7a077ca1701d5033e7df817320e901860df8011238e070c1c78b9b256e06b4127806d003d00c618b8f6e8023070c03081ad1f1e04ec2f783171f6204e418d8f93044e39240678fbf01de0d443dd915d0efe07542cb81bf00323d3495b803124e60044279809d1f9a2a740a1847481df0cac0df8f4c80630d34097811b0ede1ef4871835104ea3ea40778f9b055e00c2077c22706363e4a030c1c300c102e6077812f0996045c3b8880d02e204542bd832b01724212148d0390ce63de4196906882e303bca0886cd01a60062030c0611d0e05c40d6900280c304ec0d685ef062e018411cc57b0032080e00d86de80c304ec0d681bf0bde0c5c12580af0b2e006436680b50b563d64077832b00c104ee0d681ec801f105400740d78276035c27c8371093d079e2c380a0818709040614187a8ee061c0c98ff2830b08e417540fb840605cc0c28eec80a7))) (q (q (ReplayFast.packedGroup 6 0x56c01340158e0614cc01c801d00fa4e4c06582b3147a2b5c5ae8635049202ec1cb815b01b63e0c7cf8b3f095601145ba86470ff6021c21d84cb002a3e9c06b8fa4808b0acc0c44039803a023c03e80cb056614a45b780279f0616ac7d2401d803a009c9c9807d0e06023c06582b3008a00e451e8a2d01fa056c52487810f2a23b201cd393003a009c02286750cfa19bc8e38ab7059a00e40614045811e4e4c06582b302d500e603e83970492027436693930e0614cc8e3809b02b6036c48f8f8b1d5600e43e287c70f3621cc3bb8273087e10ec0cc80b702661d4c8ca915d0ef61edc7d786d90f02075201cc04500fa0e5c0ad80db0492026c1bc869b05ea0bcc3fd843f087610f405b85190ea62054399879b007209ca013d39300fa023c06582b315ba14a45218b6316de09241cb87810e0a2d140cb801929b6434c00d88190056009c8bc84bb105208f4555401d82421c1403e8131003a13a40768d1e82d70df45ae93d702d504d69c98a492a5a2ac2076d2c70139007604e807d003a4b1c2ea401d8cfa1c0c299807d2726032c1598795002a028438f8a4916d203b440e85ad003a060a098c3950e0614cc047807d2726032c15986ef0a52290c5b18b6f120209245a284ab101204c40bb817d061e0c541c2822b030638e477080d1026a317400c810d0a321b345aa881310320d643eb91790f760de49ed81f2830701f42d58c5c82fb4e4c0478a43019601f4294817d04d23dfc0c18ee282fb023c1598b6f019601f42948e391c2e16ac67c41778dde0692098c07d0baa391c18d82691f21014e047939301960df402985e08243023c9c98a2d15ba0b34061ca61011e0acc56e8ad70e3e4f5c571401d80fa023c9c980cb056607f45ad801d103245e447f83a926da24ca060c08f056604c2026d3930dde0132057c08f27261bbc2fd80e3015e1c1416786e3007a030a047c08f0d9a061a047c07d056608a40bb80c1011e048411b954c82434e4c9eb945e811f1bbc9c981770182196c0268661053e1c1406586e504123184047866d0f5217dc11b812927ae531c10b812081830acc065870502ee031c0608998818f006c14f40c182ee032c15985952726031c060945e80ef01cc03b83a9036505de0c880730e0a0e8438180cb056615940cb9207025e066c0bb910502fa1a24217810a82ef01cc1598705032e01dc63081770376104c0d9c0eb0cbe097ca5b419b856606440478b7482ef01cc38182b301961594382819700ee05dc9b6831704061b8c2ca819b168105de381807d01960acc35b81710b2a05dc085419180e61c1403e80cb05661bbc32d86610dca16440c48209218e04fc34381910d6d048603e86f70dde069436c83850ab61cac11081be811f061c9c986ef011e0bdc903835b034a33c46ba8320811f1c141d087030e124e4c06582b30dde04842ca803d0036013c1b186db053e12d427185f5085e1594047817d03361a1c211865f238e1afa0cdc25f12521afa090cc61272619742c780c102422d04470821282431c0c06582b30ac9031e43380c7046e1b72060c7032726032c15986ef018206cc0398121033506ce433825f054232720cdc5650cf6225c890418780fa0acc114417780fa4e4c37784e30d6e471c23481c500aa0f22047c0cb290213ea03ec07d2726262a03ec9b102ee01f438283951366006c1d089a10492061c2c8808e830f481c4ca807d1366032c4da84ab18c216444dd89c3137216ec111417da20a111c8e64177856626dc0f7807d139d05ae38f8b68817b0ea43848b5503a204b203ec2b3019626d403e83a9136e132c3818533017a45ec4dd86c702d626fc27a89a9048105ae1d4921913421b949eb89bd1322012c90340bd856601f41d49219136e270c0c380bd03b104669c9942e80fb032c03e89b481874e4c159816a817b4e4c377812480fb0acc4db811902ee05f437289c303ee200c15989c30d8626dc85289ad27261bbc381853313622114a4e90c3086a26bc1fa865d00fa530c5a09121091a11e4a2f80bd018505f615989b70e7207dc37289c282ef04640bb93931316092412289a112f6263c1d090e482ef4e4c159898b137a18d408c89b71aa645ec4dd89b10b26093c4d7411993620acc4db8177023207dc39c88030d8614d48618ef5056a0fd44d7843502fa26f40e1945682fb0acc69e811882ef032c4da4119819626d44e19219272612b44d08593078e0f144d7898f132a1c0c2998e4b103245e400b88c482171bbc02c40cb821605f438f81190196161c5aa4119a06605dc08c817d0196162446f8b1f086e2d148b68b7882ef032c2c48b330233042c38f817c819705f4085870905661c14065810b27261c141ca903302ee16241598c610232066c5888a35164e2cc40d98095115e2cbc1d485df11f506ce598864d153e06cca0490af126d066e085817d20660464630939302ee066c4d68b13162a28cc58e84a909d6235c1f485df0ffa22bc85694f11539066e0be810b20661c0c08c8c61272614cc0bb86e9091e10dc0e386c3033626c451b8b432176092432086ba838f10dc32986e913662d4c51c90bb0b76092432090c4833705f463091b5038e2dda0bbc17d0216162438e921920662b3c56f8ad1159a04646308ad315b61b0c0e3410b8566042c0c4817682fb0acc0f341778566042c5ba416ba18e) (ReplayFast.packedGroup 6 0x31842064061860a0052019c16700650146028806103261a42009c5b3021a004c2c881130a02019c34480068227040c009410d8db206bc08687f922f609ba086c6d9035e1b9400a404b809602ea002c00514ed000e2a280028217431c08540b9828202e204ac3a901d6069c04a4107820e06bc0364107820e26da085c90705c103b603d8083021603b403dc07b011e057c067407b821626fc0678723011d01ce03d80730a060a4a085c9a1021a263c08589b7000a023a087c05b04ce00e2086c08f021626dc38c93d7138501fe0a686d906c2141403f8688821715fc00489ad011e26bc31e857b136606344d089b90b721acc0858395002e15d44da949d102a047c3e1828b131d042e31e91e50e0226d443088590ae6372c4e1898f0ca653bc08741078286023a056c0ad233902be58c80af0e322c92081c5910029040637982c90041003e7618f7120e641bc0079070815301ac05480ab05ca0192001c003036d03fe00182a681bf000c06f40fd800607aa079c0032315017e001805e81db000c07940838006020a073c0030201036e001848081b3000c3ae401f8006007a02ec00300b9035e001815481a3000c2c14071800601c2066c003185d032e00180d88193000c56540c3800625aa060c0030a8502fe0018cd8817b000c11d40bb80062b1a05bc003157502ce00183a6815f000c59140ab80062aba054c00314f5027e0018af08137000c5b9409180062bf2047c00313810236001856680fb000c580406f80062e12035c003166d01960018b5880a7000c5c5404d80062c3a022c00316cd0106001856c807f000c2b4403380ca55741428393089a113c1838032801f133c007403d800602a4143808d12d500e6336826500720d6c905803d05120a0c01f8129008201ec17b811d11f20f041a481e10cb2176424282068083000c1ad86cd064e1bcc2b381b11b56364464480d104f500fe903803d06b600e4905828300d6142a01cc039240d00f6903835b05ee0c8401cc05b034900de412808d2a81003e00787dd008100ae0158d0902fe31b2015c175031631a2013c003022900961cf800a803b000c569839b16b10056001820c800f077c001d219002a06bc013801d011e01f4159801527ba4e4c89f80070b22090c95b81a30196000c09685291f41000e01b801d011e01f4159801527ba4e4c89f80070b2200942c781a30196000c59c8b69092e056c7d24003806e0074013808f00fa0acc00a93dd272644fc003859104864adc012858f019600ac82480032a3100de04780070b22009456e871f15c5009600382b3011e009200ec0070566023c00e8025824e2b5a00ec027002a001c159807d030e4adc0d681a3011e4f749c9913f0dde009400e82bf006e08544a18029021a4f0c09b80b2803b0094003807d0b22163c0479393019607f41be853b000607dc5308739003a042c2538e4b159d00760138015000e0acc03e8187256e06b40d193dd09321aa417d8211003a0a4c01c80e1091500de00380150566061c0d68027011e4f749c9913f0dde0afc105836904ba02ac0108403003a139a012c07d000e16440138187256e032c012853b0dde1c1489e803d009e129c01b8ae302b6146440c9179026900de00384cb011e1c7c05e402b811e1c7c096402783520052003c015056612644aa8007002a1bbc09b4007802a0acc0d48187035e4adc33080cb0b2a06b40d1808f27ba4e4c89f84990dde011491793c301c24664013802b005200fc94580ff1b4203ac35e800700fa0acc00a80a12726023c04f84eb01960df40c3866103fa01340e48af6800f3e847b08f15204e3af48239049207a00dc1108d59019a001a026c08f272609b4275809e808b0054159807d035e068c0508045009a1694181404d802a0acc0d48187035e4adc33080a1009a13ac56881f9169501365ad8aa3075a2b4a022c015056601f40d48187035e4adc33080cb0b2a06b40d1808f27ba4e4c89f875701d60afc4a085d711e9009e070804c802b023c15980cb002a009c38185330b2606ec2c8917b0e0a0114274879516aa2ccc5b1822f1701011600a80cb00fa06d40c381bb256e009c9eb87db22f6086438286ef020605b40489393011e0acc17180b101ce062436f86db08260d8c18b815709f6011465885e1052e014c10f4045804e164c159808f0935009e38180270e0900e637780c90dbd009e00a802701ea4e5c9638186804f032c00a86ef016200e400a853300de08f4022802680df032c0894045802a032c3778103008a05b2013c027002a054c047807d2726032c17180eb079207c43c5404581960acc377803f0b2900e6377818700720acc06585650db60054058806f274613ea01cc01d030d009e0c382b300fa032c043801d0dbe481c38186ef11da013c253858f0e0614cc06582b30436171a00ec70301960acc00d88ec802b1c143818015004e030400e82b30072006c0504039815e4e4c04782b305c601f4065812f030a041c043820302161b6c18a8565096a12cc41b803328ce551a013c2b300fa006400e9393011e0acc00a81190bf602fc05786b700f90076377831700d20acc00c807c802b00e400e807d013a0054013804501361b7c38283170ed205bc3b9409b80fa0acc3778795034a1472022cf830b523e9c2c8804a804f00e400a871f003a01f40658b6915c6)) (q (ReplayFast.packedGroup 6 0x331c0178011038a00cc2ca816b008a00ac01180110072331c00f802f038a00cc2ca80d9001a1a54023c045013d00ce01986f3216206ac08b4033803e011401c88db2a36056c1e44011803e4ecc008802b008a02842a9854d0962162406d934c805f0114036402b808a01b4022805b00e604fa011c045003e01b402280d50de2011401180e3013d008e02281a502c1007e01585ef062e034c0118065003d008e069802b0bde0c5c0119465005e16548588175003100be10181028057034c0118045250e054a011c0d3005e17bc0118033062e00ac04e8039003201949b681c507920e7ca2f813e806b16ac22b80ae80470264069802f0bde0c5c12582550456027418d803900c602846638047006a1744011403580560692011c6b1150e02d40488023084206842d3803501021d048ca95791f1e1d2c922848f0145018e01785ef062e08e2017c0d3005d00ce0228062805f051c019804500d6003408883170352011401780f90176163c00d819509ce042404a40bb808a06bc08d8147220a165402281188067051c0228575220a06bc006803306364faca4c80b2813b004404cc0990aea01f204cc0d30181012e0bd810d0302064c776404581a6011404e402b805614da022c0bb008a0ab402581890f2a017429e40458e22011204ac429081210ac370408f853240ea034c53101f631e2025c069009604ac04c407b8de60262034c0bb009601963788068809702ec025805d8b160232025c0bb00ca1bc42c5804b035e0112025c9cb01622f0a01cc0d300ba00e400c835b240e080c02540678eaa032202ec05d076e00e41cf86f505ee006447c813f11c5017601c80b3021e016201cc05d243e034c01c805d243e027202ec0d300ba0164903812b0349017602e805b00b1017602c81a5240d007e04e801e80b3027401cc015003f035400f8712803b0e7c08f83c900ba00e2007c009001e01ec00e800f0b1602ec02ac5210de608c4222805900ce002c2c38589218e023c024894d00aa0f22047c009088a1bcc0a68149018a0dec3a640678036016429086f304621494222858900ce01541e4951b0215019e0cb801b00121114379803d08de10b41bd812308ba05144a680e702924a3404a40598a421bcc11885250012046404f805901fa0be40d28095079203dc22e801b269a01244a6401d8012003c03d86f30a4209e400e4063a946037a00ec5870142003c29287810b1600242c4807b00ce1484379823119fa145426a817326da018c0058037025a007404a83c9027101ee04e816e80cf16242c3858b223602ec0334071825a04a4099400f8b1602ec0d481af0b1214840d681a300e2161c24c89550142162c03d809b0226055409a9289002a52a4004858b0de602540478279001d023e2d285ce80f712644aa959f0dbe0052038c445254a00bc0a393dd093204f4882858b017611bc9d1809a80c7125c0384027888a018a004c08f00f604ec01380ed001200944c54009830a03b400482650dea26541db8124801315d40c28027001201ec3628327030603b438489b3136a26b44dc84ad1f021acc409873923ca1ffc4388395288204844c780f101d106164df871500f5060e03d857b027501ee4e1807b004e057c4e14027804e03b20bfc2b903ca56aa0bec109013501360af804c82f32fec3b9408381aa078a013c0650105000e001802682ef0e7c04e800a82eb06ac36f4005903e0012032c66d00c9019e033800480c30184002411382260012087c10f000901fe03f800480d701ac002403980720012012c025000901de03b8004806f00dc00240c7818e00120b8c1cb0009002e005800482df06f4002416d831e00120b5c171000904ae336812a82c30a7c002415f860a0012004c0090009037e06f800480ab0154002415d83ae0012006c00d0009056ea398004810719b40414001800200120abd4ff000901b6036800481b7036c0024155904a00120a9c201000905362b8800482871d84002413590b60012099d41f000904c612c8004825b0984002412984be0012093c2bb0009048640d8004823f0584002411d82ba001208dc6e5000904665a0800480b7016c00241159b4a0012084c5f10009041e16d800481ff19fc00240fd8cbe001206cc65d0009035632d8004819f196400240cd8bee0012054c2d70009027e343800481371a2400240978136165c04b830501b1026e4c780d314e1025e03280fc81230354747407d8b962fd2032c065013a001200fc107003d01ae0698096807b1e7401e40538db208fa003c44d02350016002858101a6020a002c0050b22001a002c053014201ac00380a100a603fc9eb800480d7165c1f8800700cb0efc022404d81a603b2022c9670dca013402280650e4a042453b40658b2216040358065169d01ae38986670b022cb2032c0450dca16048bd8967009a2dbc3768631022a2db41268745087623aa022c58101361644389866700d601943728045092e014a022d17b00de1c4c321807d0b16011203ec3f9044901362c581190b221c4c333864312ce1b948bd80cf009a01f4055921b036a4ada03ec06f064e1b2402280cd00d6019441580a8809b024456d804d013e01f41fc82268233164438986670c861b948bd80cf0b161c945b18b3316aa2e0429c83ba822b29dc3928a7082271964343410d82f63cc40bc8fbe80cf) (q (ReplayFast.packedGroup 6 0x94001804501a60184001800102c60be4022803900160e1c1c08005014a031c101801b00ea050c0f480fd020e074a002c00500060114069800102ce1bd4005838702e2047401f80d70a7a000c022815f01a600040b386f500160e1c0b8811d283600fc06c81b901ae0f440d2800501a600d464640038002000c07a80070221000e0078001008a00e40d181bb001a0044001801301fa03ac058880e802707ec0004003808a016c00140118006011402d8039001e00040dd81b9008a02cc08a80eb001a068c05880cb1955003600780d3000206d40dc81bb03460044003804500721bcc0b2852b129a14b40098053009e0084077800d18fa01c4075401381a6161c0438001034606ec0da81b9129a14f2008c0110dbe000a008c0010346004400080070026022c06492710d52067411a8c7d0245004e00980010a4a0232009c011016600040228039037606e4655811501d5004600080110026068c5e14013863e0bf435480070002022ca4082470a5a31f42c3850a8023032c0004007800601e41b18007016622dc001836302961b7a003c039008a003c00380a901d6055c00183630002004407f805b0026053c0a5872d03f61aa411a8089043a203a009c00306c61b7a008c00306c61b72003c045001e000c069817d000d003e00080450105001e001836300f200040228039037606e40da811501d6085c06585f32aea02dc2c48587010e154c2a680d0800b068c000400381a60162000c0d3002202340088003003a011400b811d000a004c9ee8499002a000401c858702d211140678217081a505400791cd000e07740a081ad0a42095c00c400f8072001400980ad002a162c07583c90022005c007800108d60c0a00cc19d0209004600b8013002a00140228011004e42c406781ad0d5212dc0168257282a0402008c019000a000c00f8011051a0c540114011803e00640028013015a005400080450072049c03383c9002249fc0974023803e000c00e8045002e047400980590056080c2ca401f803200140098003051e038493f805925161b7a00cc0132b3e4b5c36f8058802f010400b8013008a006405e802b000a004c0568015000200e41e480eb0989006600b8005002602b400a80010072162c1e480eb00fa131200bc013008a038493f928b0dbe01aa00ac0130006011407e8005015206b40d782c48027005c00980050002513400a858b011a272c07981ec802b001400080450072055c00f80eb007a03da009c04500da005c002800100720464009944d01d60f2407b829b002a073c0464017808a056c0024015810e004c002944d0072007c07583c9269a0714022805b007201242094013808a049a002c0010026034c002802303d9001600280030029004e0028003002600560d780c28027005400280450026057c0594015800a000407180f305f2507405340138026001400b8203002a006400280b3002e056425385870006030c1d480d32aea00e42c785c6802f00540698087002e006602280390a7a014c04d401781a6021c002801701660be400180c3052a005400091c700720c8495e8001039a167c2d581c10bd1005e00280b32946025a00ac001000a005402280d3238e000c05982f902be507404b808d0082161c0078169010e033c01680171276038c053401780020adc01981ff170e1c64037401581a64f0c3aa802901664f740fa8476802700140598013008a057a009c0d30029001606980590002004c1fe89cb238e000c8f180d3008a00e400b836106c6016c00c809b02da014c08484d5153606240028077079203da00cc26b27f64fb200bc001064a227c36e401381a600049ee801301c24a2c45b4013808a00ac00191e30032011407e801701a64f740018001007222dc009959f2516050c06e8a9b058500ae06a82ac802f034c00191e3002e00040228039002a521c378858b01aa0bf417d81510062021401d803e8007011401b8003000207b40498023811a01040078c5c803f000401c83c901d6117200cc00100720f2400b860a8007000c00c8057005d0066022807f0b661b7a001c62b0c4218a400080450072007c0018023005605dc08f80eb009a162ca5e93dd0b220224129801901720234018805100be081405f4019808a013400c402b80461884022802b01ca027a015c001005602cc1c1825b014e00be31080468057008c015801f0002010c01880d300ba0052015c0e12331008e0228037000201140b781ec803f016400080450072013400f8023041e024c4e54023808a0134310803907920aa404f401f80720dfc1e482510165000e0018011808a046c00a40038002024c025829b008a013431586210c5215d40ed822d098a11c400140018022024c000401d80460162000c02b00f60044020802b008a162c008801f02de015401c802b0b0e331c008801f005e003c0228587010e148c2c586f302de018c00080ff04d6098c034894d003a0dfc0594063808a05bc066810900ca162c01c8063129a01cc1e48097127605e42d4808f12d101ce02280cd02120574032c0450072085c0988cac80c701142c58039038600cc616817f025a085a019c03901561c64558402f8022011400f86e302dd00b601c8217005a0862015c08d0021008e022805a803f004404686f3026d0046008801f01a6067a008c0d3003e011401c80230056) (ReplayFast.packedGroup 0 0x48003008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32817 : (runProg 6 (evenMask 217) (s32817,get4 s32817 0) p32817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h90 h96 h104 h106 h111 h114 h118 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,Z7456,(R u1 Z4 1)⟩,⟨Z938,(R Z4878 u78 78),Z938,Z938⟩,⟨Z1803,(R Z5767 u106 106),Z1803,Z1803⟩,⟨Z2717,Z6674,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z176 1),(R Z3992 u78 78),Z7764,(R u1 Z176 1)⟩,⟨Z1110,Z5261,Z1110,Z1110⟩,⟨(R Z1998 u47 47),(R Z6008 u104 104),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),Z6844,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4455 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5564,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2276,Z6218,Z2276,Z2276⟩,⟨Z3183,Z7077,Z3183,Z3183⟩⟩,⟨⟨Z662,Z4708,Z662,Z662⟩,⟨Z1476,(R (R Z5643 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6450,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3472,Z7294,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,Z7518,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4902 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z5788 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6737,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z250,(R Z4040 u78 78),Z250,Z250⟩,⟨Z1146,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1146,Z1146⟩,⟨Z2054,Z6060,Z2054,Z2054⟩,⟨(R u121 Z2940 121),Z6913,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4482,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5595 u32 32) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u111 Z2322 111),Z6278,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u64 Z3275 64),Z7119,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u90 Z1533 90),(R Z5667 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2469,Z6508,Z2469,Z2469⟩,⟨Z3542,Z7334,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,Z7639,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z5848,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),Z6769,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4318 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1177,Z5490,Z1177,Z1177⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R u57 Z3010 57),Z6977,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4570 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1375,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z1375,Z1375⟩,⟨Z2355,Z6324,Z2355,Z2355⟩,⟨Z3353,Z7173,Z3353,Z3353⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u79 Z1596 79),Z5698,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6556,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,(R Z7371 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,Z7688,(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z5956,Z1949,Z1949⟩,⟨(R u117 Z2843 117),Z6809,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2226 111),Z6162,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7053,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4626 u114 114),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u90 Z1435 90),(R (R Z5627 u32 32) u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩,⟨Z3417,Z7229,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R Z4856 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R Z5739 u114 114),Z1720,Z1720⟩,⟨Z2667,Z6614,Z2667,Z2667⟩,⟨Z3675,Z7425,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3727,Z7463,(R u1 Z9 1)⟩,⟨Z954,(R Z4885 u78 78),Z954,Z954⟩,⟨Z1814,(R Z5772 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z6716,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4004 u78 78),Z7787,(R u65 Z202 65)⟩,⟨Z1119,(R Z5275 u106 106),Z1119,Z1119⟩,⟨(R u111 Z2021 111),Z6016,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R (R (R Z2911 u104 104) u118 118) u128 128),(R Z6869 u104 104),(R (R (R Z2911 u104 104) u118 118) u128 128),(R (R (R Z2911 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z453,(R (R Z4461 u32 32) u96 96),Z453,Z453⟩,⟨(R u90 Z1315 90),Z5571,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2289 u106 106),Z6236,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3211,Z7095,Z3211,Z3211⟩⟩,⟨⟨Z666,Z4732,Z666,Z666⟩,⟨Z1487,(R (R Z5647 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6466,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,Z7578,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5072,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5800,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6742 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4138 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1157,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1157,Z1157⟩,⟨(R u57 Z2086 57),Z6070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z6923,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z4502,Z546,Z546⟩,⟨Z1346,(R (R Z5599 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2330,Z6298,Z2330,Z2330⟩,⟨(R u64 Z3285 64),(R Z7131 u104 104),(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4822 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1553,(R Z5671 u106 106),Z1553,Z1553⟩,⟨(R u64 Z2473 64),Z6518,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3548,Z7339,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R Z7654 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5858 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),Z6775,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4340,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1181,Z5500,Z1181,Z1181⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,⟨(R u57 Z3014 57),Z7005,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4579 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1391 u123 123),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2359,Z6332,Z2359,Z2359⟩,⟨Z3373,(R Z7182 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z771,(R Z4840 u78 78),Z771,Z771⟩,⟨(R Z1601 u96 96),Z5704,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2585,(R Z6580 u104 104),Z2585,Z2585⟩,⟨Z3596,(R Z7384 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,Z7701,(R u68 Z163 68)⟩,⟨Z1088,(R (R Z5236 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1959,Z5968,Z1959,Z1959⟩,⟨(R u117 Z2847 117),Z6821,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R (R Z4440 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1233 u96 96),Z5531,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7057,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨Z1448,(R (R Z5631 u32 32) u96 96),Z1448,Z1448⟩,⟨(R Z2398 u78 78),Z6410,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3424,Z7238,Z3424,Z3424⟩⟩,⟨⟨Z859,(R (R Z4861 u78 78) u106 106),Z859,Z859⟩,⟨Z1735,Z5751,Z1735,Z1735⟩,⟨Z2671,(R Z6632 u104 104),Z2671,Z2671⟩,⟨Z3684,Z7430,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7474 u104 104),(R u1 Z15 1)⟩,⟨Z964,(R (R Z4891 u78 78) u114 114),Z964,Z964⟩,⟨Z1818,(R (R Z5776 u106 106) u114 114),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z6725 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4016 u78 78),Z7810,(R u65 Z212 65)⟩,⟨(R Z1127 u118 118),Z5293,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2033,Z6036,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z6886,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4465 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u90 Z1320 90),(R (R Z5587 u32 32) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2293,Z6250,Z2293,Z2293⟩,⟨(R u111 Z3257 111),Z7107,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z670,(R Z4780 u78 78),Z670,Z670⟩,⟨Z1498,(R (R Z5651 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6480,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3500,Z7315,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3791,Z7593,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z5114,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6753,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z281,(R (R Z4202 u32 32) u96 96),Z281,Z281⟩,⟨Z1163,(R (R Z5442 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2121 121),(R Z6078 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2949 57),Z6934,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4522,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1353,(R (R Z5603 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2346,Z6308,Z2346,Z2346⟩,⟨Z3319,Z7141,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1571,Z5683,Z1571,Z1571⟩,⟨(R u111 Z2484 111),Z6538,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3577,Z7349,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,Z7663,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z5169,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R Z5862 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z6783,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4368,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1206 u32 32),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2210 u47 47),Z6138,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3070 64),Z7038,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4596,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5619 u32 32) u96 96) u114 114),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2363,Z6350,Z2363,Z2363⟩,⟨Z3384,Z7191,Z3384,Z3384⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4844 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u65 Z1692 65),(R Z5709 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6588,Z2635,Z2635⟩,⟨Z3633,Z7400,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R Z7735 u104 104),(R u68 Z167 68)⟩,⟨Z1100,(R (R Z5240 u32 32) u96 96),Z1100,Z1100⟩,⟨(R (R Z1974 u104 104) u118 118),Z5978,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2869,Z6827,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4444 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1251 57),Z5540,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2246,Z6196,Z2246,Z2246⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7063,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z654,Z4665,Z654,Z654⟩,⟨Z1458,(R (R Z5635 u32 32) u96 96),Z1458,Z1458⟩,⟨(R u111 Z2429 111),Z6418,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3430,Z7248,Z3430,Z3430⟩⟩,⟨⟨Z887,(R (R Z4865 u78 78) u106 106),Z887,Z887⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5755 u106 106) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2697,Z6640,Z2697,Z2697⟩,⟨Z3692,Z7440,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7492,(R u65 Z20 65)⟩,⟨Z969,(R Z4896 u78 78),Z969,Z969⟩,⟨(R u4 Z1828 4),(R Z5782 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6733,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,(R (R Z4028 u78 78) u114 114),Z225,Z225⟩,⟨Z1135,(R (R Z5418 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2040,Z6046,Z2040,Z2040⟩,⟨(R u57 Z2927 57),(R Z6895 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,Z4470,Z517,Z517⟩,⟨(R u90 Z1328 90),(R (R Z5591 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2318 u47 47),Z6262,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u64 Z3267 64),(R Z7112 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z677,(R Z4802 u78 78),Z677,Z677⟩,⟨Z1509,(R Z5663 u106 106),Z1509,Z1509⟩,⟨Z2465,Z6498,Z2465,Z2465⟩,⟨Z3527,(R Z7326 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3805,Z7601,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5839 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z6764,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4222,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1167,(R Z5471 u106 106),Z1167,Z1167⟩,⟨(R u121 Z2128 121),Z6086,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3000 57),Z6964,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4561 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,(R (R Z5607 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2351,Z6316,Z2351,Z2351⟩,⟨Z3337,(R Z7158 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1592,Z5689,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6548 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3583,Z7358,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R Z7674 u104 104),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z5215,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z5869,Z1942,Z1942⟩,⟨(R u117 Z2833 117),Z6788,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4422 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1215,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1215,Z1215⟩,⟨(R u111 Z2216 111),(R Z6148 u104 104),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3098,Z7044,Z3098,Z3098⟩⟩,⟨⟨Z607,Z4609,Z607,Z607⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5623 u32 32) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2367,Z6370,Z2367,Z2367⟩,⟨Z3390,Z7198,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z791 79),(R Z4848 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1703 65),Z5731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u123 123),(R Z6606 u104 104),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3642,Z7418,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3892,Z7750,(R u68 Z171 68)⟩,⟨Z1104,(R (R Z5244 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1978,Z5998,Z1978,Z1978⟩,⟨(R u64 Z2877 64),Z6839,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5550 u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2264,Z6208,Z2264,Z2264⟩,⟨(R u64 Z3169 64),Z7071,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z658,(R Z4692 u114 114),Z658,Z658⟩,⟨Z1472,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1472,Z1472⟩,⟨(R u111 Z2433 111),(R Z6428 u104 104),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3458,Z7261,Z3458,Z3458⟩⟩,⟨⟨Z922,(R Z4872 u78 78),Z922,Z922⟩,⟨Z1782,(R Z5760 u106 106),Z1782,Z1782⟩,⟨(R Z2713 u114 114),(R Z6658 u104 104),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3712,Z7448,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7457,(R u1 Z5 1)⟩,⟨Z940,(R Z4881 u78 78),Z940,Z940⟩,⟨Z1805,(R (R Z5768 u106 106) u114 114),Z1805,Z1805⟩,⟨(R Z2718 u114 114),Z6682,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7772,(R u1 Z180 1)⟩,⟨Z1113,Z5266,Z1113,Z1113⟩,⟨(R Z2003 u47 47),Z6010,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2907 u118 118) u128 128),(R Z6850 u104 104),(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4456 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5565,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2278,Z6220,Z2278,Z2278⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z7078,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z663,Z4724,Z663,Z663⟩,⟨Z1478,(R (R Z5644 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u111 Z2438 111),Z6458,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3473,Z7295,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7527,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4903 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z5794,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6738,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z251,(R Z4044 u78 78),Z251,Z251⟩,⟨Z1151,(R (R Z5434 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2055,Z6062,Z2055,Z2055⟩,⟨(R u121 Z2941 121),Z6917,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4494,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5596 u32 32) u96 96),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u111 Z2323 111),Z6280,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u64 Z3276 64),(R Z7122 u104 104),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4814 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1535,(R Z5668 u106 106),Z1535,Z1535⟩,⟨(R u64 Z2470 64),(R Z6510 u104 104),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3545,Z7336,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,Z7643,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5852,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z6770,Z2806,Z2806⟩⟩,⟨⟨Z330,(R (R Z4320 u32 32) u96 96),Z330,Z330⟩,⟨Z1178,Z5492,Z1178,Z1178⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨(R u57 Z3011 57),Z6992,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4574 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1378,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1378,Z1378⟩,⟨Z2356,(R Z6326 u104 104),Z2356,Z2356⟩,⟨Z3355,Z7176,Z3355,Z3355⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1597,Z5699,Z1597,Z1597⟩,⟨Z2576,Z6562,Z2576,Z2576⟩,⟨Z3593,Z7372,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,Z7693,(R u68 Z160 68)⟩,⟨Z1070,Z5224,Z1070,Z1070⟩,⟨Z1950,Z5958,Z1950,Z1950⟩,⟨(R u117 Z2844 117),Z6818,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4434 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1230 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2228 111),Z6170,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7054,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z639 79),Z4630,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u90 Z1436 90),(R (R Z5628 u32 32) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2388,Z6394,Z2388,Z2388⟩,⟨Z3418,(R Z7232 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R Z4858 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,⟨Z2668,Z6616,Z2668,Z2668⟩,⟨Z3677,Z7427,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7464,(R u1 Z12 1)⟩,⟨Z956,(R Z4887 u78 78),Z956,Z956⟩,⟨Z1815,(R Z5773 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6718,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4008 u78 78),Z7792,(R u65 Z206 65)⟩,⟨(R Z1124 u118 118),Z5284,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u111 Z2023 111),Z6022,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2916 57),(R Z6870 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4462 u32 32) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1316 90),(R Z5574 u114 114),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2290 u106 106),Z6238,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3216 64),Z7096,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z667,(R (R (R Z4755 u32 32) u78 78) u96 96),Z667,Z667⟩,⟨Z1495,(R (R Z5648 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6470 u104 104),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3493,(R Z7301 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R Z7582 u104 104),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z5089 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R Z5805 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6743,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4140 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1158,(R (R Z5439 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u57 Z2089 57),Z6072,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6926 u104 104),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z548 4),Z4510,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,(R (R Z5600 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2334 111),Z6300,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7133,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4823 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1564,Z5680,Z1564,Z1564⟩,⟨(R u64 Z2474 64),Z6520,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3550,Z7341,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,Z7655,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1033 53),Z5147,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),(R Z5859 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),Z6780,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4344,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,Z5501,Z1182,Z1182⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7022 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4584 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1393 u123 123),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2360,Z6334,Z2360,Z2360⟩,⟨Z3375,Z7183,Z3375,Z3375⟩⟩,⟨⟨Z773,(R Z4841 u78 78),Z773,Z773⟩,⟨Z1659,Z5705,Z1659,Z1659⟩,⟨Z2613,Z6581,Z2613,Z2613⟩,⟨Z3611,(R Z7386 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R Z7718 u104 104),(R u68 Z164 68)⟩,⟨Z1093,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1093,Z1093⟩,⟨Z1968,Z5970,Z1968,Z1968⟩,⟨(R u117 Z2848 117),(R Z6823 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4441 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),(R Z5532 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2243,Z6186,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7058,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z645,Z4646,Z645,Z645⟩,⟨Z1450,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1450,Z1450⟩,⟨(R (R Z2399 u78 78) u106 106),Z6412,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3425,(R Z7242 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z864,(R (R (R Z4862 u78 78) u106 106) u114 114),Z864,Z864⟩,⟨(R Z1760 u106 106),Z5752,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,Z6634,Z2673,Z2673⟩,⟨Z3689,Z7432,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7475 u104 104),(R u1 Z16 1)⟩,⟨Z966,(R (R Z4893 u78 78) u114 114),Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z5779 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6726,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4020 u78 78),(R Z7821 u104 104),(R u65 Z213 65)⟩,⟨(R Z1128 u118 118),Z5294,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2034,Z6038,Z2034,Z2034⟩,⟨(R u57 Z2921 57),Z6888,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,(R (R Z4466 u32 32) u96 96),Z493,Z493⟩,⟨(R u90 Z1322 90),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2294 u106 106),Z6254,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7108,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z671,(R Z4799 u78 78),Z671,Z671⟩,⟨Z1499,(R (R Z5652 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6486,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3501,Z7316,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7597,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1865 u104 104),Z5821,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2756 53),Z6755,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4204 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1164,Z5446,Z1164,Z1164⟩,⟨(R u121 Z2123 121),(R Z6080 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z6940 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4548,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1355,(R (R Z5604 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2348,Z6310,Z2348,Z2348⟩,⟨Z3321,(R Z7146 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5684,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 Z2487 111),Z6542,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3578,Z7353,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,Z7665,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z5174,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,Z5864,Z1935,Z1935⟩,⟨(R u53 Z2820 53),Z6784,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4370 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2212 u47 47),Z6142,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 Z3071 64),Z7040,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R Z5620 u32 32) u96 96),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2364,Z6354,Z2364,Z2364⟩,⟨Z3385,Z7193,Z3385,Z3385⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4845 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R Z5713 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6594,Z2639,Z2639⟩,⟨Z3635,Z7407,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,Z7736,(R u68 Z168 68)⟩,⟨Z1101,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1101,Z1101⟩,⟨(R Z1975 u118 118),Z5986,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2871,Z6830,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),Z5541,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,Z6200,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7064,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z655,(R Z4676 u114 114),Z655,Z655⟩,⟨Z1469,(R (R Z5636 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u111 Z2430 111),Z6422,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3446,Z7253,Z3446,Z3446⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4866 u78 78) u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5756 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2701,Z6646,Z2701,Z2701⟩,⟨Z3696,Z7444,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7506 u104 104),(R u65 Z21 65)⟩,⟨Z970,(R Z4898 u78 78),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z5783 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6734,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,(R Z4032 u78 78),Z228,Z228⟩,⟨Z1137,Z5424,Z1137,Z1137⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨(R u57 Z2928 57),Z6896,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4474 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u90 Z1331 90),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2319 u47 47),Z6266,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u64 Z3269 64),Z7113,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z678,(R Z4804 u78 78),Z678,Z678⟩,⟨Z1510,(R Z5664 u106 106),Z1510,Z1510⟩,⟨(R u64 Z2466 64),Z6500,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3531,Z7328,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R Z7618 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z5841 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z6766,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4238,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1172,(R Z5472 u106 106),Z1172,Z1172⟩,⟨(R Z2131 u106 106),Z6088,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3001 57),Z6966,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4562 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1368,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1368,Z1368⟩,⟨Z2352,Z6318,Z2352,Z2352⟩,⟨Z3341,(R Z7159 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u79 Z1593 79),Z5691,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6550,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,(R Z7364 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R Z7676 u104 104),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z5218,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z5871,Z1945,Z1945⟩,⟨(R u117 Z2834 117),Z6789,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4426 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1218,(R (R Z5516 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u111 Z2220 111),Z6150,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7047 u104 104),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z609,Z4613,Z609,Z609⟩,⟨(R u90 Z1424 90),(R (R Z5624 u32 32) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2368,Z6374,Z2368,Z2368⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4853 u78 78) u114 114),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1706,Z5734,Z1706,Z1706⟩,⟨(R Z2661 u123 123),(R Z6608 u104 104),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3647,Z7419,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3970,(R Z7754 u104 104),(R u68 Z172 68)⟩,⟨Z1105,(R (R Z5245 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1983,Z6002,Z1983,Z1983⟩,⟨Z2878,Z6840,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4450 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5552,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2267,(R Z6210 u104 104),Z2267,Z2267⟩,⟨(R u64 Z3171 64),Z7072,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z659,Z4694,Z659,Z659⟩,⟨Z1473,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1473,Z1473⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6430,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3469,(R Z7278 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z924,(R Z4873 u78 78),Z924,Z924⟩,⟨Z1787,(R Z5761 u106 106),Z1787,Z1787⟩,⟨(R Z2714 u114 114),(R Z6660 u104 104),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3713,Z7449,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7461,(R u1 Z6 1)⟩,⟨Z941,(R (R Z4883 u78 78) u114 114),Z941,Z941⟩,⟨Z1808,(R Z5769 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z6694,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7778,(R u1 Z186 1)⟩,⟨Z1114,Z5267,Z1114,Z1114⟩,⟨(R u111 Z2014 111),Z6012,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z2908 u104 104) u118 118),Z6851,(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨Z436,(R (R Z4457 u32 32) u96 96),Z436,Z436⟩,⟨(R u121 Z1279 121),Z5568,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6226,Z2285,Z2285⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z7087,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z664,Z4726,Z664,Z664⟩,⟨Z1479,(R (R Z5645 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2439 111),Z6460,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3475,Z7296,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,Z7535,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5058,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z5797,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6739,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z264,(R Z4048 u78 78),Z264,Z264⟩,⟨Z1155,(R (R Z5435 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2056,Z6064,Z2056,Z2056⟩,⟨(R u121 Z2942 121),Z6919,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4498,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5597 u32 32) u96 96),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u111 Z2325 111),Z6286,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u64 Z3278 64),Z7128,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4815 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u90 Z1544 90),(R Z5669 u106 106),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u64 Z2471 64),(R Z6512 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3546,(R Z7337 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,Z7648,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5124 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R Z5855 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),(R Z6773 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,Z4328,Z334,Z334⟩,⟨Z1179,Z5493,Z1179,Z1179⟩,⟨Z2157,Z6112,Z2157,Z2157⟩,⟨(R u57 Z3012 57),Z6997,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4576 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1389 u123 123),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2357,(R Z6328 u104 104),Z2357,Z2357⟩,⟨Z3357,Z7177,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z752 79),(R Z4838 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1598 79),Z5702,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2581,Z6570,Z2581,Z2581⟩,⟨Z3594,(R Z7377 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R Z7699 u104 104),(R u68 Z161 68)⟩,⟨Z1076,Z5228,Z1076,Z1076⟩,⟨Z1955,Z5962,Z1955,Z1955⟩,⟨(R u117 Z2845 117),Z6819,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4436 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1231,Z5521,Z1231,Z1231⟩,⟨(R u111 Z2233 111),Z6174,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3105,Z7055,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z640 79),Z4634,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1445 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6402,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3420,Z7234,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4859 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5746,Z1729,Z1729⟩,⟨Z2669,Z6622,Z2669,Z2669⟩,⟨Z3682,(R Z7428 u104 104),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z7468 u104 104),(R u1 Z13 1)⟩,⟨Z958,(R Z4888 u78 78),Z958,Z958⟩,⟨Z1816,(R (R Z5774 u106 106) u114 114),Z1816,Z1816⟩,⟨(R u53 Z2726 53),Z6719,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4012 u78 78) u106 106),Z7799,(R u65 Z207 65)⟩,⟨(R Z1125 u118 118),Z5290,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2026 u104 104),Z6030,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2917 57),(R Z6872 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z462,(R (R Z4463 u32 32) u96 96),Z462,Z462⟩,⟨(R u90 Z1317 90),(R Z5576 u114 114),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2291 u106 106),Z6242,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3220 64),Z7098,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z668,(R Z4764 u78 78),Z668,Z668⟩,⟨Z1496,(R (R Z5649 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u111 Z2444 111),Z6474,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3495,Z7302,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z7584,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z5102 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z5808,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6744,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R Z279 u78 78),Z4154,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1160,(R (R Z5440 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4514 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,(R (R Z5601 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2336 111),Z6302,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z7139 u104 104),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1566,(R Z5681 u114 114),Z1566,Z1566⟩,⟨(R Z2476 u47 47),Z6526,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3574,Z7344,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,Z7656,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5154 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z5860 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4352,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1186,(R (R Z5509 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2193,Z6130,Z2193,Z2193⟩,⟨Z3052,(R Z7023 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),(R Z4586 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z5617 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2361,Z6336,Z2361,Z2361⟩,⟨Z3380,Z7184,Z3380,Z3380⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4842 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6582,Z2623,Z2623⟩,⟨Z3613,Z7388,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R Z7719 u104 104),(R u68 Z165 68)⟩,⟨Z1095,(R (R Z5238 u32 32) u96 96),Z1095,Z1095⟩,⟨(R (R Z1971 u104 104) u118 118),Z5972,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2859,Z6824,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4442 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5536 u114 114),Z1235,Z1235⟩,⟨Z2244,Z6190,Z2244,Z2244⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7059,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4652 u114 114),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1452,(R (R Z5633 u32 32) u96 96),Z1452,Z1452⟩,⟨(R (R Z2400 u78 78) u106 106),Z6414,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3427,Z7243,Z3427,Z3427⟩⟩,⟨⟨Z877,(R (R Z4863 u78 78) u106 106),Z877,Z877⟩,⟨(R Z1761 u114 114),(R Z5753 u106 106),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2677,Z6636,Z2677,Z2677⟩,⟨Z3690,(R Z7438 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7477 u104 104),(R u1 Z17 1)⟩,⟨Z967,(R Z4894 u78 78),Z967,Z967⟩,⟨(R u4 Z1825 4),(R Z5780 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6727,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4023 u78 78),(R Z7833 u104 104),(R u65 Z218 65)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z2036,Z6042,Z2036,Z2036⟩,⟨(R u57 Z2922 57),Z6889,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4467 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u90 Z1325 90),(R (R Z5589 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨(R u64 Z3265 64),Z7109,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z672,(R (R (R Z4800 u32 32) u78 78) u96 96),Z672,Z672⟩,⟨Z1500,Z5659,Z1500,Z1500⟩,⟨(R u111 Z2448 111),Z6494,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R Z7599 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R Z6758 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4206,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1165,Z5463,Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6082,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z6941,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4552,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z5605 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2349,Z6312,Z2349,Z2349⟩,⟨Z3323,Z7150,Z3323,Z3323⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1590,Z5685,Z1590,Z1590⟩,⟨Z2493,Z6544,Z2493,Z2493⟩,⟨Z3581,(R Z7356 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R Z7667 u104 104),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z5209 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z6785,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4372 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),(R (R Z5513 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2213,Z6144,Z2213,Z2213⟩,⟨Z3072,Z7041,Z3072,Z3072⟩⟩,⟨⟨Z605,Z4606,Z605,Z605⟩,⟨(R Z1418 u26 26),(R (R Z5621 u32 32) u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2365,Z6358,Z2365,Z2365⟩,⟨Z3386,(R Z7196 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4846 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1698 65),(R Z5715 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6602,Z2646,Z2646⟩,⟨Z3637,Z7411,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3889,Z7737,(R u68 Z169 68)⟩,⟨Z1102,(R (R Z5242 u32 32) u96 96),Z1102,Z1102⟩,⟨(R (R Z1976 u104 104) u118 118),Z5990,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u64 Z2874 64),(R Z6833 u104 104),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),(R Z5544 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z6202,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7069,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z656,(R Z4679 u114 114),Z656,Z656⟩,⟨Z1470,(R (R Z5637 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6424,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3451,(R Z7259 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4867 u78 78) u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1765,(R Z5758 u106 106),Z1765,Z1765⟩,⟨Z2709,(R Z6654 u104 104),Z2709,Z2709⟩,⟨Z3707,Z7445,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7508,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4899 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5786 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6735,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z248,(R Z4034 u78 78),Z248,Z248⟩,⟨Z1140,(R (R Z5431 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2046,Z6052,Z2046,Z2046⟩,⟨(R u57 Z2929 57),Z6897,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4476 u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5593 u32 32) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2320,(R Z6270 u104 104),Z2320,Z2320⟩,⟨(R u64 Z3270 64),Z7114,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4807 u78 78) u114 114),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1520,(R Z5665 u106 106),Z1520,Z1520⟩,⟨Z2467,Z6502,Z2467,Z2467⟩,⟨Z3536,Z7332,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3808,Z7634,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z5843,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z6767,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4242,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1174,Z5474,Z1174,Z1174⟩,⟨Z2147,Z6094,Z2147,Z2147⟩,⟨(R u57 Z3002 57),Z6973,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4563 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1372,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1372,Z1372⟩,⟨Z2353,Z6320,Z2353,Z2353⟩,⟨Z3351,(R Z7161 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1594,(R Z5695 u114 114),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6552,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,Z7365,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,Z7680,(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z5220,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1946,Z5927,Z1946,Z1946⟩,⟨(R u117 Z2835 117),Z6794,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4428 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1221,(R (R Z5517 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u111 Z2222 111),Z6154,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7048,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z621 u15 15),Z4616,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1429,(R (R Z5625 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2376,(R Z6378 u104 104),Z2376,Z2376⟩,⟨Z3413,(R Z7221 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4854 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨(R Z2665 u123 123),Z6610,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3651,Z7423,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3982 u78 78),(R Z7755 u104 104),(R u68 Z173 68)⟩,⟨Z1107,(R (R Z5246 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1984,Z6004,Z1984,Z1984⟩,⟨(R u64 Z2879 64),(R Z6842 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4452 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5557,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2268,(R Z6212 u104 104),Z2268,Z2268⟩,⟨(R u64 Z3173 64),Z7073,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z660,Z4696,Z660,Z660⟩,⟨Z1474,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1474,Z1474⟩,⟨(R u111 Z2435 111),Z6434,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3470,(R Z7281 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z926,(R Z4875 u78 78),Z926,Z926⟩,⟨Z1789,(R Z5763 u106 106),Z1789,Z1789⟩,⟨(R Z2715 u114 114),(R Z6666 u104 104),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3718,Z7454,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R Z7462 u104 104),(R u1 Z8 1)⟩,⟨Z952,(R Z4884 u78 78),Z952,Z952⟩,⟨Z1813,(R Z5770 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2723 53),Z6713,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4002 u78 78),(R Z7782 u104 104),(R u1 Z187 1)⟩,⟨Z1116,(R Z5270 u106 106),Z1116,Z1116⟩,⟨(R u111 Z2018 111),Z6014,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R (R (R Z2909 u104 104) u118 118) u128 128),Z6852,(R (R (R Z2909 u104 104) u118 118) u128 128),(R (R (R Z2909 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4458 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1280 121),Z5570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2287,Z6234,Z2287,Z2287⟩,⟨(R (R Z3208 u118 118) u128 128),Z7091,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z665,Z4728,Z665,Z665⟩,⟨Z1481,(R (R Z5646 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6462,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3488,Z7297,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7569,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R (R Z5060 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z5798,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6740,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,(R (R Z4137 u32 32) u96 96),Z270,Z270⟩,⟨Z1156,(R (R Z5436 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z6920,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z543,Z4500,Z543,Z543⟩,⟨Z1341,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1341,Z1341⟩,⟨Z2328,Z6294,Z2328,Z2328⟩,⟨(R u64 Z3281 64),Z7129,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4817 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5670 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2472,Z6514,Z2472,Z2472⟩,⟨Z3547,Z7338,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,Z7653,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5125 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),(R Z5856 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z6774,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4336,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,(R Z5496 u114 114),Z1180,Z1180⟩,⟨Z2159,Z6114,Z2159,Z2159⟩,⟨(R u57 Z3013 57),Z7004,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4578 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1390 u123 123),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2358,Z6330,Z2358,Z2358⟩,⟨Z3359,Z7179,Z3359,Z3359⟩⟩,⟨⟨Z758,(R (R Z4839 u78 78) u106 106),Z758,Z758⟩,⟨(R u79 Z1599 79),Z5703,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2582,(R Z6578 u104 104),Z2582,Z2582⟩,⟨Z3595,(R Z7383 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,Z7700,(R u68 Z162 68)⟩,⟨Z1082,(R (R Z5235 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1957,Z5966,Z1957,Z1957⟩,⟨(R u117 Z2846 117),Z6820,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4438 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1232 u96 96),Z5529,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2239 u123 123),Z6176,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7056,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4638,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1447,(R (R Z5630 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2397 u78 78) u106 106),Z6406,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3422,Z7236,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4860 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,Z5749,Z1734,Z1734⟩,⟨Z2670,(R Z6630 u104 104),Z2670,Z2670⟩,⟨Z3683,Z7429,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7469,(R u1 Z14 1)⟩,⟨Z961,(R (R Z4890 u78 78) u114 114),Z961,Z961⟩,⟨Z1817,(R (R Z5775 u106 106) u114 114),Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z6722,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4014 u78 78),(R Z7806 u104 104),(R u65 Z208 65)⟩,⟨(R Z1126 u118 118),Z5291,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2032,Z6034,Z2032,Z2032⟩,⟨(R u57 Z2918 57),Z6874,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4464 u32 32) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1319 90),Z5582,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2292 u106 106),Z6246,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3237 u47 47),(R Z7101 u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z669,(R (R (R Z4771 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1497,(R (R Z5650 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6478,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3498,Z7303,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7588,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z5112,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z5809,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z6749,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4178,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,(R (R Z5441 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u57 Z2102 57),Z6076,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),Z6933,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4520,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1352,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1352,Z1352⟩,⟨Z2339,Z6306,Z2339,Z2339⟩,⟨Z3317,Z7140,Z3317,Z3317⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1568,Z5682,Z1568,Z1568⟩,⟨(R u111 Z2481 111),Z6534,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3575,(R Z7347 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R Z7661 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5156 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),(R Z5861 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),Z6782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4364,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1203 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z6134,Z2198,Z2198⟩,⟨(R u64 Z3069 64),Z7027,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4590,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1404,(R (R Z5618 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2362,Z6342,Z2362,Z2362⟩,⟨Z3382,Z7190,Z3382,Z3382⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4843 u78 78) u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5708 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6586,Z2634,Z2634⟩,⟨Z3620,Z7399,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,Z7734,(R u68 Z166 68)⟩,⟨Z1097,(R (R Z5239 u32 32) u96 96),Z1097,Z1097⟩,⟨(R (R Z1973 u104 104) u118 118),Z5974,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u64 Z2868 64),Z6825,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4443 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5539,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6194,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7062 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z653,Z4656,Z653,Z653⟩,⟨Z1455,(R (R Z5634 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u111 Z2428 111),Z6416,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3428,Z7244,Z3428,Z3428⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4864 u78 78) u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5754 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2691,Z6638,Z2691,Z2691⟩,⟨Z3691,Z7439,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7479,(R u1 Z18 1)⟩,⟨Z968,(R Z4895 u78 78),Z968,Z968⟩,⟨(R u4 Z1827 4),(R Z5781 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6732,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4024 u78 78),(R Z7838 u104 104),(R u65 Z219 65)⟩,⟨Z1134,Z5309,Z1134,Z1134⟩,⟨Z2038,Z6044,Z2038,Z2038⟩,⟨(R u57 Z2926 57),Z6892,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4468 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u90 Z1326 90),(R (R Z5590 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2316 u47 47),Z6258,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u64 Z3266 64),Z7111,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z676,(R Z4801 u78 78),Z676,Z676⟩,⟨Z1508,Z5662,Z1508,Z1508⟩,⟨Z2454,Z6496,Z2454,Z2454⟩,⟨Z3505,Z7323,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,Z7600,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5838 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6759,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,(R Z4214 u106 106),Z304,Z304⟩,⟨Z1166,(R Z5466 u106 106),Z1166,Z1166⟩,⟨(R u121 Z2126 121),Z6084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),Z6942,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4554 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1363,(R (R Z5606 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2350,Z6314,Z2350,Z2350⟩,⟨Z3331,(R Z7152 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1591 79),Z5686,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6546 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3582,Z7357,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R Z7673 u104 104),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z5210,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z5867,Z1939,Z1939⟩,⟨(R u53 Z2822 53),(R Z6787 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4416,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1212,(R (R Z5514 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2215 u47 47),(R Z6146 u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3076,Z7042,Z3076,Z3076⟩⟩,⟨⟨Z606,Z4608,Z606,Z606⟩,⟨(R Z1419 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2366,Z6362,Z2366,Z2366⟩,⟨Z3388,Z7197,Z3388,Z3388⟩⟩,⟨⟨(R Z784 u32 32),(R Z4847 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1700 65),(R Z5716 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6604,Z2649,Z2649⟩,⟨Z3641,(R Z7417 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3891,Z7744,(R u68 Z170 68)⟩,⟨Z1103,(R (R Z5243 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨(R u64 Z2876 64),Z6835,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5547 u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2254,Z6206,Z2254,Z2254⟩,⟨Z3158,Z7070,Z3158,Z3158⟩⟩,⟨⟨Z657,(R Z4680 u114 114),Z657,Z657⟩,⟨Z1471,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1471,Z1471⟩,⟨(R u111 Z2432 111),(R Z6426 u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3456,Z7260,Z3456,Z3456⟩⟩,⟨⟨Z917,(R Z4869 u78 78),Z917,Z917⟩,⟨Z1776,(R Z5759 u106 106),Z1776,Z1776⟩,⟨Z2710,(R Z6656 u104 104),Z2710,Z2710⟩,⟨Z3710,(R Z7447 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7510,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4901 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z5787 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6736,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z249,(R Z4038 u78 78),Z249,Z249⟩,⟨Z1141,(R (R Z5432 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2052,Z6054,Z2052,Z2052⟩,⟨(R u121 Z2939 121),Z6910,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4478,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5594 u32 32) u96 96),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2321 u47 47),Z6274,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u64 Z3272 64),Z7116,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4810 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u90 Z1531 90),(R (R Z5666 u106 106) u114 114),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u64 Z2468 64),Z6506,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3540,Z7333,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3809,(R Z7637 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z5845,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2762 53),Z6768,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z323,Z4250,Z323,Z323⟩,⟨Z1176,Z5476,Z1176,Z1176⟩,⟨Z2149,Z6102,Z2149,Z2149⟩,⟨(R u57 Z3003 57),(R Z6976 u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4564 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1373,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1373,Z1373⟩,⟨Z2354,Z6322,Z2354,Z2354⟩,⟨Z3352,Z7163,Z3352,Z3352⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u79 Z1595 79),(R Z5696 u114 114),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6554,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,Z7366,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,Z7683,(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5221,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,Z5954,Z1948,Z1948⟩,⟨(R u117 Z2836 117),Z6806,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1224,(R (R Z5518 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2224,Z6156,Z2224,Z2224⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7049,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z637 79),Z4620,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1430,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1430,Z1430⟩,⟨Z2377,Z6382,Z2377,Z2377⟩,⟨Z3415,Z7223,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),(R Z4855 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z5737,Z1718,Z1718⟩,⟨Z2666,Z6612,Z2666,Z2666⟩,⟨Z3671,Z7424,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3984 u78 78),Z7759,(R u68 Z174 68)⟩,⟨Z1108,Z5257,Z1108,Z1108⟩,⟨Z1987,(R Z6006 u104 104),Z1987,Z1987⟩,⟨Z2892,Z6843,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4454 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5558,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,Z6214,Z2274,Z2274⟩,⟨(R u64 Z3174 64),(R Z7076 u104 104),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z661,Z4704,Z661,Z661⟩,⟨Z1475,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1475,Z1475⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6442,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3471,Z7293,Z3471,Z3471⟩⟩,⟨⟨Z935,(R Z4876 u78 78),Z935,Z935⟩,⟨Z1797,(R Z5766 u106 106),Z1797,Z1797⟩,⟨(R Z2716 u114 114),(R Z6668 u104 104),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3719,(R Z7455 u104 104),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32817 ok32817)
