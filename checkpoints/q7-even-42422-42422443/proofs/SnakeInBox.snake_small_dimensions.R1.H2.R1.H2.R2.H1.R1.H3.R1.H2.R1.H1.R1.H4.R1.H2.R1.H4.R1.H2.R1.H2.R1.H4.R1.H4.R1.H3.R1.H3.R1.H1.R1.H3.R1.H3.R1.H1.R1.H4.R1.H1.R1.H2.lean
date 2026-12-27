import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39317 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506477) (lf 8191291202118238208026) (lf 90117)) (node (lf 3825541159) (lf 1144050653250650119) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 927843785336537146) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 140752723410980) (lf 1859779) (lf 1859779))) (node (node (lf 13758734475) (lf 3293529) (lf 8191327243009885143088) (lf 13758734475)) (node (lf 34637770711055) (lf 963857189192777758) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 1117019159478976576) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 1022435875822960708) (lf 1941675) (lf 1941675))) (node (node (lf 10671546515) (lf 3441023) (lf 1153040265822011472) (lf 10671546515)) (node (lf 12819308711) (lf 94565516918828) (lf 12819308711) (lf 12819308711)) (node (lf 6107586627) (lf 1135024762163822678) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 8191210130727875624974) (lf 811059) (lf 811059))) (node (node (lf 105014032031895) (lf 125353386082368) (lf 105014032031895) (lf 105014032031895)) (node (lf 8389107757) (lf 9372080992216517935150) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961290) (lf 140754333843470) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 8560280123490093989908) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3277113) (lf 1153018272636338212) (lf 1597579)) (node (lf 12416589993) (lf 8486285987109820284958) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 1144016568390123578) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 1022421580829409328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113810124955787) (lf 3391845) (lf 1153040264211398712) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 9150611968144450551838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 1117004865827717196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501029) (lf 1044959922079203408) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 918821194462494750) (lf 12416393367) (lf 12416393367)) (node (lf 11511056563710483300376) (lf 927837185984856110) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 120960776290500) (lf 1144039658134208602) (lf 120960776290500) (lf 120960776290500)) (node (lf 8523817079) (lf 7674521155976508391444) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509813785) (lf 113256140750855) (lf 6509813785) (lf 6509813785)) (node (lf 69823216705567) (lf 139646432968756) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353229) (lf 1022401787874983958) (lf 16980353229) (lf 16980353229)) (node (lf 17249059064) (lf 1153018271696814102) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1630343) (lf 3547567) (lf 8560118003799113007142) (lf 1630343)) (node (lf 11745452171) (lf 837756398552432670) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 1035941170838618176) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 1022431476971077688) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456911) (lf 3457387) (lf 8191327249606954909756) (lf 11879456911)) (node (lf 91882494649641645491191824) (lf 94562295382060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 131405532684431) (lf 963883577471844430) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 140754334580840) (lf 7584210991) (lf 7584210991))) (node (node (lf 102815008776331) (lf 95661806960647) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648939) (lf 95663954591790) (lf 103916399648939) (lf 103916399648939)) (node (lf 103367511432038389123694614) (lf 1144050653250650208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136904835801273) (lf 6789149498030877360148) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528894308389) (lf 126452897726554) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356260913) (lf 138546787336244) (lf 35738356260913) (lf 35738356260913)) (node (lf 69825364451407) (lf 1022408385213284378) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 1153042460952985622) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384601) (lf 3457357) (lf 8191201142220318539824) (lf 1384601)) (node (lf 11879686309) (lf 918821191442595870) (lf 11879686309) (lf 11879686309)) (node (lf 13758980235) (lf 7516930112) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 1022439173821022268) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14161240211) (lf 3408249) (lf 1153035866970128452) (lf 14161240211)) (node (lf 1466515) (lf 1035922479140831276) (lf 1466515) (lf 1466515)) (node (lf 62127843418129) (lf 1035941171509903438) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 7674539167076483022862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 102263641866298) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 963865984212058158) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332287348809) (lf 1130488178395004942) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 7674692292762348781588) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846892702916925472774) (lf 136348502524000) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 918836583665762362) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051161) (lf 1130525562596212762) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244321) (lf 8560117997202043240474) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 8191327230915257237530) (lf 155659)) (node (lf 7046766629) (lf 7527046288075924013086) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 102261024571450) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 1022424878693253158) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13691617418) (lf 3440987) (lf 1153043562209460272) (lf 13691617418)) (node (lf 97318524510351) (lf 1035914782559649822) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906513101) (lf 138546787516480) (lf 15906513101) (lf 15906513101)) (node (lf 1958059) (lf 140752723673156) (lf 1958059) (lf 1958059))) (node (node (lf 1253401) (lf 9060122629) (lf 8560289163674697580624) (lf 1253401)) (node (lf 12819259543) (lf 94565516967980) (lf 12819259543) (lf 12819259543)) (node (lf 1728659) (lf 9371972927815693402198) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 8117504219226196017166) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592731) (lf 7516717063) (lf 122608365592731) (lf 122608365592731)) (node (lf 138551150198956) (lf 102262098051124) (lf 138551150198956) (lf 138551150198956)) (node (lf 104576584825607806998102042) (lf 1022413882368851988) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358887615) (lf 6493947550754970746902) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 873787397950750854) (lf 3391803) (lf 7674692301558441803812) (lf 873787397950750854)) (node (lf 1400875) (lf 9371729702649489375262) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 112156226453568) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1022435874480783408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600770206283894702214) (lf 3539301) (lf 1153043562746331192) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 9298194927933650157598) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858300559) (lf 112157703012428) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389500973) (lf 1022439175700070488) (lf 8389500973) (lf 8389500973))) (node (node (lf 14564139161) (lf 86867861291013) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 1026916379263402030) (lf 16711622825) (lf 16711622825)) (node (lf 120960776175764) (lf 125351842578528) (lf 120960776175764) (lf 120960776175764)) (node (lf 8523800663) (lf 6936669407425293664276) (lf 8523800663) (lf 8523800663))) (node (node (lf 532497) (lf 113258758275150) (lf 532497) (lf 532497)) (node (lf 12819325103) (lf 113256140750900) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034767) (lf 1022420479572934678) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326211) (lf 8191201127926667378710) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598023) (lf 3260741) (lf 1153035864956862502) (lf 598023)) (node (lf 33538393350181) (lf 918821190502973470) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 1144027563506122816) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1044959920468590648) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027202705) (lf 3408241) (lf 1153042463503122492) (lf 14027202705)) (node (lf 97318524526737) (lf 1135001672419278892) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781587041621250719886) (lf 1035941170838716494) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 8191020979543525720078) (lf 8523735119) (lf 8523735119))) (node (node (lf 102265185853578) (lf 95666572230702) (lf 102265185853578) (lf 102265185853578)) (node (lf 105015911276699) (lf 1116988373153087534) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881943) (lf 9371981942711529554020) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904768684216) (lf 7010555462912068419604) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 88255274414891845003001860) (lf 139647037456474) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592305) (lf 7516979252) (lf 4362592305) (lf 4362592305)) (node (lf 52232641437727) (lf 1022420479841370138) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178773) (lf 6789140494130157486106) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3440975) (lf 8117423173124600873008) (lf 1138699)) (node (lf 12684992677) (lf 9371864810638310735902) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 125351037239360) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 140752723607612) (lf 893003) (lf 893003))) (node (node (lf 3556974613) (lf 3187075) (lf 8117504250012521594950) (lf 3556974613)) (node (lf 33538930286629) (lf 1144008871808335916) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901283135817486237712) (lf 1135020364117442638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 1153006176531857422) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375596059) (lf 113258757996608) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 95663954804782) (lf 4094124077) (lf 4094124077)) (node (lf 12691900403601495359512) (lf 1022418280012775438) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224653533) (lf 7674701299961603538964) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 96218610196643) (lf 139647037456480) (lf 96218610196643) (lf 96218610196643)) (node (lf 1613893) (lf 102261024358458) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 1022408385884373028) (lf 6510338137) (lf 6510338137)) (node (lf 3195173) (lf 7969840201240773361690) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 1153042461221421082) (lf 548883)) (node (lf 89464347826477860678582308) (lf 9297933719155262193694) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 118211393151171) (lf 1035930175722487866) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474179749) (lf 1022439172344627238) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81604190059559036492267526) (lf 3162463) (lf 1153024871048380472) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 1026907583170740254) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 1144052852273938496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 1022438074980466758) (lf 2056363) (lf 2056363))) (node (node (lf 5972893719) (lf 9060614149) (lf 1153042465382170712) (lf 5972893719)) (node (lf 104465954128022) (lf 9371972904725949218860) (lf 104465954128022) (lf 104465954128022)) (node (lf 14564352197) (lf 125351037239386) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 8191345238716696985614) (lf 1728691) (lf 1728691))) (node (node (lf 122608365592719) (lf 138546787123207) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356244527) (lf 117653516058676) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321755) (lf 1130511268542185492) (lf 6510321755) (lf 6510321755)) (node (lf 1153061709118554302) (lf 8117261029244364079126) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1105927) (lf 3522875) (lf 8560145024297365651492) (lf 1105927)) (node (lf 3959775267) (lf 927828389891833886) (lf 3959775267) (lf 3959775267)) (node (lf 7047028805) (lf 112157702848576) (lf 7047028805) (lf 7047028805)) (node (lf 1044962122311188646) (lf 1044959919931719728) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1187857) (lf 3457383) (lf 8117450201319434911804) (lf 1187857)) (node (lf 62126769446959) (lf 7527055302971760164908) (lf 62126769446959) (lf 62126769446959)) (node (lf 131406606508239) (lf 8486529206778466173004) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676909) (lf 1130525567025397852) (lf 15906676909) (lf 15906676909))) (node (node (lf 3959644179) (lf 1035914784774340638) (lf 3959644179) (lf 3959644179)) (node (lf 34638710399003) (lf 837765194242801710) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232775721031) (lf 126451354222688) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 8191048004439824875540) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 117654187327495) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 117653784674356) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701911) (lf 1022431474689376278) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 1153025968278323222) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3211591) (lf 7674674293757002055728) (lf 79791760605869320014184452)) (node (lf 11068532865973856059428) (lf 86867861569566) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5302231115) (lf 1035945568885194816) (lf 5302231115) (lf 5302231115)) (node (lf 136904835916005) (lf 1022425979681292348) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3506545) (lf 8191327250706466537534) (lf 10134659219)) (node (lf 97318457376912) (lf 837764096207568940) (lf 97318457376912) (lf 97318457376912)) (node (lf 1712209) (lf 1026933971449806926) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 6493929531958414721038) (lf 16040911055) (lf 16040911055))) (node (node (lf 499739) (lf 4295393285) (lf 499739) (lf 499739)) (node (lf 9224227824150620029082) (lf 918829987535618094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 1135033558256975974) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 1153018271562596372) (lf 1007707) (lf 1007707))) (node (node (lf 125905692598437) (lf 126450683084805) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543153) (lf 1035953265466703924) (lf 4362543153) (lf 4362543153)) (node (lf 140202699579599) (lf 1022425977399590938) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227927) (lf 6936768489915630878746) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1400971) (lf 3260753) (lf 1153029268558086192) (lf 1400971)) (node (lf 8707709976289488486564) (lf 8486430102297896402974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249052440094493458500) (lf 138546787385408) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 811083) (lf 1022431477373730878) (lf 811083) (lf 811083))) (node (node (lf 1237015) (lf 3416479) (lf 8191345269503022563398) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 927836088755142700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912791199944) (lf 1035945568885227606) (lf 114912791199944) (lf 114912791199944)) (node (lf 958563) (lf 7010555459613533536270) (lf 958563) (lf 958563))) (node (node (lf 4228112399) (lf 6040322053) (lf 4228112399) (lf 4228112399)) (node (lf 4362575925) (lf 1116988373153349678) (lf 4362575925) (lf 4362575925)) (node (lf 16711885015) (lf 1022425976594284558) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606910172) (lf 7674728321559367811092) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11745419427) (lf 1117018059967332359) (lf 11745419427) (lf 11745419427)) (node (lf 11953940561512800755716) (lf 1116994970222854202) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510321745) (lf 1022421580024102948) (lf 6510321745) (lf 6510321745)) (node (lf 3227943) (lf 8117423161029972967450) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 6936768495413189017636) (lf 1335431)) (node (lf 15637749927) (lf 783713200876404766) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 1144016568389992506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062975421309026468) (lf 846773493613166640) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113809185431691) (lf 3473761) (lf 1153025970560024632) (lf 113809185431691)) (node (lf 131403384938639) (lf 1134993975838244894) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 9371873843126332932172) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 1022435876628267088) (lf 7584194661) (lf 7584194661))) (node (node (lf 466969) (lf 837756401169678366) (lf 1153049062720471132) (lf 466969)) (node (lf 1515577) (lf 1144008871808729132) (lf 1515577) (lf 1515577)) (node (lf 14832836805) (lf 138546787385434) (lf 14832836805) (lf 14832836805)) (node (lf 8121131061) (lf 1153049057485979662) (lf 8121131061) (lf 8121131061))) (node (node (lf 999903581552459918) (lf 112159246516300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956079) (lf 126450682822708) (lf 69823350956079) (lf 69823350956079)) (node (lf 68725987057741) (lf 1022438071625023508) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304291885304) (lf 1153012774138593302) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 581639) (lf 3375425) (lf 6789194543922755797030) (lf 581639)) (node (lf 12550774955) (lf 1134993975837884446) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 963883575726948416) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 140754334122032) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 401425) (lf 3342697) (lf 8191291220809935880252) (lf 401425)) (node (lf 62126769446953) (lf 9150368781461153497132) (lf 62126769446953) (lf 62126769446953)) (node (lf 113813078204559) (lf 9371981929517390020684) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1044959923018727518) (lf 1957999) (lf 1957999))) (node (node (lf 6107389979) (lf 1144001175831429150) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 918829986595995694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106488855) (lf 136347495825504) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496542763149099064) (lf 6789140490831622602772) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013887651) (lf 1117010364392734806) (lf 12013887651) (lf 12013887651)) (node (lf 17114325151) (lf 1135024762163740724) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 1044959918186889238) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 8117504223624242528278) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646727) (lf 3342663) (lf 1153022671488221232) (lf 1646727)) (node (lf 103915460059301) (lf 1116979577060065310) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107521091) (lf 1144031961552699456) (lf 6107521091) (lf 6107521091)) (node (lf 1117020816129425608) (lf 1130522266342981692) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403111059) (lf 3424627) (lf 1153043563148984382) (lf 10403111059)) (node (lf 3557187619) (lf 963864884029161516) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192783) (lf 1135020364117311566) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 1153003977508569102) (lf 16040714415) (lf 16040714415))) (node (node (lf 499733) (lf 102258876825607) (lf 499733) (lf 499733)) (node (lf 1548349) (lf 927837187193028654) (lf 1548349) (lf 1548349)) (node (lf 972895731106496662) (lf 1135043453861691504) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056379) (lf 7969822183543728963604) (lf 2056379) (lf 2056379))) (node (node (lf 125355869642914) (lf 7516979207) (lf 125355869642914) (lf 125355869642914)) (node (lf 5033730115) (lf 1117019159478976564) (lf 5033730115) (lf 5033730115)) (node (lf 139652943757518) (lf 1130522264061280282) (lf 139652943757518) (lf 139652943757518)) (node (lf 3490077) (lf 8191147086930162090010) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624270987) (lf 3473751) (lf 8117504237917893689392) (lf 13624270987)) (node (lf 34637904994343) (lf 9371873817837565493278) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 1117018059967332416) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 140752723623998) (lf 1958125) (lf 1958125))) (node (node (lf 10256777031044749778950) (lf 3539325) (lf 1153049061244076102) (lf 10256777031044749778950)) (node (lf 93091568025198314593222676) (lf 8486466138791496826924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912656949392) (lf 1026938369496318038) (lf 114912656949392) (lf 114912656949392)) (node (lf 974947) (lf 1153022669206519822) (lf 974947) (lf 974947))) (node (node (lf 52228882915343) (lf 6442975239) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389140541) (lf 9298194936729743179822) (lf 8389140541) (lf 8389140541)) (node (lf 16711885001) (lf 1022439170734014478) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 8560226080294565445652) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 1117019160485757030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 918836585008037946) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 1022435873675477028) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 7674728324857902694426) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 8560226083593100328986) (lf 155653)) (node (lf 7046766631) (lf 774706000816341022) (lf 7046766631) (lf 7046766631)) (node (lf 56630151028807) (lf 963872580879171642) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 1022413883576811558) (lf 1859747) (lf 1859747))) (node (node (lf 13758734481) (lf 3342681) (lf 1153040263674527792) (lf 13758734481)) (node (lf 91277957943850287122169894) (lf 9371909846634584522782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432133) (lf 1135033558256894016) (lf 14027432133) (lf 14027432133)) (node (lf 1958115) (lf 1022438074846249028) (lf 1958115) (lf 1958115))) (node (node (lf 14429642899) (lf 3473791) (lf 8191345275000580702288) (lf 14429642899)) (node (lf 12819308695) (lf 1144008871808548908) (lf 12819308695) (lf 12819308695)) (node (lf 6107586579) (lf 1144031961552781398) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 1153025967741452302) (lf 679987) (lf 679987))) (node (node (lf 122606218076311) (lf 126450682822661) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 102258876825652) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825608357357961242) (lf 1022399588717477908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544365527102) (lf 1153042460818767892) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3309881) (lf 7231952429390097743908) (lf 1335443)) (node (lf 15637815465) (lf 783713204097630238) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1022424879364341808) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198697611) (lf 3424613) (lf 8191345261806441168952) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 9298185920734395400222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 1135019264605634636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 140752723771472) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 927828393717252126) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 963865983540690990) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 120960776290452) (lf 138546787516506) (lf 120960776290452) (lf 120960776290452)) (node (lf 8121147495) (lf 1153003977911222292) (lf 8121147495) (lf 8121147495))) (node (node (lf 6510092319) (lf 113258758144078) (lf 6510092319) (lf 6510092319)) (node (lf 69823216607263) (lf 927853678659469364) (lf 69823216607263) (lf 69823216607263)) (node (lf 16913244364) (lf 1022407285433204758) (lf 16913244364) (lf 16913244364)) (node (lf 17249042680) (lf 8117396137233185439766) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 139271) (lf 3178821) (lf 1153024869840420902) (lf 139271)) (node (lf 12550758563) (lf 837756399626174494) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 113257214492736) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 1022435875017654328) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14026940559) (lf 3539307) (lf 1153040264479834172) (lf 14026940559)) (node (lf 91882494649641645491159056) (lf 963864884029063212) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131406606491791) (lf 9298122896727891165262) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735143) (lf 5682263785514463297550) (lf 8523735143) (lf 8523735143))) (node (node (lf 837756402512576650) (lf 95666572050478) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 1026916379263500334) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110882003) (lf 1144052852273938528) (lf 122610110882003) (lf 122610110882003)) (node (lf 140754200363224) (lf 7674593213570546450452) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 55528894341157) (lf 9060614234) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592317) (lf 139646433181748) (lf 4362592317) (lf 4362592317)) (node (lf 52232909873183) (lf 792718203456716826) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260687) (lf 8560289131788860375062) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646745) (lf 3490125) (lf 8560136023695180660784) (lf 1646745)) (node (lf 12685025453) (lf 918821191845249054) (lf 12685025453) (lf 12685025453)) (node (lf 13893198019) (lf 136347495645248) (lf 13893198019) (lf 13893198019)) (node (lf 1117020815994978472) (lf 1130525564877914172) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 8191327254005001420868) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 94565516705836) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 9150621001731984375886) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 8117261024846317568014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080595991) (lf 1026922978682372154) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504365) (lf 8486466139891008454702) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526963769431) (lf 1022407284896333838) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675216444) (lf 8117414150532183326740) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811084653856798556166) (lf 138547525812320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 927843783054721082) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051153) (lf 1044959918455324698) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277089) (lf 1153022670011826202) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 1153040262198132762) (lf 286731)) (node (lf 3825606697) (lf 774706003366477854) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 102262098313274) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 1022425978204897318) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13691617424) (lf 3473755) (lf 1153049059767681072) (lf 13691617424)) (node (lf 105015240155303) (lf 86868935524382) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832738501) (lf 139646433361984) (lf 14832738501) (lf 14832738501)) (node (lf 1859787) (lf 140754334285892) (lf 1859787) (lf 1859787))) (node (node (lf 1677910037) (lf 113258757996549) (lf 1153043564356943952) (lf 1677910037)) (node (lf 12013854871) (lf 1116987273641721900) (lf 12013854871) (lf 12013854871)) (node (lf 14430134467) (lf 9298194958719975735382) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1153035863346249742) (lf 2056371) (lf 2056371))) (node (node (lf 105014031999119) (lf 9060614208) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 1135009369000722484) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810525) (lf 1022418280415428628) (lf 1810525) (lf 1810525)) (node (lf 141304358756543) (lf 6936669408524805292054) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 172037) (lf 3440955) (lf 8560136017098110894116) (lf 172037)) (node (lf 3154485291) (lf 837756396002246686) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 112156629106752) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 1022438073504071728) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842263877932630150) (lf 3359079) (lf 7674701321951836094524) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 9371981904228622581790) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945543) (lf 1117004865827766348) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315497005) (lf 1044959922616074328) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269787) (lf 86867861291015) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1035923578652360750) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 1117018059967332448) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 794641) (lf 1144027564110495822) (lf 794641) (lf 794641)) (node (lf 12819325087) (lf 113257214492724) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701915) (lf 1130506870629826582) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 1153024868766679062) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204817) (lf 3293509) (lf 8560280133385698639910) (lf 204817)) (node (lf 11068316686594672508964) (lf 927828389891932190) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 15638143177) (lf 117653784674368) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 140752723574840) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3441009) (lf 1153043563014766652) (lf 1204243)) (node (lf 797232803100295312) (lf 837764092986343468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297806) (lf 113257214591054) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735087) (lf 1153002877996924942) (lf 8523735087) (lf 8523735087))) (node (node (lf 102264984453258) (lf 1116988373152940039) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911211163) (lf 1135002771931004974) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441649815) (lf 1135032458745348196) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058409375531192) (lf 7674638249566820237332) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 88255274414894044227608580) (lf 125351037239301) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738222010417) (lf 136347495694388) (lf 35738222010417) (lf 35738222010417)) (node (lf 69825364418591) (lf 1130506870898262042) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277077) (lf 6789149501329412243482) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1812062219) (lf 3457359) (lf 8191210149419573297200) (lf 1812062219)) (node (lf 130304812884133) (lf 7896134291938117009438) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921925) (lf 126450683084864) (lf 44535388921925) (lf 44535388921925)) (node (lf 892971) (lf 140754334220348) (lf 892971) (lf 892971))) (node (node (lf 10182836929063844724740) (lf 3219847) (lf 8191291226307494019142) (lf 10182836929063844724740)) (node (lf 33538930286613) (lf 918828888426643500) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901350691461298454544) (lf 1144027563506401358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488242360368) (lf 1153011674090078222) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080563215) (lf 117653516058629) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860077) (lf 95665028546606) (lf 68723570860077) (lf 68723570860077)) (node (lf 103972048137830297584074776) (lf 1022420479036063758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224653501) (lf 8117423157731438084116) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11342766243) (lf 1035953267681312868) (lf 11342766243) (lf 11342766243)) (node (lf 11953832472922519257092) (lf 1026922976333267002) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510338129) (lf 1022413883442593828) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 8117414153830718210074) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 1153043560733065242) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9371720695450234617886) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 102262098362426) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062977070778040516) (lf 1044959919260631078) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 7674701319752812838968) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 1035914782559698974) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 927853679867445324) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 1022439174492110918) (lf 1663147) (lf 1663147))) (node (node (lf 204821) (lf 774706006386376734) (lf 1153043564893814872) (lf 204821)) (node (lf 101167016493206) (lf 1035922479812231212) (lf 101167016493206) (lf 101167016493206)) (node (lf 14564352149) (lf 126450683084890) (lf 14564352149) (lf 14564352149)) (node (lf 137454121795762) (lf 8560280120191559106574) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 855771350710796430) (lf 139646432968709) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356244511) (lf 6040322100) (lf 35738356244511) (lf 35738356244511)) (node (lf 68725718605901) (lf 1022425976996937748) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153061709118423230) (lf 8191048005539336503318) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 122887) (lf 3162431) (lf 8560226089090658467876) (lf 122887)) (node (lf 3959775243) (lf 86867861471262) (lf 3959775243) (lf 3959775243)) (node (lf 5973352521) (lf 1117004865827602496) (lf 5973352521) (lf 5973352521)) (node (lf 1071983720075411622) (lf 140749300326448) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139279) (lf 3506535) (lf 1153029269363392572) (lf 139279)) (node (lf 35737416605737) (lf 7895990184446622285868) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609573945487) (lf 9298185946023162839116) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484301) (lf 1044959922884509788) (lf 16980484301) (lf 16980484301))) (node (node (lf 6107127827) (lf 86870479208478) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665770) (lf 837765194645454894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65427317923927) (lf 1117019159478976608) (lf 65427317923927) (lf 65427317923927)) (node (lf 13872496543863466164312) (lf 8559982885914686996500) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 117656804655190) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866527) (lf 117654187327540) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690001951) (lf 1022435872735952918) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 1153029266813255702) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3227975) (lf 8117396151526836600880) (lf 1187975)) (node (lf 11068532865974057410596) (lf 1026907583170478110) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6107537483) (lf 117655261069376) (lf 6107537483) (lf 6107537483)) (node (lf 128108608659657) (lf 1022431477239513148) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403094675) (lf 3539313) (lf 8191345265104976052286) (lf 10403094675)) (node (lf 97318323159184) (lf 9297996777246626889772) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 1035941170838765646) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 7010438366023221690382) (lf 16040911023) (lf 16040911023))) (node (node (lf 761883) (lf 125351036878855) (lf 761883) (lf 761883)) (node (lf 9224227824150619963546) (lf 918829987938271278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976533143) (lf 1144040757645934694) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 6936804515414115024916) (lf 1007675) (lf 1007675))) (node (node (lf 94569275629730) (lf 126450683084807) (lf 94569275629730) (lf 94569275629730)) (node (lf 11806208975238779568176) (lf 125351842578484) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 122609976598687) (lf 1022431474957811738) (lf 122609976598687) (lf 122609976598687)) (node (lf 3277079) (lf 7010555466210603302938) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1663115) (lf 3293521) (lf 8117459201921619902512) (lf 1663115)) (node (lf 1433647) (lf 927828392173748254) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504266) (lf 139646433230912) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 811051) (lf 1022435875420307518) (lf 811051) (lf 811051))) (node (node (lf 10256524826167014998022) (lf 3441021) (lf 8560280150977884684358) (lf 10256524826167014998022)) (node (lf 93091568025198314593337380) (lf 9371873825534146887724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 117655261102166) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958547) (lf 7674638246268285353998) (lf 958547) (lf 958547))) (node (node (lf 6375596047) (lf 6040322055) (lf 6375596047) (lf 6375596047)) (node (lf 68723839311925) (lf 1135002771931267118) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564384921) (lf 1022431474152505358) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 8117450179329202356244) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 127005338427555) (lf 1117018060974129252) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758931139) (lf 1135009369000771642) (lf 13758931139) (lf 13758931139)) (node (lf 6510288977) (lf 1022424878559035428) (lf 6510288977) (lf 6510288977)) (node (lf 3260711) (lf 8191210137324945391642) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 7674638258362913259556) (lf 1597575)) (node (lf 11879653541) (lf 7527055295275178770462) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 8486529196882861523002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1022420481317765168) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 3490145) (lf 8191291218610912624696) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 1144001175227203614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 963882476886474828) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389533805) (lf 1022438075651555408) (lf 8389533805) (lf 8389533805))) (node (node (lf 729113) (lf 86865713807365) (lf 1153049062854688862) (lf 729113)) (node (lf 66524816023605) (lf 837765192095268910) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832836757) (lf 139646433230938) (lf 14832836757) (lf 14832836757)) (node (lf 8389566565) (lf 5682272796012252938260) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581552427150) (lf 963883579015348302) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956063) (lf 7516717108) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 1022439171136667668) (lf 6510321741) (lf 6510321741)) (node (lf 141304291885304) (lf 6936768487716607623190) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1171591) (lf 3408193) (lf 8117360117232259432486) (lf 1171591)) (node (lf 11611234443) (lf 837756396404949022) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 113255738097728) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 1022420481854636088) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 663569) (lf 3359083) (lf 8560226102284798001212) (lf 663569)) (node (lf 62126769446929) (lf 9297942734051098345516) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609439694991) (lf 963883575995449422) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 140752723886174) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738740763) (lf 94567060471852) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 927837185984954414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232641372183) (lf 138546787516512) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185305) (lf 7231862348601457147924) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8338730055520019054755) (lf 6443188231) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551768223) (lf 1144031961552699444) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232909938767) (lf 140752723296278) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 8191291199919214952470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3375437) (lf 7010609521500759752752) (lf 1253521)) (node (lf 11611234469) (lf 1134993975837982750) (lf 11611234469) (lf 11611234469)) (node (lf 6107521035) (lf 6443188288) (lf 6107521035) (lf 6107521035)) (node (lf 1117020816129425576) (lf 990895278759051324) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013723795) (lf 3473779) (lf 1153049060707205182) (lf 12013723795)) (node (lf 3557187603) (lf 94564040310828) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434513) (lf 1144027563506270286) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144045712428351662) (lf 6493947546356924235790) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 761877) (lf 102263641604154) (lf 761877) (lf 761877)) (node (lf 35738222026805) (lf 8486430111093989425198) (lf 35738222026805) (lf 35738222026805)) (node (lf 999917878962077846) (lf 1022398488803180558) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072701) (lf 8560117993903508357140) (lf 2072701) (lf 2072701))) (node (node (lf 125355869667493) (lf 9060614240) (lf 125355869667493) (lf 125355869667493)) (node (lf 5570601027) (lf 1135033558256894004) (lf 5570601027) (lf 5570601027)) (node (lf 122609909481630) (lf 1022438072027676698) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522845) (lf 8560081968405024210970) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476885643) (lf 3178841) (lf 8191291214212866113584) (lf 11476885643)) (node (lf 26941189316623) (lf 963857187716382750) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432139) (lf 1135032458745249856) (lf 14027432139) (lf 14027432139)) (node (lf 1941731) (lf 140754334236734) (lf 1941731) (lf 1941731))) (node (node (lf 10256777031044682629126) (lf 3359103) (lf 8117540284307098763344) (lf 10256777031044682629126)) (node (lf 12819308723) (lf 963864885774172204) (lf 12819308723) (lf 12819308723)) (node (lf 1728595) (lf 1035945568885276758) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 8117414147233648443406) (lf 974931) (lf 974931))) (node (node (lf 34636696838159) (lf 9060483136) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 9371981913024715604014) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 1130525561790906382) (lf 16711884953) (lf 16711884953)) (node (lf 69826975096895) (lf 1153035863748902932) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1384489) (lf 1135033558995271782) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 918836586081779770) (lf 15369576645) (lf 15369576645)) (node (lf 843875) (lf 1022438072698765348) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 7674737332057157451802) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 1153035864151556122) (lf 548869)) (node (lf 3288670245) (lf 6862963501421172195358) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 963872581281824826) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 1022420480646676518) (lf 1876069) (lf 1876069))) (node (node (lf 11543904394) (lf 3359067) (lf 8191345257408394657840) (lf 11543904394)) (node (lf 91277957943850287122169870) (lf 86867861782558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 1144040757645852736) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056431) (lf 1022439174357893188) (lf 2056431) (lf 2056431))) (node (node (lf 14429708439) (lf 3506559) (lf 8560280156475442823248) (lf 14429708439)) (node (lf 12416508055) (lf 1026915279752134700) (lf 12416508055) (lf 12416508055)) (node (lf 1761491) (lf 8486529212276024311894) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 1153029266276384782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031887) (lf 126450682822663) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685099180) (lf 963872580610506804) (lf 12685099180) (lf 12685099180)) (node (lf 104576584825608357357895706) (lf 1022401787740766228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457101795695841518534718) (lf 1153043560330412052) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3326265) (lf 7674674287159932289060) (lf 1597587)) (node (lf 15637881001) (lf 9150368773764572102686) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 927853678659469376) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1022425978875985968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113811198828687) (lf 3457381) (lf 1153042463234687032) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 1035914783230836766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 1026932871938179148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 140754334384208) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 963857190736281630) (lf 12416393365) (lf 12416393365)) (node (lf 11511308769138242289688) (lf 95663551840302) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 118761350267028) (lf 1144052852273938522) (lf 118761350267028) (lf 118761350267028)) (node (lf 8121147479) (lf 6493947549655459119124) (lf 8121147479) (lf 8121147479))) (node (node (lf 532505) (lf 1026933971449659397) (lf 532505) (lf 532505)) (node (lf 11732417495893935505438) (lf 112156629106740) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 1022408384944848918) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 1153022669743390742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204807) (lf 3195205) (lf 8191210143922015158310) (lf 204807)) (node (lf 12550758539) (lf 9297996769550045495326) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 1117005965339246656) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 1022438074040942648) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1450129) (lf 3285391) (lf 8191345264005464424508) (lf 1450129)) (node (lf 91882494649641645356941328) (lf 94564442865708) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8781650092566125297862) (lf 9371909873022863589454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 6936642382528994508814) (lf 7449927759) (lf 7449927759))) (node (node (lf 86871821664394) (lf 95666572099630) (lf 86871821664394) (lf 86871821664394)) (node (lf 103916399583387) (lf 1035923578652459054) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441748119) (lf 9150621013826612281444) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754200363192) (lf 6789194534027151147028) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 88253503491431971867082756) (lf 136348502523994) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356228145) (lf 125351037239348) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451359) (lf 1022413882771505178) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 1153043560464629782) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646761) (lf 3359055) (lf 1153024870511509552) (lf 1646761)) (node (lf 130304812916909) (lf 918821192918990878) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 138546787336256) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 1044959920737026108) (lf 909421) (lf 909421))) (node (node (lf 1220629) (lf 3449251) (lf 8560262135479863541828) (lf 1220629)) (node (lf 12550824083) (lf 1116987273641459756) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192721) (lf 9298194954321929224270) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992432) (lf 8191048001141289992206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2080595983) (lf 112155286831109) (lf 2080595983) (lf 2080595983)) (node (lf 4094124085) (lf 963865985285799982) (lf 4094124085) (lf 4094124085)) (node (lf 53332287348761) (lf 1022408384407977998) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050138345532) (lf 8560136008302017871892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144904496058220550) (lf 139646433230853) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161633475) (lf 963872580610555962) (lf 14161633475) (lf 14161633475)) (node (lf 6510338141) (lf 140752723329050) (lf 6510338141) (lf 6510338141)) (node (lf 3326241) (lf 7010609509406131847194) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 8191345245313766752282) (lf 548875)) (node (lf 7046832169) (lf 774706003769131038) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 1135009369000984634) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598382910851810972958756) (lf 1022431475763118118) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1171471) (lf 3490139) (lf 7674692312553558081592) (lf 1171471)) (node (lf 97318524477583) (lf 1134993975838195742) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 1135043453861691456) (lf 15906480325) (lf 15906480325)) (node (lf 1859755) (lf 1022431477910601798) (lf 1859755) (lf 1859755))) (node (node (lf 204823) (lf 125353386082309) (lf 1153049061915164752) (lf 204823)) (node (lf 12819161239) (lf 1135001672419639340) (lf 12819161239) (lf 12819161239)) (node (lf 14430134419) (lf 9371981935014948159574) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 8191327224318187470862) (lf 1859795) (lf 1859795))) (node (node (lf 122606218043535) (lf 136347495432197) (lf 122606218043535) (lf 122606218043535)) (node (lf 16912982188) (lf 112155286831156) (lf 16912982188) (lf 16912982188)) (node (lf 53332555817037) (lf 1022420479438716948) (lf 53332555817037) (lf 53332555817037)) (node (lf 140203773386943) (lf 7010456384819777716246) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 303109) (lf 3473723) (lf 1153024869706203172) (lf 303109)) (node (lf 3959791659) (lf 86865713987614) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 1026932871938015296) (lf 5436416069) (lf 5436416069)) (node (lf 1071984270166999238) (lf 999895880944042032) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7600842271574581174406) (lf 3408231) (lf 1153025970828460092) (lf 7600842271574581174406)) (node (lf 35737416622121) (lf 1134993975838375966) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967751) (lf 1135019264605683788) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 140752723837016) (lf 16980484325) (lf 16980484325))) (node (node (lf 3959676955) (lf 86870479077406) (lf 3959676955) (lf 3959676955)) (node (lf 136351858360472) (lf 837765192497971246) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232775721043) (lf 1135032458745249888) (lf 52232775721043) (lf 52232775721043)) (node (lf 2039929) (lf 7674539170375017906196) (lf 2039929) (lf 2039929))) (node (node (lf 794689) (lf 117656804606038) (lf 794689) (lf 794689)) (node (lf 17114325179) (lf 1135020364117164084) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034719) (lf 1022424877619511318) (lf 53332690034719) (lf 53332690034719)) (node (lf 3514795) (lf 8117423158830949711894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3342661) (lf 1153049059096592422) (lf 335889)) (node (lf 90673421238059478307651620) (lf 963857187447767070) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262142083443769540) (lf 117654187327552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 140754334187576) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3457393) (lf 1153049060572987452) (lf 1543675923)) (node (lf 97318457409704) (lf 7896044227642150830124) (lf 97318457409704) (lf 97318457409704)) (node (lf 8781650092566125265038) (lf 1135020364117262414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 5682272792713718054926) (lf 7449731119) (lf 7449731119))) (node (node (lf 837756402512576650) (lf 1116988374160179246) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816351084699) (lf 1144009971319963694) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631495) (lf 9298276031209849946212) (lf 122609976631495) (lf 122609976631495)) (node (lf 1024123) (lf 8117360107336654782484) (lf 1024123) (lf 1024123))) (node (node (lf 95119098552483) (lf 125351037239303) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362575929) (lf 138546787385396) (lf 4362575929) (lf 4362575929)) (node (lf 69825364353055) (lf 1022421579353014298) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162391) (lf 7674593216869081333786) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171595) (lf 3211601) (lf 8560145030894435418160) (lf 1171595)) (node (lf 15906218149) (lf 927828390697353246) (lf 15906218149) (lf 15906218149)) (node (lf 51132727140421) (lf 7516979264) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 1022424880303865918) (lf 909387) (lf 909387))) (node (node (lf 10268876947) (lf 3375485) (lf 1153035867104346182) (lf 10268876947)) (node (lf 31339638464533) (lf 9371864818334892130348) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 117654187360342) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312604388730732592) (lf 7305658328797149446158) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 4228112407) (lf 117653516058631) (lf 4228112407) (lf 4228112407)) (node (lf 8389107771) (lf 1035923578652721198) (lf 8389107771) (lf 8389107771)) (node (lf 12691900407449987383320) (lf 1022421578547707918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304224522429) (lf 8560145015501272629268) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745435815) (lf 125353386180708) (lf 11745435815) (lf 11745435815)) (node (lf 97926681079912863791333380) (lf 1035930175722225722) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 1022418281489170468) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162407) (lf 8191201130125690634266) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1153049058291286042) (lf 1138823)) (node (lf 11879653543) (lf 783713200071098398) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 1116994970223116346) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062977070778040484) (lf 140752723427366) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81605370723245044590043142) (lf 3375457) (lf 8191210153817619808312) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 86868935573534) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139599) (lf 8412643151291691417676) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224444023323630321834) (lf 1044959921408114758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410069) (lf 783713205641134110) (lf 8560289170271767347292) (lf 3825410069)) (node (lf 104465954029718) (lf 9371981911925203976236) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832787653) (lf 7516979290) (lf 14832787653) (lf 14832787653)) (node (lf 8389599349) (lf 1153042460416114702) (lf 8389599349) (lf 8389599349))) (node (node (lf 999886538786652302) (lf 139646432968711) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956091) (lf 6442975284) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869901) (lf 1022431474555158548) (lf 6241869901) (lf 6241869901)) (node (lf 1148555359906676926) (lf 1153006177068728342) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 188423) (lf 3309887) (lf 1153035864822644772) (lf 188423)) (node (lf 11745468587) (lf 1035914782559338526) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 1135019264605519936) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 140752723509296) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3211625) (lf 1153030368875036732) (lf 3288473615)) (node (lf 62126769446957) (lf 783720899202629676) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967695) (lf 1035940071998275660) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484269) (lf 140752723869788) (lf 16980484269) (lf 16980484269))) (node (node (lf 3959644171) (lf 1116979578067157022) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665754) (lf 837765195719196718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775720983) (lf 1135033558256894048) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 1153006176934510612) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476967587) (lf 1026938371845161046) (lf 11476967587) (lf 11476967587)) (node (lf 12819226783) (lf 1035945568885194804) (lf 12819226783) (lf 12819226783)) (node (lf 69825498701903) (lf 1022438071759241238) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3260743) (lf 8191183127821809025072) (lf 1253511)) (node (lf 103915728511147) (lf 1035914782559436830) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 1117010363385823296) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 1130517868296405052) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 3359091) (lf 8560280146579838173246) (lf 12013707411)) (node (lf 1466419) (lf 918828887084367916) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 113257214640206) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 8117243010447808053262) (lf 17114718415) (lf 17114718415))) (node (node (lf 4093861909) (lf 136347495333895) (lf 4093861909) (lf 4093861909)) (node (lf 9224218816401005428890) (lf 918829989012013102) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 999917878962176198) (lf 9298276032309361573990) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072827) (lf 7010591491709087449108) (lf 2072827) (lf 2072827))) (node (node (lf 1026915284316102818) (lf 126452897726560) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1597507) (lf 1117018059967332404) (lf 1597507) (lf 1597507)) (node (lf 140202699579551) (lf 1130517866014703642) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293463) (lf 7674638252865355120666) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10403045515) (lf 3342673) (lf 8191246178216592326704) (lf 10403045515)) (node (lf 34637904994347) (lf 9150512888952648220702) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249124504285601153092) (lf 1035953265466703936) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 614443) (lf 1022439173955239998) (lf 614443) (lf 614443))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 1153042464174211142) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 963864884297777196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912791199888) (lf 1135024762163773526) (lf 114912791199888) (lf 114912791199888)) (node (lf 958515) (lf 8191147080333092323342) (lf 958515) (lf 958515))) (node (node (lf 6375858207) (lf 9060433984) (lf 6375858207) (lf 6375858207)) (node (lf 4362575917) (lf 1144009971320225838) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 1022435872199081998) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153060609606779068) (lf 7674737328758622568468) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 15503515811) (lf 1135032459483644004) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 1144016568389730362) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 1022425978070679588) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 8560145018799807512602) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 8117360116132747804708) (lf 1204363)) (node (lf 12416524453) (lf 7600842271570151194654) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 9150611983537613340730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 1130506872374657072) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113811198713999) (lf 3514795) (lf 8560226100085774745656) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 8486529181489698734110) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 9150548943038434689100) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194637) (lf 999913473130086480) (lf 7584194637) (lf 7584194637))) (node (node (lf 5973155865) (lf 86865713807367) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119913) (lf 95661807009838) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564237461) (lf 1035953265466703962) (lf 14564237461) (lf 14564237461)) (node (lf 8389566517) (lf 6789077440436839301140) (lf 8389566517) (lf 8389566517))) (node (node (lf 532511) (lf 113258758094926) (lf 532511) (lf 532511)) (node (lf 34638576082975) (lf 136347495432244) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389402717) (lf 1044959918052671508) (lf 8389402717) (lf 8389402717)) (node (lf 141304291885304) (lf 7010555464011580047382) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1237127) (lf 3473729) (lf 8560081975002093977638) (lf 1237127)) (node (lf 11745452195) (lf 7527109338470707314718) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 113256140750912) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 1022424879901212728) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436219409) (lf 3391851) (lf 1153035866433257532) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 9371729710346070769708) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131406606491847) (lf 963883576398102606) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523751535) (lf 140754334498910) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738707979) (lf 95666571739182) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559987) (lf 963865983540789294) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038939215151174) (lf 139646433362016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185273) (lf 7674584206371291693076) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1351717) (lf 9060483162) (lf 1351717) (lf 1351717)) (node (lf 1144019321196232862) (lf 6443188276) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451415) (lf 140754333909014) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 1153035863883120662) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3391821) (lf 7674692308155511570480) (lf 1384593)) (node (lf 12684992683) (lf 1144001175226941470) (lf 12684992683) (lf 12684992683)) (node (lf 13893214411) (lf 125351037190208) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1022438074309378108) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 3252619) (lf 7969930296323065118788) (lf 14161207443)) (node (lf 1532083) (lf 94564442964012) (lf 1532083) (lf 1532083)) (node (lf 62127843418185) (lf 8486529207877977800782) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 6936669404126758780942) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 761917) (lf 102261024309253) (lf 761917) (lf 761917)) (node (lf 35738222026797) (lf 927837188266770478) (lf 35738222026797) (lf 35738222026797)) (node (lf 999917328870719638) (lf 1022399588314824718) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 1153022669609173012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1368103) (lf 136347495694341) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 136347495825460) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757470) (lf 1130524463084568602) (lf 139652943757470) (lf 139652943757470)) (node (lf 3178785) (lf 1153018271965249562) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13624369291) (lf 3227993) (lf 1153035865627951152) (lf 13624369291)) (node (lf 34637904994319) (lf 963857188119035934) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980293) (lf 1144039658134208576) (lf 13758980293) (lf 13758980293)) (node (lf 2056429) (lf 1022425980218163268) (lf 2056429) (lf 2056429))) (node (node (lf 10671562903) (lf 3383707) (lf 8191327260602071187536) (lf 10671562903)) (node (lf 12416606375) (lf 9371909854331165917228) (lf 12416606375) (lf 12416606375)) (node (lf 6107619411) (lf 117655261151318) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 1153024868229808142) (lf 974899) (lf 974899))) (node (node (lf 52228882882575) (lf 125351036977157) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810925) (lf 1135002771931398190) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117012018962432152) (lf 1044959917650018318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902529118) (lf 1153040261795479572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751782949) (lf 138547525812336) (lf 2751782949) (lf 2751782949)) (node (lf 15369609413) (lf 9150503897146556252218) (lf 15369609413) (lf 15369609413)) (node (lf 1876195) (lf 1022439172210409508) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 8560181047596826542106) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 8117540254620284813338) (lf 548871)) (node (lf 3825541157) (lf 774706001621647390) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 963872582355566650) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 1022421580158320678) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13691388042) (lf 3391835) (lf 1153042462697816112) (lf 13691388042)) (node (lf 105015240155307) (lf 1026907583170691102) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832771277) (lf 136347495825472) (lf 14832771277) (lf 14832771277)) (node (lf 1958091) (lf 1044959921273897028) (lf 1958091) (lf 1958091))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 1153042464845299792) (lf 7895918115861830975622)) (node (lf 12819259559) (lf 1035922479141093420) (lf 12819259559) (lf 12819259559)) (node (lf 1728707) (lf 9150611998930776129622) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 1153030365788028942) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076303) (lf 7516717061) (lf 122606218076303) (lf 122606218076303)) (node (lf 16912982202) (lf 102261024309300) (lf 16912982202) (lf 16912982202)) (node (lf 104576584816600607743361050) (lf 1022407285298987028) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358887647) (lf 1153049057888632852) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3359035) (lf 8560118002699601379364) (lf 1597603)) (node (lf 8560118009301034123428) (lf 9297942726354516951070) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 963882476215304256) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 1022431476434206768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 6420178585566483398790) (lf 3506533) (lf 8560289150480558047288) (lf 6420178585566483398790)) (node (lf 1450033) (lf 9150620975343705309214) (lf 1450033) (lf 1450033)) (node (lf 122609573945547) (lf 1035940071327137868) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389501005) (lf 1022438076188426328) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 86870479028254) (lf 14563877013) (lf 14563877013)) (node (lf 94300641436780481642561560) (lf 95663954493486) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 120960373522580) (lf 1035953265466703968) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523800679) (lf 6789095454835348815892) (lf 8523800679) (lf 8523800679))) (node (node (lf 794649) (lf 1035941170838618119) (lf 794649) (lf 794649)) (node (lf 11732696719620923932702) (lf 112157702848564) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 53332690034775) (lf 1022418280549646358) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293443) (lf 8117414151631694954518) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335879) (lf 3227973) (lf 1153025969352065062) (lf 335879)) (node (lf 1417261) (lf 9371783745845017919518) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1135020364117164096) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 1022439173552586808) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1712273) (lf 3375473) (lf 8560280145480326545468) (lf 1712273)) (node (lf 97318524526761) (lf 94565516607532) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191291231262545068174) (lf 113256140849230) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 7674512145478718750734) (lf 7449927727) (lf 7449927727))) (node (node (lf 102265185853586) (lf 1026916381612605486) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015911276715) (lf 95665028333614) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881991) (lf 9298194966416557129828) (lf 122610110881991) (lf 122610110881991)) (node (lf 140754200232120) (lf 6936768486617095995412) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 88255274378863047984037892) (lf 138547525812314) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592313) (lf 126450683084852) (lf 4362592313) (lf 4362592313)) (node (lf 69825364418639) (lf 1022418280818081818) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 1153049058022850582) (lf 3326223) (lf 3326223)))) (node (node (node (lf 900812294652559494) (lf 3408207) (lf 7674701315354766327856) (lf 900812294652559494)) (node (lf 15906250925) (lf 9298077834343338311710) (lf 15906250925) (lf 15906250925)) (node (lf 927853687049044106) (lf 139646433181760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893027) (lf 140750105632828) (lf 893027) (lf 893027))) (node (node (lf 3556941843) (lf 3473785) (lf 1153049061109858372) (lf 3556941843)) (node (lf 31339638579237) (lf 1135001672419377196) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553310987325458780586000) (lf 9371981930616901648462) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111225344864161882050265136) (lf 8559982882616152113166) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 4228112411) (lf 113254932676613) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860085) (lf 9371909855430677545006) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691792317210438467608) (lf 1022413881966198798) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852565098911132447113276) (lf 1153024868632461332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144907794660253702) (lf 139646433230855) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8338874188302428700867) (lf 102260621705274) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 140754333941786) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 7674692296060883664922) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 8560280126788628873242) (lf 286739)) (node (lf 7046897705) (lf 774706004842872862) (lf 7046897705) (lf 7046897705)) (node (lf 118211393167559) (lf 1026922976333529146) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 1022438072832983078) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 43433863667727) (lf 3539291) (lf 8560136028093227171896) (lf 43433863667727)) (node (lf 131403519221927) (lf 1144001175227154462) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611405) (lf 1144050653250650176) (lf 15906611405) (lf 15906611405)) (node (lf 2056395) (lf 1022435875957178438) (lf 2056395) (lf 2056395))) (node (node (lf 3825410071) (lf 126452897726469) (lf 8191345279398627213400) (lf 3825410071)) (node (lf 104465954128038) (lf 1144008871808598060) (lf 104465954128038) (lf 104465954128038)) (node (lf 14832836819) (lf 1135024762163953750) (lf 14832836819) (lf 14832836819)) (node (lf 1859763) (lf 1153040261392826382) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592727) (lf 138546787123205) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564735) (lf 113254932676660) (lf 1564735) (lf 1564735)) (node (lf 68725987057755) (lf 1022424877485293588) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153061709118554334) (lf 7674539171474529533974) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 565253) (lf 3506491) (lf 7231979450987862016036) (lf 565253)) (node (lf 3959808043) (lf 918821190502875166) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1035940071326974016) (lf 5973286981) (lf 5973286981)) (node (lf 1071984270166999206) (lf 1022439173015715888) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7600842271574514024582) (lf 3424615) (lf 7674728343549600366652) (lf 7600842271574514024582)) (node (lf 35737416622097) (lf 1144001175227334686) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858267791) (lf 1144026463994642508) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 1022439175968505948) (lf 15906676941) (lf 15906676941))) (node (node (lf 6107160603) (lf 1026907585519583262) (lf 6107160603) (lf 6107160603)) (node (lf 1531963) (lf 7527109347266800336942) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 1144039658134208608) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 8117261028144852451348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10625756967207314849808) (lf 117654187327493) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 105015911243935) (lf 1144027563506122804) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690001999) (lf 1022425977131155478) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 8191210135125922136086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3162439) (lf 6936804530807277813808) (lf 598033)) (node (lf 11068532865974057410602) (lf 86867458916382) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1663051) (lf 1026938369496236096) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1022424880169648188) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812127763) (lf 3482023) (lf 8117504245614475083838) (lf 1812127763)) (node (lf 97318457409680) (lf 837764095133827116) (lf 97318457409680) (lf 97318457409680)) (node (lf 8781650092016033906830) (lf 1144027563506221134) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 6124994650483552600078) (lf 17114718439) (lf 17114718439))) (node (node (lf 221205) (lf 1135002772669693998) (lf 221205) (lf 221205)) (node (lf 9224227824150620029098) (lf 7600977388355065577518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976631447) (lf 9372063007504822370404) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 8560081965106489327636) (lf 1040507) (lf 1040507))) (node (node (lf 125905692565667) (lf 125353386082400) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362575921) (lf 139646433230900) (lf 4362575921) (lf 4362575921)) (node (lf 105785658228184424395685918) (lf 1022424877887946778) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211543) (lf 6789194537325686030362) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1269899) (lf 3244369) (lf 1153025970023153712) (lf 1269899)) (node (lf 15906349229) (lf 927828391100006430) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 136347495694400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 1022425979815510078) (lf 909355) (lf 909355))) (node (node (lf 10201768082) (lf 3391869) (lf 8191327255104513048646) (lf 10201768082)) (node (lf 33538661720085) (lf 927836087681400876) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858316945) (lf 1026938369496268886) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 1153012773601722382) (lf 974965) (lf 974965))) (node (node (lf 6375596055) (lf 117656804573248) (lf 6375596055) (lf 6375596055)) (node (lf 35738221977645) (lf 95665028595758) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564384969) (lf 1022424877082640398) (lf 14564384969) (lf 14564384969)) (node (lf 139104127525053) (lf 1153025968144105492) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503532199) (lf 1117018059967332357) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 102262098100282) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510321753) (lf 1022420480512458788) (lf 6510321753) (lf 6510321753)) (node (lf 3211559) (lf 1153024869035114522) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 6789194542823244169252) (lf 1204359)) (node (lf 12416524455) (lf 6862972508620426952734) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 1135009369001033786) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044961022799544484) (lf 1022418282294476848) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 96216999387275) (lf 3408225) (lf 8560145035292481929272) (lf 96216999387275)) (node (lf 96218744414351) (lf 1116979577060327454) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784583) (lf 9150512914241415659596) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 140752723689542) (lf 1941613) (lf 1941613))) (node (node (lf 5972893717) (lf 86870478716958) (lf 1153043565162250332) (lf 5972893717)) (node (lf 104465551376534) (lf 1135001672419770412) (lf 104465551376534) (lf 104465551376534)) (node (lf 14832787605) (lf 136347495694426) (lf 14832787605) (lf 14832787605)) (node (lf 8121131109) (lf 1153043559927758862) (lf 8121131109) (lf 8121131109))) (node (node (lf 999903581552459926) (lf 139647037456448) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356146207) (lf 125351036977204) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369947) (lf 1022435872601735188) (lf 8389369947) (lf 8389369947)) (node (lf 141304359002361) (lf 1153011674626949142) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 319495) (lf 3350935) (lf 1153042461892509732) (lf 319495)) (node (lf 11611234467) (lf 86868935213086) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 1144026463994478656) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 140749300523056) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3309929) (lf 8117504244514963456060) (lf 5435957263)) (node (lf 62125695672337) (lf 783720899605282860) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609439695047) (lf 9150621000632472748108) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906480301) (lf 140754334482524) (lf 15906480301) (lf 15906480301))) (node (node (lf 6107127819) (lf 1134993976576671774) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550600218) (lf 9371783754641110941742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 65426915254343) (lf 1144040757645852768) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466033208) (lf 6493992585651732906004) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 117655261069364) (lf 17114325167) (lf 17114325167)) (node (lf 53332689936415) (lf 1022439171270885398) (lf 53332689936415) (lf 53332689936415)) (node (lf 3227913) (lf 1153030366324899862) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3293511) (lf 8560118009296671146032) (lf 1384583)) (node (lf 11879686315) (lf 86868935311390) (lf 11879686315) (lf 11879686315)) (node (lf 5302214667) (lf 1135024762163740736) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899561) (lf 1022435875286089788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3391859) (lf 1153042463637340222) (lf 14161191059)) (node (lf 3959857203) (lf 927836086473326636) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 1117005965339394126) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383))) (node (node (lf 6241345557) (lf 102258876825605) (lf 6241345557) (lf 6241345557)) (node (lf 9224227823600260169882) (lf 9150503890549486485550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 999917878962176150) (lf 9372063008604333998182) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089211) (lf 7674674278363839266836) (lf 2089211) (lf 2089211))) (node (node (lf 125355601207458) (lf 7516979205) (lf 125355601207458) (lf 125355601207458)) (node (lf 4765294659) (lf 126451354222644) (lf 4765294659) (lf 4765294659)) (node (lf 140202699514015) (lf 1022435873004388378) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326231) (lf 8117360110635189665818) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11476787339) (lf 3424599) (lf 1153030368069730352) (lf 11476787339)) (node (lf 26941189349391) (lf 9298086841542593069086) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285802504260) (lf 125351842578496) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 109412288176133264657432618) (lf 1044959920871243838) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777027746147745798) (lf 3506557) (lf 1153043563685855302) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 963864884700430380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912791167120) (lf 1144031961552732246) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007735) (lf 1153018271159943182) (lf 1007735) (lf 1007735))) (node (node (lf 17044242358287) (lf 6442975237) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311917) (lf 1035923579323858990) (lf 68723839311917) (lf 68723839311917)) (node (lf 136903762043033) (lf 1022438071222370318) (lf 136903762043033) (lf 136903762043033)) (node (lf 1139548160517701820) (lf 8117504222524730900500) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15503581351) (lf 1117019159478976517) (lf 15503581351) (lf 15503581351)) (node (lf 15369543875) (lf 7600977394952135344186) (lf 15369543875) (lf 15369543875)) (node (lf 1859683) (lf 1022431475628900388) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 1153025968546758682) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335435) (lf 3227961) (lf 8560081973902582349860) (lf 1335435)) (node (lf 15637749925) (lf 783713203023888414) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 1135009369001164858) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 855780692867924016) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 96217938911371) (lf 3375461) (lf 1153035866164822072) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 1026907583976079390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 112156629221452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194605) (lf 1022439175163199568) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268893333) (lf 86870478815262) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 918829986595897390) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832672917) (lf 1117018059967332442) (lf 14832672917) (lf 14832672917)) (node (lf 7852564533) (lf 6936651393026784149524) (lf 7852564533) (lf 7852564533))) (node (node (lf 794655) (lf 113256140750853) (lf 794655) (lf 794655)) (node (lf 69823216705583) (lf 138546787123252) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369933) (lf 140752723279892) (lf 8389369933) (lf 8389369933)) (node (lf 17249059068) (lf 8191147084731138834454) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1368199) (lf 3522881) (lf 1153018272770555942) (lf 1368199)) (node (lf 12550791339) (lf 7600896314765679738910) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 1026933971449659456) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 1022425979412856888) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187983) (lf 3441003) (lf 8117540273311982485564) (lf 1187983)) (node (lf 91882494582086001678942224) (lf 837764092583641132) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439662223) (lf 8486466157483194499150) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211023) (lf 140753059471464) (lf 7584211023) (lf 7584211023))) (node (node (lf 102815008776339) (lf 95661806960645) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 95663551938606) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038939215151126) (lf 1135043453861691488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 8117306064141126238228) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 55528894275619) (lf 125353386082394) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356260921) (lf 7516930100) (lf 35738356260921) (lf 35738356260921)) (node (lf 52232909938719) (lf 1022407285701640218) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162383) (lf 8560280124589605617686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646737) (lf 3440973) (lf 8117414165925346115632) (lf 1646737)) (node (lf 103915728511141) (lf 7600977379558972555294) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 126450683035712) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 1130524465366270012) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013756563) (lf 3375481) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 1466531) (lf 1026915279751872556) (lf 1466531) (lf 1466531)) (node (lf 62128917192781) (lf 9150611994532729618510) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 7010456380421731205134) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1279072875734843412) (lf 102261024309255) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 4362575931) (lf 9371873826633658515502) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 1022401787338113038) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 7010609506107596963860) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628003282983) (lf 136347495694343) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 138546787516468) (lf 13624713411) (lf 13624713411)) (node (lf 139652943691934) (lf 1022439171539320858) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211553) (lf 6936804518712649908250) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11611021451) (lf 3277145) (lf 8117540266714912718896) (lf 11611021451)) (node (lf 25841409253391) (lf 8412679154799943008286) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738507) (lf 126451354222656) (lf 14832738507) (lf 14832738507)) (node (lf 1941707) (lf 1022431477776384068) (lf 1941707) (lf 1941707))) (node (node (lf 14429659287) (lf 3408255) (lf 8560262142076933308496) (lf 14429659287)) (node (lf 12416606359) (lf 94564443177004) (lf 12416606359) (lf 12416606359)) (node (lf 5839151171) (lf 1117010363385905238) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 8117423154432903200782) (lf 811091) (lf 811091))) (node (node (lf 87421577519247) (lf 125351036977159) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107765) (lf 1144009971320356910) (lf 8389107765) (lf 8389107765)) (node (lf 52233044189211) (lf 140752723230734) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 8191345242015231868948) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288670247) (lf 1135043454599921784) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649893058) (lf 927843784262795322) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892579) (lf 1044959919126413348) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 8117504225823265783834) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p39317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51e0a4801d028d472e36587292395330e2e08cc2a5170cdc9408588a5130c5c18780d90242041a943c3e307ba1482942c6a906ee1d92941c2e505c6481a90bc7570dae485a940c8311082223a93fc7570d9e1e428aec39522ba0cd243bc8e510ed22f635f84d50cee22f424f512f8d7a16f4394912ea4fb0324033516f8ea604e42ca916ea4f7210441848b1919e22c293cc2a9050949de16a871291f723ec413877f8e9e1dfc37e8332a4eb458c47652738dca0a9c14e526b8cfa19e41dc8794a2db1d4c1c9813b24d60cd433a916ca4e313f42d38580a4df1d4c09d85ad0b0949b603282d2a4d70e4c894526991e2225a933c8ed10cb23f443251d38bf6474a932c7270d861df2931c0c101514986203861ea3f7226c8fd525f85c64976290925b87e600a292cc59b0d564582795c15302b63caa92bc221065949562228066a4a71ee4028481f8fc2237440f5251843e198245ec8bd11e2219a440c8811047224c411524f89fa14fa3d8c7b10ff149368e3877ca4971af43be48c1918219da3d5c7ab11dd492626a86e8a38f165c3a888fb11fe1ec43d588ed110e471c3348764a48f1ec44768760a48b08fc34a5243a40e1a52920c0a5099548fe1fe8490a46f1d4444d923723f5488e9118876a47b08e48e6523b8e22148a91cc75907621b5c3ca5237910a1df43d886ef11da1d7a91ac8fd110947ee3a885850b0619b48fd47838e9e1e0a919c417224148c63648782907723bc478883a91371d3447d88ff0f621eac476888724611eb63d6889aa27b1d6489e52318b0a160c33486f30ebd48be122814123ef0eac8fb51cd8eb20b748e6522d8eb20b741d58350a2630e64898522b8a0e48a62848028859f1d641d98794859b0b3c02e82cca44f1d641d68794a44b041418b522391ca2402910c46508c600a290fd1d9243b1d3c39386c30efd188e2fd8622a43717fc36884170c65486622e91eca42f0ec43c85215876e1e42909c5ff0c0607e2897d12f0ef922ee3d888bb0ced4846431889d1001483e3d6888ca41b17043a7920b0ebe23b43d8888511f6453a905c5c108aa1b243a786ef0de61df427a8580a41323c4443520788c2117c01444f589ea221a902c02502890f9603e83e501c200a2901c3830d6a09c2900c28b05a147fe31b8620a3fb475c48051fb8df61df28fcc6010c0600a28fbc75905ba0d5a8fac7290b8e1df2430c8cf10c1457e34f84d522bd47ce47788f1119147c689188c6a3df14142ac51ed8d6e46628f5c4530e9e23fc3d5888711f61ec447685930ebe1bcc2c051e98d7a479e3a7877ea3cb0ad437451e38d5e1a528f0c5fd0d5a18528efc0a5047e0ebc15051dd847e0a828edc105062147668de88fa901316ec20390748f5f1ebc40451d791ca22ba8eac22b05560a0a896d12d0ced474e203862290f322c44678878a3a3031416851cf8cee222c46788c0a39b0eac1a751cb8ea208bc1cf813922ab45543c251c98272455a8e3c7510b2e1604379876284ef19ac33a86e904ee12823bec74f0ef947162c084732387221447e885aa38304a419651bf910a46f647e88ec900f233c40351bb900e233c48151b9815e02b400e805b020d46de192805110421ee646287b8a36b0b8438980dd062146ce1ee841a8c4f00fc313828f03f146c610981b303ad46be131808481af035c06a8712a35b0b8407751ab8e2215528d4c5430e25469e0928066a34b17fc3158694a34706cc0e951a1836607528cfc04107c2117420c519d8bfa18041ff519b842a084c138511fa23e466c20f841d09560f74248519b887210ec248511f896e447a8ccc75904721a528cbc129089646428cac6d12327117434a5185846a46128c8c03f042e019a8c7c0d301dd4636069918b824a03ba2a6c54d0e25462621d9187895613da8c2c6d3053d460e020843f00cd460613182d2a2ff03840a2517d8bfe45ee3ab8712a2f309a40425177810a021c35b8270a2eb0cfc0a147e991d61fa2427c8e9109d45ce3a691710b0a0cd444286f50f6223b43b351718e9a209c41787b10f5a23b444685830b0a1bcc3348766a2df0ce48b6c7030b0d45ae3aa86ad0ee545a622480668ccf199c3b388ed0f62209c46a83330ce61c12333c6670cd61c1419988d911ca20aa8b3c6d9099d45962ba8554a2c723f441344f58f5623fa278c4f100be13d28b0c4d322bf1144239515d8dfa1dfa8adc411005145663558250a2af1d3c1cf86cb045e1e0c8aad145066d44ee2fc871f0d4a44ea8a9c1ad18fd454628281050aad184e2fe8612a29f1d3c36484550efa1bec2c0483f8f5e20fa8a6c13b0675452e16e8712a29317f41fe8618a28f1d6416e834ea2831db43cf48298e9e45043d888ed227220a43d588ff0f021e0c37786650ec144e619a86f52271451647f914391e220a28a0c74f104e23ec19a86fd0f0144fe16b8332a27b0b7411f834ea277070c3075139866e19ac3b05137888a198289ac74f110a221c3d887ab11da23fc3af86650ef944ce09d822f0b061c0c19d51318e9e1e0447f87ab110e114c35591310dfe1602898c74f0d9608ac3bf912f8cee23fc896c8f1117944ae38c831b0e6d44a63a8813b066d449e15486cb07320f4c3bf91259072448e47e88faa24317fc36981f70c65447e1f08420a23b16bc2288407093d196e02d806105a5196632c80650cb5) (ReplayFast.packedGroup 6 0x1d4493848c58e9a4a12461c6c123a9230601e91b8917f01bc8ba48ab80de45fa450c0c523010cde3a983368c1317e4304461f8bf6187a0e3c02d038d072601681c8838b00b40e243ed805e0fb21f5c02f07d50fbe01783ee81ef00d407b40f5806a03d207dc03501f503e601a80f881e700d407940eb805603aa048c0330121024e0198092812b00cc04a41e3806e078a0f2c03703c9078601b81e087e300bc1f841cb805a072a0f3c03703cd102e01c840a881300e4204440d807210323c0c74f0f0118862fd86208ff723c43fd485d91e2217244ec8f111411ef647e87bc90e323f44554849918a21223f9c8c50fe5203e462880e8f8723143e14855918a21c2429c8c510a9211e46e88468fe323743f847d191ba1f42420c8dd10a5206e420881a9007210440147db90821f6a431c89d10c51f6644e87d89173233c4604211919e084245bc8cf1199228e47288e2902f239440b484d91ca228a41bc8371099224e41b88b8910720dc4414875906e21d242cc83710b1224644988b6906b224c41a4811912620423fac8930fe91fae44987ea8f4b23ac3d2484591d62112419c8e911211fde47488328fdb23a43f6470591b61c123dec8d50e0919de46186768f7722fc33b42118fee0842028c7bd00a11ed63dd80508f671ed402847a98f660142009c7a900251e9e3d380128f4b1e940095155873e1b2c3a78139045e45528ffc6bb0bf647fa998c5c5074204ec19a87030e9e0cdc33a86fd0cde1e14443c8ff11e2221c2c452318e9e48c2199c75306650cee3a9833a866b1d4c19a43398ea60ce23afc74d0ebd1d9e3a687668ecb1d343b247858e9e1e122c2c7510b0916263a885888b031d442c045838ea2160a2c3c7510b0d182e2fc860a8c1b17e4306460f8bf2183a98dc03b26354c1e3009306a4c700ec9314627842a189a8d7c0c5235d46ce02091b2a40708e490151df8db2477a8fac6c923e9468610991a0a65f01bc8bc41f9807e07e220ec0410839108602084208837010420d44198082106220fc041083d1e4e3ab87928f231d5c3c8478f8eae1e3a3cac7570f290d5e3ac83568eeb1d543ba41bb8c0606ea1f3c60107cd02ae01d80aa815f00ec05746338bfe18ca083c03d020d02b601d80ac814f00ec05340a9807602a230ac5fd0c29185e2fe86168c6317fc318462f8bfe18ba316c5ff0c590d3e3ac834e86a31d641a843538eb20d4a1aac75906a918662fe86188eef1d543bb47738eaa1dca3b8c7550ee14c5e3a69316a42700fc909532d817a109c965532b814e01dc994c0790d29413682686e120914c9e84590830e62416255dd32715762d2c1558ae695770ac415a8abaa64f32245be82a9162d4c9620e860107c61c4a991c50b0a1a00a2990d0bd0be6430a953d2a7061d4c7e84883d120c94c763618620a63701e40545319807600fc14f53178ea21d4c60653158d4a070c126522585ba0eac91253138082156a988c6c70e4e1e12854c3d12151411e781827b208d4bee19592faa61f0cac07f8312a5fb03fc97e530d9eba053c7f1530b8ae21d1a5bcc6cb0d862de2984c5050a494c1e21e844307cd4c1609181210e8d4c0e2bb8558a603145438952ff88ba132a97ec5770ab54bee1948066a5f3320c2038c56a5ef015c00c81d6a5eb005400b8144a5e74bcc52d819f18e14bce0ce81ad15314b862bc874281fb0cac07e8310906320c442092e0a48f1d3492352f1a4ca4bbe891889ea5db08bc1cf92eca4d30c6417948efa4d223ba976c6cb11f71d3447d4827822a46da3d8c7b1104d4bae2a28746a5d31c6c35087618e9a1d823ffc8cf0ffd4b9e8168f6705da424289fc4071d251d8e3a687629f9708bc89f4f419f96053c7a052e584aa1a528dec4fd0b7a160a47dc761237a23ea435c8cf10d54b8e2de877ca48f491c413521f8e9a487c3b052e1920e48723fec8a311ca1ff296bc2a925ad4b7e3888524a5bb201c41652db83fa384a96cc28905220d5a41cd16310714b5e1158282910b221447e88950be922be45788e510d14b5616e830ea5a715c42aa48a5919e2292968c7570eb20a441de52cf8d86187a966c4eb035e21c446287e28f6f23743db8050a59713ac949d29300a14b2650c839f14754a76028929d03894b1e45188e511e50a2e14581f8a58b151c2a5819aa58721ec3e6c8e90f994b06458888a91af23c446b8704a57f4af4565836715814af61b5837d17051f1640888930f894aee06680f4998b4aec2d385a90b56331295dd2bb19b616ec68152bb8b7a170465e52b9998e171c67652b799ee16bc6674cbb8b6216d465d52b598e6316c2de8c4ca56715ec03352b19a8634642de8d00a55f10148db4b8197020e7c1ca8b4a97032e041c88c90a55b00f401f831695930dc41ba8ac8a5571c7c46cc8e511b21c1240ac8f1102921f646e887c8f7f23a43df4cc3a556330c67a52ab8b62171c66c52a9916220b243cc72b0a7a21e430f52a7831e0c4a952c03d007e0c4a951c4470e8533be2d58ceea54326fc03349cf939e019a94fc051038e4a763f487b4903322c440c529b8ada1ee602887b910fd4a668d38524a5274a4c3db52978866046c2f9856d09da4a5643e929391ba21ba948c03b05494a3e0618066a24b44941e9528d8252019a446c5710aad052639485bd09fa160c446889d105e241419b866f0f09)) (q (ReplayFast.packedGroup 6 0x17427b43ed8c6e0fb2a61c42b0f6d530634d871d06e61d82a5fc6d303ee18baa5ec67f0d2609c2a5dc6b50eed52e623d84890d2952de112844b0e82198aa5ac117019a14e407b54b38a221c4aa58c4af015552be06f806f0686052aa56c0df0e2552ae0db81d685ff0bfc38954a980de021aa53c07b02895296358869504b61852a51c2e100515286a4287c083cf1fd40f3549f80da02fc054477fa246458c3bf549d8e1e0c4aa4dc753293622e441689030efd526e37c87012933479ca4bd1450665525610d81d6a9274884a34549182d60434a4380cf0f821f4407a4011a4a601443e9885901ee00442044d91805600bc6c842c5879e0b12a47c8a30e694f2e2de93caa91b16c42de8d1091bf1c5c390873511ce237c45291230c1219948f3548b8dfa0ccaa44c1250659521e0358092a90b1f440795483805600bc0168f3aa9031424389547f83fe079aa3ec4331d4151ee0d881e4a8f3051c07154778fd61ed2a3ac727243a47f446a5473845e0a1292fc43924bd4afe4518900838b06c40e24d0986ca0dec1b88aca99df34246778cf891d34afc474836106e62afa8a5c759229551c611c8352a8df47643b2544d85ba5132a36d1d90ec551ae36881f50c6551a63688694a8cf0f9c014546580de0512a31c0750289518605f808aa8bf1b2c3c2545d902e0bd247ec2dd06212196269925911fa219442d545b8412494aa2cd4310eda514aa2bc7150ec550c616e83ad286250caa2ac3530d121e42a29c2dd075a0d42a28c2d706b60cd2a27c05b05a151361d4944b847e0d5aa24c45308e9510e9299442a88f1b2c5b75365a6ca1dcaa22c7210f01510e43f8568a8831ad41c18772a87f1ca43c0543d83ee0c5aa1bc39b286d50ee06c8106a8731bec3368580a86f241447b87830f021994a1ac6ef0ebd2fee60084d317f550ce1d68790a8631a241ab542f8d6a1dcaa16c1bd07d21862a04c72128115096447920f24f62414a12542b8da2105c31654298896198aa13c1c30e3e182aa12c3a10f061e0433786fd067550861d19420a8470d9c46e54218d961e0aa0fd3e50ee5239636b88e4a83b1c8c46c541b85be07e2a0cc39d045e3f2aa0bc66b06714fd69fa8338a82b08d41505413846a1a52a08c13b0671503e0cf8c6c974f2e9c2698baaa81b115436684a4a8170d0c3895223a446493aa04c75f23b21e02a03c45d27771b449dd54058ce21602a01c6a719515006354875e96ef1b2c5bb53ff827205229c8c71d27214ff61b6917126614fee354838104994fe6353935aa7ef44d48fd53f58cea1612930c6cd24c14fce31a862ea7e30dfc38e8762a7df023c3668284a7db1ef447653eb8f6e1f0260fd2810b092f7e9f58bdf06ca307a9f5c37f06da2e229f4c45d0bb54f9e31a8614a7cb19e43c853e38dae1e4258bd3e306fe0dec58b53e397be0e0456353e180be0ffa9efc5050a450fce1f98520a7bb016c27c53db825a0cd29ecc33f028d09ae1358694a7af1ac430c53d585ae0ce29e9c35d045a0cda9e8c6d90d294f3e11c834ea79b10d410784e9a52613a29e5c7210e2a4eca9e4c6a10e361d7a9e3c077015d4f161ab93c384864f06122922aa77f01c404253bd8b2a16129ddc41709894ee63289344a76f1b3c3c753b58d520ddc3b053b3a26a1604334866d0ebe47643be53b1908221ba9d7c6650ef94eb689185810cda1df29d5c635080218b29d4d20f0b054e9e8ec8760a74b06dc0e953a381860a829d0c3dd08314e7e3b0927506694e76367843d089618b29cdc6cf0c6618b410c8662a7330fa49cbc5050a414e560b18fb0812f090404b82a0a72748242c0539186fe1d9a9c7c3eb106e01429c6c6ad0ee14e2e21e843f0e854e268dc84c8a70f453c399938590e2237a9c1c6350e650fe635783f90c254e0611f82a4a6ff1ab4309537d80ea029a9bdc5790e8d4de63d588e0a6ef1d0c9bac2250cb94dce1128660a6e314f49b7c87711114db640887b4a6d708fc1a75369a6b616129b3c2d706694d9633d8712a6c701d405753618bfa0ff4292935f81ae03ba9aec7b510220b0a9add1bf0ecd23c6107820111e14d661fe8520a6af1f343d453558aee1d1a91fc6af247d4d4e3598770a6a301d4931534f80ea02a2466c58d08a623329a6c6d70f1d4d2e2c69310a69316649a3c6a70ebd4d1635783fd0c254d0e8df8762a683134c47e533b845e4cea99fc6a70b264c7499ed1bf0ebd4cee1b68767267349d419b533790d6222a99ac6b30ee54cce2b19112a65b1acc2d08770a657151c2be531d89fa164c988c4530b014b660b68ed8a59f088c32e52bd88aa160295dc7b510220b1294bc6a10ecd4a2e2b18732a513088c33052858daa1e3a434c86924e321dc29e40ad818202b2930c22b1171131e34384c6a4bf0f7420e5215a25a22b28f5c2e524bd475601c932ca2bb1d4c8ae51c58ea64a2a897c74f225d22f622888bc84ef1b3413b51bd8ea24712899c39d2265199e3a68666a37300ec99548798bf621e28b7c45322dd4606956928882931d4c0a451398e9a44e2893c74f224d45d605d9296a29f1cac930514d8d3647aa88fc041223d44762e0914e9f971d4c8a648fd8d8a4472478c5fb263923ae3a7931091d30ddc95e48e58eae4852471c75925b123763a98fca91b700d495d48d58bf64b3a145c03f0515233e3a791bc919b) (q (ReplayFast.packedGroup 6 0x2fa460c87970f220ee4ac6c19d148145760978c0893e322044f88139025a45743cb8d1aa2bb1a0c68d879107722a124f8c8810d0627c48ae87970f221e3c0c48de4a2bb220438685fd0bfe1ad44f48c731a6e34bc8ae87711a7a18dcac5873d0e765614ac6918f1b8e14841e88445259e3712ac6c70d0a45562e6f18eb302b63674ac4c0d32b0f01bc8fc55858bfa17fcac1c06300c219728aec76d179e0b5c639888106b24574a2895738792098c71a515d8b1617f46978bcf0e3e20ac40b915d05ea0c643a394f78a36367a8aec82f241e20b443085fd1a5e1c34072932d1a3632bc351845308ea161c1f484fd0a4a15c468149f193e244fe6398c03833a2a6a4f8c88107061e5c0a38de492ab223c93d83349103220469c494b88aa1612449c5c7227d220668b85ff0bfa19646998d2b0c6e0e0c60a8c6f17960d6409c8de3028e224c67f88810baa06246a083951ced22062ff8d330bfa34ac31b86591bc61aec386894b23ae220473b81810aba100430f8727077235024a5c5ff1a661aec341882b120245744a5489385ae1d4c2fe8d2b0e3e17fc69986830bee13f4395889311b216942de882b12973504a28838f0f29224e2ff8d330e5613f431b86bb0d321d442fc86b511b21c1446588a50c1606f44a58383182a04e4449494b8d1a1ad4a8482709127222441585890b0619d42c5833906b21dda440c38f07220e545b88d410dae1e52412c0c909ed1ee636a85d70f2918ae35e872123cd15a62de85ab1809154660185b11811011601a80451db107be3dc856680930c944408568808f19e434082a0808b00e401b8f071dde1544314862b008a1d0ca7b8744808b35fc6c080371dde00e478385510c5225540228f0f061607bca5986130c2e1ac48d1404592aa181401b8eef060a3be401c8f070aa218a478c861b008a012402387310c9e224c412830d064a3c0c93f894a92ab00dc77783051df235fc6c080391e0e1544a7a86291e3246c477589f11e1e1cc44aa95732b030bb4500c0ef1d9527c601b8eef23623bac6bf8d8100723c1c2a886291e320c2c38994b30a263c145008eca8aa300dc77780391e0e00f46c08d7f06160c142a880391e0e497c77c80371dde36049928065087a10fc9bd8f0f13e255fe8d891a32afb1ac430949f19e323c14775861713e155ee1768ecaaaf3034407749f18e62181c4f85577909221fa500c2ed0c0e254a4a5c0371dde00e4783862903ee3c643988a010732252a2a8c5510e2555d63f081aeaae7047c0908ecb05da3be2ab8c0c5010918c610a82230c6155be1718243069d55b630c821f0c252d3e26f84d9169d55ae093918e96631c5c59855698ae21d0aab3c21d03b555962ff955eaac714942458522aabf141438953f98e5213f4aaf531da63a164c9fc5561a74e1df2aaec4fd2ab9557e2c793b2a29f17ec8a7555d8b1e556e3af91bf2579556636a85d7059d555e3af93790e6555561d68356aaa7136422a86bf0d36163c3af88f511da21ac91a84a102ca1612aa8c61f0e6610042af8554a70f1afc2fd863f270d553e36a879490e321c4476554d91ea22dc37152e38e524b8aaa5c7ab0ec1552626895478c6a1b8aaa2c6470e65550e35995418b421ddaa9fc5ff2a7b14148a551958bfe4652a9dd12324c954e693d890723cd54de0fc830eaa6b18dca99c6bb2a512ca65948732aa63479c3378332aa5f1cd4a96c8a3119554ae15a824caa531a7c15a86e491af22ec3fc48a786360b5c46b88e10e69218e43188a6aa4f087c0ed5525a3161d1aa91c44507fd526e35e8395293554863288748aa3f21ac24f551d8b1e4af4a8dd20f11ee1d92a8cd1bf0b0520e641c83d2aa2f06f430c551587721e52a89c2b507a5544635e869d09be1b8aa87c3952a1b08b4199550b8e764d12a84c2a70dc9540631a9344a7831af4390864729fa479a5a4c71129ce4f041aa493d927a2d24a47c59716d12d2634d876527e20de458e493d8d3624f42ce87650ebe0de438a8b48913b22744645467a91e24029a4c6470c162ca439a4b318c8e1822594c89d11c124f649e93490dde2ca434d85990eca0de459f4b298d7a16ac8a6877c96371abc2488613018e195c32a8066927b24f434d8b1b16622c7e2ce836d0ec92c6e49e869b0d7a16ac2c792370ebe1c7409c8b1a927b1a6c35e950106b216743af86ef0e361c745948b1f127a4ee41fe93450d5e195c5958619164a18d42d5920d246e1df4590812b12061174a7388b103a6187c11c840106aa1c44172808128cd541e31b8608aa0b22dc37255038e3a0d9c3b055018b3a1d92a7fc3fd0a4d53f68f886e2a9f7454c69854f98772041aa34c4f109f2030c267519f883a10648cf9468a9ef1d04182862ea9eb037406d8712a9e701b405f8085010e527c05394f188ba1b64a6354ef83e653b6369829ca9d7048c2a58106a9d3123c23f8694a9cf0b8c121835483c718740f154e58d621852a71c7cd0fda03cc0f0816104e6029a266c44909f1131e26384cca9c31b3c3ca42bf8f6a204415f54df8be6444aa6ec8e505a1536e33094d980c215f2a6bc3b90f25535606484f8a9a7016c2be54d1890e13e2a67c0c709ed5336a5c84f8a89f0184a27400f81e6003c0f054cb91ca0b32a64c43f083d4bfe36a92fea98f1adca09511b8dc2446a94fc02d0c8218dc94f54c580ca) (ReplayFast.packedGroup 6 0x1db42fe85ff0cb227c46408c79190e39de31b8ebe93e306b40734989833e29624c2c6830f221e3c0c4814691031c3c952463d8e1e17fc301831106260ed40fc413581ce04d40d6863c8c93175c2ea8641888e534c27b463d8bfe17f432c8c8118f2321c31b8130826b1ad43b8879701ce0e0c0d681348c7707b411345f780a220dc1f843db8882031c24184f8826b17f42ff813518fa3214645863702621cec1ed859118cd0f6e38683da826b17f42ff813529f626244c38c770c8204c431d863d0bee1922405c8ff22860cd2324c247034e06ac95d82631c5519064c38989048e1cec13482630bee3a9c6fd8e2b034e06ac2f9820525763a6c211842f018e13e42418e828bef164463041358bfa17fc09a8beb17da1a6431b81310e7617dc2c88be68bef1af475385e90be653f49324135826a1cf439d959887b73a9c2f98e9b018e112427c84830a41055e2fe85ff00b2015c32e413582620d642fe85ff048e098c09a897d12fe2e5c63a86410c86055c71581a703561edc40682bd037f0e7c41888dc82af17f42c88c5c826b18dc324864b026a04ac2ff89851306069c0d587b7101a317c2d5859122ae0af471541358bfe317c09c85911bb504c6759815302b639cc6f18d9d00aa463a073c38306b217f42ff8247110227c4073876d02ae25ec6348c6b17d231b431b82631ce631b45ca870d0bfa17fc39d81311cee1972098c5ff18d617f4634897912ee1a0c34685f703f60864098838f073e0a745a041318c6e1a6436187270e3e0b5c3a7921d1206240447f88a5116e23648a186090c161b8c37283db11ba0cd40df80bd057a04d409887a5101539de222852082af055c73b826326221cec9889599ab0a1c342fe85ff0a46148407780d1088a197410c949ca62339241e88e309cef18d44e98749072a566413482631ce2056cacd93111cee0f440938d88ab37056c2bd851d1b1639de0a9815b07a239da988cded0c0e38f273bcd89231e3712738ce4507a238aa0abc73d0e7e055a4e9c5fd0bfe304460786371825055e1ac826904c639c44e98e772b32084418c85ff2622275c6098bc91a620b5c38f81a50352487431d863d24a6240447f887f102e450c2b682f528a2055c75355998bfa17fc6078bc51a4e487447f914328a2562e09c8d10a62317fc31b86490c9627440d281a924a621fc2b68ea702a6056c6eb918d1b2d39de759819d02a639cc4968de30312224a739ceb302a6562a738c5fd0bfe0e546088c0f182618dc1e48e3093a737c47108e771ce600b41028437023602e4108929a855b21fc2b642118bfa17fc4e689d30c6e2762073c0e704220ab410880e70d6a1dc42fe85ff1ce21d149bd93110cb939c65ca826304d2091c2ff8c6b0bfa31a44bc897718da18dc73892a32b2f031ca684e718bfa17fc75f874126ea108c7388e211bd6389c71483a10176070408d95758f6e55d2738d5991bee39c474c80b92b2d566605e8e791c023ab4acbc39f0382046cac7d36d05794c463a282110e1e15d610c830e855b0e5473c4211ab1e15d415686b50ee21de41c186830d1617fc3009311077a08440c885d3083a13240638487010e005497d531184c615d4341868d26324c441da82ad0ef21772988d3112615563e15687790bbe0ed42ff85750c02106c156877907061c341de818f2b1e15642ec5595818e13ca108c2ad07061de41de818f071e1c3c2ff86030422564e0fc8312ab1f0ab43bc938b8ae217622bad2e126f60c0c951938b055a1de4341868b0e1a1d042ac8575099206442ee45758ef21762156c6830d160ab49bd83030aea4e2c95184c52b1d4a8e22492a2ab2310ec26745758e1a15d42ab558fa2ca3aea3f6c7ed0f5155ce2e38a6ea9ef173465e48938d061a2c38685ff007a00ec02089d50aba133c4d9889313454c46180931105924bea988c6830d1a0a7c05f92faa57308740eb42ad855a0e3c35a87710bfa17fc9ba874329ee039c35a87710b160d642ff92b9178e053c90e88ff2412450c19a83370e0619d42c38bbca573039c1ac86b505ae4ae416b80e50ee2162c38685fd0bfe18040a78335265a20bc68983ff241e233c292857119f54ae60a78831066945963bc8cc525710ab61c785fd0bfe1d1432e82118e8e1d1407386b50ee2162c1ac822311e22e5428d8d9f05ae053c19a930b105e316c626920f119d039e1c18be901ce0844156874526f6100c11188f19c960f4471a44038bfa17fc32e42ad871e0ab216dce931d5214e46db42ad8bfa303c2ff8c110e1a304c31b8ebf1d7651d43a0937508023ab48b28531180908461c18be92ae639e2073c3832b1e29045f480e71cf20ab448188b10d061a3438783991666084418b818d05490ab62d285ff24ca3042108c5ff18221c9c2fe8c0f03ba47fc60940e78b4a0e0c35a958f148217fc60886c30e4e257c4ae8b870bfa303c5f483590e1e180c1c7818f03121e1448188b1034a06a41da8b33055a08443d487cd01ce0c641e892a71c6a08540fc40e79202205c2fe8c0f170e1c7c07380f305b5084645887270c7a077c0e088f104210ab6393863b11aa100c2028bff0ba63012108c2ad04210b6e2fe8c0f170e1c7c3b8858b1b42053c9888d8281cf039c16d82f4a62323fc9048901102e2e1c07282f5265a1c0c604931117f1563e0ce8be893e322041c1868313e2)))) (q (q (ReplayFast.packedGroup 6 0x1c341f48524a8ef042c06680f2a5b717f42ff8c7918ee2f4e31f8c7497a317f42ff8bd117aa18fc5e94e139c263a1c2168ea09a3f51dc96d8dfe889b0bbc0e241cb889a072c1084c1d817e254e03680a684231ad434680e704e2262407385fd0c061ad40eb805d00c2576a0e5c70f0d1a039c22683550c0217f435a877703962f744c0821104c22624aeb95d90a3639946e48def1c9e395c3038731183a04e468f444d8d6a039c4a9805d0899254e35a80e72bc2031435a80e7089b11343bb41cb9302084435a80e70eee016402f806508465774af0824712a6399471d820f0232098403794a92b1237bc8fc848b090e5714ae880d91c9e394c6d48607017600d40e54953abc205642fe824704c252a4ac48d870916121cae28d9d1b1636546c7820705d2181c08c80bb12a6072aaf0c68d0bfa180caefc1d704e15776073898900c6017c35a95db81de0074aa08086abb3575c4c485fd02a2378c130851f1b7e373c28d82e90c0e375c3988bd4abaf38ec0a88dc6abab17f43019494aba71ad4073954097bb16841ff4bd997ba2f62ae8d5d11b1a0ba46c355d185d60bb46f755cfa4a6208419142118bfa17fc32c8210ab9b394c2f98e56ab97121c04354778412080c6f441cba8ee072a94ec02f005a37ca709c435086239fa4e9c1b1253926264c4815902a236124c4cd8d029e3722226c5a12951084635a80e70eee168435a80e70eee1a3495c821104e208843b98e130a3e031416886831cc252a404391a700da146c3d0844d076e13c415284930f720c144e989891d2a36e46f18d7d0166524429c8eaa9c2717f430095b9065a04a470995c989160ffaae3c3db2b2e111c29255c5805600bc6c7504d86025052730c01500a6021a108c6b501ce1a3410892b904e1084635a80e70eee3984108812524ad262682681ad1311562e75085f31d55274e4e9919b9cca05446f149d38e1e1a341aa85fd13a6466c7278dc91bde181cac5519b8bfa05441af8dcf1b7e181c6344e618876565a709c70d0a490b1603680aa84231c342ff86010422106c21e84390a49084635a80e70ee61a0c345868d0bfe180c3008211233607e4162828d09961e842e895b908390b1635a868d01ce466c30185ff060207e43b98683282a12fc3ca87a08423124c02086b501ce1dcc1628e610f420844ae28e1328f3571c6ce4e1384421c3ca3c8d8d02a2384c6c25479886a02ec015811302b2053c7028dc9018a080ca5487b708d221bc2734e61ab8a57242f5959b1b3605647304e13818a01bc16891f901b20edc18b42c589261ad40738773048e51e4acd8e13058a5726ae195c50be6056472b4e13ab8a10d42198eaa858b084470182c52b89380e7018e3103fe384a701c20d0406380a162c0bb058a00ac08987b710de13acae386e102b2386aae3c1591cc9084601b82111c250b1605d8d971b3a3624162811b04221b8440689d70f6d566e21e959a858b02ec6c68d9d1b121b8416255c59ca605646ca547980821a0c345870d0e1e132c036947923f13aa67548e990bd23a7a754c5f30bd63aa2ae1cd970be63652a3cc7a1244e1e5418183b928f1475624b802b0bfe570c701811323a9570e24b861d19c157060a78ddeab7f053c6e755bd829e374aaddc05d00b60cb2adcc06300ca0cb2adbce9b2b6b1b8471555b39d5e054c6ef53c18d324f02ad8c10d022636ccabc8d96ab5f15fc6da55ad81ea4b0c2b355ab8c6e32025eec63717b956968c780552b1155e608f9578a57317f430192b893e339143988ea681cf56944f880e72b4e3afc3b68130ab4f17f4ad395a98c7218fc69455a78bfa17fc69386471a615696073872d130153463868520a53f124400e808693e3039c39685fd0bfe19644f8519d895e106a4f8c9f1253e111c8ce86b529a21dc44f8929f088e031c073872d0e1a149c09395a50af9212642487d2ab4b1cb482684f70f423acc2e885e51d7153464f8929f088e031ca6855a3807200d46d7529f93e2039cad180650892110494f55a393e2031c386919d0a4253462d084f8a33b120c8ce529f8e5a1c3429085250eda522494f538b810e4a9600e80eea5471db475f529f9d7e3ab43988e4a93e3039c4f8872d0bfe17f432c904d1d7d27c6073872d0eda26044f8904da09a17f42ff81ad18fe18e463b504d8bfa17fc31f8647035a31d24f8ceb30be23a8204dc09b099526160cf81ad14ad26062fe85ff0cb125fe3c587a0826b04d42f985f11d4d04d674d85ef1d31039e07381350eda4a944bf92a301ce04d43b689f1130a4a944bf938b13021d1c28d8d9f29a2053c8268b9b265a2e3404384df00de374a94cc5fd0c06087c0eb504d8bfa17fc32e821f1c020bb472549818e1a1d044c0801700aa03bc2924981844a1d04386929892ff4a9409a876d130a27c407385fd0bfe091c3a2898100ca07ec10b8221043a4e2ca688e011d123afc303897f18ee31d40d381ab253e06c48268e02ab43169cacfc4fd0b05260695289f1130a04d43b685fd0c06075c3a185790e8a17f49c58e011d123afc303898125f54e2e996919c930b017c07381350eda031cacc8ea30bd63aecacd851b1b3e4a941c186830d16053c6f28985028e061c264938aa5474a8c2259598ab3b17f42ff9375259e23c2acdc5ff0c02151c20e55999d5a17cc75154fd890211041ff52a5826a) (q (ReplayFast.packedGroup 6 0x5bc62e28597025e47eaa73d6db29cd5b9ea33862a8f630d6c34c96e70f625432b77c36f05525bb61159314add71a8c2fc81c304560dec45d87f922b15ba6a1986892da55b9e0e1822d2a5549ce36994bf03ee18d493956cf91da19bcb6756e58472451ab71c5c502761e0c3c0866f0cda1bec8e256e1a24252fcb6fc43f08315b7616e8354adb7007c0118144a6d3114c2c9936891af0aac11588d7049d54bea9786e4ad3b007c11b81caa74f4e9c8f35423aa0649d4a1153db85ae0d949ed550d85ae0d8ca86553986be54e2024c11d0091533606394cca92717fca494011806a00428f5c71123d555de2179576ad3305c4b4c454d88721532b17c4252c5d577602b95dcabdb00e4af6551d8b5254729c3c72b270d52962fe94a4a64b010499248bd8d3a22f28dec453237944ce3a99132accb1a6cb4e54a182ee52823bfc35d0efd57ce08695f2a1df484cb324849885221222b4c72121dd15462b48550a9b7112ca6d55538b6e554ab57c4372d5d59b605b966cac3b02dcb0e561f816e587ab0ac4312c2957e608895f8889b07f422655b1823656c20f1c20303c55b0606296c08c23087c3085645817e5912b10c4452c4107160fe81c496631a6459855f1830e57c28a7c6c5229d236e08588da91ab1c9c46a428b842a0a2a450c22111415836036960c80ef030403b404580660112162c0bf05895b661dc87b8a74310e49d051b3887246cab6bc6d9014a0a92b6ac6510f4120e61ad82b110715b4e1d6914690730e4441c9602ada349ec47c8762ad9f458c19956cd82721612a9cc395027254e419b56cb846a0a72b64d28106715b1e27a8784ad8b19943359498ad871754a70528d84424a32b60c21b04c20b4ab3bc0c701154d3e0bf934e80230044af680032ced5afe032805f05a15af601a81110f6d5aee10186070362071ab5cc0c1015601dc99456b784820a6499456b5818612ccb59c187269d5ac636c84c88c2318440eb56af823a1cc42b64007800e0faab56c0c52d114df6060937cad57031c24394a8ad534e6c32c55d382ca574ab53c6790d1209c2407c80f0fc545a61119168ad4b01f403d8694acd3031cb3444f38966030c2795577aaee0faab51c6d707761e42b50c0c123715a7e8f986e8ad3b0ac4372569b8876106ab4cc0b30fc21f040d7839901295286b0c80cf2941534e3df87cd0126002407942a380be534a14dc2a30d120a6ab4bc6c105091bde37c86f70ced5a562fd86bb11755a4e32894bead2329bc2ea8cbcad1f1ab43bb568d920e1e0ab42d6850921183e47a88a50c1d541e34c9506ad170d9419a568980de0212b43c69b2a0543be38a95609987330c6a14f0d9e1a43f424c90eead0b1adc0425683a24647d22a6c54d27415a0606e87128ad7494c43f856a83cf079c42b567f85c2038ab3ec4192c521072a56c0e1295959ee32c91498d5e4522b3cc25b0d2959661eb9658acef1f4c07b567583620782a5cd4b9010d59ce017842d24a559c61eb842507d559be21e8066acdb01acb0e566b9fa2053c7a356698906021aae5c0c72b95599e3e980f2a96b14ac07b484987ae52d442483eeaccb0b843895577aaee159ab02d60507dd59060949640acc710fc20e5481889615f270ec2e11c363874a40566183a655f40eb565f8916021ab2ec48309e5596e2e8954eacb3109c2045657844a019ab2ac6071521594e41187d4aca30c24389564f887a1062b26c18729e5592e03680bf010d59261eb853b0811591e17d8712ac8b527c1d782c4ac8724e40335641844a0cb2b1fc4470af958f60379176a98700e4a61563b802e019ab1cc01500cd58de213849709cd588e0c19622ac6b53d4afb563387be0ffab18c4470956151c20c562f80720f5c9c7562d844a197ab15c16f01f558a6368862eac4f03840a5562580e201cc34a56238a92583ab10c61107fd587e24d81730125468e10991a2ac3b1264049561b84f60242b0cc177290d585ea7a8106ac2b0f5c30e840aac2706149be561184ca0b32b07c1232875583605f8084ac1714142ae44a9895212d434a5609888e13e2b03c42507ae10241f59605908a21424a9c4c708ba131436c8952ac070d6c1c888dcac031c543b055ff8ba248e23bfc395045a1dfaafec5d125090a5614482950d2957ee0c1943aabf314e407a425380c2018c31486608497092c3358252abef048c2a4810683cb1fd40f255f5805a044401a843728b503762a780dd020d4c6e25d931aabe7081c1e38320839307f40d881c8abe312fc9a755ef8a0a15c429255ed90a6494c0028408aaeb02e4aba407780ee0a240555169819245a2aefc02f085e494aae9c06b0121072e13880c5010d039e35a80e703960074ae9868d0bfa180c043805d018a577aaf5c5391b7138eeaf58e1b07a238eaaf5c3cd079e385aaf4d2b302a257320e5c6b501ce1ddc2d081caabcf3aac2f48eb883971ad407387770396147c1088988abcb01d48fc549181665242959cdd70be6374a108ce612b0d072e07381cb256639848fc806f0421578e24c8c3ca5674acc02b806123f201bc0778988a567398406295e30af24acaaf1c70d0a4a462c3a4958501dd5786148828d061d577601d8053054a0b42ae8d5d11bda38ec1778d8aa3ab1a0c34584c51c06385c7248e411c7e391c37085eb23a9576e0598d72abb3108cacb8e12abaf) (ReplayFast.packedGroup 6 0x504ac24d16311b9611e09c8a84b08b18fc549489d8c8e2272a31c18728c5610e34d875eb0831af43648cd4b07f00f401d8192a8bb517447953ab88a21b8c9d5849ea80b23cc47688d9246a5012594c64716522cc2ba6c4512e9960f6390924ab077233c27ac4f525c560e635e92e2b06f5a940a55835a3620c52c19d1450c5560c62ff86591d7d1ff634c82ab284e1ff498a582f85ae0bdac16c36506d22b12c15c3a12a193df60a78f7ca9330e7c365822f293160a634f869d15d5609e34982a0b04b0904152575fa76a5d7cbc35823a29e34d2a43c455290d60863c887930daa176a938d271120154c689191632a61188e3618622b03f16f453e581d91ee4fc299cd3390ec5606e16b9819845e0ce2693c6471a4d5b463d1927eaa070d9cb6853ed85ae4fb4a8157158d3222e2b88c1d32e225c52c0bccad19b2135469d5815b02a2e92a51c2df294520a61ca8828b02b2f2426a8ba88eff1dfc3fc58138f461e4ac08d1230ff15be63e18090823f047cb7c580f873255cac06cf9d02d63bc2c05c0892e0209148fb58098f421dd2c03c0a50535601609d85c5284a160ac01c5cb19d9600658482a916dd5ffe1bc835f182d5ff61af8b86aff70de41b88bcca3cb1a7c8f255738d96479aa7bd4f70b9655caa7bd4f714f95fe61bc8762afef13d495e57f59ebe1db47b557f390562404a9857f187322ccabf2d7e52fe217342e28cc6afe3346c2e18cdaafdf1af42b457ed8336065c03a80aaafd70e645b956d1ada22372bf4c1731df92c36bf48bcd06de2c32bf4c37306ee2b12bf3c72128db1b2c1cc837928da479abf2ca9b150a1704537450b8aae156c285841aafc70e541c88b74afc31d5c36b9244afbf17543c957dd87721e42bced79d06ad5f6ebaa8a1eafb30d1434a57d7a46a160abead69114de174453e569182c2175cb4857d3877217543ca57d1856a0ac455b57cf87065b92be6c1930f160652be5d6a52ed15f2616e83ad07064f3abe3d74f2f8b200c44757c38d9e18b2a09c6b501ce504abe0c2b11f4d5efe3b6905aaf631b5cbd857bd916e2262bddc6ad0c315ee61dd85d729c15ed615897b4af6f0c6c41c57b18baa5ec2bdac6c10dd15ece36b97b187761e52bd7c3b9020a17540cd43df87be5c4abd6c5fb0d8a115445c541d8bf6507240dc81b11f15eae1e88fdeaf530b741d591f702824ab409f91f8af4f048492b57a584560aa4ba757a3ac4a0222bd0c4370ad55e7e8fb922d2f3b08e41c6579b8ce61c0419957998a82188c07881dd062d5e2631a978886a70e341a9578986321d22829d78920a55e5e21a87b6af2b08fc1d78352a90f1b3445c53eba90e04649f55793845a0ad4b8657918c6a52fabc7c03f008218ca3f9c1e10fe61f4abc6c2b10d825df40b29472ae871aecba1578b91e61d8a507ca0f0552288a5b5cb0105522daabc4c3c720d1544e1148356a76b1aec31f87230c4120ee9da883b2a255e1e31f87230e69555611c82dd2aa95cfe16e973eaf0b0e3cb2d551386ee544ab87c3ad2e1d5e0e11c96d2a7d710d49f557638bf65d8a3d3c7f50f4d5bde16f96f6af0304e4bbe577f876a50f2bbec391045e0cdabbdc8b1229d5de61af822d2e9e0f249e95777820a0652bbac5fb0d8a22e21fac02707ea5c1abb9c5872ee319d419b576f8cea0ce2bb6c06f02955dae4379636aed352b40a5505fae52417abb3c6990c8e1b8a44ecb31113a1b8abb2c22d06ba4f4c15a882d0ffe5c32338c5870ce223629f9c39120b5230e3608807116e230c9f99528aec71cac46c5761900e22dc14186e527e707749f9575f83ba0c64187575d8d9e18ba19dc7531112223c46c927b0ce60ceabadc4550b0d5d6622a91c4aeaf538432c57558dae0edc3ca575382e63bc2659c69d0d3232caba8d4ad02992846522835d14215d3e355824eae9b1aac45c574b84420b2aba4c3df08cd289e55682b1144d28e61b88a38ae8f11542c452498d7e4922ba2c1731da15d0e31f86e4ae831a7c9304d59876208fc1a94d518daa489a6a5cd591a9618e46a84d558c8e3552b9fc3ad06ae1a24913573d88fa123434a544b8762512a9a4c69926915cee2298586ae73589404356dd84725b72b9bc06f03955cd61c1923cae5303140454fd78cf21a1c2484f4d9e9a056c7eb4fa78d821b9277dcefb02d63e9a89ec3a9227948160109204ae3b014443a84e69faf054c7924f4d9e9a053c7eb4b19ae525c7458c5733842e07e2b98c69f045618fcb7f572f818e5a22b96c6990c6e54d444e9426a7131a24346869327115cae0918106ae530ad41548b7eae4f18fc6a457258da607cc0dd95270c5d5c8ea568144ae4300f401d819aae3f0324169571d85622af2b8dc10100515c6614e926305495c5e17196db06ad5c563308614ae2755b43308612ae235c1c032844503a61852b87d1470d121e529c2c7230d7618fc31093850e695c3634f824ea26f185489b8618a6e71ac412f86150c32111494445758c2a1864222913726e615d2b85c6690b0d5c2631f952eae0f1864ab681d2a4831b649205705847e0ebc1ab516f88a619dc45c927b111645ba9c9d2e309fa16f49c988feae07483c2c2570180de0222b7fd5291176231ab7ec121020d5bee0fb94bf061e18d418c8734adf3034408356f7847a07c40dd56f58d421c6c30556658d825992b79c1f50375))) (q (ReplayFast.packedGroup 6 0x48341c6926116e231bc2ba8d4107362a5c68b97a9289a04ac11f838f0eb2188c67f872909fa16f4912920f120a638c9328cd71a6607dcb6b52258b125cec22784551956335c35993d08c4749845b882dd18de15d46a0839b152e345ca268141071e2784082922523b662eca1e81dd03da07c466b8d33065a4c8c36485c10e4e04a43be85591206100431157a7a24648d427e85bd30d64b8a2bad26116e21b5c47282dd24d608fc637838f241a0e343b58575061e0c5cbd3829c8aeb34e45e58b0b234607dc2ba8d332e5a34aa9f3c6c523a549aec87926198de0e3c906839707322a5c6a082dd24c20d44b878183062256ecb445261a41a0e34935920d161631bc5e5836f072e2a5c1cc8d412db2335c68b97a9055208ac139838f1a720b3434f991f0baa33fc9068b0b1a721a7c22a86cd0ea20b74115914b3242222c3ff88b724c2521c1268d2b0bf606f49f3927f1a654f9e3b593e70dc9648627e845513c2162409593c4b23f11543a8973f1c5a04aca43914b111613ec2c4526b979631bc1cb8a9707323504b6c8cd71a2e0b741c7920d161616942dd94e124d633fc6998d39244a5cb48d185751a5564763949560a76713f42de87292765646e10c8314a41b483469f8383047231bc8e69914a41b4834c8cca97033a31bac8bc59f0d4e4e42906cbcb06fe1c743ad82390eb20eac8fb8c6f0256345c2cb876311da48d489199171a821e74467911d19fe335c90698bb16e1483668b85970ec623b491a875b28da0e6437d970b2419645eb6c981319ae16944a559118b2e04bcc8885850b06115427e8cd72cb633fac8ac19d152d487eb7a96d919ad483669f8d170b2e483466b921f21ae34cc2d186b72329644e89191e8b22316942e1954f19ad643e89e8b70b21b1b2c1cc87848c4722c4311584d8e061bec37983612d9f0e54b62984d2d9e1d82c85c19700ea066a611c35f06f2308a04dc4ef01354ade66292b6a7074e0cbe159098c8e18e463f48d391a61b92c83c0370fa150663a99418a82304eca0887030b0550662e1813b08aa5964416888b283264163818588a5171c949455903887e106a930c5f924c155463919550b20341c43039020b1ff34dc0d68c84999f16dc66758fd8c6a1004be158fb8da2105cc2f817f099d4e9e1b08395274d0f1635e872111ea23cc47688b71146448c3728735078a18aac7cc58b2de94eb691a93aca59b046c05d92cca4c31a9493058f7903e0c82c7ac6cb0ef963ce8ec8782b1e30e7419b546b882e617c9dd946b02064882a45c7830f0219bca4558ef8d2612e415257998d8a101c3959798acb308bca4356378b5a16fc67f433b867616229cfc36d025a4e9c37e939ea76359649d89636954f18dc55358ed8d7a1e0ac75c637229d63a61dc927eaef75dec445527586c25df493a9600aff346fcbfc58e7820a617aaabc7230d3618fcaab58e5a4a6208419058e38d9217043be56c78b7a5b1c46758cf88aa633aa33c72128ce60f2c70c8f5116e5992c6fd1f325d1353631f86371a99637636a84c4b1b71314c6cc43d0839635e1f48520a67b1a9c2c686fb0dde4cf49a555538e3a554ac6ac5710bb55d46b529750acaf1124b2b58d39e2e05ac7e258cb8b2a632ac68c31b0e321cd2c67c6c92725633635e9392b1971aac8de58c98f2e4a12c63c5d7250963162d898c38e52492a477c4d90d3617d4477875eb1830ee4c0958bf8b2e5bd2c5ec7210ef962ee08285d3014a0ed40cd4c11837a47825f6cc11035a2fb2c5cc3592a852236282888cb16f1bcc3af49d3803e008c0a547f1898a132405285dc8fa307f44e9400f8fa21fc400758b584c65ab2c59c0c105a162c61c194bab15f114c3558473085a512284cc3c9213162b6044808b2e025ca400e805b01de3d32c55c0c505a562a610a82a4b14f0074c52c05b01dd628e11f93d0adeb13f42dd92bca58f5bd496393c8b14304e4c4fc5910b52252aa24c595289162760728526b13722dc4165899ab5a000c0f7531d8b764c72c4bc5290a0e0ffac4ac45311714cc61d09330b06317f4c1857a586ea5e921fac6af07e95c5e1219716a7f316ac9fc46238e4e188aa09c75528255ea634697a899671a6c65956f385be5bcaa13c6a5284d624e229858d08e56246bf680c1033523661b2835f174119ce444888f11b249ec3398338aa8b02948b3552d8c8e5514a96988cb11f225c2fa588d8d7e1364371588b8d761b8ac44c3e90c6a4dfac43c2ab1581621663e86471915620e1178332a4931a7492457678d7e1364bb3588187ba0ffac3fc4d90dd161f626f869d0dd161ee35e86e2a78318ac48088a3278217b4aa255ad822256b2c3cc4db093d216642c840aad1704e4b45587783661842c3ac7530d9608bc45c542da85a4562c39c753045a1a7c45c585b825a2a2aaa2c7172a895fce45197f2992b136426f8c949747137c5d1584b8eaa612abfbd85b0b825fdac31c6d930c561c609c8c64b0df1b64a0a56e38ac617d2998d331228a5b8ac36d27b120e20bc90784fd0b7a1e14c35c66d0b1161a68d98524b0cf16ac9a558658c7e453ac31c0a5053d618609c973b8b2a5cea338c1390ce1617e20b855cb0bb16d426c85f4b0b71b242e08784b0b33d9c0a894a91e69615e11a829eb0ab1b4c31758538802127ac28c37b309f08ac155974eb09b5b149d3584b8db2) (q (ReplayFast.packedGroup 6 0x4e42c4986d2ee11ebe1b283df82724f52013c3df1a7e15d460a8333241e009c3598cab0f5e19dc67f47af8f5e335cb2d838f0aea30541ef8d3f004e1ab46958d390d6a2c2c63787b117951ebe1ef8d3f004e1acc65584530d5a34ac2fc8575182a1ad4585822d1a721a5c3a986bf225a23243d78cff100a2a5c9768c6e900b5ec45b882ab24911ebe01383df1a7e1acc6558575182a0ccc907867789fa6182013c333241e15d460a88c319ae11544028b71004e2a5cbd8867719fd009e0138b0b07be34fc4028b710dae504c41e846108be230c66b845501ce1d544f087af0a0a277ea51871293bb170c2c2483d900a2dc44618cd718de0ccc9078cab0b2a5bd467f97b13229201669c88c319ae31bc2ba8c150562201465592491192450cb018bca900b31bc2ba8c15072208bc69c88c319ae1afc22a875313be2774b5b926b1a5617e434c9129225a20b441e88051192573cc41526b804e2c2c1ef8d3f243f550c8b6c269229144a62fc9714982308bc9f792dd2251230e637819d24d522ee1dc97de8f5f33fc27e8333241e15d460a813b2c6e1622013c02718dd19de27e85bb02721622013c0270cd219b422a8cd7290e15d460a835d045a0f7c69f8d392db219dc54b8d33225220b43ff88b72a5654a4a9a916c8cef34e436a94870aea30541ae822d2db22a5c894882d116e230ca94979116e1009e2ba8c1506ba091c1ef8d3f18224bb454b921f1a7220b41dc96d90cee17e42fd979b1a5634cc1c896c316e25b84890802707ba5c1a33bc2b50d3e15d460a822d0ea619dc45d96ff0f5e34ac31a86371a661b3ca5f862f16e207741c88282a5db15d460a835d045a0f7c69f8393225220b490fc8b70ffe15d460a835d045a34e434f98732a5654a42fc916d837a18d48f08d2a982334e4608991491771d4c116835d1175304635f86c10d76335c5b897b91a6522ee45d96ff0ff218d4608952a87bf165c8b68a9707be1d6c90f8cff0baa63028b6c575182a31bc1b08333241e04ec2cb916d24f623e43b187650de65c2a923d2470671199e37f86f10df21c04333521f8666483c90f5273845e63c223bc0c7099911c623b866908e123eeb01989b2f8123462ff85fd0cbd0f7e69c8d410aea305434d86bd07be2c2c116836b18de0e54459c8fb11661bd4a4b48b3a3ce1bbc47d43df9a821a6c2ba8c1517965a1c1b3871d11ea23b497688b722462dc411a8c6f0d7a1a6c2ba8c15072a48749cf88b31a650cce1998d3f11ee34e42ba8c152d0e2f2a199d6a51a722414468882f0aea30541ef8d410d7a31bc1ca835f243a0ccc19a98831a6608a4335812d16e222ce93983b5152d0f7eb528d3911a222cc4178575182a31bc5e5835b2c062dc4b8d8cab0d664f6c54b97b1077633fcba5948719ae5d5435f85a51a2e04e419c82290cd608b49398b0b1a660f7cb88574bad4a20bc2ba8c152d16345ab8dcbcb18de20bc2ba8c152e362a5c9edc39327b55c6e4178c6f0aea30545e5960316e25d542d28d390d3a5b64bd88cd719fe345c26a84fd0b2a46f2b88d14f0c6e34aab5bc57506be3052b52c575182a0b5c5e555cf85ae1b0415897c12f6a0f4ca398283086a080c05b81192b9d522e34d87608d471a8c38d85930ecd188e2ba8c15072a188a8e9d20f120a223c93d8395291521e6319862f07c25b7a1efc7571a6617f44f086d7076e5d5411a869510f20a7415282c9097601e4054818d062e0c54a5195b907bd21e636b85fd0eae08d434a8d1703e207743ab84fd0e5617f44f096a524561c4c17094a324420fdc66b86130d8a101c8e9863510f222b42af920931f21482b52c9e103e25c6c0fb81ed11ca0edc5e596a52e221ab43d156a5803a17f436b87570aea30544f086b12d6e1a54b5294150102488469c84f118de4dcc6558cd71a2e13541ad81391fcd5c6e2fe87570d0208d4120922b0e265c1c1fb94a2a90f15d460a839324d75b6454b520d8d36508a462c21f03a915d62ba88c5289915d6c8c83ab0ae9387eb1291ae8aeb4834c8c88c50aea56ec8fb8245010915d65e58b711c3e3504365926b241a2c2c63782a904566464462857513c20b748fb91db048a090c67f8729301e240c3ff88072dde5d3c1418d2b195607741fa971b0629387ec8c8d170ea20ecc5b8926b241a2c2c63782a9045615d4c3583192b765b64ba58cd71c3e0f4c41e94870d3e34e2c35d9191a2e0ecc5b8920d161631bc154822b118a15d416e91db2db25cfc67f8cd7061e169427e84550d9a0774141880524125bd49e8c1530b1149ae9068b0b06ea31ba462c8c51a2d49867d5816b1df9231663792611a8223141d99914918b231469f8c6f24c235042ba920d16161d6469c82b527a21654655926b2a8652b41a1834530d60b34c87991182b63d22c87d18d2af20c42c35c6d72472518cb5682a0a7a348345858c6f1a720ad42ba93d130d65ab4834586b918a168469f53d1a41a5c02462cc6f24c23504095920d16161d6c2cb98130b4a231447692350b0664442c284fd08aa5f52930c9e124c217142de8a9719fe04fc0a091f92a7949ae5e58575241a2c2c30185fd03b234ac0e18df0a4c31de493585970b2a498469f526b8aea188c47f92090ef204ac8fd85851a7e114c930ccab244b1e849964623a4621e0c3c0926519ae1b2c3948d3316e248cc67f4575a4d6) (ReplayFast.packedGroup 6 0x4f24304858b31ad028e05197110bfa07043cf87a101ce4ae439e856b18fa2ebc57482b7174115ae0e0879f01ce5c442fe85ff035a34bc69b8bcf2e5a2c3a0f6d5b51d65070605185fd0bfe220432c93750e821124acc80a30bfe17f4440865925724dd4222929d087e108c39687410c6a07b4b888d2f13ce34dc5e786990d763ab47008e972e5a070458780e71a86530447a88b70dca0aec08d83c90ad639e429c83031b7522060f697110bfa17fc0d68d2f1cee34da15bc1c31bfd07b60519711175e3afc63985fd0bfe19649ba874108925662051c5fd0bfe23c432c80a30e8e112c32e821f2b3a31cc0f695970cf61dc46488eb50b1e319a0f6cc7303da3a8c2f88eb483db146c5d08e011c960bb46cf40a38bfe17f447886590e76353c39686352e22180c3cf80e7118a028c63e8c85132a264c5748ba10d321aec0e194271bda37ac6fc884d023a0adc10588cb236e10cc37140a38f3e028c3b68d4f1c75028e47885ff0bfa196439d8b112b0a220438692af11e2353c2ff85fd0cb21e7c33d877701ce4c4405188c90ff61cecb88870f04320c3c58a83a9180607b415a8abd0269300e1ac80e7161e5e4c60c4b15962a23c46a7879f01ce17fc2fe865926221cec58c81ed18052c564788d4f0f3e039c2ff85fd0cb24c4405188cb23ae1cec31a88810d061c3c3008cb90cba08641878313254e0ed40808105163247e4b3181ed100a2c5265cc8810e1e17fc30180650c7a04048fc8cb90316027ca9b4cb980ca18f408288f1087e11246a785ff0bfa19643cf80e72622028c46591d70e7618d4341868b0d1a132458a81ed1d522c640c782a0962b340c69b914f19b52c462fe85ff15db017cb4e4abd9a9e23c434685fd0bfe112432e8219298a618c0d18a1283db38a42f78e2a814717fc2fe86590e7618d444097110e1a1c3c588869915da5f0422285230cba086418980d123f22af469b8b7b311a07b40518ce6957b2c4434c97c12a6a2af403681ec962317f42ff8b112a663522576c68b0cf617fc34c8cb915da124426886e30dda1aec15a8b1499731a6465c8d37162a137c15a86ec99731a6435d95350dc6137c5874aed997254d4576531191e217f42ff86590e761c3429097110bfa31f42ff88f10cb21e7c63980e715d21cec6a7863511021c3438784450a46197410c831301a247e498888cb109a509c5d053118bfe321435d85fd18fa1a64372988d055631245a680a303d94abe92a85209aaf17fc30099029a9f17fc2fe88f10cb2088c967805f08960b4c3a380e70f3d23c6b888d4f11e21e825d7c5fd0bfe31f431b8c8495e72d341558ae891e35dc447887490e5a1c3c38385ff0af215c499297271aae39246ff8e95005a081c57995e11c6200e472485ff2622046405c8c85255e3162579d7271aae5dc46ff88f115e62ba40e18ba095e75c4447887490e1e15c438385ff0af24c94b938d5715e61a0c3458baf09ee133c98882d3042a4a9c2ee4baf81924c42579cd7d1d2a1a0c34585ff09923a8424c8ce718922bccb968baeabc3578416657278bfa31f40d68d2e9a43169c6904d57ae2217fc31b98fe9a9f17fc3a28ebf1a9e191c31b8d569a9f17f42ff97271a9d5c6e3708e3491e3039cba380e70f365c44ba588f104c65c6abb8d7110bfa180caea81d901ce5d1c3cd88f12e971e6c2fe85ff18fa321431b9830ae8f1e7c3a255e18e1e57820eac5fd0c06097c10d81d4ab6f56dc759571b8e8a17f475f8e691c960f34c428c8eae2b1ddc3cf5711991606b469e570b8886148aaf2c0d92bc95bfe2fe85ff0cb20864b5bc7472d4b112c32e569d80ba19720f6c6830d1a07b414f568b888e13dab43c5fd2a791ff611587fcacdf3dbc7a8827d1d9558de229845518494a3e223928eab9f1c54a36555787320ac4837552b967e0aac56d5505a20e17ac88b5497a22217cc883545da8ba421aa43d7a92a7951761e490d6a82f5e741a853ef871a44f29f3c15b1e8d4f6e35886510c294f562f885ef22011d9ea2e876697bb15c42828125024257bc2ac8bdd082246ca9e5c4fd279543c68818f11093243c29decf0b093a43b29cfc7152aad43de88590f709323c5a9a5c6d508ba133a9a3c58f311e48243d58bcba6961bcc5e5533fae82222a976c6c931794b764b081ad12b549e6367978ea4d711549c943c5887a111c26243c1a48220c4aa243bf8e2a1a6c35e8721078a49ac1df83c12a5d49ae1e287150d361af4390862b2dce240c1e59504878b1a6c38a83c52c01492636981f710f2504a8b9c37f291544b689685b10b7a3452896ccfd0b5633ca780c22b24f1350635881cf2d3934fe01e80410ab934e616f87129a6715c43d14d2b808259ba68bc7a10ee133fe16b968a990f009c0d68c8699af5dc48b94cab88a64ef242cc85900a122ce36588b298df1ca4c364c15a82e4e425e5c593268d2dc6187818106252c2e38e933e952f059478049e18cde1e12461c4fd2e8d20f68a28338906310ec20e4623854e0a6a2bac72b27cd009e0138d1686671c9c3c240278aea30540138d4118de0e5409c8bcb28a249ec48388311a660ccc67f86230b4a17142e08a9719ae1414c73462398de009c3118d4090632f2c63780271a8215d460a8395027220c4a28480588ca02842674333804e3504199920f0aea305463787b1872a16f439484fd06be))))) (q (q (q (ReplayFast.packedGroup 6 0x373c2bf868b0e1a01ac6c7867b0bfe180c3008179007601b4b06964b0052039c24880d11b5a639c3e4855d087646723e4cced0b3a33d20bcc4231b9e03ac341868b1ade05e424984cb099e10ec15b852b0f9252446d647c98e1a178e462852082f335bc0758e850e1a05e429085e30936127473f8e7d088e23122f1ce8501d63a0c2118dcf0afe179466341798846373c7428d6f02f203ac741857f0e1a17fc3008dad31ce1f245428a7b0bc6155c2ae8e7f088e106a3e4c19508471a2c3868e8500d6363c34180d305965624037803d00824bd469f814b1b5a133c16798e7198a26b2165c03b2e4d03ae07582bf857e0b0e24385a2857f039c2d09676856f17fc3008830822b01ac28d8d8e81d73a140358d8f058603ac6e78169022a36b408684230fae220c165411580d6363c01e80d123f201b40358d8f01a200f48fc80690586045473f8e851ade587c3e0851b034a21f415f8e8081d70b0c73f8e8500d6363c069851b1d02046c15b82bf10f61efc3e680eb007a57948fc8d6f00d2587a075ce8102363a1407580f91b590b0e73f8e8500d6363c2f382c28f67126c5374423819e639c07a411580d6363c08a811b058504567428e7f022a373c0b480bb00d6363c0d787e110fa0b2e15f82c38a363a0215fce7f1d0a01ac6c784330ace639c15b80d11b590ade742806b1b1e1a0c34585ff0c0214acc7385311b5a39f401e811f08420adc8fc4115817601ac6c7851b1d02046c21980eb035e1f8443e806b1b1e55e46d698e70acd03ae0b781731b5a35bc01e95e480d701ac71e81150596108c71182c32b7e0f4405c815b1d065aac73f80eb1d0a17ac3d98e6d02ea63dc0d740eb859656fc0ad8e832d56108c71180b900d638f416181150f923a04b118dad019a0afc07547c981ca1c342af85248f67056472795bf067e051c2118e23017201ac71e83d12b7e04540b08181031206bc6d68e850fba0334c7387cd2c55108eadf8159316a393a146c03700660a32165c06b1c7a082c1038e232baa37ca161c06b1c7a17f430182ed05d637cc727826903b10afe06680351cfe01ac71e8115005617fc30087c90f961f349298423084e39f4a5a841c851b35bc7048281842a0a3490941e18bfa17fc0fd820f1d0e112432e417b8eda3a22035d5bf00d6056cb558e8282ab0a44b09406b83c21fa4072802b0e1a1c3c30186011cfe1ecc0bd8e09006e4c940358e2303fe044c1408e6d02aa09cc13d8d6f00760afc05f806d00525a7405342bf80d6388c0bd8e09005600dc0f087e9264a07fc0898e7f0f660a04736815504f635bc13980bf2c25055673f81550f661edc40687c10d1619ec16182bf079e091c7448e4f2c1a35bcae98dcf2e020cfc248876d07110a060ff803704f20f249ae815585023a22035d47f1ade08840f087e902f6382499280370f6600ac2fe8603292a03146f981fd02aa098cc5a82cb1b9e09cc035811302ca1edc3e0809082ab180c2fe94951be605ec70481e10fd2393c22682472ae201bc0aa8dcea8ff5ee40ac8e4ea64b39fc2fe8603017a02dc7118d6f2f725254c358e4f1be6091c226417b8f6639fc10b921302f602f405b8e23051a35ba3d9c4230f6505ee0bd83051b5a042c1808e6d317a00ac92987d328fd05ee10b921304e60c0473683051b5a17f430195f10fa61f0c9928e23051a35bc0bd809509261264a4a8e7d1be6355c1048e86a64b081499241e18f9e0784af8c305060236b4736947f82da51da3d9c5fd0bfe39fc2198e131d021d04b1642818bfa17fc370988f1d0d078670487ef0f660c0cc4d8e8704060a04a3f81e0850339b4139828104f235bc7118221316551fe0d89325a57237ca2a9c4bf0aa610823d9ce09006e1fbc3e7802b0e1e1c1c2ff8dad062e042c066947701ee14acc6b8e2303fe639c74295f100be02c4c3993250f6635bc73e827b080a51faaf8d5f102d635bac39c70f0e0e17fc02f80b101864c94c4287b2abe302e40b187b31b9e5ad473f95f130e5639e29585ff0c0214d429d8e8131b239f2c6bc16b1ade0304148961302c6373ac5ec037006a38241828dacb13717f42ff8e89311f1cf432c58859cfe61ce2138e7cb0db098c166586b80da55c2bdcc06d235d5e7610081e0af3731740e18adaaf2302cc05c8d66adff5bfc3a257718c7218dc643574b82c605946ae5747807600fc15255338dca47cca455291aa6600fc341868d075e4a44a99c70f2a655c9e301860100ea034c014476782a6053c3b3569d8316038aaf0cda51b7218746d74b19ab12014cb444af396322bcc64555b59a5e18dc69e559daa6e3a32a3ed47d086e10d474c547da8fa3aaaa7ec5fd0c0253f2a9bcea10c3a383270ace151d7d183e350871b0c1e4f22a9ace7d0c0e37d270ace150c3a3a5aa99d2af2e094dd638685210eda0e32988c2212e3d380675f8e890c0e3802957c13f028247e2611cc2317ea0db46484e77818a392eb1c80849bd71cfc2904dbb8bfa17fc1128dba9bd3558c1ff4dbb888a197a6a7cdc507a2371a6a4cda102d6357a65cc21903f1300e52e81ad1535277622a89dc975f484ca4e4b15835a34da55ec48307fd2656386852691e33a442f88e8c918b17fc300854b083922066f486071c11213638785ff0c060c44145949c8ad71cac31042b78142132a0e0c8c90f56232c426870d0e36) (q (ReplayFast.packedGroup 6 0x1cc401385f32b862704ade41c18e9217f42ff802b1b2e1cc40e0490d80d604243a480331632242e6f58d7491070424035805111065abc6cb880d829e27046eb464d8c9a083410782091c2e57546f6464d9c92082c1038e312baa37fa10bc06b0a3e04220e0c9f72ee227ba0abc22524a904d6341868d0bfe180c10b81f923220c0406493a2821301ac55e8109017602e47368e9b1c4e01b48d7815d1ca5042638681090a4504c60988ddb029e3662098c15302b6361208ace9b02b63652084c15700d62af4341868b02120b2c4d695890082070473084c908d204546be8cb51b5a266a08ac041135a36cca3e8135022a04c43228875110613b474c8e8d1b6214e42b34645806217f432686390c8a2434028464d806217f42ff89eb121e193402841318bfa17fc323863f13d5045602089ad1b6651f409a811510ea220c2b68e991aea3a3c24c84e6822b1a2c3418041099200fc01889ad1b6651f409a85ff022a380c028890b1222243c6b3959c822b26b46d985fd0c065254c5a8d1f101a01440ae802d1bdd0426084806b157a055c08a92b92af203bc06595b128fa04d4035813113e2054c7538dfb1b6a57d40b1966693e317fc6eb8dbf1b4200b4104803503de14ac29c925f1ba1154e4f8815302a23972201c03d0aa5045673f815700d62af4a3e81350bfa180cabc81150806076413489f19bb605746e444039cfe01ac55e815728fa04d42fe8603022a054c0a881d904d23972084c06b157a055ca3e81350e1a17f430180610212148c0769579231656940eb81158262100c40681531bae36fc08a8da0901b3a9c6fd81151b69100e711815313e1055e2fe860100d611141ff8469101a2af409a85ff02ae046c20180412366497cac484930a561f8c74d81531ba51f8e21984e7252a159a201c06b088a20343f18e910806015cac481531ba11f8e0ab806b088a203455e81350fc6100c21480390236015c0fd8225043e088cac48dc51b7e353c016957503de05842958539023e36823f1c157085200e408d806b088a203455e813502a64a646fd802d080607ec112822324a607bc73887e30a5635bc0d78161023d055e035880d1d4e055cac481531bad3a0e0b2966c901f203c15e4e8182c638226d9c11b021a36ca712c53903dd359e3708d6709323892705c039006e382a73fc11b0232390a73ec1fb2426347a736c0bb2bb5393e015802d1b0d38f6341868b058a029c0c884c4996b3aacaf58e94996317f42ff8cb5196e191c6584e239bae378c3988dc697b31db43d14bd18bfe2f445ec97710c8e2f5a704c0cf2b5937ce39e8dba9bd7122cb254de9844a469a5ecc5ff17b22f426e7d5a7004d227634c889c9b5b3a8424c8e949b1f124c2da97e499c7338cbb88cde9adf3a9c29c8db499eb1c342fe86012e160ffa666cebf2e363a8a65dc5392b5932b636195609947328c663859719b1328e2ce859119992c663988026957b17f43008441157927ee7578e910a7636d24e3ccbb22c917b62f68e9f09323a4a16dc2db138e14c429a8dae938f3a3c29d8db2938317f4300806f09164f84b2f49ad807a0364ac348c58bfa17fc96748318e761962406c70d0bfa18042228de88faf1db42d147cb80b613da3e4cc930b2a331a2f6c49b093a3a32191c43d11890ab62b3887b0f9a03e20e0c70d007a01042ac417b938227542c789fa82f308041914115abea0ab2075c1272c7d01ae74487cb022a03ac013879700d6534439d87c91d0d03ae0bc87d700d701ac0bd82c280d73a240358e7f0f960454075878b1cda17b4a6885a308d2162c74084330bfa17fc2f9811b017645d42b6887f10aa139c35f880d12ee25e46348c6b18e2494c34c86370c1e070410286e4901b0f0c1e48e4f1c46098c9ba45ed80d63a0473f87cb022a1e5c0bd80270bda3a0a035c7cb022a05e40358e890f2e05ec01387d78b223a0a3e5c5fd0bfe1cb432c8e890e5a05e474387cb1d0605ec3d1406b82f201ac6c7868b0cf6146c741849105191f2e2c895a6822b3a2408a872d0f41154e06891f8851b165c2c8859519590786248964b0991045608a87a11d11045608a8e890f3e0a3407381e11c46213411098aa83c31c341e783d11c9e38f43b68dea822b07842a98e8702f217f42ff8749022a3a0c2c88c6918d618dc63647c982f201ac6c787c90a363a0a3e4c5fd0bfe16442cb8d351a5a18dc69d45539d1201ac6c7918d1b9e054c0a88e832282393a146c06b2af2363a0f0ce8902ae1a0c34585fd0bfe1cec39e8e811c7a04740f08e7f0866154c71192cf087e39f42f9828d1ade1324af1428d9cfe02ec146806b1b1e5c9c3e48dcf236e05441038e4f03aa37ca2a9ce7f01d617fc300820b017a1f2c6b787c9236e00e401a8e7d0aa636b23e5ce7f017a082c01991b70f934a6494e41e1823a5614588815701d617f42ff8449231245a40f084f70cba39f471184b3043e00e42148d6f253a02d48db417980d6363c0bc8e830f92168c28d8e810f9617cc2438e7e8f971f240bc85fd0bfe34446898d190e361a849e488f5114a182431b8d148f9305e4741817b81ce01ac6c78b1902f6373a211c4872ced05ee0a8817b1c9d05e621189bd00d605e46c7457f8b361674651442380d6363c211859d138e05e6ac48178884701ac6c780e7163205e60a98dce81d73a140758e830846) (ReplayFast.packedGroup 6 0x2fb409e87ee858317fc300969a83cf042403680f303ae079a08ac0f300da04240eb811503cf36e46f18403029e367208ac603021217f4a4a81d700da00ec8fc80cb01e6124c25984af022a02c4160816903cd0b0614080050d061a3438785ff1b8236fc6d08dd12c2a06c41d2861d10ae1e541ab8dcd17da1fd4051839f03c5079e30181090bfa52540eb806d007647e406580f3092612cc257811505020134058800507d21a0c19883a50f2a0b0405180a704e6103444095352c2a18740f3440d8bfa2a1c2d58a90874b062c14880a6866300142fe85ff1b465784ae586072b5e3472160c06d007647e42598101032d04f6002802f0bfa17fc0d886070f4a04f468e41158e1e0424140804301620014017868d0bfa17fc7088dfd1bbe36dc7498eb9036204541eb86070c3a585454e8d1d10a2062c3d28357027a306a0ebc449118904560b08167014e0a4473a40f381e605840b1816f293e12cc6ef40f3821201b401d91f90c0617f4a4a80cb2b96045405881d70156124c25984af0196012c079804f0fa6214c0a980051bbe59246e841d78c0604242fe949500da00ec8fc8281009a09cc16087d503ae1fd46e096751b7d0b06065804b01e5075e084829104e601b48d782810c0617f4a4a804d0faa20d43fa82c103ae37c4b3a8e0685833814b3a8dee83af0f0c19883a4822b0424140804b009a02c46fd8e0f1bb606c40b18115015609cc098c7f301e50456078804b009e001424984b3095e27ec74880f507ae1f4c4298408821302e405d97911c4e01b408495cb1c55042605c9791007601ae0ad81531b1256246e2400580d6001455e840c800b00144d68108800b01ac55e82c102b604541608113005604c403580050a323a6c7158db50bd600d4757819f2b3623c421381d724a607b63e9947683af17f430181fb040a075c6fd411580d62af4273856d09ce103403580050a32147467a82c1022600ac0988469021204540ad89ad086a38ac0f68db5041a13b401a92928adb0b0403580050a32056c75944e7800a01ac27387411b75139e206806b000a146416081130056110c2fe85ff0cb22c4432e873b0ae25bfc10f925f1c16139c084815b2d1239146fd8e0f1d22091c17684270fa1139e03580050a32147408a440d826202ec05c8e26858301ac00285fd0bfe0b0492f85710cb201ac00285ff0582497c2b885190a3a3664acd8d9b0bca009cad38d9c858304c403580050a3a362405c85191b3233d42348d93081a36542f8842709ce13b44378109135a360c08682c107a2362c6cf8df31b3a0834a6192b91c9d0b0603580050a3a146467a8d93081a04244d68d83021a01bc23481311b1202e46ca84271b3217c427384ed10ea1f944398811035e05840b58d5b017e029cb068273048e0b02273c13100d6001428e8d890bfa17fc3708d9f10623672206cabd00d5085eade8d948383109c929413180d6001428c851d021262d40988d9902ba3632098c06b000a14640ad81591cb9042603580050a321474098400580d6042400284450bfa1804ae440058bfa180c00281c11d56103410694951c51070610b8005038201ac08494fd28fa17f430084e70412122c1ff84390a6e0c0418292b91b0e37dc6f88da31bea17cc066816d197514de2fe86031c06525468f44e7842e04242738d9c82ab03040aa44e780d6053c4e08de2881b3aac1048df8800b01ac084851f000a365c035880d02110016002806b021253f42fe8601081a139c1ff805f029e52a495944e780d6122c084440d800a01ac08494fd0a3e570a002c10900d653f4a3e81c1110618042fe800508d2147c273864507fe018c02f840d0c9a046c18c86830d162704b2580870992007403485370056053c3db81ef1ba2357c3e0852b0a7258746d08161020d14de08d85fd1b2636146ad84991d061f043e3887d0f6e21d42b3856d005a269427585370e5e4d22322c40d023601aca7e890f1b2a00ac0f744e780d653f4b258e6c800b01ac08494fd1216042403594fd28fa07043268883000a139c322490d81825aca322c06b29fa147c2458d951b261264b258d5a89cf042403594fd28fa07043268883081a046c015805110ea122c0f7929b121e1cb4276863f1961103670583052b45001608d806b29fa17f4206890d121e139c437887510fa15b432280050a3e364c015814f00a2374401995a32bca35c2002c8412986001420586391395243e295806b29fa3a3429885391d3e36c409095fb1ba6053c28f8d94921b01aca7e890b816239b4036965e881b046c2b3887b109e242c05d80b91cda3a34713840d050254da485c56710fe1f8caf68e8c910701ac08485fd0c0210e4ae4464d823601ac08494fd0bfa17fc3008ea12b1602ec32691b30872497c24983ff0a5611a43f1464d9d2a00e4035810929fa3a8405d958b023651f428f8d9d0056220a0e0c06b021253f4a3e85fd0c0239fc32681c11d563a84ac580bb0a3e122c6ce83ff005610e474a8039110707bc65a89ad029e378a0e0c06b0212193473f94fd28fa17f4300851f0382390c7208d8b0be602ec245802b07fe10e471f803903de14e46d3814f135a371a0e0c06b021253f428f81c10c9a1d2473f947d110600cc486890b0be637ac6b94883821201ac28f94fd121e3a646cb80bb1382220c0a792b2921f0424035851f29fa))) (q (ReplayFast.packedGroup 6 0x1046be8055002e1dc43d080ef1b0714142b88522927324e40cf89e89afb19e433f84c8851707fc9b6828a9aeb010401e85710ab135c608d81190e6d27269c6873b26fd268e29c8f0c87df177c4e483ef1ae224b44de89a3112611546ba923111fe48246be8041007a05ac6bfcfb509323eea6bec9bd125a005c00a803b007a3b5c0b18ee50b12053427d914a9aeb00ec01e817102da3b5a6b9c9270b1e24da6b8cd71124e068c4ba4d7187de35c44b481a3124527262ef89e9139226ac2d48d718b22010401d90f09adf233499b93409adb130c25d86949ad7048406e82fe831b5d540c6831690a746d492147c38926363cbf285a9151d10260b180f4801b1f0c4298093001a10226b4c20504f259d2194c329061d359ec1085dc9acb12fca4f48bf81b2060445f4d638a0a4b4a6aec5550ab204142ef4d4f80be017433048af8e4a1afc203863f0c3e22bc24f4d45862a506c1884d1f8cb645a2683c0a50db20ebc9c04cf58b8e173453d4cdf8d321c942b1952c997713f42dd85972ab532c65268a49196229748fa88ff2412293c2ca96f49963295c5268cbb1962294265dca4d111629444668a4e996316bc34e886b19624d0452a4cb58d7e22dc43584d5275532c626f886b116e6234c7e8c1b88a21afc24f4b37817a07ba596c3252ca603e258cc4df119a169c91a88952dc52af634f822b0556093253fc363045a070c35288f50ffe09424fbc139067127c63859283248927be0fb96d72491272e0108025029527061e89098934b030ca58499d805a516a4cdc11101e9265626f84d517fd2556b9490868b0f20bc93d920f11f2161c33487649223019c94682230e8905f60649169251a1d1208bc1170a6a05f42b392c311b5243ec7094c092170c04bae48f185565bb2471c3ad070d231626c840721d922d627e858691670e44a114883875a4b52440c77110eb1ad41c2487385ba0c5a437c50f22950426084908f05de3d6a42bc22b03860dec8ac48518ea245ba427c365109b0b5ca4c410985d20422424c367106b0e7c41a4843847247da41ac22f116520c692591d93085204631a987a901f44943c1480d8d7a1b923f9c5ab23a6619a3f7c2a723bd1fa61ca950c8fcf08fca2682dd246607dcb6b91808fcb1bec92547d1863654ba3e3c5f925551e9627e81390b051e6e34d87648e7349bc33a94108e5f1a9c9b4465d8e22149a326c9550b05191608c8f588bc7029436c83b505420a6c34981f7078115b69bc873889cf00fc01e8711062d113601f803b0d261a1c152440d881a24942e38922881b172c2e6899a87df0fbc2e285cd13390fbe49185c1124d0e9640781ae866310e4c4042c1827e0b94b82428b84f60af2140c6e1086a4d720f3c05d00c20796952808483c707245a68393166d07261d0839b1659071e3aa8759070d04f62898712822b095c9df410985da3d92079c01701dd013e0278004814f165c688404f87d22652026c00507d25342025d5d70009010e08480bb008639b4bdc803b00da0a047298e0d0096029c026804e814f180c2fe94951bee56246ca844d048e5ab2027c0bb0086042400286030bfa52546fb804f0c0e3a847368281007601b48fc80b10e1a1c3c0718317044601b438685ff0c020a440538e3d0322598c8c181270aad012e05d80430c0604242fe94951bee39b41408e0d036200ec03691f901965ee4025404f8176180c08485fd292a010c6fb8e6d050238340d8803b00da47e406597b9009e012e3f3804b1b6201364d684031311012e025804d0162538a027c1b1009a071c12395708087180c08485fd292a02cc00285ff03ae010c6be8d630c0e04546b881c901e635d4027803f051635b40f189ad060a357c3a48d69027a059c3988cdf1542101c0828d0683c735b46ba8d71000a1c342fe8d5d0ab214e4424816d1ab629fcac48192809f02cc02180f3022a35c4002810903ae35f430185fd292a358c303804f009a02c46b2861d027a078c32788b50fd24c4412396ba83c70884341868d0e5a35fc98882d101ce0a941db879a827b35d46be85fd0bfe1d246b487311a8903ce0598043022a35c4002810903ae35f430185fd292a358c30380b10bfe111c0f1813d1aca18744f580f283c7111c00280b3008604546b883d70212075c6be86030bfa52546b18607009e02c401e812300ce08546b2861d03c6212c1f741e3836201340f241c9800a02cc02181151ae20f5c08481d71afa180c2fe94951ac6181c02780b10926078c01e81c9088e048c03383ef042a210c6b2884f2c2907260218603021217f4a4a80b31ac604540f189ad092635c400281d71afa181c346870f0bfe079c18288a11aca35ac1aa96150c3a21445f687e903920d8cb5d41e78166010c08481d71afa1d240d58dce83c7124c0598d71000a04240eb8d7d0c0e1c342fe8d5d03c6111c6ba85590a7206ac67c41e38166357400283d70212075c6be8607009e078c6ba85392c0a10220f1c0b3000a042402680b1027a3594b0a861d10ae1fd4a3d413d807e03ca08ac10901620adc21d82c10956565c020800507d21c342f1870d0aae03ce946884c8087010cb55800507d200ecac48994808700ec03691f902120a040eb86030bfa525402180b10e1e03cc08a9263015609cc47181e70582040406580050bfe36846d18da51b5e57840d883d703c6) (q (ReplayFast.packedGroup 6 0x44840fb923308262a0c1da85e3014a5b5c50884cb046a347a04fc5a90b5a16ac6628a7913562d7c1da8105224207dc369943d082a528c04f98248f4f2dec6868aab3176339a333c0370f4e27f2238c8610ffe50b423844958bea5ef437143d3919a04e4b6442838cce08bc3a6869b0d820ac43b288f511da23e440388b71172458c41f969705065ed4be0977d13e60f4c05b849504064faa4b3c2ab1f4d25963a8989492a300ec05f8de890c703bc01181d290bf48ac1f347d9805a00bc0158f3f09163cea307c69b28de6312306c71d1b890bc64c18977131a37fc4c389710c1e263c3aa860d1ba225ac4bb87d90eda16844b28dc110be205c1ac802f000a00b4015850526161c4c18c82d505e225423ecc7d922d61dcc4be86b310c625923ecc797132616ac932890310c237042d089648c1f37444b58977005a00bc0158971130e1aec34d860f12fa15c45e58965268a0ff431a8df70eca23d447b88b70fb21b8cc46815f12ce04bc2f985eb1236174c8714bcb8d36114c6e684df10b6218491a88f530861bccc3391bd1bf2264a306cdd112d625dc4b8860d131e2f2c4b2802d005e183c4be85050ae24d625e5c60d131e114c3538dcd10b6218491a912311ea35a44c98bcb1bf31d442d485ad12ce246c4c3965b07665ec4b4a8957045e24fa306c9870c1a25946e0886310b625f4891938d0f2e264c6b4cdf924c918364c386b30ee21ddc3cb8359132637e49328903114a18346b4897c9bf316ac4b84dd192ee37e44be8dd11bfa18344c34dfd8b3625942c5889f224637f42ce898e9bfb1acc3b889870f2e63144c94dd192fa37444b2898710c718344318dc09ba337f46e8898f0d661dc44c387970c1a264c44f85b12a7537f6016802f0b42183c4c74df992ee37e44c786ad1bfa264c3cb87710b16261c701932d12c9380e6e0885b246a23344b84dfd9bfa37fe2c889709bfb37f4b47898706b2631448188611b8235a44b24dc1805e37026fec6c30b4225c44b28dfb88a64e4a6fcc97112ee37e46fd89651b9a470c4664dfb8eae163c395802f000a1abc6fb9345229218d44c386bb0d361d944e888f512ce22c445b845d0daa187c371869508021344264806d017e096c0424df992ee163c27e85a70e56264c3619393275a19a44768df70ec937363538dcc9bef0dfc4a84df38d864b8a6f8c1cf127614826f6c3790b2e1d926f5c06f028535a601786af07fa35a4858460d8d3218326e9d14f23fa47d26e8c02d005e183a6e6c02f08a6164c23a4dc786da23aa6e2c02d00560d9cc17460d805a00bc31b860c9b83137c2384dbb8e060ce26b4c02f00560ff48a48f7304d25c1c00f8023314a45e24e8c5970eca46fcb7a498393a206b44c147ed805a00dc3f68d6890d31cac20386c50b76115427e8869093d36e6146857f1a3136ce3ac81469b6304447124d878d96361a6d6c33f070d369638d92969b474d0c2c14da1854658226cfd8f32915367636b86cf03f13666223927c9b2f05c496c4d958b4e55726c7c4332599235e36088d6838300e40e041178866045a608c39d1821363601699069b13174cc7d4d878e525b1a6c2c7512cb1273e34889ce9837135460d4b198b1a2c626bac759314507261d181c88aff16442bf4d738ef2363a43cc68710f134e63018d3896531c748b9409b88ba026a508c6d931dd27fe2ca98ae831b1b5c0c647e787521f9a4fec1fd2ce927e62828d7493eb0da4bc949f3873a5e3246bc69f11ad27b63a8940493ab08f4b9249cf8d024e224e2c6bf30f11c5e38b8b2893871c74a8149bf8e425b9a4ccc449230d258e017962e929f00fcaee45e784c25ab20e0c0bb0381045e2f3811686ef0ddc5088a5a86ef253c1b083771409253e51d836b140d25364a690d902e23c5a4a6c17502e63c0a4a4c38106f20dfc560494786da4ce24a1c3fd229206f40e782f7313a24ee040922a92731ca4b67418d85be0ee411e81f1031a0a92497c7290e4e314ca9f915287df1acc8ca4011807601041f784c700221772475c12d24e5197e8d6813c8023004432f88df835a247a32fc19f0021077e0b28ed482f704eca12926e802300441f78939125a26644ed89bd007601046be84c70b4a1af40bd86d92d6211341c7978f13aa1c9c3c2914d0a0a278c6ba8d1682f726f401f894502f6486c4ea417b87461a7435e84530e9e17ec4758903229a61d445c89e312c208acc58893a802314146ba83ef08ba48fc0bd80410076132436886830d7235f424883e92d6224e426385a5092600444978933126224d49788b30802314146ba852b0022077c4a68947307a4bbc59841df8a0a35d402c80570cbe508448188a503be27ac59889f883bf508447f91432412240c45b88b1114a14146ba803b0e4e237c4df89f32266077a46fc6990c6e47fc372827b1e25077e598953d12c5004602c80570cbe010401f803b007a2524a7d89ed190e0e8c31c90f31e2644148258fbf11be109c05b81df021e00420bdc3ef008200ec22e84c90da235f424883e92d6224e426385a502f624b44ed894513aa0e8c4758903114a0154029805700b2141491f8d75139e2cc4013417b87de010401d845d09921b44b5889391b0a35cc0bd87270a0a48fc6ba805500a6015c02c894f0b1e270c4a192a11b0e27124a7c94f13ea27f44ff8d8787464f026c2c3ef0076) (ReplayFast.packedGroup 6 0x2df62ca983a96f7162cc1d4b798d3a137cc494b77aaf63baa5b3c3ad0f252d96117839f066d2c16389852107d2001256fcb0515bd2d8e203951f11152c160d68b0496bf18dca13452f8e4a475c451941d0c3e14bc3994b5d8d661ad4b3b90bd0ed242da5adc35d0de90a96369823f075207dca2687e72e3201d41524b55a4fe5adc3a24af980c64f72554c69d09be622a353c6a72a362332544d22103e25b5a538c09d0592615a51ac79f0e8528a616b87c68e6f158c945863f0e6d28862d885bd1a31104e0fb8412942312ac2ec49fd872a479c8a2945093e715c4013424984920f2c1748ac093571b0c35e8b7692fb031c12d892fac4a52e22cfc28d193e11a42cf8db8917b1644b6648b38bf6101c45e483f8f2e57f239bc0bb0e6e1ccc6b893cc8ef71afc26c849485530aa415a82ab16710aa661882a916a904c639381310ef6521c52a477b82621ca43938c5082631ca4393877b290e5ea44db914b026220069e191f682631c9c394877b290e33c445981310df604ac67d8333866616ac9d4477b8e4e1dea37bc22b08a65e9435588030ded04c6393813114aa1dee0d68a9282630e3c40097cf0e521c9ca438af918a20e641ba8131289a2d8a098c7270e52521c16e97a9229633c4459922f0ef61bf437786fb07322d8c41f81309167164467d483f82560e3c95685831112205c91596f703e206f49348b7090031dec39487271002521c6288d0b07322d8ca26913d02560d643d38cf090031dec3938aa914aa0e64510944d227a04ac1ac8a890f4f1bbc37d85971b4504c60988a348f0b1d943b186650dde4932140c5ab06661e043c1920f287104c6a438bb4801f0834140400b83fe003c3e080910012002c09840f982da03e2209c6d10c66104c05283b5054a090411e94a300520404bbf466d873e517a266c4530b2a1602199c5ab120a1e042d589050f06164426686c90cde1ca437e85ab120a5114c768c8706661de4a7d8785105e19b466094bf03ee1e9c53985df1f96434c1d48c008f4f04141da83150e7a435a336c6fb0b5619b42c084cd120a0cccc7694fb0d921b2c39487e724661e9c41f8c52899b16ac482833331da53ec36486cb0cde1ca437e85ff105e2d945ae84cd0ba6288c7e5953d0f4d1dfe09c877e8f0b06b44be85ab120a22cc3b698ed105e1e14571944117de33fc5cd478592fa16ac48298ed0b4230c419994fb11660d644d588010d5624bc3c28b9b0cde09440de81c318ee19448f048b38b1616ac48298ed066653ec91887810f061ca436589f3116524be2d5890531da20bc4978bef2a1a2e6a4f9c5ab066663b4a7d92310f021e0c37d87290cda1b2c2c085ff107e1e9c89e953d16c920fe2d591d306b605ec41f477f920a20bc19a87030efd27863818334935716ac482944531da321a4bec58b0b562414c7688f712fa26ac91887810f061bbc33286cb0ebe2df467492331a1d26ae2d58905287d25f62d58905287e16ac48287830b16241447b85ab0cca25f4a1a878092fb16ac48283331a1616ac482833316f21b2467298bb033e2aa2459cc4318a648cc5a3483f8bfe20fc5ae8b65099a174c511483f976e48cc5d547a7966a30049198c0686671b0c199477f8c9a0cdc37e89e08deb08b435e82b50efe5c3204fc09f0dea31ac3d38cd32db2067454947a7813e1bd463585a51a621e9cbaa8b6d0b76170c67d8a93290e2fb4bdb8bc68f4f1e9c04f86f50b4a34d401398c90f2e334ca6b85c315251e9e04f86f5107e1e9c0ce8c6a907f1694b6c809f0dea5d5441f85bb19a520fe67d8b6d1a62521c34d8bed18d622cc5e347a7813e2a4c37ac5a50d9e545437a897d0f4e16fc41f8a50934f04e42cb89468f4f1b3c91395150bfe5d542668a7d16c23014626813b0f4d25f637a85a50d9e54542ff975512fa29442df84cd189925f60ce897c93071414081497d8dea169436792272a2a5d545208a1f153263244d348b993062a5237ac97d0b4a4edc36795150dea22e491397551482287c54c8797134f2a544c3c02713075edc519497d8b4a4edc36795150dea22e491397550b8633645ff8b590f2e335401397b7175122e645c8a508deb169436795150dea294437a88b98b8630f237ac5a529c20e3c36792272eaa22e42e18bff16b21b3c37a8cd49173169441fc6cf244e5454baa8a41143e04e43d3c59710091bd611783610d820ac434d9761105a23d4c4186f52915027e2d285ad0b52027cbaa87a70d9e4edca8a9227107e28745258a3f117229dc2c78139100922e6baa8a1d0f2e29cc53a97b7146120fe2d286cf2a2a17fcbaa85ad0b4e13340d68a4c8f4f169404f85a90b5a169c3d396d9035a29523d3c9832eaa32fc5ad8a71134e31041dc9515290e1a0c5f68ce1107e1e9c672483f8722163c1b08282813f027c2d598fe813f027c2d585a9035a3122402c3612efa49ec2c388f90de61d8a3d3c755020a521cc859769032d027e04f85a50b56028c13984cd0b4e06b462c45e3b216528a266c6d12f1e486c20b942b03ea08642f181030e124c8c23293bb099e112406180672372133497e86af0cc5040ea15921b043207d420b86d12f1e51ac2aa985f0206048c910928f099d178e0828804813f16a42d685ab0b4e16943d3809f0da25e3c2f18b671452486c20b810503ea201640293230ab9178e368978f297e)))) (q (q (ReplayFast.packedGroup 6 0x1c5e0138a7d0e4a009c38b8a90a5573e240b48f9ea543058c0b6816f1fe53d561e883c91ea94a767a383cd1e894a6e7a28f47248a3cda94bd65b29c24a5a78ec1131e394a5e8d9855ca52b3d241e38f44a5270fa4002826904de097430a96330d294a3e19e8712a517596c2be5283841a08141059269204d45768ae8c70a4fb49a480f52739ae20764937c6030e2549a60fd957f1ff5407e103820f203d3d6e7a286e11eb5499e1e683d120b9418e1e883cd20c50f861f08418a4c70edc18a5245879a0ba44748b9e8bef00b430384310bed484e3ab8695050e0c52767c03700663b3a7d8c03f042a019a781cef702d63e826cbc5f32101343e6cb8f0302d63ec2685cd0b1a1d191608d86449a4f349c0135187883e0f9a7edce391c6a1c4a7dfd1870f163f6a702c03b1c0906c60d8979c9da73b4c7df817102da3b32649cc93221a10ac8764c93886a109c87c44e1a1c6429a26dc4e509c2136c6494a5f89be136452f51fda0a20f1c8334fb7a456149c071925a9d073e547de8ed91d063eda78dcfa71e353f367e687c0a3af05ac0b78ef4a3875824695934b09ed41b682b83c720d946f6785816b1f793c260ad8f089e3b04640868f1ca34f469c84285eb20f1469e2f885e520f5467601d80bf00cd3f6e7d387f09de702cc05d8ef29a4f18fc6934cb19962292a7a7cf4f029e3f6a8c3ced30fe145ce52c864714a51bb638d931c8dd71bb433286eaa2df17c483e51658d361c54a994ab5aa560ad41588ab4a2bb30ac2c98c5aa2a711141ee83310ca2106a154c2a915620ac456a4f219e4205ac763513d854e0f3c98f51338da65e3a892cc710ef6311a78dcec302d63c6a353ca511492296c52686a7149d343626a8c3c969f2d3c6868b52a203198493c8066a1e7010421c806689bb13742718c2aa1e31d5ca7a94f881ef033407b50e38e7e1e8a86cd7d1064d434e0dd922aa16f4e8420c83e30a4d42c6bd980aa9b6300d46d84b4395be0ad41558b429f873f1c0b58f18903b05cc0b58fc2864f2b741558b40800f00bc193881d104221140039252a14f013c3d1879f0e9215ec6c190418eae585a81ec0c709f12eee820903c97632ec45dd509b887a152c091857ca13300bc9c7504b8e160c42820c7550eae1e7a667c5ad199d40f675285eb1d7940e63ab85dca06b1e2c3ce4ffb9ff640d410681ff208140d67fd90390406415a7fdc201041e082c81e4ff9ae52021435796249fe3048c6954fcd841e5e5a7e5d05521361b84853456d990e137c26c8c9686e71c541b9831b0ada58027dfcf8d02d63b7a769c16702ca058c769400b84f6002a7dac5452ca13e9e0b2816302d23b5a7baca6f033a30f2711ce2320253dc67b8819d035a28ca7b8ca2d033e2e527a1ca0d035a281a145cf751ee20a2c7a14f7f9ff23f341458ffa9ee743dc24d84971e0d3dae02e8d449eb3081c1059020849341f481a909f049242f2442c5a90ac62214b7a4f3f89b21afc22a858f093e499cc214f3b8e2a23ba789c4fd13d93c3627e93712de93b6e31f955082f71634229817a9d574a446ba4ea78d3a22dc430846f31121b8a750d20723d93a6627e85bf0b0527c62fe86b10d291cbe38789f08d471c6c35085f90d461cbc47a812b2a262592747c6d32825211e282856f0a49210652c81ad004d102e069946487db0f5c420884707da102a0dac1b503a53a362198e089d131a1434784c89d0f1a2c34184c89d0b293452e85bd149d39fe03a807b0541000601a94d3012600043d44de9808210fc6f44e75891652a2220c0c708825972736c44909ed397606c96fc9ca71d349f6493985ae0d6c38e89388f0b0de49d688ed0f09393e2de8e49a3a61ec2454c10d023614fa3f8cedb02d63e22352c6d90fe1094611686a50386509c454880304a1391635e8a6a9c8704e419c9281119d39067b5814f1fe138a60b1816b1dc5389e09c864c9c4b2a4c66985c31a25388e2f590049c2f19ec3b84e118272290a707c1531c1b053c7bf4d698ef22bd46b48afe9ae72d842de8b68960708bc1e94afd89be35ca57acafd0b5616c457a4afd9606169c57e4e0b8326065c05285d89c0f137cc654bfb89be2fea702c0c100cd380e6ff9847148137fe096915c9a3f16cc68f8a9b1a0616fc68d4dfda14217cc84f4df9845a0f4a6fbc5710a0a55e49af888d0ab2174c6ab4dd188ba1b442644dcd807a00fc18a4dc5a28a63b26e0c03f0432019a6ddc14f1f0936e62d588bd11fe49926d1c51b2a491dfe09c83652e061dfa5bcc86116f135ce27e98ca9ae306dc0ec440f882e103c9bb4d698b7a2bda5e1d5ef0662358a5d8cbc30b5616c45d84bc3977a16f45d94bbb979e2f0c2d38bba9a3f347cc018a849a3f1714c0f4d0fa9be442a686cb6f09aa2d625fdc4d515dd2fde4ca8bfb182526564ca8bf909b22fda67bcfdd200a1b8480a4cbf814a011a547c5f90d7a2a0e1b48cbe94f71af46fd45b394f616e42d985ad19ed29ee53d8a8f0b4e2a0a53dc5b10b5629ea685c5eb0bd24402662c6810cf25d1a535c139307516d6a7b85b90b6a16c453549c7998a271a199c139066533a66b985ab0b7229b2145c4250515339eb1c963b029533967c9816b1dc9271e4e392b71a3532fe11686ab10a12f2e7b682ed212d22f68a19209027222f42c186751b751d7633486f30eba16025dac5b931d9) (q (ReplayFast.packedGroup 6 0x2c40638083065e1de43518c95174634143768cc91ed20e9c5914cc98dc218dc84e46ed9aaa056c80d46a38dda3cf46a38cd1187e18dc6648c2f19061a8c62f4cd19aaa0f247b646ed8dda2c846aa82b102b641e24a7c8411f021e2c3c390d30af615e40628257129e019c16385db252a562466852fd8af64a52977d35f0e1e4a968c7920ca1a73e0442085790af6098cb6087870f161d5c133c04f018a095c13396251f62253c34a81cb08fa19748698526a41b505c1c34f81908215ec2bc920d0a3a209406292950d164a947c0529f833a06b449652958eae4d7a906c8410e7e15ec027920d21e21e242bc8757018a095c13396251f621a54043847d0cba0c4a906c8410af2098c2bd873f241a0314945cfb1062948363ca8689009e15ec3ab961725a6066403790aea11f21043c48797244e0e1a678d4ad067e60da671cb2b070d332604f8cf1199216bc6894841908252ec3d14cdd8bfa42ea668c0ef2af20074652c0ab2f992f565dc8cdd17aa2ee466e8d270b3a23bc6714c95992a334464a84d51949418e831908f079e415a8d3c0d30295461ebc18146a213065440e8a9d1e65431eaa187a29f035a140434f619ec2053c7f340db8f12066406d81069ecb3d940ac815d1f013d96863815b1ec942be06c96d302950b3e033963b25ea0b3c0a548418eae210409380ef01ae423607387a29083210415187870f161d5c027826304de097413496250d2a021c8a4973d0bb631e41f090af0a4e1424c1f9207211a5f340c68f20a11b0a8cb458f5b201f3d348468f339e66403c0a78f809e67056c0a98f32a15f09bc420804f0f0e42bc3d143e1a73a0f82857d8b1212f1d5cbe55093835a349a55cc23b294509ae21e841e84b3096413548418eae1e8c07390bb04d2097413187a305461ad407398b10eae2ae43c496250d2a4b4c043847d2292149c3fb8f4f230e21049ce90b727352106151968b0abe536c4204f4f824643c255cc2a32d165384849909729b6065c8f0949f22123b4c7a790af157121067b8881d24da21047b4871914fa3dd49c38a92a30f1e243ab97cd077602ac11d9328a177049c9af50af9ed20f2452850aba89e5afc2be509da34e31aa6c6c2ed1b19425e15181230afa483422192d30f2a0664343929f020d424e037814702960364bd997eca0db425c83647f780de589a3eec25d2e7a4a4a1f0c7572eba5f0c1f091a4874f06bc3ee87f7074d42365e986e120a70f441e49092a0a31b847a6504fae7e0e1a376cb970dda2e325eac71b0e3a2f52818c2df10a540661e883c720d518ee18a91a31b9a18ec0334c7598f25d5a474c6d7053d0d8e5d1899506c631d47a3436391d20d6c1b18ae69e8f406482782ed1e8d2f2e2c68c6496570eb447e4b258daa132426583310f1619741884b23979640c2590cb2b164a2c844348b229d8f09b4b3c428b85163b1a233c4670a0e149a376cb9f171e2e443768b92a05340a485d8607215d40ce5c784d9172931ee34d869918f540be5f6863717d540ae38f86093092227a812d7550772351263ac6e1021115b62b68026987f31d46278c3f10d231727adc1232b7204142be485f90be00a206dc0db061d3476158835b27e534160898f5a99bb349c5dc86470c7e1a6c38a8d051a3a365466e50238e765202178d0ab21260f0c846402d805e00b41789023078e40ba7adc1191eb5406e82986e1212d06de0db830e9fab0f1c5e94f798e7649427a5cf4b029e3f527aad4e1007a1e54b6c830f29461a1c3889307230d35366aa8bd31ef100de6a680371ec20bb48144f3da13a40cc1768f789aab3d5494a4d4d806e0bac1748f3c821304248154d479e964144176901a97b71a6caa68eec977335346aa8d46975b2eb45ed8bc110d22ee2776c71d291500de8128f5705de4232019c039006e00cc776425f84be0b32928c44b24a149f69bf844b259949beb3094ab24dd49b65e98d2703462a72855c3c7079a42aa8c4c547054646227e9cda10ba213c279cc20b040a3ce27cec5d10baa14ac52f924509aa5f527c4cf8902ce058c7ce4f899fa605b47c4524594be298a884d7cd1da62a725d1d81509b22e8a84bc3c907a2425a63cc44b0cc65aa40308aa297a74bbc5e98c78a20b5314b8f4fbf8cb63efa86ac41d31b9417682e901b248a4142867d28324f93efe151926d0af93da67b491090bca44127ddc3490e253e3e50c82ab140d20767d38fbf103a1b847c74f698bd617c488a4ab995721b847b48f6d82b6433a55ccf6d02b64352558d91120d12a9e86c8ab505620ad45588ab316322ae2550c4d909be309254ecaa7154218fc54e4aa3887a4caa543ca9115462a845438a9d0b1e4e7a2c9ca630b262a12790cc1d0bae0b12553c647154d164e2c98a989e133c84784816b02e63eea906c447018e4a2c27b4a3f946228cc5208a1f241a2a62518c5eb09b217c48628a77147e0d9c51852f18b1a166454651f981c647e2977c6472b55207640e8ee6a5b35d5496996d918394b5650682b514a14b4e05f806d2162527a7c7cf8f02c605a47dd4ecf817e01b4a4f80ab07765b2a513d2210d2928968d1957d2361285601a8ece86e7289c50a837314493b360b98ecca4cf499c84683cf20a14b363308659043e5eea961c6d50996131c231841c9f1f40040b78f8e9de702e477952b780ae528a959c2950599) (ReplayFast.packedGroup 6 0x1d5c287873b0f2e07b42d1808308fe1adc2bd873f0af2146cae387131a8e1e247a794e92332096c12b92d9060e545497f822700ce20746594d5586fe0dc41b28bf29a8f1d5c06d850f0e2614643cb845f03da168c23f80810af65384aa7947104d64b4c1f381992c2e3b4ca518cb399664b723bcc05d24dd07b622f87970af61cfc2bc873b01b6146428d87570f161e1c3bc962300de3c742d184690d6e11fc0418d1d0e1e0014acd95c52bb2568c02193cf028e052c0b0963b03f6258c9298d9303da36ba68ed1992f951de622f80db0a36262406d8bad010611fc22f878b28e21e1c39d87970af61cfc28d850f2b8e1d5ca748713298e096c12b8f210ef2585c351ced302133dc452286a302111de62bd873f0af21cecbe6983f00ce0c2c113445f8f2e238c06d850f0e7e1e5c22f87950d061de266ec69b13a1117e12e87570f161e1c66e870f08bd34161c396231655338e02195a3000a494c4b18b23104239bc6fa8e3f1b5e0bb4af94cdda9d21f5a668c5a10f452916668835f06f22912668ca3b06da296a664ccc9035a5632664ca3b033e2fa2659c937123e248c49289270d360d844e84bad975a036a652c73b29b52eb63cb85a280cb0194a6c4b23800a364c6c5811912c51a9e9cf8a92887b180434590d4883b1ac4b8943a78eae17fc85d4373a53a0f441e78f52851b088c70241e185620dca06dc0db0daa078414683a7024e03ac2be843d078a131c22e964a874f0a343ab80db0daa0a8c0278bac851b078406d87570af20a3428e841d08ba2c8c1d382b725b24d2a146c1e101b61b542bd85790eae013c146808108ba1adc0418695046e1a9c288922b1646015c01d91c28d4f149c24192d925fd0a360f080db0daa1e540278f4f0f2e1cfc2bc873b0eae40f4730964b09964b0c33f869308ca58a404380c50d4e072c0d9922b24420ee438982e5295a28fc784926714760a341b28a2c8d4f036c2bc903d0daa0784b2584cb08ca1cec96186931cc2013c3ab82690fba1a9a61fc757217510763ab90bb04cf18042ff868b083a1b5413346a78a4e5bcc915428d8d4e0a345274267a8d263720f0c0db0daa099c61f867b0d160014acd804f07d203ac0f04c3f85461b543ab8bad8f462c9635a87772c4a09748c9808692fb04a4adc857c84cf036c2eb878b0daa1d5c39d873f0f2e099c4be811f21761c3c188497d8d6e1174040804f214e53c490c94f30d2a051c12e825b04ae08dc76988412cd219747db92dd122e247c68e891490832104429ca2d147e00da133c8530f2e15ec39f85790e76036c3ab855f207a592c13386eda6be09b6acd8e8684cf175c3c586d50eae25f413696c104cd09b63ab86d50f16175c4be90a72c9640f42d2826d297a1324198852711561bb2136d64b0f161b54a0a87570bae429c027903d04da2c94b1284b7010e5f0c7b5497da526097432e85271156253e1ab838690a71e5c2bd873f0e76036c2eb878b0b4a1b543ab855f0bfa1ac49a2957d0c2a585c66e94b3039e09a4130897d1cc2592ca52922101be1bb676986ed108328fc17846ed9492294452d8a4f147e4d1a1fbc36506fe2fca06dc8410e76036cabe934529ca07442fe875729660fdc2bd85791cc2019c03f94a288cf0ac41c8835f20b5036e42080db03d315e4a6740db81b621040f4851d25fa19ec34584911cc2592cac498d52af25f320f4c6ed01b6253c420857903d2214c02787870eae176c23387870eae52f45d680810d6e020c8f694c7212e32925d6d64b07fe5f34bc189ca88cf096cb9e846690a72104027875703d252cc2af873f0f2e253c06d878b0dda1cec2bc90b72f861e1c2bd803d2c460b7c1858853044e019c0418cb3147e0d46178803706a230fa429c04f04da096c429846686a32eb45ca8b8f17222e4c38d8d9483d3210439f8797129e036c3c586ed0e7615e485b97c30f0e15ec32e85270a0e14242ed8351279e1fdcc1f97cd1e4246740368ecf03d200a21a8c55f2c460d4418791b1147e28c2591c08101065a1251fd0511ec928c61788037187e2eb45c1836d20511bb606d878b10821e5c2bd875725de210402786ed0a221de63cb914b070d1bb642080db0f161e5c39f865d08bf338cb11920c81b721042bc94cf01b50e9e2bd935e83d720746589267039b297c37640db908215ec06d95790a3a253c3cb873f0e761d5c9af867b0d1612449698e612b125f3440e8cb11ce206b42cf40db908215e4a6788410e761cfc4a785790af6013c06d90f103d61e5c1d380830d6e02049698789009e1d5c3bc825b25ee1a54b9e806708be149c0e692288ef31adc3c4838f009e1d5ca5e91ed298e0ee4ba88f71006e207451f43a790821cec39f894f0af215ec02780db21e207ac96987890f2e1d5c1d38467809e09b412d86952c4a58cc23343a7874e149c1ff83b9240a3dc440e803719623d343709062874f39841d388ab16923dc440e803714621bb692284d51ee91a8e7b892f3006e0dfc3708f46874f0ecc3fb97cc83d7423c06dc8410f2a253c0f592d32d4e013c2bd873f236260d4344873f0eae53d406d96d32ed907ae0f588410f2e1cfc1c391b1110507ae4208359009e1e5c1c3914b10821e54344894f25a61b5c35c873b0af242dcbe187970af61cfc2af87110a0e1424288835700de45fc0b09721033600a47aa81eb00ce))) (q (ReplayFast.packedGroup 6 0x4a2c3ab851302123b4c1bb8389088e4efca6682a11c763e3c70d41eb8eae001c12086d500e2049c0f5857d078a1a2c33f87f70546019469584c72eaa46e20f5c071000e090409385130af246b40f542978cf642ea120c0db0eae01c4003960d047b049c376410986a61a348a540718fee042403880070daa489c0a341eb8eae1c4c8be843c8213001c36a80db0eae07ac3cb8109088e36842be845d2a861acc2d080550246013c34a8385068209141218fb683d707ac3d185792b2e04220f5c7a3000e013c36a857901b61d5c084903d09de4efca664109800e01c406d863c80e301c43fb81090f2e051cb07897d165504263fb8071028e583c8718b2a80e301c4223959700e2001c25386d501b61d5c02781090f460a8c7e986b3277e1a52084c04f00e2111c00384b30fee1e2c36a80db0eae15ecb0b81eb1da60424150829b048208f401f922b07b6149a084cf4d013b107c7c7407181b601c43d182a3013a1684045409d80e225f400380710f461fdc027822701b63efc151878b0daa1d5c04e8c7929b61ab42cf863b021212fc6b682970c6518ee8dc8ed31e9a2a9c7c7459f88ba48fa04ec00700e21e8c3fb804f044e036c7df82a30f161b5404e960d0213011c8ee83850eed02763d1878b0daa1d5c04e84bf23725f0c356900e813b3b4c7a6832906a23e3a038c0070fee1e2c06d873b0af215ec39f8797071a042404e85a3268a167cb0686d500e1167e06d960d1ab2001c3fb878b01b609b414d822723421a8a04ec75701b61e2c00387f7021215ec2bc86d5009e0274a798071aae201c473b409d8f2e1cec39f80070fee429c027875701b61e2c084857b0af2498c0fb8dcd03e20c448da863b2442197404e925f2d6104263ab878b0e7e1e5c39d838d0b3e168c9a281092c6a30741364109859a207459583111ae2042240ecc1d1da5167e16687570f161cfc3cb873b071a429c40e8b2b06220c547a18f7110764e942cf82b510a520ee1098840903b013ca798ed28fef5b640034641a1b22aec2c78ab48c7b583436a84cb25fe1194044459f85de4a6a005c10f001513868588194883f0ad47a14351a0a647f2003c3510a36147400386410eae107c246c0972175107e06d80070546022a1b1cf792cf50d461a880070c82036c151808b010a0084b2790c701b60a8c045808508c20074b44960d06c62f64032923f28525f0c0329429009e036c1138fbf22110d8e0ca8d1d03310d4600380db0546022c320878b0bb6431c151808501161184b44960d0326048c2be844317b2124435987a2869b0d7c1bc837515a50bc6693859d177100de830816f1f35001e3ab85790af600dc003851d0a36533c058d35f012f19ec3458490800f036c1a696890162014c02e96ad00de15e4a67873f0f2e00dc04b838d0e764d14234872d0eae076c1a897b32e1e1fdc4e5814b2c9e008c06c94ad21de0bc478e80050a325764ae88e7d1c762c8c00391d486a30514a5695d11ee10d3606d960d06a2025c39d8037268a1e5c2bd873f0af21d5c1a6850f08fe123c1b1841f091a2624b0b448d8772066220fc0db2c1a533c20f8e77059a085436b89892425107e0ca875724e62074084434d81b6025c20f809701b658342468579299e0d441a68036891b013c3cb873b1e9e0664270434d8e764d143cb873f032a2074246834d10a60ca4933434d832a46840ec834d047a23a2246c04f268a1d5c3ca86790d0e12444208d712965107ebaa82cc86c70d4404b970e86a3025c3cb80db2e7e0e221a6c2cd071e3d349798f4316863e3c1e8871b10750ca67a686e11e65025e01b87970e7e15e406d87570f161e1c04b96231a0a5a2402e805306520d340a3848f0c7a425a1a6c7f7009e149c2469096865301bcab7922b05e2176c95794e9069a1c4a178c04f216e52b40dcd20724b6217a04bc7870f1600dc3cb873f0e76036c1c685db037260fcb0697cd28a615e4a6793450eae157c178850f0a3249cc04b85ff14610bc685b97c303f246846b8832903b507e61788c7b06a106e601b85db0f0e1e2c3cb857b0af21cec06d983f2c1a5f340dc81ebaae239dc166807180e262a20dcc38d0af228fc28785191312025e247847f0eae53a4a7a87132c4a06e4185885f2eba107a01bc57b01b6022400e80ef0e76036c044801d2e525834b8084f10af600dc04b94f9032a20740e68cb11e860ad47a54097806e036c044801d2e525834b8084f10f2e15ec39f873b071a066408381ea806f1cec06d80890042593cbe18071003e022c02e97292e021e5c39f878b0f0e0d4c1c6809703f213c42af98d5254e4e941b1905d006e499cc438b208aff15fc2cf4d478e1e1c348fc4d1d824653e2177cf4705de0bac80b4cd1aeaa564a659ce291f2132960d98d9c975b31ec51d8a19145a508c52d445fa55605bc0b18fd8859f09949724271a19e4a0c80b820920ad07b626b84e314dd036e06d81ed19a207b484680db03da0a8c043807304760b3c03285190a1e1d5c2d187690d2a1b5c36790ab194a49f49378270859f036c0f68bd8844f048c82041ed81b6146c28795c70af21cfc2bd845f03da089c0378bad08d21adc23f8083196618042ff8683000a10f44d68419059e3c7402181fb12c6364c0ac8e5099671d5ca568d1d028a1a2436b87890daa42bcbf6422788be036c28d898901b6) (q (ReplayFast.packedGroup 6 0x3fba11ec6b704ba1a520f0ccf7087a099a0dbc3c720b102c61778f4505d23cda016c02d036e176c3ab80b103c203ac28e851b047a025ca7941e1816228fc151802d036e176c22e86d50eae078422391890afa048c24383db0912013c32e885f0a12038a0f0c0b100ca1dec0db800703c2089e3ab94f31e420a4435141e181620194151802d036e176c22e86d509923fc4136877b000e1d5c0f090ab29e23efa0f0d32d078a09b41c7845d0daa1d5c2af87f703d61b7c37082270a1e53a438993bf068e096ca63914903c22eb2113c59f144d02c601681b70bb61174113851d0a2602c425584ef07ce0f6242fd4cd2c4a4efc11b885e87b3047c2bd8579000e03bc00b801d07b12916ba58d4880d701ac71543019d6a054c6f240b18a3614742bd87570161089e0168227000e4cb4a188387090e01c4485429b829e056c8084227954e15ec2bc877b005a06dc2ed845d0daa124c003932d0eae2394a188f2102ee09b42648ef30536089c52287412c8e0c04283967c948b3c745228efd1f5652847f74ad3807653cc0368d46954f00b40db85db000e4cb422e86d5070e0e3490b86b723323c84136477b836e09e2246cfd70f2106de0db8649005a001c246851d0a363f5cbee44f39f0e053c80a448d877200b40db800724fe536c9a285d72d46192499685a5215633dca6d855f17aa053c7c341f99f8e3e843708fbc836f15e42eb802d0eae06dc27b81f90a3a146c24641f989e606dc003857b0af2175c016932d0b4a0ee427b80072d46157c93f983f0f2251544888067164618d43a08657043e5a9c5698aa718f61dec2c58c7b03f24494819838125cd2c8e97d874489e7175c0db8007005a0ee4279451180ae06e2279d6a3265a1d5c93f983f0f2209ac3448683241a036c04080ab032653d416f81b8836f175c01680070eae017402985110e822c44279818f29ea49fc3c88b5504d6452465281b703a62c8604081b88ef72b9c56e8ad70b3a1dea569d31f06be2afe6848375157d2a9e1458f4d20662ad486c8d090b224322288c02d000e1d5c3a284f3031e1e4433c86870d060bfc2878511018e1242279c0bf09e5002e83e9049213e3ef478580b5001528c66868c2a932b6114013429b800e09b411387f682ef03148e8805712210426785900502ee3ef2016c109132a0a8c01680070536022a413c29101590a7e89e931f079a416214dd42f0b45042600385790af6209c14d81090af2265428d802d000e176c2d1916b0ee61ad433d82270d021b54acb964b011635f43fb8aed0c520a7c04e81ea932b001c01687750afe242e864815120210a6e003802d14620a6cabc964b09e70ee40c9429b805a001c3ba80070535042600387450212242c93f41098212001c2bd8579104d042600387450af200b43ab89950a1e28c455384f309e260840849646954f001c01689951462168c3b985db0d6a592c0448d7d00426362518c5a314621dca4cac0070af240f44ca4377b18e13c441d435181de0354952402d86a200b41bb435186a2001c0168da100ca1a8c61f4a6791ca3512530ca611fee05b47ca4a6182ce4e521a8c02d06a20dde03282a306ed28fe02c80550af90d461a8802d0eae0a8c00380651b421a8c51f876f14c2176c36a973894c3001c0168a6131d2536a530c351147e1dbc016800700ca3684351851905461d5c67b937f010e5894367878d23822982474c8e91ea1298621e814f1a9928fe2d18351805a0194151837706a128c633c97dc86a30d44003802d271a3684513cc79132b33dc0a9884091d33e1c3708f7a907715fc420402d805a146c41d485384b24e9241dc02d000e1d5c41d4841a20e421c37091189077049c9af867b0ee215fc75a4827818a3984488481d84c65ca23fbc5931dd205ac7ca47f191ca2302376d90121151a8e2ff85fd2d4a33321bbc00729b90a2e14583768c77087c9d2459382ca058c76c44dd8fe205940b18ed089b7164c9788a670b1e2982154d0d9156a163415444a781822442084d03d04d900b6003802d021111ae1669217071110f60a78f510dc23e1a20fc3d11eb90f6697d94a30e8a370418943779ffe053c7bb428b82b6054c796402d805a0a2c11380e70b46013a145c757000e00b413c878d05160ddc1a843c59ef6053c802437781ce1ad43b8850f0e2659fc16f86b501ce398412e8a2686a3001c2d1829a83bf32cc71481de853715fc7c1814f20210a2e01685da84f3001cc10426799ee053c7bd4033969e265411780328483053c7a8402d805a001c084d4310709036e1a98388805b001cb5198c7058a042406d8247077200b2019cb4f132a2e8c64a98830ea61a64416902b225210b423583d9271d00b62bd85791b821d0400398c72d461cb43c8927f307e19e41358067122207ec10f9431070e1dc428c802d006613c412083511e963bcc1338f5702320a2a133c0330226053c7bf8ee08483136c5a781eb05621374b379047104e09e47a041eb9ea2053c7ee410981b61d04003805d07722d54a188387271a146413493d681b7001c1dc87450eae1e440c986790d0650c417f83870a1e1dc2038c15b02ba054c79440078fee01c408f81eb01d61cfc0038b2b028d001e03881eb01d6049c22380070fee047c06d8109048213bc0f242418eae099c9af41098f2e1cfc22381270daa1e2c259903d09de) (ReplayFast.packedGroup 6 0x12bc3d085d30f72062cb0541818ba606542a5934b0f4102ae0c98549033101d60558181030a01d4ab5964b2c1a09741378269038e15bc2b8804f2292090c8ca84a90cb20a5a121c0c31a9a0a5a0c0c0ab03024cb43b8826f2e0106062b9918f0486174c2b8856f01560604a54903d1076131c15ec4171a9d060605585710ade15cc28294ff08ba362432c82970a0a53fc22e8d890cb2174c2498161018e5cbc5aa8247095a34fcb058067030207ec15e82f128ba2f4a15ed08b1e32436c83682bc848715cc8c7856f299e02ac12182ec857b09f415e42edae0215fc1348f83214a40dc1769106848715bca678e2b00de52bc2b88573015638bc01e80d90a9606e40a5885904860e3413480830a22328c4204e2f9b5a066a715c06f295e15c42b785730156151c1c6838704d20974041813f0a220a5a3e2c57f1d6e3ad485d42bd816a02543e282bc836f27040db906e8157383c0c3818502fe01d40558e298ae21e82061c0c32d1502ae3dc97b329c23dac05542798eaa0e0c13c4e1b81be476a707c5712f5e1e82265c68b0d06132a13cc279029509c693482709c1b52bc8ed4cf18ae21e843d187570f121dac6784de58eb2502a6eeca3105622d3a1ecd0e707b241c26dcc45d1fae13126d7ce351c7242ea6ced07d092e41da11ec23d0109365622e96849b27442c88d90889b171a4c0dd92209afb1c2c38790ba9ae334d42cb8d129ad32c3c1558b7496ab013c1ed8b550a4e1c2411e4d598db2609cb584511a2923704a1481bb0a212bd66b48af5161d3536331865900ba0864a7680aa9a934adc9d24b2f87320e545974d218bfe4b346904d478d3223ea1e4d01920aa0f2484a4d219d3e38bc3708eb899df33bca468d211a5d3476a4f8c1d2c96583422e984a9a1b47a48f8880c9a0b18042ff868b0d06636a659c76b0eaa592cb06847d06c609747479195058919f6ad9867d29e532c605d80b920f52ace15882b51565325616482c700cd01c664a8cb100e205447974cb182b2325664a80711ec53256038814f1fd531ee08c810d1f4531e663c8e0f02b63cc263cce0d201930fe34d97ee8cfb3ac40a98de08923025c85d867d0d1e12425ead543297651825e5cbcb02a205746ee4bcb9cbe054c6e54bad88ba35f42484aa195aa2b6456e88cd15b528c65508a3096ab013c2448483010a149c3849624968716446dc48019002452a591c72910992b7e11e972e86530ca414541d183a25392553c6990d3e2b7a533d1ad06210dde1bb816302d23f12135c06f234d095e22597130cb100b62898256800f00b4003878f04d61a0c61f426b84d6048c003802d0eae1e4c3c794f90d0653d2135c007005a09ac9a690ab04d6001c016934d018a0b4402b857b0af22442437c44b2511217e0b9816f1db10a5e474815b108109ae003802d250a1e3c34182970eae21bc50e885f04d5287624384f084d7001c016928525a64edc135934d052e1fdc5338a4b143a2a8e15881ea94cf3dcc1e24a2783be056c78d486f805a001c3c78683052e1d5c14d885f80de5c8a42ccf73277a43da084c10900150d2e0ad834a8ef7073c30c4717816e02f477b46a3a9520652324c94d15390bb61768ba2895722041c3448d830a4d8a235d1d72e8a3e7a1f0c113021a3c8a1bbcf9502de404a14bc02d000e535a12bd14b028d092628d8227852e1dc20bbc36906da0d7c573402d82ee55ac0164177805a001c0bb8249030e5ad4032822730410926016806f02ee001c12482570bb60a8ca548147010a260436a9218816302c47a342ef836a1a5212bc18924fe536a124c02d00de05dc00382492b960a8cb2f850f29525a2423f848f265a0f8417798b504ae0dda1f0c6d50bae09b438b4377805a05dc15196892afa1694003855f07c22f541bb42ef999a0bbc474815906ee11ac370906485df1d5ca57871284931924016804f0d464fa41248447299e1b54169c7172e5d0926246878d0c921a8c9f48177268a001c996804f00ca0a8c01696230bb64f642648aa302521c5c169884103b60bbc25582490be24b5238bc6b72332051a246c1770d464d140038649005a588c2af927f091a0fa46878a9d0e2e44642f8910c8c9305dc01680070bae062432486a3091a4cb49a28177000e00b4027927f0b4a157c3bd8bd51ec91dee3ab94af29651a8e0bb802d054652a2255cfc31e061b848de434b82ba3d9a0bbc02d000e05dc22394cf318e1b543c8903d090e1d5c027903d091253341a5975082ef12ac0bb802d0eae1a8c0379465010a2c44a5646a3805a12ac003982127b21dec037875728ca143c35181470bb652b404192172b3638f4136477b805a1d5c02794ad28ca12ae003802d031205dc3a084aa89c7136427188588dbf2f2c61a44abac4649fcc8d8a6685df3d448b782ef172a2c3498f414380de0d0c0a1427981ce52b20bbc27902ee12ac01646a3828e168c1a4936489570eb40a3427982ee09e2235d0bd02b23dea1bbd0cd02b23e1a0bbc177005a0624003806f0f221a0c3ab8377295a1234437814a86ef01bc3c886830eae52cca5694af2dd2052a0bbc02d00de001c0c487910d061d5c0bb94ad2e02168ca20814a82ef06243c886790ee25a8c970857b02ee0dda21ed0031dce12647fe43e7a232054c80a43d98dc243821a3c26308d50a6e14d8f8302a63cd2133c14f02b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c01685710a3618d41ac81612b2e141428c810501c6592c2d181931de6090c02287550ede4b341c7871305aa210419e86192906198c02e81fb0432022cb9c91850d720bec0058f1d0065038e28c85730a0a112c2d0848f071a09a4041914918ea198c02b85110a8e0b8c07182e5070d14460cb81952c8a0e1a1f0c3e10f7e1f3474180f511b6033c79a42e3889616841c6826901060974040851103720b8c1c349a5a29250a24cec5eb1b76388a474cf231f4a3ecc7cb8f99085a3632420c21f04d24e92370c8db01ea033c79241bf947628b452e8a55037e2862353c1cd078913ce7d38ce502de3b321f3c06f07cd10262048de102e63582204c16502d235ea1f3cdb32e450af62a482bc87b3111cacb42bd857a1e4a0fcc54910820f9a015c02b088e565c0164113a4da13ca015c6a7020a1a9c016851b0a32044c2b88cf12c96058429588e903f2236c3e687d3021600ac0f094a900ba3bcc0fc8035238209c420483d88d4f00b428d85050ae22f644ce4113805a15c4353909b0a361524678852b02251a9e6788469005a14ac0fc86a70a8e122c4d281610a3623a446d8c9307b21f3c42283eb07ae43b487c86e120ed26960168cf10d4e150c28d899d866a0782353ccf103f200d4016852b0d4e058428d88e90216236c3e987cd19e200b424583d90a3623a4015850503c2267403780b9134a10241068ec08d4f00b42458cf11b2615c42c5855f0a5605bc6ce80270b422a6451386a69b3b364c0b7810d006a2eec2f594f320fa44348708ef3041a10c401792530fa6236c28d88e8881310243d44cf18ae22f6401649a59bca5da21f6c209041e3fec8d890168227324c47481130056364c234848b07b2269483e8d9d211641dc05d85eb07da5daa4d2c4691b2602e44d2910d21f217ac24b93b0934b11a410686e12c5e43b24ced07d211602ec21a87a9133a080c810903f04d2468a204d67308624432145c0cf0811068696284c680eb350c60b8bcd037e34d2016c02d051601d42b88e17000a17f42ff8e351d6a60c410680431b9e2a745dc85e50342166475d89630a8e3a5a169c5490a56031ca67903d09122694249845d09620b4c0c58de71b7a52446c04ce99d6e0bc4760485f90be634a513d42b276e1f0a4d2c4b301851f7606c946487cf3ed44a64363892611a42959345285649b43ee402d851600b403a95790536050e2a28334805b01d40a1802d00ea0a2c1b183e7134a14acb25857f0fee3f0488390111e2a07342499490934b050c3aa90ba87cf050c1b182978a3a12420a1c36300ea15c414583e7052e0a6c6d994a9028655946a748fd8f9a03da32ed4290cba19621f3c50529fe0a2c03a836307ce051c19f8297296e23f21f3c28b05350d8e1458363134a0f9c2bf8eb721750f9e4d28075005a26942b88447024e147403a828b144e13bc2448c750c2650ac93683e698eb095c6e0921a964b524478c4a27888e533a4d2c28b00ea2694223829b1b6611eca678adf095a12c4b0549a5888e40f232ec21924350d8e223932d20790a2e14585710f46039c02783632ad61a34387835707090d8e14585710f4201d43c583628c7b1e2c0278573070a55e407783b12c16291400e89a486c71c3469f85ff0bfa19649368e728653528c18842bd8eae3ed2145c0750a0a0cd471480750ae20af41b1965b0eae42ec282865d06520a2c7a68c7529e653fc76985492eaa37721b1c75721761e2c67887a31f6a347451342bd80ea19742b88ce91c5214143ab87a321760cd43b58527051634741b18f9d039a18f426386d5057a2c921b1c75706c653fc23e86cf285201740c54ce99c521d5c28280750cba42ec19a83288cbb15c432e47c38f865f946748a788cbb14143d0875722f642ec1ed865c9b3f1af46cf4d8f8be6363a6d7c2152401191608986449b131d44bd640f9821a03e24b3c69f12cd102608684089a9b1a6cc464cf58b8233d2690c1fd28f5050e06f814284db09b426540f7821603da667c20b203d32ce3a09640994b08740e941d18cae0742109c21319492f76360976082230444c4c417d888e05f23b3c71d0ecd2d560318bdc8e7316b439c400f817a003a5a8ccdb09aa32ba420cde702d23af23e2cf9902d63bba3dcd80d02e205b4768418187420602270d0a921110e9e0b481731dc50cd66f281468553118c4ef423dafca33a466741e396360064b8341c983c607241ce839717e9089eba9906a8317589411e41819b8a0cd203ac075031606048c5801d0ae255e48c687a12b761754b6c84e0831701d40c0804f0ae214143d085270baa45ec17d8f5b252d0606a4384aa80eb0e9c0c0807503160e9c28e81810922089c3e2418b8a3a15c42b785730a0a031c81e847b299e12242e987b900da4674257960d22f255b46d7825d1afa1574068818b080614444e082a928562f4c76047b98ba606542a58d7d0f72133c341955e90774cb4b2547dda1f2581c87343a7830201d414d42a9ac1a097425441819a661d540c0856f0ae21e842ea97b30fba147485d83a70922039c69092cd2b6e17941548dcf1c611f762b887a10baa15bc28287550a4e013c70792d32c1a32cc36a87dc830301d422394cf030240f2113c755044d1ee6342868f099d0bb62ea878e8487174c263854b032906160c28b530b2a2da20c2c59b0b222d420c0c5710302) (q (ReplayFast.packedGroup 6 0xcf6094925685f704a4add95b9232221ca176c6df0b1e1664614416d85da05b40b58efe85db3eb40b88ed485a7281c1698a2d0386294a169ca5b14b2294c52a8639258d0b1e1ce89c2857b067c48f4293a4f65a32148c03b0082131a146cf1102ca4032144c797242d097e1c8822f134d095e521839f1445090e2f18310844308842d685b71995088654585a914e507e61d997de83db0e4c1c88a2283ab16749f841a1872a0e6450b419b8eca1d743b1417d8722620a0aad20b0ec623b491a9123223904d69d6889482131ab4a8b40e381c60e541cf8b4681c72fbc1cc8b3481934514336407580ea2dca060c66b272102b61d18b34815329942698a7280ef3084557839d16fd00ae01580770bfe00140ea83e9015215c443780ad018203243b680971039032607394ca81831a0c2fe85ff0f460bb49369830815b00141f485fd0bfe1e84c188e01015902a603b85fd0bfe00ac22381d7104a02a4afe965b0ba20304073883f0eda0b34aff97b1316a18f454e8eb31bc63ae42f28e02818300ac2238825015234ccafe40a98056111ca6a807703aa04240eb800507d217f42ff879f1d7e380405480ada1264b6a054c1d70bfa17fc054817d008238544f5407780ee2074015407780ee1d54056802b0d6607e470f40ad805601dc2b887a1265a2072055c03b094d01de01580770ade15c428285730f460554071803b051a50ac05584c309760af405640ab805615cc2b780e30076141405580c1057a4df2060c077005615cc2b780e3051a50ac060803b02aa15c43d180ab019204d425c84c1015a0a2411041358056254c40e40e380ee15c43d1802b0156032407185471d1242ec0cd85710f4614642d18dd110de0d8a071c15500ee15c43d1802b0156124c064852b098e152c20b886f01c662d410c40e3805615c4263841710de253454e8995268a168c07140db9e2a3f04a489010815b030401d944f04be5afc166828d04ca04d416740ab80ee032401585d30156068405091ae815707b4015407780ee02b401585710f460d1c2ef4077815a151c01585710f4615cc2b785d5015600ec0608077032224341468e0501b6086c163863104ca0a4a055c02b02aa02aa0f6c26330da0ebc1c441558a0a095a056c5730ade00ac0aa81ed0076209c03b9351015907b601598b502aa15c43d181ed0f2625343e18223a026053c0a98f850a36445a0f6c02b103a055401585710f4615cc2b780c90a5603141319571315661b47d8802104464d34c2a841b03da216412142879b76404a0aac02b0ae614142b78287007603041488155269e624415ecc9522960e22148c02b05220a1a149c1350db65ae2148c0770522098c06d4291852261b2143c02b316a5dda12bc1c7251e0e1a12aca51063628ca056c0ad0443325406d41f98dae61b20f6c5df1f6a07e415e403380662d4426c8c98815762d4055419bb16a0a6a089ca9d0431038ea8285f10bca442a064c02b088e2094a6a845d01c6044c35980c92cb60426714932c81931d540648daf02860b44166822104aa0e0c08482cf095a0ef425484b10aba1c445b8819482870a1c1498694822700ac22388250226596c3cf814305a6050c0158447104a044c071835903da111c412965b0f3e535422e84d1054e157c687819b0ae221bc9a28649150e1bacc6f92f282fb15dc0be419b882e1b4426741438056111c412811301c6174c0f6819a822700ac22394d5104a1174089879f0ba2042416692390711044e0158447104a03246d7921b01c6124ca6a852b0286044c2b8886f268a4f64936821884874d1442f8a9d27b208667e38b252029050e0158447104a038c2e9814303db12bcb0541438056174cc5a819482270a4496884b52c225a8207dc69b2d3e1e6a071c02b088e5354412845d0a92152c07187550d66098c16692b322cd038e0158123007a366410d854b0c6245a422394d5104a03ecb2d879f03da086407185712292050c08942198056111c412965b0f3e048c01e854b019245a494694d509021d141b141ed8056111c412854b0a92535422e954530d904d69468e4d1cf63b0448886151fa903ee2a585490056111ca6a882508ba03ec1668109020a0ef43ac8fb482131d5cafe8789059d03ee148916681c742ec2b8934519d100b635e86bb155500ae016802b0ae22f62054c4470aee04d43a2402b805a00ac05483d9199902a6016802b0a3219ec2ff857104ad00ce26f8b50805700b42b88bd9005a00ac2b880330a32038c282844b2b2e146c29583e702c202a2071d4a92e02017413782690c3250a2054cde50a3201bc23494af02965da47ed80cb01b236446de8ea51d1602e407d8035021a10b43e787d3108a494c1f881fb0c0a50a2019ccf10152592c17d802d005615c405485190a0a112cacb80330a36038c08487550ede186442087128213168c01640e38cba1a9a054c02d0a3215cc015844b2b2e00cc2b8851b0b160d6429585a1091e038c121838d048e09a4041808122921f646e08c750152198ca5b8109142a3bcc3fb81fb04323c740f688e90f521f3437088db083d0bee0fc87f685c7105c6e842bd8f863af210cc0451de63c7429581fb043e08643ec810903da1ea40f583e12aea151c4ce42438a92426c15e9407293e07e442c87c314f229dc53a8a6d0d7a1c8492640e38cb21abc12b40338056) (ReplayFast.packedGroup 6 0x34548e58b6e948f168c2bf91169457165cc1d4a2996ea31cc1c88c18944f56d469b4a17937a278c4d989db13d2471cc6143ed999e0fb4813820520ad285634d946e92c3346c09c8c18928b26f44f4894522aa2582509cd150b2a32a233fd37b1b821d1233dcdcd0651178633d85e10cfd28465188c4309a630c2505d14b14130b749e24a05887e094c6e043ed841a0fb2501d22b0a4527aec4b852293872f4c63b9909190d265662989951911269e387870d1609267661a8c65119a315a3e5c0630f9526566188b9b161631824a9cc5717ca0d9c5c840a994be02a249cc5e9202519fe33f908485bf0b7c188490da01217bc8064167921a059c54b490d9fe605c477248e991d24a847c981751f190f3e34d9402879b0f3c7e883cd1f9d0f3e1e797aa91d3059c0b18fae910f2a642cb8a8490e748ac92e486f8662497c0e793da83c70ff435781e28783104c1e0485fa25a34f2412cd7316e9206e3cc90ca8b9316d46818a9b0b92336a3f9c4fd09991f3ec20877c8f032d845b993cb16d11dee5758bfb1611130e2618d428d631ac43bd475d85ee1bd640d87608dc31c9468146df8e3a0b5c9234001a9a600043d487c100065212353d1110d033f0429c90f48cff17bc840467ba10a17a483f463da1464454398910e8c0b0d2c0ac8f828b6f031ca54437d95a20df45c440ad83ee0c5203bc0ad00ed05ee38a940882bb01340ae817b0b6e18145a4914a8c0b0574aa194bb2e010f865848aff15ee2bac35e845307c24e4a2dbd68f0eee550ca5d86970b6e181460c8d3d04ae2c3c1af867e8c0b181431e83750cf630245fc8c130b2a19fe15a905e8cf70dd409c86f51a2918f6302863d181230145fc8c130cc7114c2ca98cc8c7b0e549e98b5b19fa31bc68a4605959e2bfc57b83e1072a0d7c9ff45f98d7a13d42c445b7989a316c5f48c7318d22b746158c6d08a617e4116912e86bb1ca44fe4333866618120bdc17b02ba0d743bb86812399166e33d8b9b241e2414c62435d82ba17741ae45998b361644614435d8b320d74302459986660d763bb954309e219fc33c8bd52b2240f20bdc15d02f606b41ae436f8ea628a21aec35d17ce2f945fa954317c218f45f7435d82c2550ca5d835d18b2319c61b8ae91916169c57e435da976550cb47835d0b6e1764249836f1896313c56c8c27151e314a1b7c5b70b4a1ddc34b94bb2a865a3c331822d0d4e0dbc36f84fd0b1a114c85f85991b1e632a36fcc6109be166c5ae46a7985230c42c88e448cdb1af4c1d466395b6198c56a436f98ba31dc2c684531cb644ba1aec35d06de0da456d866395c618f62c68a7a8b6734241b48ac086df0da456c435d86d22b520d1c365171d05ee0ae87770d6a1acc2ee817b0b6e0dbc0d18a4706ba284a1b7c5dd0b6e05ec1b78663159a0d6c561436f8bba16dc0bd81a30b660d741b78a2a8b6f16dc31e45b3940a280c5058a0906b613f43f9417b8b6605ec62c8c8b18ce30dc57e8ae882f716cc3368c4b17ca29340bd8c268cdb16cc394866d11fe48248a18aa10d4e293c4668a488d4f1a9cc15867a8d4f2f9c4668be08cf72e4c4668b8c8cdb492c3c08bef0742295a331c36f06ba2e12019c0331a7915de9ea949687870f0c2bb465d8d425582324d7fb18e20dfc5ca434d92922b9c1bd8b9e82ef0d340bb8acb07022fca31ed0bf0bd24312302c6050bd217ac87d43338bca0cca2dbc5e50b6d18c611b80288c0b440c2f9910e8aef44442f491168aa30bfc3a443c38bca0f0a199c5ef0be243f20aec33302ba1e7c86486050aee154458690c88aef1e7c11c8577239a17722bbc2390aee445a302d1110bd217cc88b91070bba1764258890b0282031c0429219295117de3ce90c88bc72c342a8cc7107022b72288d20b27f112e6c008c6c82bb057425c83330afe0fc43cf85110aa2165c0a98aff1a2a3fbc15a96ad20c9154611c8551219615de8e68d1e8aa31adc11c90c3023611a43ac85dd0bb235b424992191dfa12c425e80b3217a42d43f180810a7247ac7d5818306a914463cf83f10afe340468c8d430b7a432c97981531fde05040c491eb215a4dacbf544c188aa221cc7144b98a2216742ae859106e22f021e1c5ef22250cce2bb84c10aa20ccc25c8bf30aee0f0a199c4b90aa215dc260833306be3192199c33306be315a199cc2309fa60141e1987114b60cccc1d839f0d861b245a58c830826311a2bbc551097215dc2c88c0c8aef12e42bb85108b6f17bc8604577897215442bb45998bf21a64897457786be15762c88c648aa312e42ce84c10b3a15442ae83c38f3e44441e185f30bd2435c8839117142217742ec90f50312063c0c884931f8214e406d455d97ea2f9c5f293f90e3a2e0a2a8c59d06da1302288c79f0bde430a261c5971a3512e625c84ad09831e7c86444b9895a0fc425c84c1182d12e625c8d011a32393c6a144b98b2e12e45de44c18b2e302225dc1531fdd12e667689391a3512d62a88c18895b12b41bc8be906ce2e52256cc17179a0d6c63844a99b9e60c2253c0050bee258c6fa44818baa5f4c08286cf2049107e5f7813918c10fc662d859718e10d8e69e8bc918260d8c63643e78b3a164469143e195fe16545754257995e165468d40ad84ae0e8405640a7a5d2029a1b1c721072a0b5cbf9912a85f70b7417d8310868f304c63683951a79))) (q (ReplayFast.packedGroup 6 0xda668d825706d1119e2c585a106d3160cbe38cae856f0cbc0518755056e1b6465f97ca856f31cc3aa8b752fc60da415b8466900b0f24639875530de2dd4bf1836908ce0ac415bc76d20dd06660538199056e31341b88bb2856f04ac35e83592a860adc40283592a8629941b8837507c262c45bd8bbc900b1af46048b7d17f10ade1af8a648333029c3aa809b0bb215e42bd8187031216940cc82b7180a0f244d992af189a1d548ef894716c10ade62689b30d7a04ac1ca91570f062d8448186d90ffe20144fa8c9515ed066604d85a50312061c2ec80a703320f2435e85a50e521df447f9209120221dc48188b70eaa061c0c4812b0abe285427e983b099a162429e858b0cd2100415b91df31624364ab586e9009e4f9c2688343315a52cc5d642b78eaa2fa45fc86b3056e2ccc36c82a1142f1a34be542b785620e6471082b6942b1d540c489bd18b6302495791df16d2251e1588399056e5efc8374199865e1af43aa812b22ae066436c83c9100b0cbc73f82a102961a34a5640a78256029c67e8d3d1a7634542cb88cf241e20141bf8bc8900b241447b8d3b1a2a165c69e8cfd0e52026c2d2877d0cca1d92053c09b025616940538d031a86346c261869b09fa160c90788f727222f3a053c6490d7a026c2d2812b11261ca43be88ff0f56240443b81890af61764402855f142e1bb42c5857f07e211744a380a71a32305c27e813f02824abc29e8401037255bcc5a875923be0adc5b9494787fa2c6a402c8051a06350c68d84c306da13f42c1920f11ee1e6a449c6bd19da34044888892900b1af4197880512221ca43be88ff24120fc4bff87b110523462488cced0b2e3402402c6bd100a33b468088938d3648da402c6bd30761bb41b68d188ddb1ca435e983b0efa285468c42b785620e6415b436981462dd4bf182b1056f41a40ad90bb1e9109c61ac836906be52ec56e4199856e2d020a1d345181d026e04d8143000e33f468a81992e7e304a0ccc2711a76165c63683792f662dbc1c8822f02720cdc0cc91710b8f16ec66a41438136001c0a18cfc89c308bc4a34143825631b41388d3b06f25ecc5b78d1509fa165c0a18199195233542dd96f522e2483cbbe88f7182636941d98d292a161e4a138c79729ad066663697b316de55644028c1282875cec90788f7322e2f2204dc2710eaa026c2e386ed09c2224caa186b308ba098c16680a52482066453b814291275ca440e94ba89c31bb4138809b018a1382376c2710792026a33fc3991b0d171e13887550136271c1e480c5138213863aa85a10a1e022cb2580e70dd90f26c5a80c52a8652a2138c09b0f3e09c42bd8579148e4ad406292b106f22aac8d78015122109c604d82710f3e15ec2bc80c50792028c449891084e31e7c13843c9813603142bc83c90f3e62d403784e10696034c289914b02951386b6098b50f3e146cb558291251a19249738bb087931e7c4e38271b16a55ac138435d989a31cc2e38c3c856f2ccc5938b6106ba2dd204dc3c9056e19fc996809b0abe592c0cc819501e2124418184e0892331346398c5b18561ca427e8a9709990ade33f83c9265a1d542bc89c7056e42ec04d867f10be4ad41e4932d0eaa20ec56585790a1e271c15b86ec87931cfc33f875501360f244e085a1092127064e08c788923162c5438c4d18e6316c6368a7b18550f2604d867f0eaa271c56685a108ba0f2428e90bb0922039cb068a768793271c42f92b5009e3d341e482b129e22092566c09b0cfe271c42f92b50e7e1d542bc857b150e2b2c32f82b78d161a0c68282b728d12b2e7a682b12c9620941da8198950f1d54287876d1c76592c37649c1ab6642ea376c1992ca2065233fc79f0136291c95a867f15560de4958467f8136291c95a86050f3e15e42bd89c105360c0428e85130cfe1d046be90bb1c9a0f447ed467f90be4ad43cf838d268a33bc4e3825d04d2020c37682b1104a19fcc3149c18136291c4e3885f256a1e7c28d8a870e8207ac15889c1104a029436c8195061a615c1e44a878a36217c3cf85792b2e0782523c79f044518163cf85a3148e0ed4566409b813618149968a87285e5c02543c09b0c0a4cb4b808ac30c09207e6268c7318b64ffc5f44605813618142f1881f20ca0f24865481f871a18163028239103e4732523ca47150e4ad4565885e903f181411c8141013615e42bd833f06865c8440f850f245609a40dd8acd010619fe8c8867e959b291c2bf945d2569207e19f9721255e452a302c09b070e207c135834b86961814864481f870e026c28d8271256a271c25a85a306be41947358e6929e22b32138d0cb02b23e1204dc57b0e5a1cfc811879f15ce05043bc8afd0f3e1d54811876d068655ac02794b304e2026a1e4caf52569026e19f81612e5e5a24b808fd70136271c1e4881f18d91de63aa9203070662c4aa1850f0a32021cabe877895eb2bd415a885e95cf2b9c3cf838515fb550cb804ae78f3e1d5407394ad2ed92b3652f8acb85622092561c06f04f12aae7f7826702a63d9c28d90c8952f4dbc9274243ae42090a52fccfd1a7a217c52f4a8f938e33f469e8d3b1a2a6104394924c903f32c47e58119064a207c0d74a878b4615fc8434a79827233b253bc683056e133a53aca0b0d1a282c387835694db2fa4639839f168129966268c7318b62df46154a5f9826) (q (ReplayFast.packedGroup 6 0x1ac0138715138e11743ac82a30abe162c9cf96ab2d12123c9208239232a2094bf38b14814f01ac3cc84b900d6009c3cc84ad014e16941c485d9147e04ac4e583c107e215fc22e81490db2104ca6d8d7131b24d14ad486a51d7e43347608ade829305240cc438992c2130c1c443c187120f0468086ed1a750f06390871528ae44d447691fb224660f468a43899a06350c68d945709fa5462053c06b0f320a8c03280a71016271c1e08aab05360e2413180eb0a3a049c3028d2b1b710f0603580271016217c95884b50d36271c95a82a3147e04ac4e594a924ea11741e08824814f01ac3cc84b902560f6403580a70b4611742c5802724821384405c3871035138695a84b5104a0e4427047799b72592a270d2b1096a209438a84e0814f146c2d18799054601944e38a8f2d16206c143806f235e4cbc4d28d9281370564c2c406b8abe026c2d2806b000e175c0538797099b5a8c67e8cd51a2a2dbc22a84fd08ce0ecc93f87911a6219e439584070ee2162c786446798da304c15b813906d308bc1c891c4814f026c03585d7000e33f466a8d151a7631b41bc85972dea483c47b8da51a52222c45880a708cd0a5e2038d30814f4d149dc8635229e34c2035c297101631cc3aa80a3014e026c2d28779161e133469e82b50bb201ac1b486b308ba3aac85d82cd1e990da66398b0f1a7a0ad4c56406b9a06346c27e8c73161e34f415a83750eaa028c4f48c19045a25841b495430d6642ec0358f4d0db2387a266cd030b42346c65784fd099a222c44787ff24f65e945ba944d18322584bbc47798af215ec14b880b18e61d540518d03014e026c2d289ff316252ec69e82632176176468d89611e9a1de427e82b1105e2dd490794f104ae160a4ffc5790af631cc68185a50b42176468d8caf09fa1334447927b10861de64f48c1912c20d7cbbe877916e9275e15391df1ad1251653697e32fe1216e7b3814f1fdd2016394872719f512e62568804879b436425c40c9873e032446e437386e6053c1e64297814e202c14b835901361694aa1922d05670adc35e82b2856f304c1af8c6c856714fc1af8c05181213d43f942979016026c2ec857b014e169415b82b30b42117435998b103c63aac1668665064e0a5c48187830efa0e643948b60852f1ffc45b829716de2f2458496ef1a510a5ebe88aa70dd23d342688296864f19946368c5b189a2d041938add172a31a4971822b30224c52159c2b71016026c05385a507560aca32fcc9b2f4a2d82159c65f289a0aca37bcc6d18b631346158b4115ba2e5427e98512f8a1332159c55f07c2199429f82b310b6326c5b086f70b2a44c242dc72909fa4b8c481890111fe201c43b9209249e13340788b5303260e640468f00856733b439482b28cbf0e0ca38453f98b6313461584918b2a37ea15bc80b0136176405385a50922168422e9543056e0ed432f89b30e52251215bc55f307e197c705984b01e2216c29f8cfd056e304a29fc6bd13ae301429f8ace93af0e54c76890312021ffc43b89f515ee2bfc394924e90b731b462d8c4d0d7a4b8c39492228cbf1d5452f89d700d6039c13190bb1e9a0ac45998b691c922d82248c9470d7a026c2d2865f07c212441c798ed120623fc3ff92090fe627d44ff44918abe026c2d289470cbe0f8424880f1014e382c50a449190b6124250ac0a70cbe0f844a3809b0b4a157c4eb885b01e220a6b2581928cbf251c35e880b0eaa026c2d286b501ce20a41c798ed11fe48248a187f313fe197c3b8850f076a0e3c4ec927702f9197e04d85a5031e1764249857b014e1cfc1da865e93ff316c09c8a648cbf0e3cc7688ff24121fcc481880701ce1af43aa89d713b2197c15891571e3a27fca3981a9029e528478f47f3980a2fe43f98c0893ff1db41318f4c93b32ccc5b4818527fe2d824ebcc5b189a2fa48e58b40928f33f468a8c1314260d1c9ff485b8d7a14fc5ad8c048a7f1ca43be890111fe21dc8a1924f0a7e3024381950e80d7297c16690d91e9a01ac85d4829814e60fc04d85d90af215ec33f8a5f0cca15ec2bc809b0bb2029cc1f867f0b4a157cb25819301e212444148ced193630145b0869d08a608bca4d48298e521df44808877249e30245b4884d1779202e324879f014e2aac40588430719202e053879f100b0e1c5554779876a19fe05288048ccb1af4a2346179dda49345de4467879e1d921e4c39510161e0a159cc9f15fe2da4c8698112f49086e394924d2f4e19944768dec8333302460b8c051666165c33f4149829220a46808d1923962dca0a4c32f18b631341f88a6d0291029e04d85d9014e066467e8d3d18da086c1b88bc8843731b44ed8493031204ac2d282b718260504957821b05661d54aa185a10ef10ace68a97a710b61fe458484fd18da275c4ec8ca91426632c4ff983b034a06a4965866f05665d3a15bce491a290666053809b0bb206646818d1b18e613f415b8371179d0ade63981870312169415b8c190282086c58782b508ce08ac5ba83c923bd11d631a8b0f04ae32bc1258475037a181c1f486171a5d119e68d80a30eaa04ac2d2836908ce550c3bcc6b308ba0d0c1a28695296612c47eb421b8d6a08e4a2098b107061cec2d08519039655bc3bc821b2cc1201636c8c9528290ade1978c7301461d540958805161e08b415a82b7059a1b641b486b32f95) (ReplayFast.packedGroup 6 0x4761b68075071e1a6c41a83b516c224f4394991311d901d603a80270292048c68189e513ce30646a18d3d0ea61c5434d836d0ec223d447988b1116e228c1c48d370c7e1aecc3293b52e865e1c297861f0dc61ccc66d81dd03fe0a9c08e82d7080a02f4c0398e52cca2dd21c4c1231a8630641b68075004e0e241df8123138e27a420943bf8246350c03a80270e2a30641b68d3d0d361d84476916316ea2584bbe8c728247048c1df8cfd1a76304c0e5d4fb0d86072c68a43bf824601d401383c7182e2fb431f83bf17d10d7634d87150d7a522cab088f511e622c4451835c878f048c03a80270292110c6808d35095a18fc6e98cd9144260f448188b1116e4ed446a81dd08020f1c5b986d9014a5b5cc038693054e132426886ea899b0e7cc198b648887048c03a802702921c5434d836d0ec223d447988b1116e228c2218467935e26c467d863f2f0e4ed4ba188d530f61ccc100811d08522cda221c36d0e2a1a6c3b088f3114623d445886bd2ac24e9c635835d8c7e235429887328247048c4ed8d3b18260db452f8413151d048e03a80270246305c256869b0d7a12d42b4412380ea009c09184ad06b90f1e8aa8d1886bb278c0a48065179a1c644268b73297e44842098635087e4e8420c8cc328ce141c14bc319015a065eabc8524824701d4013836d0d361af42b4883502921c549d381230da25e3c209882482471a6c35e835d0ad101d603a8d031832065c5e78d370e5617ec6a18d3d0d361c7472984fd1a3501d614b85a5078e048c40282970b4a01d469d94fb06da1b0c9268d1480eb048c14b84431a6a340440286bd00ca12b45e6807505ae119c31a8a3488cf16943be88ff2286240c4588dd30c4233640ee96d71a3208a44fb4443900a169435e877d11fe1eac1b686bd0c2d048e14b85a502460f1e6098c05182e630c17dc8ff0f562ca45c34123852e16940918cfd1a760db439489db179203c438e9693082634a4c20865c82470a5c2d284ad024634044f18bcd0e5221345b984130bb1048e35e869b106a0becb4981231b3e55841ca872918990bee5938b610e3a647214bc79f095a065c0328387219642b48618e67068e0bec6818c191a862f3c29685330d360a5a17dc4ad00ca0e1c8568e672186432c40284b5072a31c434d8395189a2e5429682978e3a394a0e5c1391455065e256879f032e17fc032832b070e42b473580a726be448489984132dc24e841f18524832f1e7c032874682471c7438d8bc481e334f46098b6f16462f22035cd4319ba336a032c0f100d628fc032809baf522002032c09b000e33f403580f11a2a13f401387250546157c09580650b4a588c2eb8cd508aa162444488770a7a10042038d310d9e18cc316919716550196078814100d6026c17d83b305460194a7094db2d120e0c11c98b10d6a550cab781cb0a325982078c09b000e048c2eb8cd519fa01ac01387250b4a157c17d8d1509fa304c09c84550b12222443b853d080e34c420086cf0c660a8c3169197249e03c423384cd16de1e2c0564123813601ac17d8297000e345460981390772001c6368027032e538409194db1a6215f4221927d2b523fd41e3897d1fc10a5e03580270136001c67e87250256272c68a96d919fa13f42af8cd52c9e11542dd858908ce22245b788770a7a448414b42fb85f6026c003806b004e33f469d8d1516121c542cb940111da48d4b7a848485f7026c37083b305f61924003806b004e08e41ab82d53026169467e8d3b1a2a1c9438a85971e26515a370c09b0772026c003806b004e12e66098d15027212e2270c6e11a310bee270806b01360eccc60962305f5138604d83b909c11b862dd8cd88d4b30242dd8bfe8c0b316c2dd8c3c89c304ac04d800700d6009c25cd31719fa34ec6098d150e4a1c541b18bc8890b5b6466a436389fa165c1b682d706c645c44f68c1486c713f42d294e11a625d8cbc542f1976206668aa8bbc82931c8437040a7928a28a204dc0a700d60a8c04d814931621e84996808a8293026c03580a7054616843d094410115026e03580a702920d64c04806b0546029c0a483592a86146c25c809a829301ac05382a3029206642ec84b9265a0bc4555876f0a364cb46d08755054628fc013855f010e022c40e801f003a08eca49848506c512e603587a0833301ac05382a30f424cb4555819905e31dc435a808a83334cb46d087550546019428d876f050e271c68281990db25ce20a4c06b014e0a8c3d0932d2951029e0a48359014e48f42f1414980d60a8c3cc80a700ca05242ec82f109720a6c075851d024e34ac2708d9500da2eb2270d22f010d12e6178806b05461e6405381490bb201942d1851b08ba123c75582d103d6210c1e64485a9b60782178c06b004e28fc1518799014e05242ec85a50eb201940958189255e0f042bf968929e20fc44be82d1036d052603582a30f3201940a48a47138e0bc414d80eb0a3a049c6958779098d0bc603582a30f32029c52389c700ca168c28d845d033249042428eaa8333217c95a82d1154620920a4c06b004e28fc3cc80a70eb204ac957814910360f040ad8343027a3e120a4c06b004e28fc15180a729524abc95a885f25621c54a4588f5116e0524b44885f25621a6c4e392b50eb21e641518065243253c436882d1104a536c15897c1268a0bc48434149a562)))) (q (q (ReplayFast.packedGroup 6 0x5ea4095811d19fa34046768893176624443cd869b138e1c7447a88f311da22c445b88a3246a055c013814908ce51b4b7d8b6082af1d648a5874309f618d4b9d9665193653c45b0411d806608e48fb812b07565b94bd482f10f3e5fec3ac87290376055c01381cb04361af408e94f1138e328cc1e890311fe22c43d598650c2e07fc6b8411d823a098caab421b9a7644b410d8d14823b04745b941cb804e1adcbfd81cb078218d442f89c7268a46546934157837600cc11c91f702560eacb7297a905ba0bc43cf875900ca03f43a38743255a4a9431a81cb0b1614a4041815683975fec0e594f1138e1bb454741cb8cca60ec68c8d15177a243c5b441bb8e5200cc11c91f702560eac178879f2ff601942bf85a321ae0e640dd802707821e0442f8a21138e0d7438a87e7039506ee88883ab2dca48bcbd482dd047203f48a587470e864ab49528507245614a4b1081bb10de0c1434042f1806608e48fb812b0c92313495a8c6d07e21bb215dc35f1c910a1646487fb13e9024e41c978911f501d634e8cb4806700cc0328075183212d46028c090e52058460986bd0efa240c47f88b124121fccaa1835901260e142d08c19180a1d5407394f117fe0a1417a8bec850b63ac6e99501181d024e60c87290d7a2fa43be88ff2412240443b8903116e201c27e895d12be2ccc05382b11152203c0d482b30cea19a422a845b050a5ed4be08fcd01250ace9e8858084a306f48a4423589fa0efc46740f18272390c337983a806700cc013814900ea1e8499680f11a06258468d88d9195e13f4b9d8bcf03330b5c38c83be81e301d401987a1265a009c078982d068e066411a83b5057503c603a80330f424cb401381490d6a50bc3b883590b16251c17886bd04a214fc1da80f1072a0f1c15993ff0e320c6c689863f137d0efe3a9867284a31994128438999da344cc328cc6868f0524c1682f1068e0f84116838917922e945de8bc70d7a60a42fd88508713052416b871907120efc67e8a131c8634521dfc7530d7a60a41df8139067220b4415927b116222dc451890725c6119a1dfc6bd19da344c2fd863f0a5e232c48087bb30f660f422784d10b4a49021c4c753138e1f3c47f9143067204e46768d15193e344c4598cc6868f60b43328b27156e08b41a342f1909a0bc211ac06505ea06663328033004e052403a8755046a1acc0cc919504520d1c5d88bbd22aa2c9a1a3c2d7109a2da45b08139107a4b8a0ccc9c70f9e23fc904832b109a0662195cb6916c22d6417dc13911850bd689094bf2266104c21f9287083108d63328235073e061412842bb85760ace03a85a10066009c0a4806505664484a5f9133082610fc9d08419138e176427887cf07c6442c480981511461c6409142bb8bfe01d42d087550ed20acc36997a2856701d42d0858b0cca08d41cf8250846b00cc0138149046a297a128cb6914d62d8211ac38905e22762019c07500660d641af954318e64ad415941f789561dd2078ccfd176633b435e813913f900ce03a80f118e634f468189e900ca2f3c0fb8b75076a0bec1288d370bf61cac35d89611a3613f401986350576029417a8d2f0caa0cac33f823505c203f2195c385161e550c5418cae846b0ed411a8a8930950bd635d86992e5a0dbc58788cb2a1261ba15dcd031a3613f466d89c708aa453c9608588806734f469b86bb0bf607dc5ba83b505ae31cc3a9874906320cac0198a271a5e1a6438f836f0e0a1ef446588a51162204c37286e32a0e182c8ff82f505760ae421680e90fd900ce68d8d3d13d24d149bf8caf04ae0fecc308a8308a6222c5878ea70cfe00ca128cbcf13d25a4ca5f84131a5e18d49248251161d0bee078806500ea34f45e781f716ea0b5c6398d0313d21d4c17d8d370e56258468d945109fa20ac41787c7241e34bcb9d8caf2a8616848a483fd1be20e1217dc3b5032e104c8569249070907de6399603107220b418c88b70e9218d4be089670d3a1a645878caf243e34ba078c07503ee4cb40788347072a1af429f40f180ea01940fb874706564cb407883b50eaa42b473c84ab070a4d7c2c582351ede207c4a389ef0d7a20140a789fd078e2eca0fbc0f100ea01940cb81f7100a33ec6268bb30d8629e44fe41f780ca065c0fb8395172a31ac16b8c5b256a04e427e8df311fe48248a182fa83ef01940cb81f7078e0efc417927b241e241c3d8921d1a250efe39482d72a62231cb6283b519fe344c68a83bf0e9218d4a3a8dd31a1a61ec2008cc7054e13440528d58877f0cac1df43c7977a2ec472443bf8eaa51443f48cff15fe039c9af8153029e5fd20fbc72918da2e548f488ff228633fc62d4197876a52fc89081f722661cf41878413015a1c449d0819681e301940788cfd189a2d845d98839109a0c6440295210e9233e431a8d4681e3029c39480f123d223fc9048389172a1ec45de4389a3d223fc8a1884d19fe2da217dd76f0b110a5e65d8c0883ff2f3438c83b51a86340439489e300ca104c8908cc319b25b849d092ed07c64afc09141cb9a2635c49d94123a97e18d414b8734823b523c3c0407580ea047460c83b51a7a350c34d838f16ea508c5e7411d80ea0e3c08e8c13180a305c35e872905f6479a08ec075071e047469d8d010e5247a447f920918e21ec468c411d823a33f40e5836d023a2a3c4ed841314bd) (q (ReplayFast.packedGroup 6 0x4ac915818d0396078c0be8d351a0234645b9844f19b2065c203875108aa222c43588b1281a127c8a7857504fe1b74bba417d8066024c1d982dd255a48bc3ab97a90e2648ac0c682f1039601949e196d306b213ec09580fd2ab24d7c34d81e3050605f40d4879b034a23b46768cbd246a5d6a0d4c58b0afe165c6b88529177a243c31b83fd1a210696158869b0f3603ec47a88ed116e48d4be08435035206940fa89d12e76334c4d0899f0c865c720fac635198e344c26a863704bd072ea7081f503060c5a0a0c76111da48d409c85970b0a160c33a8703248d048e34d8715071233ec65d8cd2812700cc0498027095a05041dd81230971065e22783e0824712b401996d92eaa16940918d01182e2f340e58d18824700ccbaa85a52db20eec25680650e2a1a6ca45819711e6095c45196e12242141c9d081230df61c94b488ced1222556a0a0c02707725b6425c81411a02305c5e68d19089e072e39284fd05ae1c6409c83bf07c1050638a869b0506065c0a08296832f2ecc5de8cbb1751050638a948b11da458c479881711ea22dc45886c10d361d5c16b860d303204e467689bb137a0e2466387250bfe538436785a500ea327c0a08319063e0c740cb91650dc6259c05e84d715fe014441b81cb1a220ff48a48ec70d6246d490341cb8e4a23d445288f306de2cc427f83ea832f18d432393451a21050638a948b11e6228c40b82f30e6a06f432391491a21024e0328033095a05041dc96d901265a8cbd981970b4a072c67e8c131a762f2468a871d02721e9c1b141cb83962ecc5e68bbd19ba2ea20e5c5a50282095c6808c171a3234d466c82d7027213f422a872b0d76101c1f0888b039621acc0b849e84af1a6c594871d11ea23b443588b1246a095c14bcc05052e2ffa12bc5a504ae5a4467689110272252a12bc69b04ae32ec6898407229e63ac60d863504bf34449a28c9e84af331c65187a482fb313462d89d11879024e0498c131a762f245b78c6d1a2a1c7412f409382fa09441b4844f0d36024c12b444f89c23402049c69b01260a0a1b4c6a518090a0e5b08b6913a22d62128c605189905f6128869b02fa095e5d98bbd13a22ea2128cd01182e34645b98c7119b204e427e845506d105f634d8b2911da05f46028bff13a230220bed163246a0b5c195817d303204e462d41e38d821aec5b641418e9a1d4c60b411d87220a0a035c3bf0b1100ce01982f100d6095c912811d0066095c0359735161e31cc69e82b5028204fc0958bcf06e21acc4f4875900ca078c2c58777068a0d0c4398251232a34dcb968d2f2e5e167a128cb0f1a7a1a7c6818d1b09fa2f3c4e38cdb08aa1afc2c4888b0ffe22dc3728635268a34bc51388f113aa2dd20f1c11d0066095c0359735161e31cc69e82b5179e1acc3ac95430b420cfc1a2834304a211748ca8d372e5a34bc07e81e284a3271c2ec96ad210901ae08e806b04ae340c0198bcf04a25e7a221c2dd282d09462618d1b1a862c3c354939111da48d4b7a8cdb025622d433a8d3d1a862c3c35484c3272223d43ff838113ae4c549fd82511a5d01ae08e8bcf04ae00cc08e80651a06346c11c875900d50d76907981c80d731cc6a1837f0d6e028c69e869b298201ac47a94f1232a22dc5ba8d372cca0ac4ba18635146a009a12bc11d1a0600cc68d84fd04ae5cd4221835d1a361d44657845318e62c3c1ba944d18e634f458782b516ea0b3471988d686bb31cc69e812b06b9110e12b8033023a31cc69e8d032e6a2c3c15a8375195e346c22984fd0ea20d7409584430eda62b2221cc731a7a2c3c15a979516ea0b3470c88d686bb2c3c15a8375195e346c229869d2e76222c43087ff116e5d3c33784752a51095e08e803304ae346c69e8caf1a06168c1ae8b0f18e61e7c15a895486bb350c27e8d3d0d3a08e46398ded11da48d41ae973a883311548e796f487c3340468c88c319b10f1e1c191cc8783197c57b435d825647da1a3c3fd2e0d07feb998316823b07fc019811d19fa5cd457b89b300ca313415a83ab05ba48bc1a380890a124f1499685a10f4203f418780ef16c20b341cc8ab0868f5ea48a5432786361c64b8441ff806607fc896811d17925cd4584837b064e1acc1ae83472a850d76c20866508ba3aaa1a3cb0906f6345489682f10e521df447f920912061ffc58484fd13b61d6409592af068a162433a8669089e115434a8cd50db20f3412743279a2a13f43948a1319524eb422987f9272619bcc2086650fde5d3a0ffc1ff00660bc61d5821b85ba5ea49568a0a83ff07fc35e87290256086c5d88b95158a2ef43be8375056a13f4bd388ff0ff248242c486752e19086e08e81ff15fa00cc08e81ff00ca0d0c19f82f104364cb43d0830f8b424a440a0813f229603f4273922b01de5bdc0f88529061e0ff4ab342f1806604740ff83cd067e0d0c1ac813f02561af439480652f52086c2d0932d0f42452c07e84fb01de14a41fe8aa7064e0bc42de92e32f4e23fc3fc88c7241220342c486350cea1d2418c880f2e1a0e6455b42f195fe2da4688980f30225bba10dd70103ff0474b9a80328397222c44488b10f8e34b49a293b90c6a608a0ddc5970e3a4eca08ec11d03764fbc01941bb823a178c3cf838d059a0f34832415786f21e6a0a4d0c31f5614d4865411d85e21e7cbfd8033047201941d591f705ba) (ReplayFast.packedGroup 6 0x2f9c3318be0857716f415d431d85562cf218bcb93109e2cfa127c69f055608ac12742b38d920aca035c36500d50ace1af82b283470d7c0d142fb86be16ca17ac943189d0bce26a8ea6856f6144908915e856711542e0813904bd078e59f8b3b03c62cf2035c72500d50a265c0828919210a5e5dc8d4a851361c462b8b4b1b0e3192141cc330cee318a13fc7290b2e16f427e878481270b5c04993f084e344cc209425fa3a664141e44257b09a0e542c39139237e065a128c461245508ce03291551725084e97691d928ad07d61af97808287263c6328c83188e024620386c50e5617ec27e85bb08aa050c445888910d622c443b84a5093e27148a7853d0a821b7426b86432d7a36146c487c1046602420f1c4f5028505562cb8154834b2cf461c94bf09aa20420cccc47028631920c2cbe3317e2f9a0a1c5bb05f5024e476923511e61d3427e85970ce101ae27e81390b76066417d406586ca0322019c0332db2050c0138033012601ac1d98065288249fc472932d030a33f468a8b6f19aa34c45848a1319521d4436396f50bf608acba6888a830b069427882cd079a078cc1482571c6e38cc0c2907d04e22d3c3bd87250456106413f41a58426316a032c03300d601940c6c18d03e90196019809300d6050c01381a504a262c41d9825704be0b341e680650eae269c16e914b255a13ec28393c5084204ac144828319fa33544048d3085070a0c1384289a45e060c59595bb010909c60f1875119f632f45b0827115ed0a0e0f187510e4a09fc22a85bb0b1238b483a888b080e2db4ba08b0684ff2bbc6698ba90d3e0c9a0c2c7510b2a06143e48ca715d609c622a85fb2e61097e3a88c6d187a31346358b4115ba078c22a85fb30ca08ac34f921484af33b468a8d1318b61c9431f827084a30ecc3b68231aade07d2109cc6d187a313463582512c6e28c445741f587665ea416e922f22964ab491541a5806601ac04dc2dd0bfe026c8a541438066024c03580650f2e1d0c31a879707661e4433c87710b161a0c35c87930b4a507c1ac927f2882631c144875728b20b748a5812b030613ec18b81dd04264cb498086f70c32050c2c1888b111221843ff88b110ee0f042b581a519a6329c8af8b06828734545b48bbd15fe1ff4688406b80665b6403540ad8e3254ba035c0ad012600cc1dc806b19fa26bc6028ced19f632f409c84550286009c0fa8c4d06be2ecc31f87230bf61d4c38c831b05ae6344141938511c214042819143102a0ce417982330462199a0fac25f1899050e602879711ca1e4c62681f717662d842d2858b183e580a035c033012602b41dc8065028607d4baa88e50f2e009c392825700d6304c5f6827f17fd01ae27e80270e4a1694035813906be13f401387250b4a0a5c22a8589111622c4c328199178d0a5e3a88cd30bf618fc5d482838e32229a12bc7251a2a344c1c4863f1162239cc688bbc83eb095c1418c1317da2ffc1b4872b03ea009c13fc63f30ca22c4473827e83eb115427e87970e8607d431a977a8507095c1af81390506009c14b84fd16de33541c8822f0b765d6214bc29716da2d642dd986525820caa14bc35f2f025edc41688b1178e61945d4428382720d7c27e87970e861e4c0fb86350b4a162c2c1888b111e22c493d978116da453c5ac4257981234546898cc716d20a0c12b802685071e5c3a18635177a453c95496028287050c4728c5b18da2fa461e8c6b04a21e5c27e813908aa009c2c492c130c9050e62d8c6d17d230f46358251168213f40f1813908aa101c1178589111621ac4588d89093e1b748a7406b827233545e4845506ca1c6416b806a815b00cc0a18cfd180a5b640198093189a1b3c03283b92fba1e5c013825f015a2d8212fd7b71765050e01996d900660ee40a141f58fe616042c5935283e716842ff887908c207cc90380d71405050e049803329c21694367806503ea097c0a180adadc2448401283e327421494abc918b015909c668a8cc715fe2ef435f869f056a1c643e8425f86b20adc1af8bff2a861fcc5fc807580ea222a0a1c6cf29c2169493f8797004e07d412f84fd0e4a050c599832b02720664593414389fa1b3ca7085a524fe1e5c01381f502860c6c5c38139072208bcbc091c5105a19a422a8cd505622f720a1c4fd028620b4445978105062ffa0a1c72504e2222444788a324f65e046098bff00ea050c5fc427189fa09c4141c4550565050e0a1827fb1a22e1a0a1c6350c8e050a138cbff19aa20e45d4425f981234545b48257af6e2ef20facc6d17d2316c61e84fd027211542c4888b111e01d493d8c2b0b420bd41388b4130362e520e5c5972ff205f204dd22f076649e404d419793c25dca0bec1390b2e05043348584812700cc0498cfd1a7634545e484850b2e048e27e85bb06ba4af2049c17d0126072c0918d35004e00cc68083b32db20b7466c9865115a48240cb812b282d048e0e5817d004e00cc049869b0e2a0eccb6c82dd0246610c3b0859706b20e04bc18afe82471c5447a88f31162228cbaf8122839705f4019809307665b420d4c6af068d026e04d81cb245505f604980332ab205f467e8d3b1a2a33542cb96f5111622244588877034b3454aac8cd50b7613f44ed83b305ba5ea491782f1229648ac0e597991a6105f604980332ab20ecc3ab82dd2f5248bc17892ad0e26))) (q (ReplayFast.packedGroup 6 0x4cc6448bf318ca61c4064421b8182093c35b845d002600cc249875904723aac8ca821b046f312c62985ab046d086e4d584690e5216c43be8901120a228c3d685b100ca09c42b182a1043617d2150cb9306d22e7a10dc0650e52086c38c8991131e1cdc6414271991a0da4631424f848e004c019824f04e2129435a828906b20a8416ccc53184e312c2d580a507810a862cc831f0b360eec16b80f118c109c613886b507060a263d0877284e3121425a424f802600cc126cc8f18b2319c61b8b191915086e2d8872927e21c7447693f9224663d459f40658b3a1572009c01300ca11741fc803318a6312c5c885ab046e2b641bd824d02821acc7558be5168609c4628414198a62b6434f8b9106f6312c2d585910d7a315c8e3871d246e0a040a0812b071e086c5f2424d80262e441fc806518a6312c01985ab046e2b641bd8591059a2cf4155824f049a47245f2424d8d6608dc56c869f17221af423484930b42550c126908518a2447c93290731206581c45288b7227609d4627424f8f3e0e3483242379722117435b823730963aac62b8be512a61a6c22742379722058459e823718ae5cd425d8be4846f2cf435b86bd17220d1c34d8849249a2f9409887590472465211ac759046d004e009803307f2019409b86b308ba119c230823518c22d1c2c886cb08ea60ea11ad8c512061ffc11a8ac1163a62e41274235b18a240c45b87ff046a08ca13ad3452a92167a126c6b30eaa08de2ff86d12f1e0d02119cadb167e0dec47889670377540462e41378f3e0d341c6813318ca3224064812b026e04e4bca8bf2826f0b3455d90648267167430781bb18c103262c8866c802700cc1fc806504665cd4c5c845d309616c4394822900262e6c5a380c917dd004e2c887290b6213f49d6889f01ce1d5435b84690e9e1af4c62866d14d64e4c4818901026604dc5c1895712b2256c22c88b10102550c8b68beb0e3e1f1c16a82d900261c4c41b922b046e46545f6902f2a0e187c20283ea846708cc1ac824d173e48f41fb424d86b20dfc1b6923d170508ce019879f07f216c43948065049a0e1c7358e6929e208a42c884fd275a23b4119828917e5093635b85b10e5211743ac82391d5646544d5877d11fe1eac1198c65191208d62c884750cd908ce2ce860f03760caa114cbe704662cfa07ecb8306da2e7a032c3f9006616640328c4b184e314c2d5869d0d7a0294140924b24ca1bec37c8c5130ce09c44458b3d116e259413a987c814b2de44814065894a0fe4019859b049a0194684804717de318457184b91861011e2cd8d090e52166435e98c507760c7c5358903045a0c5c61487ff2e9e456405284df076a0a9cbcd804708e101962d887290b32091c1dd8bef1316318420f8c3106ca0b5c03293ff046a0f4c5a3838f0e3e08a405286d930965b5c1508c7708c6119416494a307f603f47d843bb8b621ca42cc86bd318a0c7c481890500ca29ac45b87ad12e225cc614951130fa137c10685f50ac215940d5958e849b0fe401984a50b365cd4084c24d18c22b8c618837b119a1aac229888b10c21ffca2483e902122d1c8ef8d07054e468c12581c32f7631da084c37b0e9e1b2c11596eb22b2042463b424d8066166435e98c5120623fc3ff88b724122a8434f837b07762034c3e863518524e4c33a824d262a06f48f08c2c87770a9c8ef83ba89770d948e444b985ae37e2252c03307f2129425acc4b18ae309c62985ab229a4cf492544a580660fe4242c5b10b362654c6288ff24121eac594899c88eb04ac17843f98066316463385a709fa03045748c8b1c0e30dc1fc836f2a862ba462c84fd0b4e322c7038c370d661d5422e869f0b222e841bd899701460e146ba8b4d059a2bcc11586c10b420d04642911f20e611d40de91a3049a40ec401861d11a511d68a4901d038631f21a0d19506824f0c389436f95d2322c34f85a70b222e841bd838d19221e7c3cd871d06de23b40a0923517ea5684095979487f32ba463384fd0b4e322c7038c3708ba16445d0837b07f21acc22d84679d5611861c2954288b72ba45d0837b07f20b3457985a121090fe61c6879f21950f1e32a83f881830f1c0608bf517420b5c1b28c590eaa028c0198c8b18ce164427e85a70272193445e95a1071e2324445888f10c249ec19c98190cd619bc33a8b4d014a53c4c378c37054e137c23786e707d218d4abe8c7d0c6e09c464240c1878e03021dfc3bf2b41113e38e81408203272c6e6814b02020ca21fdc65507f655f2060c033184632445fa8ba118b2167416b8c670272169cad09171241e0ce447b80c0878f08e41e3844e86c70d8c648444f8066113c11c8c91174231646338c8b165223b491a91f702565682227c59d0b22349220cc4fd0bf1104e04498a701150f06c1c983d18a90eee1dd83c087c7007c0d443bb8d960f8455a82ab07750f8662983e118c10b9e31f82e687c3124461843c1969a2d1c59e8b3f0cc62ce21ddcae915b2124456a4389873255cc8dd92d685cf0aac360869f0e321c94a9786e511962324bb187fb05ce2af21b7c38d059a2bcc83241bb98a606ec5cd43698b2e09fc9d993cb0e3a2e721b1c37f06f22e821aec38113a10d1e1bf8379172105560c484ba8247165c0aa8c491742048c62c415582aa2e3c0dd8c3886574fc43cd8bbe864f1b4c150431f97de) (q (ReplayFast.packedGroup 6 0xd94c50821b111623241799767189d01d62ec87a1221601ae99684f0808f00cc02385af021202340358b930b221154091888b246a21ac44a80750f2e5a8c58e86cd1736136424f840731d22e6203acb9d173616bc03a406b811a00cc0238109002601ac3cb932d0f2e16bc0a083b328821e4493f8a110d7204dc27e845502462d8c07141418b321e5cb5185af14220504091888b116205f42af87430c6a453cc74814282fb048c447927b1116218422a8869028649fc1c78cff17c22fbc34e847282872fb46178b4506ca0b5c581414197ce31846148b3f0ea60d9435f800708a208bc3a188b318be194493f8c5d071e44a441688dc80eb1364b71406b811a00cc02385af0212004c0358a11028230cc6438c631ade048c03a8c808283158c2cc85af028617d2071cc2f15c2134cc65406b80d6023401980470b5e0424aa1838301c6321c6318ae50d7e136422a81230d3e222c43588b7093e623420084070c6a5f0c64040e3811a01ac01980470b5e158c392871901c609342c88123110a3c3444484d90802228c9c18c7e80d7023401980470212004c0b0806b142216642d78141028617d42b18bf11866321c640828300eb1b3c03a41438b32226444b92090246318c6308c2919be1afc22882f318b901ae2d787552a8616841ac838501ce05040a1859108aa048c445888f246a21ac45b927b112a01ac35f84d92dc6127c5f88c81080205f2035cbef00d6321a0a1cc6312ea318462f8cdf000e1b3c62e914907fa09640e782510a410506071856317e22634643809118c5038e203872b0b5e038c2c88f0c81c7318c6308719270d02360198047011a2e843648141172502360468033008e16bc08480130bb2038c1c28d092a86284427890b881c7058400981090066011c04681430e5217642d780e32a860d648fa890311fe22c4904812312ea3184114818d18be63ac0dd8dd2831b168407386b50eaa3a3c36981f32f962702071c247008e05840098109006602340a185990e5217642d78a1109e20eec630841f186213f4bfb90011ade038c4e596e129f5050e5fa8c6713260b5c1b281230272223c93d83df303208b45a68ae9249232140488c8a813743a429c8fb8811b011c01981090eaa004c2ec808d0d92026c35985a1316247d448188ff0ffe22c445b9209024625d46308adb0466136434f9291075e08fc16086e9311a0a9c31a934518ba63ac62f86d329de490a09bcc2915b6219462f409b8b321b248fa83e1120623fc4309209024630a434e9160811b16bc633859102461154445886b013630dc2d098b11916116c35f84d9075e08fc24f84a12206101c0469105064e321204dc1231116218492c973515d1011e0198013171e050c62287250e3230ec04d8be30346011a04dc1090066004c61d8143026e13f43a88c45171e310c58c8c250b42550cc58835915ae026c0c68c4105ce2cea0a1c13700262e3c01981090f2e5a8c59d8c3b09fa169c9968c25119a223c93d81ab17c6068c0a141ab8f2e510456b8e07188504de0098c3b189200cc2c88c430d7a0324535812b05e22f8a084c13702122e420ccc63f308647cc6a64109826e2e7c0098033033216bc09b81091732101c3628b93317e1154445886b093e40cc5cd4109806606642ce813702122e4cc5f888b241e21ac47b84550b5e4f245cb81ab173a1c54c218b9a835719445cd97c30d7e1364c294199802604dc5c74185827262849409818826f004c0848137187200cc62b859d06fe061462a945711da48d4625989f314204ac5f283b30885061609b8c57002600cc4b6896b18721cb46258c530b520dfc38e859d0d7e136447780fb17b610dc10681ab034e510a0bed7c307be18d4335988c828708bc1ef4137826e004c019817d021206141fb8bf305ae322401985af02c21afc26c8c65033261c40a184550436223c43388c924f6127c19c84010cd6551cbe1418598ca048c445886b18ca11542d78c890d7e136424f809b25f104de019817d03aa23b491a98bf18c209c40be8013006607544769235317e23dc3d688f5116e0dfc38e859d0b5e042400386bf09b2353447796e301f610dc2b281ab18c6083431a869b0d7e23b491a98bf22c623d41bf816112e225cc0c287a90f6a0b5c3df88910e92093c18c864f0ece29fc09b427182fa00cc0ea88ed246a62fc0848c6103aa23b491a98bf12e625c447a88b706fe1c742ce85af02c21afc26c8d4d11de03ec21b8565035608343d487bf049a093e458886b080e15d424f84a308ae586a126c09b18bd05f60098c4706fe1c740098033021207544769235049a2f8c61d85a702f909362ce83b3187656840958442821304245c88109173e042400980330b3a2e845c78511172508de1cf82933105086e2c888bc828316449354137b032563a099c2ab01f5048e2c896f4821300cc0328013021204cc6258c57068e048a099c133188e633c63241338e3a4fc49d988ed2d0630ea084cc6706c6048c6484013adb2004a023c591008d03c639087151061011e27e82d702720efa009c0130f4204cc996804681832ad46304047802600cc12682d900661664009824d026603042cd81091a120c7c16b80f1008e3182084c109006504ce01980c1026604dc0a0413398b20dbc63340c1849e030400992248183086c060824f002600cc11b82a107ee) (ReplayFast.packedGroup 6 0x3e4b6080c503160d2c42d8fab1ece40b4b558e75006a236c10390bd21661f4c05d967280f701a403d8263071901ee009807b052603f40c795fd02aa07e20c7c01300f60a4c0aa81f9002614142ab956b03c50556009807b0a0a069203dc013031e004c2ea807b290e03f4009930b02a901ee00994870026147c2d1851b0baa01a403d86b7059a196c1da8a6683f3521c07e8154831f521c0c740f981f24c34c5a9090831f004c07e838701c6216c0a0c1890281061ea438155870e038c2fb815304d63fba03dc0130b4601a407e852b02c20e1c0718e691f56430c8598e6b085e01ec7f782c3264238220a0ce1b2ed903e60ac8f5c80eb038c42d406981fa004c98580fd002622ec00982370026521c07e829f00ea04ac034816101c64244832820b023202e407c8c6d18e62fa46388027172a133434d86df045a0e9207cc81b062e1794b5585f680eb01a407e801300ea57f40fc838701c6078c0d5885a80eb004c11b80690026062c07e80131fde216c0a995790a0a06942fb4069802608dc00994870282061c0c18189002603f4295816101c6272c83290ad1f563bf405c80f904fa01d419487d300d25be20a0c14102aa0c9c0aa801301fa17540a0829f0a0a174c29581612122419442d8aab04160464abc90c3062a35747d582a714ce094c866415581fa004c2ea81410a56062c0c880452122419442d8aab02aa082c08c80b9031e430c2fb87d32bbe147c85942f181fa427c7f18153002614ac0b095791f4a0bc48508dfd1d190c9e07194710461063e0c781891f560c7e1458fee862f206c2f590bc861f054479a42fd87fa149217dc3e71a76165c68a42f58be63df480542498eaa0922179cf5102b6421a178c0fd0a363ad475b90bb05350bbe9968412822b031408a41ab8a0a06aa173cdcb1b5639647468e54822b0454b9c42d98c5232e2160c2b70a0a149a15bc47d2e910a9e3988b2c8543031c4974293aaf22232117c159045d0a3e94c8ec685071d64bec423384665ff45ca427984ba09bc34a42718522456c263418ba90e038a088c0350221050611b801281fb050407e818b04e201c43cf95432976104a0c5c141002638a407e81410026071c3cf87a10ed609e4abc8505111a269c29085590ba64d7c21c83dd2366016c09295210e920ffc312847d031509e60a087a101fa360c009427181fa0504138879f2e2a09de35a86b32e0109c6009806f02821e7ca43827907090946243903d2b960f6c57c801d01de211a0e8c1d104a243fc21890dc84b328143148d4e83a310cc12c407f820a004a014c3dd066239840e88d4121e601fc01440fd82821e8400980fd020a223212cc42d086a4392128c42f086e437a127c6510c2509367f2814f1ebd08dea43838684670dc41b28be8828734240a14231869a252456442158662156203dc9d3030606242e991db062a373408091b52f961c4414782151a8a481c03d91a51ab908be0a88f2683d307a47b041f38eda550a0f7c5f31d1903f60a0879f0ed21db407e81ef002605043d085710a0a063c2ac879f2a861d542e983b503e61d246fb8d570452016cb9c42298c4a1b6a0f9c7552316591c00e80e7011107be00981410f4215c428280fd031e15642e9879f0eda550c3aa95ef0096454cb23874883d305440ac8f2c81fb004ca43801302821e844fc85710f3e1db4aa185050ed21d542e98d5d03d2272c07e868300de277a07ec57101fa5f2c8c68d570e9107a600981052a8620a207ec5712bde012c2a6915323661d2417e862e81c7355407180fc83c7004c2ea80712af24b4c0ca41d58b523cfa0ddc50530d215520d5d579034b146c2ab41a3942228c4636418d886607ba0c2cfdf029e3d4a0becec5029e3b720a1c2fb157e2e0a09bc1373029050600996d907720414bd885d52fda0ee4b6196d9020a175402f805d0a16120439f91c0826f2e8c5d34115818a0454a744123aa4e087c35782ee82135cf429440e386be0de45c54013802600ca052c4fd1c4d023665082bb17f901d602b8055065a3732009c1ad0025011e1c19542802700cc084804700ea315462980131872312c5c88591011a1e5cb518b3d014a2b6415b932d184d0296a20942f17ca0d6416b8184811b004c0238c4b0bb2316404685911872314c26c85a900ea315435f896f0212550c2d091030f9602941c18ad9220a42141558b3d05820ebc07781e90a4648ec18793c4814b550c1ac8c4b187216a44b78b9117ca0e1416b82371686078c0c68c50811b314c61c84d90b2216a435f8c2709e21a740528e9d223a49944458c5110d622dc4b28277034901d6019872d0026011c61c8c4b18a62e4408485a909b201d4091932d184e02345f283b301c6507a091c04718a6004c084872d189630e42d484d90b2201d4003896f0eaa048ca6287cb09e20cb435995430b4204dc1d9814129c218f46a78e6c8283269c3c3935f0a4614a49e184790d2904de1ac8b910b521c644b78be5070a0b5cc50821b1112232440b976705e9048e0238c53002604243968c4b187216a426c859100ea001c35f875502461acc2d091030f0e04dc0a0852907d20ff444e8c4e82833a6cabc80d723162caa09bce9b17ca425c09c8ffe8247011c629801302121cb46258c390b5213645c88075184e02345f283b30462038e1c1980a811b16442d486bf08aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4bcc1e88a5914ba084ca5041d1a8620736005946501c2452c012406980d2009a0dfc517229506966438aad155e295c51187212b9d068e2fe85ff0cb21e8475f8dcf035a270a0a2c1ff0621050e00580252a7a177203ec07d0289036e4b184a71d2901ae9f484c880d32a5454c8c3f153500960058229004a050c1c280690bfe17f44c48dc92c1a55e420981531c065d2caa181ad05a501a6012838500d2550c0348755004a0e14114841300e201ac3d087690f0e5e8a034c0252c1a0e140a1822900161e8c1028fef2af23324701859301b50096114800b004a01a407380e31b9205067018cc9033e036e0d6811480d301a401280db0d6a05043d087870eaa550c0e697388283036c35a80250ee5036e3d180da822b04e452740db801608a401280692af2038c053875729e63fbc07e8aab1c06168c2439320814f1e742ee85df1cd63fbc7d5852b092653cca488efc80d300941148989004a08a4005807102821d5435a8d1d01b6068c3c587870b42002c1148071014e07a408a973900b656ec034837302021744b0b8ed30432292426f8a5683471e8406d4141804a08a43d1820481b70094114820480ef1e741024025870e00943b686b501ce071c3d0878b0f0e01dc85d80db2cb64e5c094c2792c4a0ada06dc38701ce071c01287a100ee4d7c02d87870016050203bc0250f421e1c3c583870eda1ad407381c704f2589403b965b058101de0e3838701ce1ad401287870016589413c878b0bb60504231805b2b76585c33d4025895601dc28d9579070e1ad407381c70016168428b80db0bbe176c9af855900c6016c01297390d9e106a06dc07709560e1c2d080e7038e036c36a81a51cc209e406b9220822704949af40db895601dc28d85172af2002c2ee838701b6612c25b855881b712ac03b851b0a2e55e400585dd0252002c1de84ab00ee146c28b95790bba04dc28f835904521fdc06d81bf26e61074adc81b681b7124c114800b01b617743fb852b026e044a053c48703f101de00583871a3a098c25586b501ce071c11485a103f2398477980770d0e01ccb9c95bb014e01141e2930d020209a413181eb03a207e41e286872e72017c1238493096e1744151864503464a4c64981e129064aec0d692ca8347017c6a796a924fe18cc30c83072601029e00585dd0bbe14141544077838e12ac1c380e70d6a16840fc800b04c608a413c80770dae1b543c681eb078a079c6ee81a303da2fda03bc1c7070e039c13c84ab0d6a16840fc83590452002c2ef86d130960f141de81e700ee029c0e484df037e2cbc53441018ada04040d142298016051a10cc255004d081642d8267061d07e60638a1d09625ce20f3cf6f029e3fda0f1c4872b29076eb35815102b23c920e8c20b1e7208140a78fc8839b016c9af40db8fee002c6438aaf0e42036a0d2c01f004662940434191839a2a520c7c05d00c24e2a0c5cb210b45061e0158006830b018c431417ba4560bf2084c04f021103f63fb80131215036e3fb80fc817b4c347ac81eb0536168c24383c5017a45242c587d908d2122c2ef84930bba169402280db05c6152432c864503c2074427441138cb2044a06dc52b09261fdc00980db02ef1fdc29584930b46121c17191490cb2086454e8297190e2abc54f86a102f505560da91e303b50506137903904f24fa4b9c4137882e1562094c4bf0ab103f60058aaf144628dc4278a4280eb00748c585248027221c2c8859d1519002e00980fd001601d403f8129020a15c4add932d2c961a8a094c01300fe15c407e8013290e0e1c094834b0252004c07e88bb030d04a6009800b290e038c1c3807f02520cb410e80fd2b760cf428d885b2d1252a4b1e96a7091e1a4450b40f9abde454c6b1407f80ea454400940758026521c09b80130a8601fc0a1838500ea272c07e968900de014ca5180f8826f01fc0a180750306062400985d30baa03f41c289d313965a24b56806f2e5e5db402f80532646528c9908e1d1aba106ca1e83cc80eb004ca4380fd00fe01ac009948700ea01fc009800b01fa14ac0b095792316049417781e7003a0214063832d0ae255a46fb8759071605dc99082e680ff01fc07e81370026521c03f801301fa5db41c380e301be143407cce691cd61c4a03fc013020a521c03f807501ce1d5400580fd0a0a4cb4b23882880eb03f41c3807480ff002c092807f0eaa039c9af407f8026521c07183870016049407e8e6b1cd24d7a034c22f0309002e009800b020a03e4a43806901fa272c121807f026f2b0ca174101863604da07cc01301fa041400580691076065203fc06915fa01ee19f83848017004c07e930b0026002c0c4948700de0402005c00b0026521c03480fd00d6098ca17406b870a050c177885a8017004ca43807b0026002c0c48e0c8017004c07e800b053607ac9868251078a0f4407e80130ba601a499681a2801701a403d838501ce004c2e985d501fa058428282491aba01ac178807f036e06441da806b036e009402085052af2039c35a8755265a277c3899625060e08a4005856d07a24c9a03fc0fd0026174c034806b0a0a55e43aa8161265a20ec0d1871303260c1c005402580420094077805b265a021a03dc013290e004c0a080fd00f601a442d942f028501ee07e8069285e0bba034c07f002608dc03d8f1d00d203f4009852b02c2) (q (ReplayFast.packedGroup 6 0x146c2a994a908d2010cac4803f0062001405185e703ae14dc0558033034e036a055d29f057a25ea051c0770142012c000851b0aa6562402b806f135a031c341868d22ee4c6495c8bae8143012c03b956b00ee012c00084470ae2146c2ff860131b20014341868b0e0e02844e080890f1e001cabc8797299e51a417d849308d23a444fd9606814301dc02581270002031c05080e703c9028602580a100ee049c2b8800b0bba1e2c1a840a180ee012c28d830080ef01dc02740898016347a03fc00b0bb901de2ff8601009615c4c6c80010c06572c2118015003a039c0c54001809615c400040759d5e17ac74d400180ee012c0008075000a0fa428d809700fe592cabc819480ff01dc025800100ea022428d95b3000a0fa404b8d05023e527c279807f0f2e1f0a044c0770096341400086830f1e146c4e395b280eb00141f480d30a3601d203bc00b00ee0006005800080eb025c1084001809615c402580a11a0a17fc30098d900ea1a0ca4f80890e7e02ac4d6800101461e5c3ca8dad017e01748c39688817f1c3c2ff860319a10006ad18101008600141f48e130b6a3a7c7238e931d7235e46db8499041e05ac00040ab80960284682949f0bfe1804c6c81a50bda02ac68f800704423352055d5c11b350226050804b0d061e3c04480a28143012c2b8804b01421cfc05596230202566c00283e900ea384c017870f0bfa051c2ed85dd04da1e2c05f960d2c964f3c997826308d20fb467140ab814202ac3cb85dc8157262405081a30f3d028603a956900ea1d1402580a10096051c2ed85dd242e307413640a193122284050826d0bb50286341868d0e0e3074569830506060a7203ac00b00961cec34180750f1e028c2b880899a0a16d475d40758016012c39d8741261601d408f804b0e761d04b7f949c80ff136c0448e9a80ef012c00283e90a36635404b964b04d901d6005804b0e761d04985929900961cec225868d0af601d499685db0bba09b40558c1d017e01b48bb9217070d01d6025964b04da2c44a548087042e007404495f71489012e03b804b0d061a2c386870700ea0b2cac489ad00b2010469f82db099e269c4d981e31d5101d603b804b0e0e01d43a4807f03f2269a03fc70d1d5201fc01985550aae355c20180a1099501fe386807f0806047c03685550996355a03fcea90d061a2c38685ff0c02155cb3184c505b6527c2798a7c80eb013415f819900ea4ae403b872d1d5201fc346870f06aa001401785fd1c06377c6eb8dbf1bc6010c0a882090c0e2a444e68d110b7e5e820ccc04d0096049438680770bfa17fc300873d03da3aa40cc80330aaa10fc207841a8333012cabc819880eb01343868077009600141f4957900ea002cae58ea903321d0c3b6904f0f3d066638685570d061a2c2ff86010e7a598c3c784c505b6028ca4f8199197901de025807703a21d24ac2918e83a3012c8c68076839b046ca2140778e0e269c0e68747009601dc0e6874903f2078403f868d0e1e0d540e880e32b9a380a0fcc48708ed07860e687470d1a1c3c1c381e106ad073602681cd009607e403bc0e70eda01da0fcc2c300fe073439e868d0e1e012c0fc83552572074400285fd2af2038c6d48def2b9a39940b1965483f3049438792a503c31e2c8a041cd8e0e269c03f804b024a1d0c0f681e1039907b624380c71cc2595a0f0c0e705dd0736acc804b0d1a1c3c0e683551c060746346870f06aa3724664836d25e507363a181250e1e0e1c952944d075a073460e8de91d0e177a0e6cb110e8506966af814f1ab5068e346870f0f16253a0ccc5ed19ea35e20a8c11b1bae054472b419184d232920bbc27b0f89050e02c805309f1046602c805711a1040608681191b4d03f654d8a41072a294205ec12f025a2f9a054ca59149a158c52840a7813a283c52b408981520642034c7150331019603283f0804b0094034870f0d1a029c1a7897f0111029e034868d0e1e009404580e701121db4053897f06ad029e00283e92e025cbc04b408b8f460226034802503461a0ca194069804a07340349453028501deaa1841280d301dc0058069004a0e0c3ac80890ed61e1cb12808500b656ec3ac82dd2d022caa044c07703a2009203bc02500d20e0c3d082ef001601a40128383039a01dc3b78423078a022423f85dd0bbe35d416681eb079a1d6416e91a905e902260128069070601dc211800b039a1d641e2876f1cc22074045808903d6017c02e95bb003e00741228073261a04046ba9493079a19840f0898480ef073414d4069839a00940349453001601a40e6802500ee55e4b6e8231014d01a61c6806901fa073401281ed08fe47b43c3943080d30734012844300161e740e680250eb253cc03480fd071e0e3413485df2af2162c2d281770bb901a6005879d01fa07b424381cd078a00943ac94f3071a098c1ac858b0b4a513405e83030fee01a40d281e119660bd205ec025039a0e34131879d00160e3c3ac94f304d202f20f6c5a301fb07b40e680250eb2002ca799453001601c4abc879d01f907b60e6802503f200940e69431039a0e340128759001653cc0f683590b4a177c14d92192af212c47eb87f70a3a15dc03441ed804a07342d281ed03f340d422141ed80161d64a799431071a098c0058359053655e40c787f72912136c8088f15210e3f0485280b318f6) (ReplayFast.packedGroup 6 0x58fa027c03d1db2010478385391e1e14ac02a80591e1615f40208f07007a00fc76c8eef0402043c396804f104224240e0401b9e1600f401f8ed900823c1c7778201021e00bc00d804f0382208200dc02f00823c1c7858427007a3b6418c803f06260b7496e8eef0402043c00a801b008a06dc174835b1dd646dc6a482610e2d06de77e81b110823baa0d8c055002e560208bc03d1db2010478385391e1e0c643a280532c120104783803d1db214e478780550a5614ec78b963f0e5a00fc7778053003211a46c081171df2043c10084831e0a10941eb896307d6212c3fa8823064a06c4357861903525a2c22e84b1051d06c601f8eef00b24bdc77581b11a420abc30d92cf003904f6168801c822f14ac29c8f0f0e8258fa070c25105a10346184813c803b00740708fdc803b0bcc12082f301a2157c0708fdd03d6009400e907d0a2e045a00ed5cb2b2e0074224918b0e95045e00585f301d6380a070c00b28ca102c0708f5102b20b0483240d181a2002c84485e9022e14ac29a8fa1023e3d440f581591cba419445f81b714a1045e06890890bd2002c53e855f05e60c147d081170a2e155a08bc2f3001638e47a881eb04325aac77b811720f90c1617980d100160c14abc8ef71ea207ac0ac80d92d5637ac832907d067e41bc2f4811b093610cc2b3887b10fa20ccb4c85ce8483420c28d8240863762c40fb431789265862187c2372ed90bce84382f302a63f74183c00b0815034671c816101a2086478143059c720862068c16101a255e4a3281ea81a3034406c81ea844b08948c140ff81fe15cc2ab41a38a1e068a11ecd7f1dad08ae11e87c2843708ac1558bdc811b30cc1af808d193a0c1c18288ff04363282046cc33065e0232183c5ab19410c161ca8783243a48c43658cb7192e48cc5ab430182721644acf42ff804a443a0efc1df067e3bea17ec0d71b45099e9828294849b00f49894099801602640e8814681331414abc872d13e6558c07f850501d6358cabc95ef07ba10e46c1872d13e600f400585a307fe1d5413380f302d609bc119865724aa4c2c04c876d020203f4126422f8e221d5c3cb8793045e4c2a136c50504d90bee2c7873885eb309c0d68c9a815f1e5ca204079a78e01e405741bb800e06ea178c5050ae2360c176d5790ab10b9e3cb982085c71aa43b042db8e524b8c2de84fd24e1059611d8630816f02dc76481651e6102de0b981691d85003605b849900190b4e74282d318ce172c62542d38b8a16fc62c411991d205d408c41338d8204ca060c0c1156a2daa03cc07903c10b3e0978e1085975aac10242c3823a3fb20dfc5050aa9000600081be85430004150415580020552094c0010251048e0008122850700041414279800209e2160c00106690afe0008de4857b0004b9c42b780020b3a154c00110a50a9e0008ec685470004818429d800242ea14bc0011d410a560009616851700047fc427d800235aa13dc0011ae909be00082fe84db00048bd413d800204f2133c00113bd095e000921884a70004bf04251800253c2124c00105290916000964c848700049af4237800252b2117c0012c8d0886000955e84330004a7942178002467a109c001298d084600094f483ff0004a7441f9800246e20f6c0012601035e00080d683cb00048da41e3800247b20f0c0010d290766000871283af04bc4ee41d1800254f20ddc8e5286650c41d682dd0d9e5b6c8c0973319721d2a0d3c30929c2596c0dd41a5aef65bd20d1c0010eae3eea0bed64b02f902f605e8115822a28ea0ccc5c50e421c5489a96f0831f06ac984418b91ee4f24a1b8c7f168e5a4c63b4073827201ca089c001022505e6106958e82d700042a8415195660c7456c411d82d205bc7c5411991d205a49508f8c820304040ba81668203059c0b481731dbd03ce000965081d700048a540e781ce28e452d40e786fe0de451640db80023b1cbd140ab8b7a1062051c5b12665025e365838880eb157c2f0407386c2095a036c50707e5013e0878178809b01cc15b404389ca138a018c361023900162148db08003028c00280432b12000407385e50062036cad940438062013a002c031015639ca000c04d00620004002802f07d2010c027812701563acc218807508d2025c22380eb018e562429580671bb607ec0368db5006a04349ab828a80db14ac01880050a920c8c2018eaf1d2201b4b03849d1aed01d6018804d009e049c03a8447018e063c0334075806202ac07980db00e903ce0188eb301cf00046e7404d8062013205fd6d3028d00c601880a381b6000408c8041007a1c342fe85ff1a7e28fc16d89b9136626d44db86392bcd00c605180e7084602fc055803101e656240a840f3800202ac06d80bf1d52373c95180a2817f146c01840a3815603cc01880db0002146c75d8ebf1d5a17a46e74031806202fc05196ad1311028e06d80e7058600043d1816a8063028c08080e701e600c2051c0ab014602fcae8800117a251e2051c0bf131201bc05140bf817e00c606d803102d700042548ebb0bd63a8a0a8c001233657a46e741018bfa180c0ec40f380021e8a06dc001004902fe0008bd8815700044c040a380021a3495c95bb22ed028602a80f280ef0bb48ae404b8e5632b2018c70d2b8d000605080770096146c2a9958913f2012c03b80010bfe1804c6c80c70142))) (q (ReplayFast.packedGroup 6 0x5ac31a81d104de0c2c1848be7045e2e4c6338c5b074231842dc9475176a4344822909518be240c1009521114a012462e842f0d321c7c30440db833a02de0d680728043009405b80fd0ed2168428287550ae21e5c2ef802102121d2430a827d0ab212f425b80da8213008407e879703a25b54084807319923dc40d6836514aa29745a18a4e821303f43cb875504420b540e885a5033e37fc119819d199231b40c08c72804303f43cb85df0ae21d5411080b70b421414084957902d657bca9180210616486c576965e821315c43aa85a10a0a156409b83312bde090c5aa95830e9103f605b85a10a0a1d5408480fd22d600942b8930b05fa09f410a95ee821314143aa81d881fb074405b83850b4214143aa80250ae227e4985956905fa149413e855907ba454c19884bd096e2ae44f840b78a0a043c9cb93df016e1acc35680fc816f043c9ef8109016e177c0e887550ee21e8406b89f9070a0bc425e8411096e05940f0410f816e15c468b810903a221d2084c1090ae202dcc044109ad1e550c282939727be03f619882ec816f02dc07b8774816f074405b878b110102de05b80f78f2e009205bd3e50ee102b60b18fa8813f316c5f4933118e502663cb8792812f067462d409189e655e405b407b9fda05647989579043213ca03cc05b0579017e1618fed2af2017a026c04d004a03ac455973e80bb00945b3404d9c06051c01280730466013402e957905861db41bb405d80e601342d082331c06051c012805d1fda017e0b9817c80bb051c7018073009a00941c280910eda4edc2d080270eaa4a143c982112eaa03cc27885050a0e145480994f908422304712826304d2018cbdd92cd2b5233dc21e8cd4809b08cc7018147004a01cc3aa81f700f61e24026855f00ba1dac1c2805f0a4648ec294821904d209e412e81090a1204a42798e61061a362a02fc073004a01ec3aa9579048613cc02d83b703f101767f680712af20472026c1470466380c3aa804d070a3fa414e8070809b01cc0fb8025028e01ec3c487550d6a52ec048803d2af20134108821904d209e412e845d24420a8415e84c700be0174a7596f3226e27aa026c1472af200f403c85050a12141cb9581650a5201340f040919a3a13ca03cc02500e65d54079807909e501ee68e810080e700040128a8500f601cc2c580130b2a1e5c9a98a6280e7294403d80731c06290454280010b4a02443cb88e5143e07d4417920f19564cb4531409180e62904528835f1c062a1400085a5152a2a6434d8ded039623b437997d680f72a5454d86bd00e6380c5208a8500021694528835f04be0f2433a86fd2a7101ce3ac82dd044229440398a850002169454a892d14fa177427e83ad00f61e5c54c80130d3637b447692350b0604ac53a407b804a0002039c00100e607442ee4073875a0744c1040318ae2001a000ca5100e629bc0188001141a2a1403d97c903a262c454d8a7d0b16633a03dca8500e629bc0188a9515320de434d89d103a229f2039c001141a00c454a8d51153601cc35e8a7d150a09fc2488a99008e298a039c1d1006300c454d8a4100f601cc54c407b94820d7c0188001141a1ad403d802715362a1415d82b314fa29bc04c888c80f703f454d8a41152a1cb431587a111fe1dc490491430b162a1470181968063290454a9755143e261c54a8a4100f629f4baa8a1f125624a40488a99002600c2048ca41152a24a4c64879714de4edc5428091152501eebaa8a1f1172009c3ab89f30442223414981a6800300045208a950d3e0ad4123807b2eaa025c1668027050a5d0c54281471c06027c7ec407b800201ea04bc00114822a54123892b12525d5450f809707222a6401881532ec9025e3cb878f070a19e43b9407b952a29045ad8a9a80030dd454a869f056a091c3ac80ad153603dc50f82cd073200743d082dd01d600040989127012e343418c81dd0c6a0c4c3a482110a8a5caa000c0ad01ee2a5415a8247059a00743cf87a11536287c1cc875906ea24b4000876d021e3d34b0697012e5e0d1403d8ef107de419c3d9906a821f091c54a80ad056a03dc166801d0f420b7450f8a9b0eb20a4cabc80d7231629f4189872903ba025a000c7591c3a043c149829d00020572087d46503b503de07b82a5152503de056824727de2a6c54a8727125a03ac1d4944d09f65c5c0958a33150a0f94b968a910d5a09ec53797e5098102b6bed83ad152a091c13982cd0d8203dc54c869f056a5384549801d0f2e009c31f8723152a28cc12a80ac81ef48e450f8a950eb60dd434f801302ae23d43ff88b7157a5994c2781bd14c64524548863715261b3ca70838f043501ce00980731509013e22980aa8037015400b80ef1d96006c0ac8efc803700fc777801900363be40c88eeb03fa00f476c801723163b2c085805500b2015c0298e4b04c6007400a808708d2010478380b902b63c54b2f89631e09006e02780a11d9600f476c801b007e03dc0878eef04021f5441183210fd60154029801500ae01647258247038a3bac8bc8261003a0f2c77e404f80aa005c00c805703623bac0e982691dfa0bac500401b822e013c01e8ed900823c1c29c8f0f0a560c6400c8a3f0e5a1d1400d8f050a3a18445bb4117807a3b640208f070a723c3c2958055022d013e01e8ed900823c1c29c8f0f0a5601540278117822e) (q (ReplayFast.packedGroup 6 0x1d6a2698b1014e03dcc58944d059a07447a680eb0a2601cc2ee807481ef0eb404540dd8a120b940ec408b811603aa051c0a1021d02362d585c500e5011e3ab804680f31e5c026406d8b1e066a030c12f0b2e3a62023d65b0ba21414079888c807b0d949b3401588d2005400585df0016011cbe7814708d20054005822b007a31e40f98286807b11a400a800b0456011cbe787552af2046403980612a86090c14e876d0079018680981ad0229011e2348015008e550c005822b0bbe051c1de87550b4231e404082692dee0a7406b8086807b1f2c19940298cfa31e40728090802b0054005913f033e300a00dc5a51306347a00ac015008e00543aa8251244a002c1de801b0052550c3aa86b50eda00f406b8243053a45b48c5806d0e92560c0089194807b051c7958e4080531ad43aa877105fa051c0f3401b839206840704015802a1ad43aa801b070608e416e91cd06aa5cdc10e944129ce62c414481ed0e7a598200dc00b002a0c6435a87550432006c1de802900c252a476981210079018610c805b007a08dc6f5403d9da6040406e826e805328bc5248a3d1072286a00dc6d9057a0b2482686d914e1005609c808d001600541c1823905ba03ac4558354802b002c35a8755002a0ef40f28029053a03bcabc874900c2016c57c82df062a0b646a289cf003500a63aa800b077a07940a38219007a4c2c2b880210a0a360c07f95ef0aaa1db4014403d877a347c2ee8167035a292200ac00b0d6a1d5436c984b01ee118c01e81d90442142400a81f1062601e4083408d82721e8407d86b50ee60e0c046800b004a051c09e82f51a3e088c051413d8056342c1e181ab0a0a571a09ccc2b0267002c098c19d00e503ee65781ad186d03de11d846503c103860e492c914b902360468bfc8143163422984df1d4d01661da831503260c44825829900b100460088164813700440bd408b80222822043c01110e501ae0088b2080cf00440ae405980220a8a02bc01103710156008829680a7004449d404180221cba01fc0112cad00f600894a2807700449e1401b8022524a00cc01107c9005e0089206802b0044915401380ce004601d80410026005426381a7007e005c0d381970022005c01e85af0032001c00d4011802200f600b81a7032e06b44b740118022005c0d38197007601040098015098e00f2008c00b007601040098015098e005c0d3805500a6015c02c89332c8610348fa8905032e00443d6801b0b16157cc2e403f8016248a01ec1ad12d1006e00a8013008200ec01e84d902fa08f200cc1a7001624ca00ac00b0032005407b803e802b005c2ee81a7002e065c93c8931002a022c4914015802e014c00980150daa01ac0434019834e005c0cb803f24f2006c498808b12461b5400c408b834e005c492893300260104462403f802e177200dc7870033069c49b8019002e004c03585a28033005c0d381970b3a24cc49280130022001c0bb809b0f0e137c0358920802f27e400981a700aa014c0208017002a00ec01e805700b2006400d9279220200fc0a597cd126624d44988927123218fc09c843d027a053201fc18100371e8400cc0130082005c00a80190076006c0128271049a00ac42c89a88037006c00981a70082005c00a80190076002c045827110b2248a00dc053002a4cd404340138026006c029805909ee00fc2e98020807f004c0a186b3003602840d39721049a24cc01595408037069c00588df032d004e0d3805500a6015c02c8013003624cc673803e8037004c00d8017002a052c01fc0a1307d006e029805909ee004c00d80a109a2069c02a803f0076015c49b9643123206c434d86bd06da20d407d86231229006e0d396d9026617444998073126e246449389250d3604c48df8b1e8027050c029805909ee13440d3801b03225b6436a8933126e245400982570252244a00dc05300b213dc0db879f0eb2050c0d3800b071a24cc128825701c2006c48a41b780aa005c3cf80ef0329028600580a0832b0b2c1a540a1a5ea0054ae5819500a601640508e6109ee0a6c020803b0f3e1e2c9a54195832a069c02a8053002e005402c80ef00160714499891f070a070473091af08f63d341588915309613da0cac1b70329071603881c1890e39820cac03b007a065426881a7122e072c02c81c10389072e0d3891f126624dca60869b11ea22dcbda944d122907160298015010906de1d581b7071e069c02a805300ae0164b21891f034e24cc35e85a509a20164c76890311fe22dc3d591e51226245c59489370383565cc5841b7834e014c02b83b303221e2c499891505a2006a04dc041007a026c87d41b18b2e249a0d3c161253e067c4bd4197806601ca09ac1350be90386342805300ae016427c80e109ed06461d8819082ef010401e86a6827b17442ea8922803700fc01d803d003604f400e8177123d06061d6818083231134662825283030b74956406b808200ec03585da829b00f401d8041098e248c2798017002a0cbc0a6417d934643aa09ec05300ae09cc158813c82b71afcc3f41598b524af209bd7e9219501d603a907f0bca4202099c03b00820a449a581428263169c1804129870204ca08bc359285e12b2087c5ab1116240c3f2858082131bcc2c340fd9272388c1ec900a8093036c01085050a561d5439682210ae222346b18a4f0802) (ReplayFast.packedGroup 6 0x616c60540018002001400193208003001400080451cd600340a48009048a0812004c00d0a560114004400d801a001486180451f5600047b3810b0ace23f443d400d800a430c00084330279001600580052196000c85e80451f5605bc2f58072800b01140028161001a4982002c003217a00740008e6b0696091477e80050016051c2ee81a3304100760008204801b39ac10c4005808a3eac0008f67019a042c295854701ea42d43e984270019000e0ca8001808a3eac0008095003a14ac01790bd000642cc28e851f21864c848648775086607bc03995ad1fde032c037826b031215fcab78086800700bc85e801d012a000401980451f56043401a80052186049c28d85470ade432485a85f108da0f5c001402f803a14ac0008033008a3eac0868035018e0144859802f000a00fc86181270a8e15bc00990b503f6258c3d484690f9a16dc18f4051803a0254000851d0a3e110486190c90ba617bc039403f885e1094861854721690076000801d2186147428d90b3219200fc2f890bd018e01442188425219a266485a4051803a430c093851b219200fc2f890bd018e111c00981fb0a3a42cc0178001006601147d5810d006a1edc02887c1106e019c234967107d642d41ea963080cf0074861851b219200fc2f890bd088e000401980451f56592c2db95951dfa0c5c7f7403f812a065a00ec095000200cc2af80052166147c86480670bde0074039803f0bae10cc22090bc812b00040228fab1cd6058c93082451fdd00fe0228fab00e604442eb8539274242d200ec03f003a433201fc20d0412080c832902d208609848d1401d800a42cc090851f219217bc022844512a200269308196800b157c0008033008a3eac08683e9085e002483280c5000a00748488125012a089401f90b5264214e41eb8e812aee3fbc23494a8812b43341048203205a28948214033817602cc85e8efd096604ca00ec0c51cd6083c1038201219a40b482182610366189c14591a0801302e4002820b00124242002c55f000201147d5810d006a577c3e980050bde4c8486496ab1fde565c0678163087657e485a4005808a3eac08680352bbe21fc217802f000a045c85a81611aca4982004c1192315000e21683eb213221140fd87df10da004c0d784ed018a0ae400e4001a19604b4000956b15550006022814921863eac865816f021a0004019855b0006147c859842f0559000e86180451f5605bc08680352192054c7f7806f272e59a421c90bd017610cc2b3887b10fe1efc3e6899b00060024929961f03f6048477e8125233901160228143012a00cc08f4095828601140918e6b040a04e409b8196808b0344861811b0a56048c86585e9020a42cc217856710fa1f8443f885510f61efc01780c3029642f405d87e309d611a4b2580451dfa04dc0c68095035e07ec15c827323a241920a5c14b216a10ec81e80d1020a121c9cb41058246432c06890c30bd214ac061810508d2053424190bc829b046c05d87e2820b592c09190cb01a2430c2f48104829703440918401235639ac11040d18246432c06890bd0bd639ac5558139020b04dc0828000827305fc10c40d18246432c06885e52192146c0ca40d1820a048c8658e6b00e605d485680d10329030e06181390066050eabc81230286432a09cc0c32af2124c09190cb0272050e2f5813d832a42f209cc123219601cc2e487f12fd1030e24981232196041406190c30bd201ccbf4817502d217348568fef104e1234181934d053e31ca061c4930246432c2a590b5092e127485e80c31df904ce73580b90166419477e964b058a11ec2448248825b17942f490c90a36430a090d091040e04848164123aaf208140c187dc82434244100820f208661dc86641199cd608dc06b82110a1259fa03fc11902421abc1fe956d268a4524096960d07ea06a4091801f010a353caf7966300fe131a096c44909de004a091c45d0eae1b5409141218d5e0ff4ab6914910c6046602d83e30109045e2b3852b032d04260398a4f0b1e296a053c27d2615025e1cd839707262dd4a268c1880eb31cc1d183a1168251345f440498092009403a800b00920134c094075875a01d40058049009a04b413980730eae37fc0a38025095a01ec0b98c1d1db901d60058049009a238a024c12d04e6002c039810900f220fc0248097014e01d41e681f7022e162c08c819d13ba2fa4447927b11d5046666a82b1187901d641f807319923dd403a8c110d2e0462053c00b025a042403c883f0092025c3a8827300e651041e682cd0242370c053819d1eea162c6368add08aa4cfc4ee4121907e1d5c9b181210132507c3dc854f057d04861a48220812f025c03940498212002c039812f009104260058073021204bc09e4109824204e409e8133025a002c03985970d3607445f48dc706da0e74084933a827b04cc62d412d825a04e60998c6c825b002c09681d1199104b609c869b00161d6c039812d033a316c0328b95272223b491a916313ba00f4bc28c3c8273002c0398139033a2d0209cc00b024201e4472412180164bca08cc35906da0d7c3b98c70822b21c417140ffa65a16841fe89c90f4103ee1d6803b228d01d61ce84550b8604eca0c86ff0de21be4380833a805362c4a2682cd00ea00a4053cf4d2af2583426e4029b162513406080f715e617140e885dd0051)))) (q (q (ReplayFast.packedGroup 6 0x6b403d40a785ba5c5c0a24015801660843c985d500421e4c2ea80a727c61e4436a8014814f1e4c2ea8757014d03763d08de681a32a042d38a8a819f163c90487ab316e0562066c7630eca1bbc9d740cb874e0a32008c01113e103061fe86b100a61482036d2090f5601b205ed0d902a202f405a80c12a365682064c0c926c60d5a03ac075014100060548000810f021c68a85c719f9032611f93c6815b04740568fec801f003c9f740c7801e038a062c00f0461030e0078c2280cb003c03240bf801e2f7a03bc00f00ed02f600786408177003ca0b40b9801e0d4a05bc00f162d02d60078aba815f003c97940ab801e1e62054c00f0f3d02960078b4a813f003c69d4099801e31c204bc00f16e501ee0078c8880f3003c1c54075801e0e1a038c00f0b4501a6007838c80bf077c0b6404f91365082002cdb30009011e2788332801f002c0074029805201c2007c0db001e3dc2022c09700e90056687936314c1003e0058007033e003c022801503a2313200ac00b000e316c097800f18da011463986bd009e02ac33697a7185619a422a858b113e231c35980152a8630f456e823504ea31ac5af8c68808b002c0038233013d003e0058007033e011c007879703ee002c0a380450b4a162c5f48049189a316c11982d705ce0e3c0524045800e1e5c3aa809900d24b64279400f801e011401340478016001ca07800b001e0114013804900f206ea022c00b007f067c003400f8016003a00ed14907ea0112007c03f0e5a1e84051932d003a0d6401f8073008e04bc02f807b0706036c6158c7315ba25e44bb8c690b2a114c04686ab03861614445888f114a21843ff87db284e11cc42b824b02be03a4007407b8146011c996803f03ee051c2c580db00e630ac6398be900ea114c046877e80bf4e342c580a300e6011c097932d007e036c6158c7308a602342c2920f120a60f4636401d807e1cb40519543004a01ec00e805f012901ee396803f0f41017e039812f0eaa01ec02f837118e500fe396803f0147067c01040a18f42000204ec00b01b50256005804680f7171403d40698606099c97580f2808f036c003819f18b5010e2cb812f26b63a62019c6d723b900c6113817502e23bd2016c1ad000d00a624381e8804302dc003401d84ee1dca003ca570042157c527891b005a01cc0148031149a001c27e8a5d0bba1af4971872905b6240447f88772412493c4668a490b424cb407f87a10e76294c2c88581026a445422c810d0c6e192c00e40318052008401680730abe293c015954314921a74229858d09be17d444c886108e500a6010802d00e600a45258a4f0b4a00c42b8802b13062964aa18a55149218fc2cc869d08a6137c55488c910ba11ca016c029149600842af8a5b005a1694018857113062964084939f14a900c600382d2805b296c52785970052292c0108a4f006623b4891802d006215c452e9839149900b652d802114b21e8c0788a5d2bfa001a014c0210abe293c03985a9005229342b88a59005a296c0848f3a805b00840148a4d005615c403984d9149e16a435f855f2a86292434e858d092a17d48b980a1113100a60398a4f004214ac0038a5d0b22633a010c0290042296c527891d123601cc084803311ea23b447b886b116e48d489187ad0086292c0168a5d0d7a4b8c140808d149a499452a81d124660382021c69b08aa1afc2d48d4d09b2056cb7a84a1093e17d410680b508560732019c10914b61a6c0198764805b1b54010810900e6296c5279235005a010c52685a7119a568452480bd2472095c50c8a07059a02746cb8128808700a40238a58805b48d4010810900e6293c2e88a4d2b4204ac07b80bc8053008452d872d005a23d447688b7005201cc3d181090086292cafe8a4d01520254012911280871c5452781d51a9a01a42008635017100b652d87150d36293c2cb875e805329745279123011a60f2010c755149e02ec014858b0b4201cc5248453008614140108557035605ac07c8bc3107e040c52e802d0145010e0398a4f149a13f42d388cd1c0e223c9078a0724f62414c628a5d015e0b9c51d80bd071e00f45164029817602fc527807300862924996879714ba030c52680c9005202f2061c02105264f7a021ca4f017601cc2c8869d08a6010c26f879714ba1af4087849110c229349cc846e817702fc05d80bd018629242d08a4f00e6164406240c3817602f405f8a4f0b2a030c062d00700e602a42f480211219030e05d80bd14b202fc52780731632137c526802101fa1db43d0826d037e06ac96f84392b2e07a205dca590186031c05d40c3817e03dc3d040bf949e030c52e80bf149a031452c80c700f202a404a8591163229242d082fe818f293c9968a49163201ca062c147015e1e5c9969700817f051c3aa8505046e0afc05f40c3828e04ac06183430eaa293c1108a4d019201ca061ca4f2a8629242ca866d017502fea5380be8177074452640b9af86295204ac0730b4e293a043c0871996169c66040878b5e16a4679406fa68a48fc22494ce808b468c022406781f603aa028d17111da48d417d404da77201fa022c6332dbe18ba021c31b08d25c04177829a807f002c02640398be6053200dc01b045500d62cb81988067002c073402f8eb2037200ec0390085003638582a8801315e42bd8012800b071c5e54003859e) (q (ReplayFast.packedGroup 6 0x1ebc9fa80250cde006c76d8d368013002c010812f0b2e030c0018147001e00440048bce802316b4028879a801f067c60c4009808a002c01080c30b2e04bc01e800924f6169404488f90526645c6d295ef195e0ff4697400d8b1e023403688ff0199001e0058007001a027401f8b40800f004400a87590dae485c91c806706b2003c164809d056e01dc3eb800b2636001c02f801901b201f200cc3b1011500461d6808b075a002c00a809d00ce01c40018187001a004491c954f008e2d02008c09d000e00343ac823728c600440cf8b40802b019c0348015003e0ec403386d70eb2084c00e8055003204fc160401f847e1b5c1d8944b01721adc020401d80165c5a00ac015003e067c00a801d003e5b64016401f803a5b640068131168100760068003003a007c011800b00e600bc90788f702ae2d02017c00d03ae2d62011c00d16d1007e006801f035a2cfa00fc0030d3600340d68941127e2cec35f845509b216a40678867112e232424f84a10bea056c6a681d1085202cc08d817906ba2cf200ec00d012e00340d680a4802b0274032400d801a09cc166955500160eb40068273002a0b34a27801d04ca007ca7080a703a250ea00fc7590f0e0a0c11b807c803b00341399783059900361d6800d0016007cbc1800305560ac456d8273016a0f3400380c5025e2b0400e95532cb62b5a00fc0030562002c1ac8007007e01245ca809918b6313438e869b0085007600180b50d3602f2006c0150eb2003400e801f0f161ee41228f88803f0074006816104e6117c23593632a9e0cfc01b9783018900760068273003a05841d682dd1aa20324018401d802a1e2c3c3800d02c21d64abc827d11060074bc191a30162005a00ec16105ba02ec06c807d0eb209e4034401580ba0eb400a40098276002200bc00b1ee100461d88032801345c419b866b19ad000e0089711001a067c03d80090b2e005c006800300921d9467e88ed246a018200bc07b06fe0de45cd4013825e165c2e293fc80230044004807b001a00d4643812f0b2e1714b78889b241e49940c54011801a0024097807b0b2e1714027400d80160082004cc61035a3452001c07b0d420f3c69491490006073c029800d000645249a2821f07fa1494008808300110046006800300224d141fe8525229249440e7847f002609a404086850d9e18940ec80ab00ae037c10240138006452415381e304d200ba008d149039e014ca7f4003a68a00440018013010e1a1c3479149043e074c0da800d03fe002cb6d85db18f1004e0099149268a087c0e98023003e000c008863500de162c00596db0bb65834042805b020e13cc5408a73151606945524013a68a000c0089149043e074c00683fd0d5e093c00e85d9138e02ac00596db050d000e025845d22924d1410f800300fe1b4400940038022012c22e800d22924d1410f801700c6198436882570452002c00182a70e121c2c0354017a292073c9a29481002d012e0069149268a087c1e3804d039e03842bd80178102026a006d149268a087c2348017001a1cb402680830012030428b804b04d20c1c07580bf0016000c7f491751fcd012e00b800d009a45249a2821f0106002424380c0801b005c9a29149043e012c33086d108ba004c12b800b028e0032009c07b02aa1d643ab805900f20282006d579002e4d148a4821f00961984368801108ba020c12b8013017e049c00580250182000c28b806b001a02b47f680d1032d01ae8be80dd03b1012e00b93452292018c32a865300fe09a412d80ef231e03541aa8243005f02fc3ab80a0802f00449a2809f002e10fc0438074802f4d148a4821f0096198404f81cf0022021c017801700d6189402a80bf054e00941348e62813f00440259149268a087c31d91a3010e027c330801d0bb202ac75e887903b2145c037401d8d9e007204fd149268a087c0c2404b8022021c008934527725324025807580d600be06980d7005e1d5c2ec800b00063782035d149039e01aa025c0b7268a4ee4008863500f6012c5808b1315e201d457d404ba68a4ee4008863500f6012c5db8bbf17ae2eac03ac5970349012e03d86a900ea45249a291a30c764ee40728011037a1c7402583190dea0be2025c07b0e3a1aa43ac863503b2027c27d88ad11fe038c441804a81c701ec6608cfd2a3a33ca025c07b01c633ac0258ce081c7453c8fa8d52813f1c74aa54075a77200449a2863500f6016403a8bed1712301c5688c01229e1c7408a4075a772039400893450c6a45240de807b0e9a01d4354822d013e2edc5df8bd7175617ec362914f08aa485204fc6a901ca45240de871d05ae1d7203ac07b158e2c4c5788afb0e3a0b5c17b8819229d01661be836706d62b1a008d68700221d5c3859149268a087c1fe80bf00b2468c03c80a12bde4c3c431405980221d5c02c857100e901668a480110eae1c2c2829345043e0ff4292957923de10fc02c80ed01c10166abc918b01de0c4c12c80a926a900462829149268a087c1fe86af03b234e417093a5002e027c00885712bde4ee49b0818f05fa55e40899303054e1a2425e8787061e1b6c02c85de802345249a2821f0a0a07649d282e11a72005c1fe80e30a4a4d84abc806323de198420a86250021038e8a49345043e14140ec93a50ade15cc070c0830025027e28283fd29fe0a749cb407b813e) (ReplayFast.packedGroup 3 0x146c01440178eae1a3c3428759002a2eec7018de11baa347c115852b092613142a58dd9007211a4002c0710009005600480212e7e02a41bb4013800e02a2008c19f1879003e0a78ee4801b121c0384009801602bc04a800b0042165c004800d0092003c2d285bf17663014163975516c1003e00682330016008409787a7001201242cb80db002e3324626871d0125003600580a28013002c0108009001e5bc490788f7018e0032007c00b0042002400985c5025e08cc5c3871d0b2e1e9c9fb40098016165c010812f0186000c34d800f00222f3c16b871d2722010c47a88f311da340c45888a3246a458c2828009004e))) (q (ReplayFast.packedGroup 2 0xa002c1d10011000e00480030432008400280cb01b60192002c0150042040400180f300e200840808015289a0eb400180910a0a00ec2838d1f052a018c007800d091e085c26380db033e00440478b4080070084204949f002e1d64257800302823782001c01709a21d5c3848d1f0aaa0014001802b1796) (q (ReplayFast.packedGroup 1 0x22ac0ec400580065b740044003801200140058003001e359c1d685dc8007003c0058003001a0cfc00580031b66008410c894c801f004c004400d828e) (ReplayFast.packedGroup 0 0x140018009018a001c0004005801600146d9800905ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39317 : (runProg 6 (evenMask 217) (s39317,get4 s39317 0) p39317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h70 h78 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u6 := (R u70 Z228 70)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have good : Claims4 f s39317 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,Z7385,(R u1 Z4 1)⟩,⟨(R u4 Z978 4),Z4727,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R Z5538 u120 120),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u70 Z264 70),Z3730,Z7679,(R u70 Z264 70)⟩,⟨Z1146,(R Z5025 u120 120),Z1146,Z1146⟩,⟨Z1961,(R Z5644 u96 96),Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z6610,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3883,(R Z7836 u64 64),(R u91 Z531 91)⟩,⟨(R u91 Z1372 91),(R (R Z5168 u109 109) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2100 57),(R Z5800 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z7006,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z743,(R Z4448 u96 96),Z743,Z743⟩,⟨(R u14 Z1520 14),Z5312,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2316,(R Z6100 u64 64),Z2316,Z2316⟩,⟨(R Z3234 u64 64),Z7168,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R Z7511 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z4932,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,(R Z5583 u120 120),Z1817,Z1817⟩,⟨Z2635,Z6458,Z2635,Z2635⟩⟩,⟨⟨Z322,Z3776,(R Z7726 u64 64),Z322⟩,⟨Z1179,Z5044,Z1179,Z1179⟩,⟨Z2001,(R Z5684 u109 109),Z2001,Z2001⟩,⟨(R u53 Z2758 53),Z6666,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4076,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u27 27),(R Z5197 u90 90),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5827 u109 109),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3000 57),Z7047,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z765 16),(R Z4527 u112 112),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1569,(R (R Z5351 u90 90) u96 96),Z1569,Z1569⟩,⟨(R u106 Z2391 106),Z6170,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7237 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,Z7586,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4972 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),(R Z5603 u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,Z6510,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z366 68),Z3806,Z7760,(R u68 Z366 68)⟩,⟨Z1206,(R (R Z5075 u90 90) u96 96),Z1206,Z1206⟩,⟨Z2022,(R Z5721 u120 120),Z2022,Z2022⟩,⟨(R u53 Z2810 53),(R Z6712 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z639,(R Z4203 u96 96),Z639,Z639⟩,⟨Z1478,(R (R Z5240 u96 96) u112 112),Z1478,Z1478⟩,⟨Z2215,(R Z5851 u112 112),Z2215,Z2215⟩,⟨Z3098,Z7096,Z3098,Z3098⟩⟩,⟨⟨Z879,(R Z4632 u109 109),Z879,Z879⟩,⟨Z1608,(R (R Z5395 u90 90) u109 109),Z1608,Z1608⟩,⟨Z2415,Z6242,Z2415,Z2415⟩,⟨Z3385,(R Z7289 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3675,Z7649,(R u68 Z171 68)⟩,⟨(R u70 Z1114 70),(R Z4994 u109 109),(R u70 Z1114 70),(R u70 Z1114 70)⟩,⟨(R u117 Z1907 117),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2717 u120 120),Z6558,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3859,(R Z7807 u64 64),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5122 u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2046,(R Z5743 u120 120),Z2046,Z2046⟩,⟨Z2878,Z6926,Z2878,Z2878⟩⟩,⟨⟨Z705,(R Z4396 u112 112),Z705,Z705⟩,⟨Z1504,(R Z5278 u112 112),Z1504,Z1504⟩,⟨Z2247,Z6040,Z2247,Z2247⟩,⟨(R Z3180 u64 64),Z7131,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4664 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),(R Z5509 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2455,Z6284,Z2455,Z2455⟩,⟨Z3471,Z7351,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z7389,(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z4909,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R (R Z5559 u109 109) u112 112),Z1787,Z1787⟩,⟨Z2581,Z6418,Z2581,Z2581⟩⟩,⟨⟨(R (R u70 (R Z279 u66 66) 70) u78 78),Z3737,(R Z7686 u64 64),(R (R u70 (R Z279 u66 66) 70) u78 78)⟩,⟨Z1158,(R Z5031 u109 109),Z1158,Z1158⟩,⟨(R u70 Z1966 70),(R (R Z5648 u96 96) u120 120),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u117 Z2745 117),(R Z6626 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z546,(R Z3910 u90 90),Z7840,Z546⟩,⟨(R u91 Z1379 91),(R (R Z5174 u112 112) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5806,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),Z7023,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z747,(R (R Z4455 u96 96) u120 120),Z747,Z747⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5336 u90 90) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2321,Z6122,Z2321,Z2321⟩,⟨Z3246,Z7176,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3591,Z7525,(R (R u65 Z34 65) u66 66)⟩,⟨Z1023,Z4936,Z1023,Z1023⟩,⟨(R u4 Z1827 4),(R (R Z5590 u96 96) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6474,Z2649,Z2649⟩⟩,⟨⟨Z329,Z3783,(R Z7731 u64 64),Z329⟩,⟨Z1184,Z5049,Z1184,Z1184⟩,⟨Z2007,(R (R Z5689 u112 112) u120 120),Z2007,Z2007⟩,⟨(R u53 Z2762 53),Z6678,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4093 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1429 91),(R Z5202 u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z5839 u112 112) u120 120),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3011 57),Z7058,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4540 u120 120),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u91 Z1590 91),(R (R Z5366 u90 90) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2403,Z6194,Z2403,Z2403⟩,⟨Z3327,Z7254,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3637,(R Z7622 u64 64),(R u4 Z147 4)⟩,⟨Z1087,(R Z4979 u96 96),Z1087,Z1087⟩,⟨(R u68 Z1863 68),(R Z5607 u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,Z6526,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z379 68),Z3827,(R Z7765 u64 64),(R u68 Z379 68)⟩,⟨Z1211,(R Z5086 u90 90),Z1211,Z1211⟩,⟨Z2026,(R Z5727 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2820 53),Z6898,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4240 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1485,(R Z5244 u96 96),Z1485,Z1485⟩,⟨Z2222,Z5856,Z2222,Z2222⟩,⟨(R (R Z3102 u122 122) u123 123),Z7109,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z888,(R Z4648 u109 109),Z888,Z888⟩,⟨(R u16 Z1614 16),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2419,Z6254,Z2419,Z2419⟩,⟨Z3412,Z7309,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z175,Z3683,Z7656,Z175⟩,⟨(R u70 Z1119 70),Z5001,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z1924,(R (R Z5632 u96 96) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R Z6566 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z452 14),Z3866,Z7819,(R u14 Z452 14)⟩,⟨Z1299,(R Z5126 u96 96),Z1299,Z1299⟩,⟨Z2053,(R Z5748 u120 120),Z2053,Z2053⟩,⟨(R Z2883 u64 64),(R Z6931 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 Z709 16),(R Z4428 u96 96),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u14 Z1508 14),(R (R Z5285 u109 109) u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2266 u42 42),Z6058,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3198,Z7139,Z3198,Z3198⟩⟩,⟨⟨Z944,(R Z4672 u112 112),Z944,Z944⟩,⟨Z1712,(R (R Z5514 u96 96) u112 112),Z1712,Z1712⟩,⟨(R u16 Z2461 16),Z6350,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3489,Z7357,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R Z7394 u64 64),(R u1 Z16 1)⟩,⟨Z992,Z4919,Z992,Z992⟩,⟨Z1802,(R Z5567 u112 112),Z1802,Z1802⟩,⟨Z2602,Z6438,Z2602,Z2602⟩⟩,⟨⟨Z302,Z3750,(R Z7696 u64 64),Z302⟩,⟨Z1163,(R Z5036 u112 112),Z1163,Z1163⟩,⟨Z1971,(R Z5652 u96 96),Z1971,Z1971⟩,⟨(R u117 Z2750 117),Z6638,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3958 u120 120),(R Z7845 u64 64),(R u4 Z555 4)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5182,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u106 Z2164 106),(R (R Z5817 u109 109) u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),Z7031,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z751,(R Z4463 u96 96),Z751,Z751⟩,⟨Z1555,(R (R Z5343 u90 90) u96 96),Z1555,Z1555⟩,⟨(R u14 Z2352 14),Z6140,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R Z3259 u123 123),Z7184,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z7537,Z88⟩,⟨(R u53 Z1041 53),(R Z4941 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1834 4),(R (R Z5594 u96 96) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2663 u123 123),Z6486,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z334,Z3789,Z7744,Z334⟩,⟨Z1191,Z5061,Z1191,Z1191⟩,⟨Z2011,Z5693,Z2011,Z2011⟩,⟨(R u117 Z2786 117),Z6692,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z605 14),Z4104,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1450,(R Z5227 u109 109),Z1450,Z1450⟩,⟨Z2194,(R (R Z5843 u112 112) u120 120),Z2194,Z2194⟩,⟨Z3072,Z7065,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),(R Z4595 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,(R (R Z5382 u90 90) u109 109),Z1594,Z1594⟩,⟨Z2407,Z6210,Z2407,Z2407⟩,⟨Z3341,(R Z7264 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3644,Z7637,(R u4 Z158 4)⟩,⟨(R Z1101 u6 6),(R (R Z4984 u96 96) u112 112),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨(R u53 Z1874 53),(R Z5620 u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2694,Z6542,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),Z3831,Z7788,(R u65 Z415 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5111 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2030,(R Z5732 u112 112),Z2030,Z2030⟩,⟨(R u117 Z2844 117),Z6905,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R Z4261 u90 90) u96 96),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1496,(R Z5250 u109 109),Z1496,Z1496⟩,⟨Z2230,(R Z5864 u120 120),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z903,(R Z4653 u112 112),Z903,Z903⟩,⟨(R u16 Z1623 16),(R Z5403 u90 90),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2444,Z6266,Z2444,Z2444⟩,⟨Z3425,Z7333,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z207 65) 70),Z3692,(R Z7666 u64 64),(R u70 (R u65 Z207 65) 70)⟩,⟨Z1124,Z5007,Z1124,Z1124⟩,⟨(R Z1946 u6 6),(R (R Z5636 u96 96) u112 112),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u53 Z2731 53),Z6578,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z493,Z3875,Z7827,Z493⟩,⟨Z1309,(R Z5144 u120 120),Z1309,Z1309⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5791 u109 109),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2916 57),Z6973,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4437 u96 96) u109 109),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u14 Z1512 14),(R Z5295 u112 112),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u106 Z2271 106),Z6074,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3205 u122 122),Z7146,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u91 Z954 91),Z4683,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1738 u42 42),(R Z5518 u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u16 Z2469 16),Z6366,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3501,Z7366,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,Z7502,(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4924 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,(R Z5571 u112 112),Z1813,Z1813⟩,⟨(R Z2611 u122 122),Z6453,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z311,Z3761,(R Z7704 u64 64),Z311⟩,⟨Z1174,(R Z5040 u112 112),Z1174,Z1174⟩,⟨Z1984,Z5662,Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z6654,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4068,(R Z7851 u64 64),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1394,(R Z5189 u120 120),Z1394,Z1394⟩,⟨(R u106 Z2173 106),(R (R Z5821 u109 109) u112 112),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2950 57),(R Z7036 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4488 u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1562,(R (R Z5347 u90 90) u96 96),Z1562,Z1562⟩,⟨Z2362,Z6154,Z2362,Z2362⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7226 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3614,Z7567,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4950 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R Z5599 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,(R Z6492 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3800,Z7756,(R u16 (R u4 Z351 4) 16)⟩,⟨Z1200,Z5070,Z1200,Z1200⟩,⟨Z2016,Z5701,Z2016,Z2016⟩,⟨Z2806,Z6702,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z609 14),Z4120,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1472,(R Z5235 u96 96),Z1472,Z1472⟩,⟨Z2198,(R (R Z5847 u112 112) u120 120),Z2198,Z2198⟩,⟨(R Z3078 u64 64),Z7084,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4612,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u91 Z1598 91),(R Z5388 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2411,Z6226,Z2411,Z2411⟩,⟨Z3355,Z7279,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7642 u64 64),(R u68 Z163 68)⟩,⟨Z1107,(R Z4988 u96 96),Z1107,Z1107⟩,⟨(R u53 Z1888 53),(R Z5624 u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2713 u120 120),Z6552,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3837,(R Z7795 u64 64),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R Z5118 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2038,(R Z5736 u112 112),Z2038,Z2038⟩,⟨(R u117 Z2848 117),(R Z6916 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R Z4371 u96 96),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨Z1500,(R Z5261 u112 112),Z1500,Z1500⟩,⟨(R Z2239 u123 123),(R Z5869 u120 120),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7123,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z4659 u112 112) u120 120),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u1 Z1666 1),(R Z5409 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6276,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3456,Z7340,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3721,Z7674,(R u65 Z214 65)⟩,⟨Z1134,Z5011,Z1134,Z1134⟩,⟨Z1951,(R Z5640 u96 96),Z1951,Z1951⟩,⟨(R u117 Z2737 117),(R Z6598 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3879,(R Z7832 u64 64),(R Z518 u27 27)⟩,⟨Z1314,Z5160,Z1314,Z1314⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5796 u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2920 57),(R Z6991 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z720,(R (R Z4443 u96 96) u112 112),Z720,Z720⟩,⟨(R u14 Z1516 14),Z5305,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u106 Z2282 106),Z6090,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3211,Z7161,Z3211,Z3211⟩⟩,⟨⟨Z966,Z4700,Z966,Z966⟩,⟨Z1750,(R Z5525 u112 112),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6382,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z7371,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,Z7386,(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R Z4905 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1771,(R Z5551 u109 109),Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6402,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u70 Z270 70),Z3732,(R Z7681 u64 64),(R u70 Z270 70)⟩,⟨Z1151,Z5028,Z1151,Z1151⟩,⟨(R u70 Z1963 70),(R Z5645 u96 96),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u117 Z2742 117),Z6614,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3884,Z7837,(R u91 Z535 91)⟩,⟨(R u91 Z1373 91),(R Z5171 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2102 57),(R Z5801 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),(R Z7008 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z744,(R Z4449 u96 96),Z744,Z744⟩,⟨Z1535,(R (R Z5327 u90 90) u96 96),Z1535,Z1535⟩,⟨Z2318,Z6102,Z2318,Z2318⟩,⟨(R Z3235 u64 64),(R Z7169 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,Z7514,(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4933 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2639,Z6462,Z2639,Z2639⟩⟩,⟨⟨Z323,Z3778,Z7727,Z323⟩,⟨Z1180,Z5045,Z1180,Z1180⟩,⟨Z2002,(R Z5685 u109 109),Z2002,Z2002⟩,⟨(R u53 Z2759 53),(R Z6670 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4080,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),(R Z5199 u90 90),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z5833 u109 109) u120 120),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3001 57),(R Z7052 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z768 16),(R Z4528 u112 112),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1573,(R Z5352 u90 90),Z1573,Z1573⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6178,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7244,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,(R Z7596 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z4975 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R (R Z5604 u96 96) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,Z6514,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z367 68),Z3809,(R Z7762 u64 64),(R u68 Z367 68)⟩,⟨Z1207,(R Z5079 u90 90),Z1207,Z1207⟩,⟨Z2023,Z5723,Z2023,Z2023⟩,⟨(R u53 Z2817 53),Z6885,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4224 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1479,(R Z5241 u96 96),Z1479,Z1479⟩,⟨Z2216,(R Z5852 u112 112),Z2216,Z2216⟩,⟨(R (R Z3099 u122 122) u123 123),Z7101,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z882,(R (R Z4636 u109 109) u120 120),Z882,Z882⟩,⟨(R u16 Z1609 16),(R (R Z5396 u90 90) u109 109),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2416,Z6245,Z2416,Z2416⟩,⟨Z3386,Z7290,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3677,Z7650,(R u68 Z172 68)⟩,⟨(R u70 Z1116 70),(R Z4995 u112 112),(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨(R u117 Z1909 117),(R (R Z5629 u96 96) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2718 u120 120),Z6560,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z436,Z3860,Z7809,Z436⟩,⟨(R u121 Z1279 121),(R (R Z5123 u96 96) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,Z5744,Z2047,Z2047⟩,⟨(R Z2880 u64 64),Z6928,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u16 Z706 16),Z4400,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1505,Z5280,Z1505,Z1505⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨(R Z3181 u64 64),Z7133,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z940,(R Z4668 u112 112),Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5510 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2456,Z6286,Z2456,Z2456⟩,⟨Z3472,(R Z7352 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R Z7391 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4913 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R (R Z5562 u109 109) u120 120),Z1788,Z1788⟩,⟨Z2582,Z6422,Z2582,Z2582⟩⟩,⟨⟨(R (R u70 (R Z280 u66 66) 70) u78 78),Z3738,(R Z7687 u64 64),(R (R u70 (R Z280 u66 66) 70) u78 78)⟩,⟨Z1160,(R (R Z5032 u109 109) u120 120),Z1160,Z1160⟩,⟨(R u70 Z1968 70),(R (R Z5649 u96 96) u120 120),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u117 Z2747 117),(R Z6628 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3930,(R Z7841 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1381 91),(R Z5175 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2123 121),Z5809,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R Z7026 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z748,(R (R Z4456 u96 96) u120 120),Z748,Z748⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5338 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2348,Z6126,Z2348,Z2348⟩,⟨Z3247,Z7178,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z7529,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4938 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),(R (R Z5591 u96 96) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z6478,Z2658,Z2658⟩⟩,⟨⟨Z330,Z3784,Z7735,Z330⟩,⟨Z1186,Z5050,Z1186,Z1186⟩,⟨Z2008,(R Z5690 u112 112),Z2008,Z2008⟩,⟨(R u53 Z2763 53),Z6682,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z599,(R Z4095 u112 112),Z599,Z599⟩,⟨(R u91 Z1430 91),(R Z5203 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2189,(R Z5840 u112 112),Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7059,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4552,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u91 Z1591 91),(R (R Z5369 u90 90) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2404,Z6196,Z2404,Z2404⟩,⟨Z3331,(R Z7256 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,Z7628,(R u4 Z152 4)⟩,⟨(R Z1097 u6 6),(R Z4980 u96 96),(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R u68 Z1864 68),(R (R Z5617 u96 96) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,(R Z6530 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z387,Z3828,(R Z7767 u64 64),Z387⟩,⟨(R Z1229 u96 96),(R Z5102 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2027,(R (R Z5728 u109 109) u120 120),Z2027,Z2027⟩,⟨(R u53 Z2821 53),(R Z6900 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4243,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1487,(R Z5245 u96 96),Z1487,Z1487⟩,⟨Z2224,(R Z5858 u120 120),Z2224,Z2224⟩,⟨(R Z3103 u123 123),Z7112,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z890,(R Z4649 u112 112),Z890,Z890⟩,⟨Z1617,(R (R Z5400 u90 90) u112 112),Z1617,Z1617⟩,⟨Z2420,Z6256,Z2420,Z2420⟩,⟨Z3417,Z7321,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3684,Z7657,(R u1 Z186 1)⟩,⟨Z1120,Z5003,Z1120,Z1120⟩,⟨Z1925,(R (R Z5633 u96 96) u112 112),Z1925,Z1925⟩,⟨(R u53 Z2725 53),(R Z6568 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3868,Z7820,(R Z464 u42 42)⟩,⟨Z1300,(R Z5131 u112 112),Z1300,Z1300⟩,⟨Z2055,(R Z5749 u120 120),Z2055,Z2055⟩,⟨(R Z2884 u64 64),(R Z6958 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4433 u96 96),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1509,(R (R Z5288 u109 109) u120 120),Z1509,Z1509⟩,⟨Z2267,Z6062,Z2267,Z2267⟩,⟨Z3199,Z7141,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z945 91),Z4676,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1734 u42 42),(R Z5515 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u16 Z2463 16),Z6354,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3495,Z7358,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z7396 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z4920,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,(R (R Z5568 u112 112) u120 120),Z1803,Z1803⟩,⟨(R Z2607 u122 122),Z6442,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z303,Z3756,Z7699,Z303⟩,⟨Z1164,(R Z5037 u112 112),Z1164,Z1164⟩,⟨Z1977,(R Z5656 u112 112),Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z6642,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4052,(R Z7847 u64 64),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5183 u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u106 Z2166 106),(R (R Z5818 u109 109) u112 112),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7032,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4465 u96 96),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1556,(R (R (R Z5344 u90 90) u96 96) u109 109),Z1556,Z1556⟩,⟨Z2356,Z6142,Z2356,Z2356⟩,⟨(R Z3260 u123 123),Z7185,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3606,Z7555,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4945 u90 90) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),(R Z5595 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2665 u123 123),(R Z6489 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3791,(R Z7747 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1193,Z5064,Z1193,Z1193⟩,⟨Z2012,Z5696,Z2012,Z2012⟩,⟨(R u117 Z2787 117),Z6694,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4108 u120 120),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1469,(R Z5228 u112 112),Z1469,Z1469⟩,⟨Z2195,(R Z5844 u112 112),Z2195,Z2195⟩,⟨(R Z3073 u64 64),Z7066,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4596 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1595,(R (R Z5383 u90 90) u112 112),Z1595,Z1595⟩,⟨Z2408,Z6214,Z2408,Z2408⟩,⟨Z3351,(R Z7271 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,Z7639,(R u68 Z160 68)⟩,⟨(R Z1102 u6 6),(R Z4985 u96 96),(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨(R u53 Z1879 53),(R (R Z5621 u96 96) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2695,Z6546,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z418 65),Z3832,Z7791,(R u65 Z418 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5113,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2032,(R Z5733 u112 112),Z2032,Z2032⟩,⟨(R u117 Z2845 117),Z6908,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4291 u90 90),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1497,(R Z5251 u112 112),Z1497,Z1497⟩,⟨Z2233,(R Z5865 u120 120),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7118,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z4655 u112 112),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R Z1628 u64 64),(R (R Z5404 u90 90) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2445,Z6270,Z2445,Z2445⟩,⟨Z3427,Z7334,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z208 65) 70),Z3694,Z7669,(R u70 (R u65 Z208 65) 70)⟩,⟨Z1129,(R Z5008 u120 120),Z1129,Z1129⟩,⟨(R Z1948 u6 6),(R (R Z5637 u96 96) u112 112),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u53 Z2732 53),Z6582,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3876,Z7828,(R Z514 u27 27)⟩,⟨Z1310,Z5147,Z1310,Z1310⟩,⟨(R Z2078 u112 112),(R (R Z5792 u109 109) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2917 57),Z6976,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z714 16),(R (R Z4439 u96 96) u109 109),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1513,(R Z5296 u112 112),Z1513,Z1513⟩,⟨(R u106 Z2272 106),Z6078,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3206 u122 122),Z7148,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z956,Z4684,Z956,Z956⟩,⟨(R u106 Z1743 106),(R Z5519 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u16 Z2472 16),Z6370,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3503,Z7367,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,Z7506,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4925,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,Z5572,Z1814,Z1814⟩,⟨Z2613,Z6454,Z2613,Z2613⟩⟩,⟨⟨Z316,Z3762,Z7720,Z316⟩,⟨Z1176,(R Z5041 u112 112),Z1176,Z1176⟩,⟨Z1986,(R Z5673 u112 112),Z1986,Z1986⟩,⟨(R u53 Z2755 53),Z6658,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4069 u96 96),(R Z7852 u64 64),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1407,(R Z5194 u90 90),Z1407,Z1407⟩,⟨(R u106 Z2175 106),(R (R Z5822 u109 109) u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2951 57),Z7037,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z756 u80 80),Z4520,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1563,(R (R (R Z5348 u90 90) u96 96) u120 120),Z1563,Z1563⟩,⟨(R u14 Z2363 14),Z6158,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7228,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3615,Z7574,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4966 u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R (R Z5600 u96 96) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,Z6494,Z2669,Z2669⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3801,Z7757,(R u16 (R u4 Z352 4) 16)⟩,⟨Z1202,Z5071,Z1202,Z1202⟩,⟨Z2018,(R Z5717 u109 109),Z2018,Z2018⟩,⟨(R u53 Z2807 53),(R Z6706 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z615,(R Z4164 u112 112),Z615,Z615⟩,⟨Z1473,(R Z5236 u96 96),Z1473,Z1473⟩,⟨Z2207,(R (R Z5848 u112 112) u120 120),Z2207,Z2207⟩,⟨Z3095,Z7087,Z3095,Z3095⟩⟩,⟨⟨Z859,(R (R Z4623 u109 109) u112 112),Z859,Z859⟩,⟨Z1599,(R Z5389 u90 90),Z1599,Z1599⟩,⟨Z2412,(R Z6230 u64 64),Z2412,Z2412⟩,⟨Z3357,Z7280,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3671,Z7643,(R u68 Z168 68)⟩,⟨(R u70 Z1108 70),(R Z4989 u96 96),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u53 Z1891 53),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2714 u120 120),Z6553,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3839,(R Z7796 u64 64),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5119 u96 96) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2040,(R Z5737 u112 112),Z2040,Z2040⟩,⟨(R Z2857 u120 120),Z6920,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4372 u96 96),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1501,Z5263,Z1501,Z1501⟩,⟨(R Z2240 u123 123),Z6030,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3158,Z7126,Z3158,Z3158⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R Z4660 u112 112) u120 120),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u1 Z1668 1),(R Z5410 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6278,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3458,Z7341,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3725,Z7675,(R u65 Z218 65)⟩,⟨Z1135,(R Z5021 u109 109),Z1135,Z1135⟩,⟨(R u70 Z1954 70),(R Z5641 u96 96),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u117 Z2738 117),(R Z6600 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z519 u27 27),Z3880,Z7833,(R Z519 u27 27)⟩,⟨(R u91 Z1368 91),(R Z5161 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2083,(R Z5797 u112 112),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6997,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z722,(R (R Z4444 u96 96) u112 112),Z722,Z722⟩,⟨(R u14 Z1517 14),Z5306,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u106 Z2284 106),Z6092,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3230,(R Z7162 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z970,Z4704,Z970,Z970⟩,⟨(R u106 Z1752 106),(R Z5528 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6386,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,Z7377,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R Z7387 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4907,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1773,(R Z5552 u112 112),Z1773,Z1773⟩,⟨Z2560,Z6410,Z2560,Z2560⟩⟩,⟨⟨(R (R u70 (R Z275 u66 66) 70) u78 78),Z3733,Z7682,(R (R u70 (R Z275 u66 66) 70) u78 78)⟩,⟨Z1153,(R (R Z5029 u109 109) u112 112),Z1153,Z1153⟩,⟨Z1964,(R Z5646 u96 96),Z1964,Z1964⟩,⟨(R u117 Z2743 117),Z6618,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3885,Z7838,(R u91 Z538 91)⟩,⟨(R u91 Z1375 91),(R Z5172 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5802,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),(R Z7015 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z745,(R Z4451 u96 96),Z745,Z745⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5331 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2319,Z6106,Z2319,Z2319⟩,⟨Z3237,(R Z7171 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3587,Z7516,(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z4934,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),(R Z5587 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z6466,Z2645,Z2645⟩⟩,⟨⟨Z327,Z3780,(R Z7729 u64 64),Z327⟩,⟨Z1181,(R Z5047 u120 120),Z1181,Z1181⟩,⟨Z2003,(R Z5687 u112 112),Z2003,Z2003⟩,⟨(R u53 Z2760 53),(R Z6672 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4088,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u27 27),(R (R Z5200 u90 90) u109 109),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5837 u109 109),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3002 57),Z7056,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4529,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1574 u27 27),(R (R Z5356 u90 90) u112 112),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2401,Z6182,Z2401,Z2401⟩,⟨Z3319,(R Z7247 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,Z7602,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z4977,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R Z5605 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,Z6518,Z2675,Z2675⟩⟩,⟨⟨(R u70 (R u68 Z372 68) 70),Z3823,Z7763,(R u70 (R u68 Z372 68) 70)⟩,⟨Z1208,(R (R Z5081 u90 90) u112 112),Z1208,Z1208⟩,⟨Z2024,Z5724,Z2024,Z2024⟩,⟨(R u53 Z2818 53),Z6891,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4228 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1481,(R Z5242 u96 96),Z1481,Z1481⟩,⟨Z2219,Z5854,Z2219,Z2219⟩,⟨(R (R Z3100 u122 122) u123 123),Z7107,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z885,(R Z4640 u109 109),Z885,Z885⟩,⟨Z1611,(R (R Z5397 u90 90) u112 112),Z1611,Z1611⟩,⟨Z2417,Z6246,Z2417,Z2417⟩,⟨Z3388,(R Z7291 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3680,(R Z7651 u64 64),(R u68 Z173 68)⟩,⟨Z1117,(R Z4998 u120 120),Z1117,Z1117⟩,⟨(R u117 Z1913 117),(R (R Z5630 u96 96) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),Z6562,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z440,Z3861,Z7810,Z440⟩,⟨(R u121 Z1280 121),(R Z5124 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2050,Z5745,Z2050,Z2050⟩,⟨(R Z2881 u64 64),Z6929,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4421 u96 96),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u14 Z1506 14),(R Z5281 u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2249,Z6050,Z2249,Z2249⟩,⟨(R Z3182 u64 64),Z7135,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4669 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1703 65),(R Z5512 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u16 Z2458 16),(R Z6290 u64 64),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3475,Z7353,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7392,(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4914 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,(R Z5564 u109 109),Z1790,Z1790⟩,⟨Z2583,Z6426,Z2583,Z2583⟩⟩,⟨⟨Z281,Z3739,Z7691,Z281⟩,⟨Z1161,(R Z5034 u109 109),Z1161,Z1161⟩,⟨(R u70 Z1969 70),(R Z5650 u96 96),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u117 Z2748 117),Z6630,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z3950,(R Z7842 u64 64),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1384 91),(R Z5176 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2125 121),Z5810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z7028,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z749,(R Z4457 u96 96),Z749,Z749⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5340 u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2350,Z6130,Z2350,Z2350⟩,⟨Z3257,Z7179,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R Z7530 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4939 u90 90) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),(R Z5592 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2660 u123 123),Z6481,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z332,Z3786,(R Z7740 u64 64),Z332⟩,⟨Z1187,(R Z5052 u120 120),Z1187,Z1187⟩,⟨Z2009,(R Z5691 u112 112),Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R Z6686 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4096 u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5222 u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2190,(R Z5841 u112 112),Z2190,Z2190⟩,⟨Z3052,Z7062,Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4592 u109 109),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u91 Z1592 91),(R Z5371 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2405,Z6202,Z2405,Z2405⟩,⟨Z3337,Z7261,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,(R Z7632 u64 64),(R u4 Z153 4)⟩,⟨Z1098,(R Z4982 u96 96),Z1098,Z1098⟩,⟨Z1865,(R (R Z5618 u96 96) u112 112),Z1865,Z1865⟩,⟨Z2681,(R Z6532 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z389 1),Z3829,(R Z7768 u64 64),(R u1 Z389 1)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5106,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2028,(R Z5730 u109 109),Z2028,Z2028⟩,⟨(R u53 Z2822 53),Z6901,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z651 u109 109),Z4244,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1490,(R Z5246 u96 96),Z1490,Z1490⟩,⟨Z2226,Z5860,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7114,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z891,(R Z4651 u112 112),Z891,Z891⟩,⟨(R u16 Z1618 16),(R (R Z5401 u90 90) u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2421,Z6258,Z2421,Z2421⟩,⟨Z3422,Z7326,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z202 65) 70),Z3690,Z7658,(R u70 (R u65 Z202 65) 70)⟩,⟨(R u70 Z1121 70),(R Z5004 u109 109),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z1935,(R (R (R Z5634 u96 96) u112 112) u120 120),Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z6570,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3873,(R Z7822 u64 64),(R u106 Z470 106)⟩,⟨Z1302,Z5137,Z1302,Z1302⟩,⟨Z2056,(R (R Z5789 u109 109) u112 112),Z2056,Z2056⟩,⟨(R Z2885 u64 64),Z6964,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4435 u96 96),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u14 Z1510 14),(R Z5293 u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2268 u42 42),Z6066,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3200,Z7143,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z948 91),(R Z4680 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1735,(R Z5516 u96 96),Z1735,Z1735⟩,⟨Z2465,Z6358,Z2465,Z2465⟩,⟨Z3498,Z7359,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z7397 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4921 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,(R Z5569 u112 112),Z1805,Z1805⟩,⟨(R Z2608 u122 122),(R Z6446 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z306,Z3758,Z7702,Z306⟩,⟨Z1165,(R (R Z5038 u112 112) u120 120),Z1165,Z1165⟩,⟨Z1981,Z5657,Z1981,Z1981⟩,⟨(R u117 Z2752 117),Z6646,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4056,Z7849,(R u4 Z560 4)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5186,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u106 Z2167 106),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2947 57),(R Z7033 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4467 u96 96),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1557,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1557,Z1557⟩,⟨(R u14 Z2357 14),Z6146,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3263 u123 123),(R Z7187 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3611,(R Z7556 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4947 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R Z5596 u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,(R Z6490 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3794,(R Z7753 u64 64),(R u4 Z340 4)⟩,⟨Z1197,(R Z5065 u109 109),Z1197,Z1197⟩,⟨Z2013,(R Z5698 u120 120),Z2013,Z2013⟩,⟨(R u117 Z2788 117),(R Z6698 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z607 14),Z4112,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1470,(R Z5231 u120 120),Z1470,Z1470⟩,⟨Z2196,(R Z5845 u112 112),Z2196,Z2196⟩,⟨(R Z3074 u64 64),(R Z7067 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4600,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1596 91),(R Z5385 u90 90),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2409,Z6218,Z2409,Z2409⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z7640,(R u68 Z161 68)⟩,⟨Z1104,(R Z4986 u96 96),Z1104,Z1104⟩,⟨(R u53 Z1885 53),(R Z5622 u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,Z6548,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z421 65),Z3833,Z7792,(R u65 Z421 65)⟩,⟨Z1235,(R Z5115 u96 96),Z1235,Z1235⟩,⟨Z2033,(R (R Z5734 u112 112) u120 120),Z2033,Z2033⟩,⟨(R u117 Z2846 117),Z6913,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4303 u90 90),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1498,(R Z5254 u120 120),Z1498,Z1498⟩,⟨(R Z2236 u123 123),Z5866,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7119,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u66 66),(R Z4656 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1659,(R Z5405 u90 90),Z1659,Z1659⟩,⟨Z2446,Z6272,Z2446,Z2446⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3696,Z7670,(R u65 Z212 65)⟩,⟨Z1131,Z5009,Z1131,Z1131⟩,⟨(R Z1949 u6 6),(R Z5638 u96 96),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u53 Z2735 53),Z6590,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z515,Z3877,(R Z7829 u64 64),Z515⟩,⟨Z1311,(R Z5157 u109 109),Z1311,Z1311⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5794 u109 109),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2918 57),Z6979,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z715 16),(R (R Z4440 u96 96) u109 109),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u14 Z1514 14),(R Z5297 u112 112),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2276,Z6082,Z2276,Z2276⟩,⟨(R Z3207 u122 122),Z7152,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u91 Z958 91),Z4688,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1744,(R Z5520 u96 96),Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z6374,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,Z7368,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,Z7508,(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z4926,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,Z5574,Z1815,Z1815⟩,⟨Z2623,Z6456,Z2623,Z2623⟩⟩,⟨⟨Z317,Z3763,Z7721,Z317⟩,⟨Z1177,Z5042,Z1177,Z1177⟩,⟨Z1995,Z5677,Z1995,Z1995⟩,⟨(R u53 Z2756 53),Z6661,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4071 u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1409,(R (R Z5195 u90 90) u96 96),Z1409,Z1409⟩,⟨(R u106 Z2177 106),(R Z5823 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2953 57),Z7042,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4524 u109 109),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1567,(R (R Z5349 u90 90) u96 96),Z1567,Z1567⟩,⟨(R u14 Z2364 14),Z6162,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7229,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,Z7576,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4967,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R (R Z5601 u96 96) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,Z6502,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z353 4),Z3803,(R Z7758 u64 64),(R u4 Z353 4)⟩,⟨Z1203,Z5072,Z1203,Z1203⟩,⟨Z2020,(R Z5718 u112 112),Z2020,Z2020⟩,⟨(R u53 Z2808 53),(R Z6708 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z619,(R Z4192 u90 90),Z619,Z619⟩,⟨Z1474,(R Z5238 u96 96),Z1474,Z1474⟩,⟨Z2210,(R (R Z5849 u112 112) u120 120),Z2210,Z2210⟩,⟨Z3096,Z7089,Z3096,Z3096⟩⟩,⟨⟨Z864,(R (R Z4624 u109 109) u112 112),Z864,Z864⟩,⟨(R Z1603 u96 96),(R (R (R Z5390 u90 90) u109 109) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2413,(R Z6232 u64 64),Z2413,Z2413⟩,⟨Z3359,(R Z7282 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3672,Z7646,(R u68 Z169 68)⟩,⟨(R u70 Z1110 70),(R Z4990 u96 96),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u117 Z1900 117),(R (R Z5626 u96 96) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2715 u120 120),Z6554,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3854,Z7803,(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5120 u96 96) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2042,Z5738,Z2042,Z2042⟩,⟨Z2871,Z6922,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R Z4393 u112 112),(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨Z1502,(R Z5264 u120 120),Z1502,Z1502⟩,⟨(R Z2241 u123 123),Z6034,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3175,(R Z7127 u64 64),Z3175,Z3175⟩⟩,⟨⟨Z917,(R Z4661 u112 112),Z917,Z917⟩,⟨(R u65 Z1689 65),(R (R Z5412 u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6280,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3469,(R Z7342 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3727,(R Z7677 u64 64),(R u65 Z219 65)⟩,⟨Z1137,(R Z5022 u112 112),Z1137,Z1137⟩,⟨(R u70 Z1957 70),(R Z5642 u96 96),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u117 Z2739 117),Z6602,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3881,Z7834,(R u91 Z525 91)⟩,⟨(R u91 Z1369 91),Z5164,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2095 57),(R (R Z5798 u112 112) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R Z7000 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z723,(R Z4445 u96 96),Z723,Z723⟩,⟨Z1518,(R Z5308 u120 120),Z1518,Z1518⟩,⟨(R Z2293 u112 112),Z6094,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3232 u64 64),(R Z7166 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4716 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1755 106),Z5529,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6390,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,Z7381,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,Z7388,(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z4908 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,(R Z5555 u120 120),Z1782,Z1782⟩,⟨Z2576,Z6414,Z2576,Z2576⟩⟩,⟨⟨(R (R u70 (R Z276 u66 66) 70) u78 78),Z3735,(R Z7684 u64 64),(R (R u70 (R Z276 u66 66) 70) u78 78)⟩,⟨Z1157,(R Z5030 u109 109),Z1157,Z1157⟩,⟨(R u70 Z1965 70),(R (R Z5647 u96 96) u120 120),(R u70 Z1965 70),(R u70 Z1965 70)⟩,⟨(R u117 Z2744 117),Z6622,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z541,Z3886,(R Z7839 u64 64),Z541⟩,⟨(R u91 Z1378 91),(R Z5173 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5804,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),(R Z7021 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z746,(R (R Z4453 u96 96) u120 120),Z746,Z746⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5333 u90 90) u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2320,Z6114,Z2320,Z2320⟩,⟨Z3245,(R Z7172 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7520,(R u65 Z33 65)⟩,⟨Z1018,Z4935,Z1018,Z1018⟩,⟨(R u4 Z1825 4),(R Z5589 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,Z6470,Z2646,Z2646⟩⟩,⟨⟨Z328,Z3782,Z7730,Z328⟩,⟨Z1182,Z5048,Z1182,Z1182⟩,⟨Z2005,(R Z5688 u112 112),Z2005,Z2005⟩,⟨(R u53 Z2761 53),Z6674,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4092 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1420,(R (R Z5201 u90 90) u112 112),Z1420,Z1420⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5838 u112 112),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3010 57),Z7057,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4535,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1576 u27 27),(R (R Z5359 u90 90) u120 120),(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨Z2402,Z6190,Z2402,Z2402⟩,⟨Z3325,Z7253,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3635,(R Z7604 u64 64),(R u4 Z146 4)⟩,⟨Z1076,Z4978,Z1076,Z1076⟩,⟨(R u68 Z1862 68),(R Z5606 u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,Z6522,Z2677,Z2677⟩⟩,⟨⟨(R u70 (R u68 Z373 68) 70),Z3826,Z7764,(R u70 (R u68 Z373 68) 70)⟩,⟨Z1209,(R (R Z5084 u90 90) u120 120),Z1209,Z1209⟩,⟨Z2025,(R (R Z5725 u109 109) u112 112),Z2025,Z2025⟩,⟨(R u53 Z2819 53),Z6895,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4232,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1484,(R (R Z5243 u96 96) u120 120),Z1484,Z1484⟩,⟨Z2220,Z5855,Z2220,Z2220⟩,⟨(R (R Z3101 u122 122) u123 123),Z7108,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z887,(R Z4644 u109 109),Z887,Z887⟩,⟨(R u16 Z1612 16),(R (R Z5398 u90 90) u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2418,Z6250,Z2418,Z2418⟩,⟨Z3390,(R Z7292 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3682,Z7654,(R u68 (R Z174 u66 66) 68)⟩,⟨(R u70 Z1118 70),Z5000,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨(R Z1919 u109 109),(R (R Z5631 u96 96) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2722 53),(R Z6565 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z446 14),Z3862,(R Z7817 u64 64),(R u14 Z446 14)⟩,⟨Z1290,(R Z5125 u96 96),Z1290,Z1290⟩,⟨Z2052,Z5746,Z2052,Z2052⟩,⟨Z2882,Z6930,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z708 16),(R Z4425 u96 96),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1507,Z5284,Z1507,Z1507⟩,⟨(R Z2264 u42 42),Z6054,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3183,(R Z7136 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z942 u27 27),(R Z4671 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1706,(R (R Z5513 u96 96) u109 109),Z1706,Z1706⟩,⟨Z2459,(R Z6292 u64 64),Z2459,Z2459⟩,⟨Z3488,Z7356,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,Z7393,(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4917 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1796,(R Z5566 u112 112),Z1796,Z1796⟩,⟨Z2585,Z6434,Z2585,Z2585⟩⟩,⟨⟨Z301,Z3741,Z7695,Z301⟩,⟨Z1162,(R Z5035 u109 109),Z1162,Z1162⟩,⟨(R u70 Z1970 70),(R Z5651 u96 96),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u117 Z2749 117),Z6634,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3954,Z7843,(R u4 Z554 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5177 u112 112),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u106 Z2163 106),(R Z5812 u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2943 121),(R Z7030 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z750,(R Z4461 u96 96),Z750,Z750⟩,⟨Z1553,(R (R Z5341 u90 90) u96 96),Z1553,Z1553⟩,⟨Z2351,Z6138,Z2351,Z2351⟩,⟨(R Z3258 u123 123),Z7182,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7531,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4940 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5593 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2661 u123 123),Z6482,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z333,Z3787,Z7742,Z333⟩,⟨Z1190,(R Z5053 u120 120),Z1190,Z1190⟩,⟨Z2010,(R Z5692 u112 112),Z2010,Z2010⟩,⟨(R u117 Z2785 117),Z6690,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z603 14),Z4100,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1447,Z5223,Z1447,Z1447⟩,⟨Z2191,(R Z5842 u112 112),Z2191,Z2191⟩,⟨Z3066,Z7064,Z3066,Z3066⟩⟩,⟨⟨(R u16 Z783 16),(R Z4593 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1593,(R Z5372 u90 90),Z1593,Z1593⟩,⟨Z2406,Z6206,Z2406,Z2406⟩,⟨Z3339,Z7262,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,Z7633,(R u4 Z154 4)⟩,⟨(R Z1100 u6 6),(R (R Z4983 u96 96) u109 109),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z1871,(R Z5619 u96 96),Z1871,Z1871⟩,⟨Z2690,Z6538,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z398 1),Z3830,Z7783,(R u1 Z398 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5108 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2029,(R Z5731 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2843 117),Z6904,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4248,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨Z2228,Z5861,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7116,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z897,(R Z4652 u112 112),Z897,Z897⟩,⟨(R u16 Z1620 16),(R (R Z5402 u90 90) u112 112),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2426,Z6262,Z2426,Z2426⟩,⟨Z3424,Z7332,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z206 65) 70),Z3691,(R Z7659 u64 64),(R u70 (R u65 Z206 65) 70)⟩,⟨(R u70 Z1122 70),(R Z5005 u112 112),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z1945,(R (R Z5635 u96 96) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z6574,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),Z3874,Z7824,(R (R (R Z487 u66 66) u78 78) u90 90)⟩,⟨Z1305,(R Z5141 u112 112),Z1305,Z1305⟩,⟨Z2060,(R Z5790 u109 109),Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z6970 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 Z712 16),(R Z4436 u96 96),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1511,(R (R Z5294 u112 112) u120 120),Z1511,Z1511⟩,⟨(R u106 Z2270 106),Z6070,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3204,(R Z7144 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z952 91),Z4681,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1736 u42 42),(R (R Z5517 u96 96) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u16 Z2467 16),Z6362,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3500,(R Z7361 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7501,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z4923,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,(R Z5570 u112 112),Z1808,Z1808⟩,⟨(R Z2610 u122 122),Z6450,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z310,Z3759,Z7703,Z310⟩,⟨Z1167,(R Z5039 u112 112),Z1167,Z1167⟩,⟨Z1982,Z5660,Z1982,Z1982⟩,⟨Z2753,(R Z6650 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z561 4),(R Z4060 u90 90),(R Z7850 u64 64),(R u4 Z561 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5188 u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u106 Z2169 106),(R (R Z5820 u109 109) u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2948 57),(R Z7035 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4468 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1561,(R (R Z5346 u90 90) u96 96),Z1561,Z1561⟩,⟨(R u14 Z2358 14),Z6150,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3291,(R Z7214 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,(R Z7563 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4948 u90 90) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),(R Z5597 u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,(R Z6491 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3799,Z7755,(R u4 Z341 4)⟩,⟨Z1198,(R Z5066 u112 112),Z1198,Z1198⟩,⟨Z2014,Z5699,Z2014,Z2014⟩,⟨(R u117 Z2789 117),(R Z6700 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z608 14),Z4116,(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1471,Z5234,Z1471,Z1471⟩,⟨Z2197,(R Z5846 u112 112),Z2197,Z2197⟩,⟨(R Z3075 u64 64),Z7083,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1597 91),(R (R Z5386 u90 90) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2410,Z6222,Z2410,Z2410⟩,⟨Z3353,(R Z7277 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,Z7641,(R u68 Z162 68)⟩,⟨(R u70 Z1105 70),(R (R Z4987 u96 96) u120 120),(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨(R u53 Z1887 53),(R Z5623 u96 96),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2707,Z6550,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z422 65),Z3835,(R Z7793 u64 64),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5116 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2036,(R Z5735 u112 112),Z2036,Z2036⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4369 u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1499,Z5255,Z1499,Z1499⟩,⟨(R Z2238 u123 123),Z5867,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7122,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z4657 u112 112) u120 120),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5408 u90 90) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2447,Z6274,Z2447,Z2447⟩,⟨Z3430,Z7339,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3719,(R Z7672 u64 64),(R u65 Z213 65)⟩,⟨Z1132,Z5010,Z1132,Z1132⟩,⟨(R Z1950 u6 6),(R (R Z5639 u96 96) u120 120),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u53 Z2736 53),Z6594,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3878,(R Z7831 u64 64),(R Z517 u27 27)⟩,⟨Z1313,(R Z5158 u112 112),Z1313,Z1313⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5795 u109 109),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2919 57),(R Z6981 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z716,(R (R Z4441 u96 96) u112 112),Z716,Z716⟩,⟨Z1515,(R Z5303 u120 120),Z1515,Z1515⟩,⟨Z2278,Z6086,Z2278,Z2278⟩,⟨(R Z3209 u122 122),Z7159,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u91 Z961 91),Z4697,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1746 106),Z5521,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2507,Z6378,Z2507,Z2507⟩,⟨Z3512,(R Z7369 u64 64),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3583,Z7510,(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4930 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,(R Z5582 u120 120),Z1816,Z1816⟩,⟨Z2634,Z6457,Z2634,Z2634⟩⟩,⟨⟨Z321,Z3775,(R Z7722 u64 64),Z321⟩,⟨Z1178,(R Z5043 u120 120),Z1178,Z1178⟩,⟨Z1998,(R (R Z5680 u109 109) u112 112),Z1998,Z1998⟩,⟨(R u53 Z2757 53),Z6662,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4072 u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1410,(R Z5196 u90 90),Z1410,Z1410⟩,⟨(R u106 Z2180 106),(R Z5825 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2955 57),Z7043,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4525 u112 112),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1568,(R (R Z5350 u90 90) u96 96),Z1568,Z1568⟩,⟨(R u14 Z2368 14),(R Z6166 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7235,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3619,(R Z7577 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z4968,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R Z5602 u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z6506,Z2671,Z2671⟩⟩,⟨⟨(R u70 (R u68 Z361 68) 70),Z3805,Z7759,(R u70 (R u68 Z361 68) 70)⟩,⟨Z1205,(R Z5074 u90 90),Z1205,Z1205⟩,⟨Z2021,Z5720,Z2021,Z2021⟩,⟨(R u53 Z2809 53),(R Z6710 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z637,(R Z4201 u96 96),Z637,Z637⟩,⟨Z1476,(R (R Z5239 u96 96) u109 109),Z1476,Z1476⟩,⟨Z2212,(R Z5850 u112 112),Z2212,Z2212⟩,⟨Z3097,Z7091,Z3097,Z3097⟩⟩,⟨⟨Z873,(R Z4628 u109 109),Z873,Z873⟩,⟨Z1607,(R (R (R Z5393 u90 90) u109 109) u120 120),Z1607,Z1607⟩,⟨Z2414,Z6238,Z2414,Z2414⟩,⟨Z3382,Z7288,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3674,Z7648,(R u68 Z170 68)⟩,⟨Z1113,Z4991,Z1113,Z1113⟩,⟨(R u117 Z1903 117),(R (R Z5627 u96 96) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,Z6556,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z430 65),Z3858,Z7806,(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5121 u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨Z2875,Z6923,Z2875,Z2875⟩⟩,⟨⟨(R u14 (R Z677 u6 6) 14),(R Z4395 u112 112),(R u14 (R Z677 u6 6) 14),(R u14 (R Z677 u6 6) 14)⟩,⟨(R u14 Z1503 14),Z5267,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨(R Z3179 u64 64),Z7128,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,(R Z4663 u112 112),Z924,Z924⟩,⟨(R u65 Z1692 65),(R (R Z5413 u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6282,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3470,Z7343,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u70 Z257 70),Z3729,Z7678,(R u70 Z257 70)⟩,⟨Z1141,Z5023,Z1141,Z1141⟩,⟨(R u70 Z1959 70),(R (R Z5643 u96 96) u120 120),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u117 Z2740 117),Z6606,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3882,Z7835,(R u91 Z529 91)⟩,⟨(R u91 Z1370 91),(R (R Z5165 u109 109) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2097 57),(R Z5799 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2926 57),Z7005,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z742,(R Z4447 u96 96),Z742,Z742⟩,⟨(R u14 Z1519 14),(R Z5309 u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2299,(R Z6098 u64 64),Z2299,Z2299⟩,⟨(R Z3233 u64 64),Z7167,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4724,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1761 u66 66),(R Z5535 u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z7384,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39317 ok39317)
