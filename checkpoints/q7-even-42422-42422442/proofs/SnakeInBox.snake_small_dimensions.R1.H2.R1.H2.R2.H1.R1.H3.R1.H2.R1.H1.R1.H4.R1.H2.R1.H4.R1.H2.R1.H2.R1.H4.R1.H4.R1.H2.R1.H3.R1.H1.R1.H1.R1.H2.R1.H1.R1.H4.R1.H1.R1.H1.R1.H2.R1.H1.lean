import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s41137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 127554355527716) (lf 57349)) (node (lf 88521357615247) (lf 900825489529700416) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 1135017065582231580) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 122606285078542) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 3539297) (lf 1062953972912341048) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 98965710602256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 9298077834343338311710) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 15839518828) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 13087473688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941055115281) (lf 6641602569237720039448) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412305) (lf 109963242962996) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852433461) (lf 90165322481676) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563207) (lf 810742501865848876) (lf 2080563207) (lf 2080563207)) (node (lf 135802505322663) (lf 1134993975837704220) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 9297996782744185028662) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 855765297222058004) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3244351) (lf 129753513033766) (lf 1335443)) (node (lf 123708011454623) (lf 954875282128011340) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 7822176178857304195102) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 14966587448) (lf 7852630117) (lf 7852630117))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 16375513168) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 8264961079325340647440) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 6862999535715749363752) (lf 15772278987) (lf 15772278987)) (node (lf 13429720636300764741676) (lf 1098966279136378888) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417992841) (lf 1335324) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619602099) (lf 123155503644696) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632900) (lf 112162668904506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 5369167884) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 12482797626) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 900814488306286620) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 8265042167208377647162) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 91270202982438) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11945787440) (lf 11074183301)) (node (lf 1400995) (lf 6641512492847125954576) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 116558836432926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 116009617260582) (lf 7449944167) (lf 7449944167))) (node (node (lf 909820593553129611) (lf 3416479) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1400875) (lf 756688302966538264) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 7600923341861002149928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 9127264264) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 123158389325852) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 7084387477402337886232) (lf 64325255864371) (lf 64325255864371)) (node (lf 679959) (lf 123158993305676) (lf 679959) (lf 679959)) (node (lf 16980599019) (lf 10738581518) (lf 16980599019) (lf 16980599019))) (node (node (lf 7969714099905612644488) (lf 15033720928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11585104749883086422042) (lf 864790088797028380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369941) (lf 8265069192104676802624) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 10738073656) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 107757508788272) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 86871082516496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 8264961087021922041886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274537) (lf 1728568) (lf 7047274537) (lf 7047274537))) (node (node (lf 17043571204107) (lf 13087408144) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926672416811) (lf 6715326495137909162008) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920481182758518798) (lf 112161729380396) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577896691) (lf 78070694395916) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 1135014319085289502) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152566751380) (lf 8265060162915189489688) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002143725928598) (lf 9297996781644673400884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1139548161054703836) (lf 1098966279941685268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627475) (lf 1008913530995081268) (lf 12550627475) (lf 12550627475)) (node (lf 4362592311) (lf 900822184887795740) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 116007603994632) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227941) (lf 747687703466000420) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 8560172045895129923620) (lf 1106053)) (node (lf 105014166282383) (lf 927847087293972544) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028280) (lf 954876376337989660) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 1004407180038225934) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3309923) (lf 134148203872312) (lf 92919001325703)) (node (lf 31338833174565) (lf 109960827043856) (lf 31338833174565) (lf 31338833174565)) (node (lf 972888033719779464) (lf 94569274638376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 74770548883464) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 878304192119652376) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369129474381414440) (lf 7527046284777389129752) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53331750363153) (lf 123157382692916) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706483601589) (lf 97859890708492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10268893331) (lf 918841537910636588) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 837761893560287260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 7822284278442500816950) (lf 761883) (lf 761883)) (node (lf 3350935) (lf 9932767252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3375425) (lf 801734195918815274) (lf 872488965)) (node (lf 123708011454609) (lf 1008922871206674467) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412128261) (lf 6641602572536254922782) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 130856850292846) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 134156257230956) (lf 7379454317793767399558)) (node (lf 57728186064937) (lf 9297996761853464100880) (lf 57728186064937) (lf 57728186064937)) (node (lf 1679437) (lf 7822230227550390878248) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 7231862342004387381256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10738606222) (lf 107214597963804) (lf 10738606222) (lf 10738606222)) (node (lf 133603213615283) (lf 7084360455804573614104) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704738771093) (lf 138550948364346) (lf 134704738771093) (lf 134704738771093)) (node (lf 206715971502168) (lf 13153894412) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10330573028832560988180) (lf 12885450816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638497305) (lf 12080021532) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 9298113878533520130106) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 11409817642) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3539273) (lf 104457765847088) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 7822104113566684741648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302198343) (lf 6862999530218191224862) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 1044951123167608870) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 3359103) (lf 42333143932939) (lf 42333143932939)) (node (lf 102815948431499) (lf 819738698689249304) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062970472097464516) (lf 7527172394363048755240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943823) (lf 104462731952136) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004497941) (lf 774706001822973982) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 9297996766251510611992) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 138552290541646) (lf 1827033) (lf 1827033)) (node (lf 1135045111048913082) (lf 78070694674446) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 972865490711117960) (lf 16912769148) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 102816351084699) (lf 954862082686615580) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 8265096218100487585864) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 12751994942) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 97861904039986) (lf 13356032135)) (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 7527109338470707314718) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 127558314950712) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365067) (lf 878307490117713936) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055082509) (lf 8264852997332330070040) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 138550008840236) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 9932275724) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 878301994170105896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930803) (lf 9298167903037351002136) (lf 34638441930803) (lf 34638441930803)) (node (lf 729173) (lf 7822284277342989189172) (lf 729173) (lf 729173)) (node (lf 210014909087806) (lf 6567806583544469602324) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 10478164980977407000588) (lf 878307492667850806) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228341791) (lf 1008908577555300380) (lf 4228341791) (lf 4228341791)) (node (lf 193520556769360) (lf 855758701561626632) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309863) (lf 11006246948) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 91264834207782) (lf 1597573)) (node (lf 8191210140627843104910) (lf 1008913531800387648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575585) (lf 1135023662652096540) (lf 12953575585) (lf 12953575585)) (node (lf 1925283) (lf 14161182740) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3309929) (lf 129755123646526) (lf 92918464454789)) (node (lf 26940786663433) (lf 123154966773776) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296242312) (lf 105564391079976) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 900827138058944536) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132547092496) (lf 98966247473176) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 942163) (lf 109963377180726) (lf 942163) (lf 942163)) (node (lf 134705544077493) (lf 5369102348) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546515) (lf 12080144436) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813353) (lf 927833887449874460) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 8265060179407863906358) (lf 614427) (lf 614427)) (node (lf 3211529) (lf 747687708834709540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1098971775351849002) (lf 1409392645)) (node (lf 1008911880453079184) (lf 1135023662652096579) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840344261) (lf 7822194193255813709854) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 950357388916310052) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402149) (lf 9298023783451228373008) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 7084369471799921393704) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 8560036922513145774088) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 105557613084700) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 8264952076524132401176) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 116561118134336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 15972810764) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 13691805772) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543145) (lf 13422362652) (lf 4362543145) (lf 4362543145)) (node (lf 2056347) (lf 7822320312737077985344) (lf 2056347) (lf 2056347)) (node (lf 3227925) (lf 10738073648) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 134148203675696) (lf 2617368583)) (node (lf 95119098552453) (lf 756683904920027152) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 7822230222052832739358) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 14966669354) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 837764100167843978) (lf 918817891967795224) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097464516) (lf 8265060171711282511912) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958125) (lf 129751499767816) (lf 1958125) (lf 1958125))) (node (node (lf 46731190509573) (lf 819741997224189982) (lf 46731190509573) (lf 46731190509573)) (node (lf 11363446580124630417428) (lf 7822284261949826400280) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728711) (lf 6863008549512073887796) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756252) (lf 104463134605326) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1946378251) (lf 864790095440904244) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078618) (lf 864791188308672540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 8265096221399022469198) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 15839002732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3539291) (lf 13153894456) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 7084306408210998558736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 7379562407478526738462) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 14966833214) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124972175) (lf 1008913528579162128) (lf 113810124972175) (lf 113810124972175)) (node (lf 130303739125925) (lf 6715371531134182948888) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998050958) (lf 7600959372857044434988) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566579) (lf 10737811468) (lf 8389566579) (lf 8389566579))) (node (node (lf 954862087250813060) (lf 918841537642201128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437260579666835947558) (lf 810734797835190300) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6510288921) (lf 9298059832039456702516) (lf 6510288921) (lf 6510288921)) (node (lf 2072769) (lf 801722100888240148) (lf 2072769) (lf 2072769))) (node (node (lf 1279072873654419468) (lf 1008906378532012067) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691405471) (lf 927847081589604380) (lf 106115691405471) (lf 106115691405471)) (node (lf 843877) (lf 1071972718918615048) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 97867541135396) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 855775192826708006) (lf 1597575)) (node (lf 106113677910169) (lf 927851487487967304) (lf 106113677910169) (lf 106113677910169)) (node (lf 614467) (lf 6715371534432717832222) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 14161281072) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 3244397) (lf 127556503011396) (lf 92919001391241)) (node (lf 57727112241161) (lf 8264952072126085890064) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 116559507521576) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 87970057486344) (lf 1941613) (lf 1941613))) (node (node (lf 10035244958226898321416) (lf 1135014318682636312) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 63225878470707) (lf 109961363914776) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728659) (lf 123157516910646) (lf 1728659) (lf 1728659)) (node (lf 1103514964915290292) (lf 97861903990796) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 11543085084) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 7527136375461634375738) (lf 1810643) (lf 1810643)) (node (lf 3358987) (lf 11007164452) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 127554758180906) (lf 4630814725)) (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 102265185058846) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1004407181514620964) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 127554691580068) (lf 9298077826646756917264) (lf 127554691580068) (lf 127554691580068)) (node (lf 51132458639373) (lf 8264979106917989695528) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127590573) (lf 855758700152225800) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 113260637044764) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 7527091320773662916632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 116561655005256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007731) (lf 1044942872669356044) (lf 1007731) (lf 1007731))) (node (node (lf 119307817394325) (lf 14228414548) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 15033171996) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 7822338327135587500096) (lf 6510321741) (lf 6510321741)) (node (lf 3375385) (lf 11946688562) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 15570108464) (lf 9597689991)) (node (lf 99517413499013) (lf 837748699420655632) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 7084369466302363254814) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 122608297689136) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 107212047613968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578863022218) (lf 1134990677302804504) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 100067101294636) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 87970459795468) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 918841536971112478) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 7600959361861928157208) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 8264961099116549947444) (lf 1826967) (lf 1826967)) (node (lf 16980599021) (lf 882783597659455502) (lf 16980599021) (lf 16980599021))) (node (node (lf 3959676955) (lf 954862082686615587) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 954863182198259740) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1004392885984198664) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 129753110380624) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 15972810808) (lf 40134926082057)) (node (lf 127005875298439) (lf 6715389541134645952528) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 7600959365160463040542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1728592) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 774708756306296856) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15839109290) (lf 7822176175558769311768) (lf 15839109290) (lf 15839109290)) (node (lf 53331750412365) (lf 8265096202707324796972) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566549) (lf 129753110380556) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910023) (lf 1008913530189774888) (lf 1677910023) (lf 1677910023)) (node (lf 105015642841255) (lf 900806791724777500) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 9298113875234985246772) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 1098959680723877908) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580369010702) (lf 878307492936286266) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 864796144299327646) (lf 918844280247222300) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 106994141370981130044981282) (lf 1728524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 90165322645540) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 129753378816036) (lf 90117)) (node (lf 105014166282395) (lf 900827140743299136) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356228145) (lf 954875276826345500) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 122605076348942) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 3162467) (lf 1071961172301299768) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 100065222246416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 8265096195010743402526) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 15973638254) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 810737553325326360) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 6715389545532692463640) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 112162266251316) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 11140382732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 878300894926897196) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 11274616860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 7379562420672666271798) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 81369229623316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3277119) (lf 1044926379995037734) (lf 1597587)) (node (lf 106113677861009) (lf 954875284275494988) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 8264898036627138740254) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1728672) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 129757942218856) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 9297978747454954586128) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 7084360464600666636328) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 6125057697579801018376) (lf 16980484331) (lf 16980484331))) (node (node (lf 87970662170760) (lf 1597468) (lf 87970662170760) (lf 87970662170760)) (node (lf 100617462112403) (lf 138548666662936) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762089264516544363790356) (lf 113262180548666) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259766) (lf 129749620293644) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 927836086473162780) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 8265060181606887161914) (lf 2056415) (lf 2056415)) (node (lf 3326221) (lf 11141382182) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 1062947375842476080) (lf 13221666949)) (node (lf 1466531) (lf 6715299469142098378768) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 123155906297886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 122606687027238) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994520700901422022666) (lf 774702701744455704) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344827939107644646129676) (lf 7822284270745919422504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960527) (lf 855758700152291336) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496403) (lf 138549404860444) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140480991253) (lf 7379535382582227583000) (lf 29140480991253) (lf 29140480991253)) (node (lf 581655) (lf 138552156323916) (lf 581655) (lf 581655)) (node (lf 16980598971) (lf 87970460336142) (lf 16980598971) (lf 16980598971))) (node (node (lf 972865490711134356) (lf 15033172035) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911276715) (lf 900818886352863260) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 9298086860234290741312) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 127554087092280) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 1044942872669356080) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 6715326490739862650896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 9297978755151535980574) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 1826872) (lf 7047258185) (lf 7047258185))) (node (node (lf 43431850270731) (lf 878300893047848976) (lf 43431850270731) (lf 43431850270731)) (node (lf 24741897609229) (lf 6862900447727854010392) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920480632667160590) (lf 113261241024556) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16846332147) (lf 81367081844748) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235077) (lf 11275624488) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 9298077831044803428376) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 7379562419573154644020) (lf 1777753) (lf 1777753)) (node (lf 8255299647) (lf 90169885884436) (lf 8255299647) (lf 8255299647))) (node (node (lf 12550627467) (lf 1135014320561684532) (lf 12550627467) (lf 12550627467)) (node (lf 4362592287) (lf 918836583665713180) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 122604673761288) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 8560036937906308562980) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1044925280483409956) (lf 1138821)) (node (lf 105014032031887) (lf 954868685058244672) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926223028272) (lf 1008919572671741980) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 950349691261059092) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3342691) (lf 1099005860212703288) (lf 110511187370119)) (node (lf 22542605918217) (lf 112159850332176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 98967321215016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 9126903816) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 864774695634100248) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227708629008) (lf 7822194189957278826520) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632368042000) (lf 138550545711156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104664461525) (lf 3758489612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671562903) (lf 954870334929666092) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220062870) (lf 864783491727163420) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007699) (lf 8265006136212335362102) (lf 1007699) (lf 1007699)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 9002812842170206535722) (lf 1409359877)) (node (lf 864779649745617040) (lf 1008922871206674499) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926681079912863791333380) (lf 6715389548831227346974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 134151156957267) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 3375481) (lf 8781695121958818873412) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 7379562399781945344016) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162635) (lf 8264952085320225423400) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900154029) (lf 8560027915313891016712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87970662170760) (lf 107214866432028) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602810945683) (lf 7379508360984463310872) (lf 133602810945683) (lf 133602810945683)) (node (lf 121510330671253) (lf 109964048269376) (lf 121510330671253) (lf 121510330671253)) (node (lf 206715971502136) (lf 655372) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 84628054252196339615170568) (lf 13087801408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639465) (lf 12214255644) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 9298167921729048674362) (lf 1728667) (lf 1728667)) (node (lf 3490065) (lf 1062942981286101034) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 5369167920) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 8264825971336519286800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528711) (lf 7084360459103108497438) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 1071972720931880998) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 129205167038635) (lf 837753097467166744) (lf 129205167038635) (lf 129205167038635)) (node (lf 120960038027460) (lf 8265042157312772997160) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 107761266884616) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 7379562404179991855128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 123159530176596) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 9529917454) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1008905279020367900) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305045) (lf 9298113886230101524552) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 13154648132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 129754318340146) (lf 7305658333200028598407)) (node (lf 10846928731713944436742) (lf 9297870661063897497616) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535120437257) (lf 7822257243650597011486) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 129756532932664) (lf 15638257833) (lf 15638257833))) (node (node (lf 113809185431691) (lf 900827137522073616) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926672416805) (lf 9297870665461944008728) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 7527082324569524437036) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 1098959680723648524) (lf 16846315699) (lf 16846315699))) (node (node (lf 954846693886673028) (lf 864783498371137576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 756691601501437980) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 8265006135112823734324) (lf 5973385241) (lf 5973385241)) (node (lf 25636487230) (lf 765693304271880212) (lf 25636487230) (lf 25636487230))) (node (node (lf 1279072873654468628) (lf 900827140072210486) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4228309023) (lf 1135009369000722460) (lf 4228309023) (lf 4228309023)) (node (lf 15101304993) (lf 1044957718224109576) (lf 15101304993) (lf 15101304993)) (node (lf 3326247) (lf 90165322580004) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 1044926379994775590) (lf 1138823)) (node (lf 8191210140627843072142) (lf 1135012670153392192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953567392) (lf 1135030259721961500) (lf 12953567392) (lf 12953567392)) (node (lf 1990851) (lf 122606553661476) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3342697) (lf 130854635290686) (lf 110510650499205)) (node (lf 57727649128487) (lf 138548129792016) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 109962437656616) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 738678308946083848) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 918841536568459288) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 112162400469046) (lf 1745107) (lf 1745107)) (node (lf 1135041812513980628) (lf 127550328537100) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159251) (lf 13087703092) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 954855485616750620) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007643) (lf 9298077847537477845046) (lf 1007643) (lf 1007643)) (node (lf 3227913) (lf 765702107344224292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 104465013653546) (lf 2483134469)) (node (lf 1008911880453030032) (lf 1135023667417153620) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713432342661) (lf 8264916051025648255006) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 122606552809508) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 3473785) (lf 5033287691) (lf 5033287691)) (node (lf 128104447402121) (lf 7527172381168909221904) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 8264961092519480180776) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484301) (lf 93467615510536) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422740499) (lf 107215269134364) (lf 3422740499) (lf 3422740499)) (node (lf 6863008549520194945170) (lf 9297969744653746339864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 123158187999296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1024123) (lf 16375513100) (lf 1024123) (lf 1024123))) (node (node (lf 84122774184073) (lf 13825761358) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 13690830876) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 8265042170506912530496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 127554087092272) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 12751192112) (lf 4764852231)) (node (lf 125905692598437) (lf 9663905808) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 8264952079822667284510) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 14965735472) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578930204834) (lf 927825091356753944) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129757137707204) (lf 8265096200508301541416) (lf 129757137707204) (lf 129757137707204)) (node (lf 1958121) (lf 882780299124572168) (lf 1958121) (lf 1958121))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741415444) (lf 8265006119719660945432) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023635) (lf 7084369478396991160372) (lf 2023635) (lf 2023635)) (node (lf 1711436586065690716) (lf 9530114062) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3959660571) (lf 878307492533633076) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 900819985864507420) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353237) (lf 9298113889528636407886) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 15973220462) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 655416) (lf 22541666230281)) (node (lf 100616656707719) (lf 7379454313390888255504) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 7527136360068471586846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 13154017348) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955787) (lf 1135014318145765392) (lf 113810124955787) (lf 113810124955787)) (node (lf 11611226276) (lf 7084306412609045069848) (lf 11611226276) (lf 11611226276)) (node (lf 1071978770998018190) (lf 8265042159511796252716) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679253) (lf 10737877004) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237015) (lf 954870334661230632) (lf 1237015) (lf 1237015)) (node (lf 11437260579666835947542) (lf 819741997224149020) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 729161) (lf 7822338320538517733428) (lf 729161) (lf 729161)) (node (lf 16980385985) (lf 81367618945044) (lf 16980385985) (lf 16980385985))) (node (node (lf 1302559) (lf 1008906378532118582) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 954868679756480540) (lf 106115691372703) (lf 106115691372703)) (node (lf 876645) (lf 10738098188) (lf 876645) (lf 876645)) (node (lf 3309867) (lf 801730898994544676) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 91264834273318) (lf 1204363)) (node (lf 123705863954585) (lf 954873085252239432) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 6862945487022662680606) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 14966587440) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 3309933) (lf 129755526299716) (lf 110511187435657)) (node (lf 31339370061861) (lf 9297969740255699828752) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893214411) (lf 123156577386536) (lf 13893214411) (lf 13893214411)) (node (lf 68726792478765) (lf 10738532360) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10035389073414974177288) (lf 107212987154460) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92484965266054652776169490) (lf 112160387203096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1744981) (lf 138550679928886) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 1098976173398310924) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 810742494416699420) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 7822284280641524072506) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 1044925284241702948) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 129753781469226) (lf 10000343173)) (node (lf 417827) (lf 684626310076760080) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 105563719991326) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1044957720103157796) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 1044928033423917192) (lf 9298113855443775946768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 9297996775047603634216) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 882780298319101960) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 116559171977244) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 7822239225953552613400) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 123158724870216) (lf 729159) (lf 729159)) (node (lf 1007723) (lf 127550328799244) (lf 1007723) (lf 1007723))) (node (node (lf 119307280490633) (lf 14227767363) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576115755) (lf 16912449564) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 8265060184905422045248) (lf 8389402717) (lf 8389402717)) (node (lf 3408153) (lf 1310776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 15838576688) (lf 10134560903)) (node (lf 125906229502117) (lf 864770297587531792) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 7379517371482252951582) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 127558314950704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098442) (lf 878288798419763216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 6198817661073102192664) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 102266124582956) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679219) (lf 78068546912268) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 954852741804097566) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 7822320290746845429784) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 9297978767246163886132) (lf 2023623) (lf 2023623)) (node (lf 16980549869) (lf 1098956382189256718) (lf 16980549869) (lf 16980549869))) (node (node (lf 10671579283) (lf 954870335466537012) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 1008906378532012060) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827023) (lf 950350789967396872) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 134151156957264) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 16375513144) (lf 79790579942186610048679940)) (node (lf 819747502366670982) (lf 7379472327789397770256) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 7822320294045380313118) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 15570985064) (lf 7449976939) (lf 7449976939))) (node (node (lf 927820697673220230) (lf 10200834072) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 129753983303844) (lf 8264898033328603856920) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535523155985) (lf 100067638165556) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566517) (lf 134151156957196) (lf 8389566517) (lf 8389566517))) (node (node (lf 3691192343) (lf 1134999476013858856) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841239) (lf 918821190502694940) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 9298167918430513791028) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 97866467393556) (lf 3195139) (lf 3195139))) (node (node (lf 1288063580368977934) (lf 954870335869190202) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105565935583390) (lf 927851479636181020) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892581) (lf 1826828) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 1044925280483213348) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 134151425392676) (lf 90119)) (node (lf 88521357582479) (lf 918839888039215168) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047669808) (lf 1008918473160097820) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 14161133582) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3195235) (lf 127550328799288) (lf 84122371432583)) (node (lf 1384489) (lf 102264245534736) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 9298113863140357341214) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 16376291444) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 878300893584719896) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 6862963498122637312024) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388905489) (lf 113261777895476) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664576213) (lf 93462246801420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691175943) (lf 878301994438541356) (lf 3691175943) (lf 3691175943)) (node (lf 1107989974220161190) (lf 810740295393411100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 7527136373262611120182) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 1044916484390191124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3326271) (lf 93462246850602) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 1008918479804039244) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042054213) (lf 9297915704756752678942) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693605) (lf 1826976) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 134155988795496) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 7527109330774125920272) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 7379508369780556333096) (lf 15772246155) (lf 15772246155)) (node (lf 15906726093) (lf 738665108900970504) (lf 15906726093) (lf 15906726093))) (node (node (lf 87970662170760) (lf 107214463729692) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945179827) (lf 6715425574329711493144) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632852) (lf 116560715481146) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 134148203675660) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330428896601853558792) (lf 12885426211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 954857684640038940) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 9298077849736501100602) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 1044926383753330726) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 1098976173398310960) (lf 13221798021)) (node (lf 1351717) (lf 6862873421732043227152) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 138549069316126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 14161330214) (lf 7047274535) (lf 7047274535))) (node (node (lf 42332338626571) (lf 3506557) (lf 42332338626571) (lf 42332338626571)) (node (lf 10994736881380184383522) (lf 10200776728) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871749) (lf 8265006128515753967656) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927759) (lf 1044909887320424456) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190509587) (lf 138551552344092) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 7822257240352062128152) (lf 64324987412517) (lf 64324987412517)) (node (lf 1540279456575832086) (lf 116562057658446) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 16846315707) (lf 78069084061710) (lf 16846315707) (lf 16846315707))) (node (node (lf 972861642219094152) (lf 15033983072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 918833285130780700) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369933) (lf 8265096213702441074752) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 129753110380600) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 127550328799280) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 6862900443329807499280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 7084387480700872769566) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 116011227922488) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789811215) (lf 878301992559493136) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403964965) (lf 7084261376612771282968) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 116559775957036) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 801722100888010764) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566636692) (lf 8265096191712208519192) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288981) (lf 7527136372163099492404) (lf 6510288981) (lf 6510288981)) (node (lf 25636585582) (lf 738671708118220820) (lf 25636585582) (lf 25636585582))) (node (node (lf 837756402512576650) (lf 878304194132918326) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148511) (lf 927843783054671900) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556802136) (lf 14161084424) (lf 193520556802136) (lf 193520556802136)) (node (lf 3211559) (lf 93469494558756) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 91263223595046) (lf 1204357)) (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 1135020364117164060) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 950350790772703252) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 3178857) (lf 12751339582) (lf 110512261111943)) (node (lf 57727112241189) (lf 113259361976336) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 100066832859176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 882780298318807048) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898505) (lf 864774695835664408) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474381414416) (lf 8264916047727113371672) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 696403) (lf 102266795671606) (lf 696403) (lf 696403)) (node (lf 139104664461493) (lf 393228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893319) (lf 12080021539) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 900812289282998300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 9298023804341949300790) (lf 679963) (lf 679963)) (node (lf 3358983) (lf 134150351650836) (lf 3358983) (lf 3358983)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 11408965674) (lf 2483101701)) (node (lf 1008894837821472912) (lf 1008922877850550356) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681115943859833552900) (lf 6862963501421172195358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1004393987374891044) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 7527136352371890192400) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 9297969753449839362088) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484325) (lf 747672308155727880) (lf 16980484325) (lf 16980484325))) (node (node (lf 10738606216) (lf 105557411520540) (lf 10738606216) (lf 10738606216)) (node (lf 102816619585683) (lf 7527082313574408159256) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 112163071557696) (lf 134705007206549) (lf 134705007206549)) (node (lf 206715971371064) (lf 15570108428) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10330573028832560988168) (lf 13423108168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 12482723868) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 7527172407557188288576) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 10737877040) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 127550328602672) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 9297843639466133225488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 7379508364282998194206) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 93464058789930) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 129204227498123) (lf 864774695634042904) (lf 129204227498123) (lf 129204227498123)) (node (lf 129756131049668) (lf 9298059825442386935848) (lf 129756131049668) (lf 129756131049668)) (node (lf 131407344877774) (lf 9127460872) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801155093) (lf 13087522846) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 7527136356769936703512) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 138552693194836) (lf 2023641) (lf 2023641)) (node (lf 14020088513050675347548) (lf 855761998687174670) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080612379) (lf 16913031292) (lf 2080612379) (lf 2080612379)) (node (lf 855786745484361882) (lf 1135006070465789980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 9298167929425630068808) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 1310800) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3391835) (lf 134152364916786) (lf 1122313)) (node (lf 10847144912192706764834) (lf 92368640737296) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259970569) (lf 8264979101420431556638) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 130856044576824) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87420906365063) (lf 918841536031588368) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926672416781) (lf 92369177608216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978770998051014) (lf 8264952087519248678956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 90170691190796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813074) (lf 878307491728326696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930791) (lf 774706000279355420) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 9298023803242437673012) (lf 6510288969) (lf 6510288969)) (node (lf 210014909087806) (lf 93468420816916) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 1279072873654468620) (lf 918841538581725238) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11732417495893935570974) (lf 900825483422728220) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101272225) (lf 1062965519663857672) (lf 15101272225) (lf 15101272225)) (node (lf 3162411) (lf 1044925280483147812) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 801731996895559718) (lf 1204359)) (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 92369580261406) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 116009618112550) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3178861) (lf 134153170223166) (lf 92919001325701)) (node (lf 31338833174537) (lf 6715425569931664982032) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 112161460944936) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 747685508200841224) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 954870333587488792) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284441139) (lf 102264782405656) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728707) (lf 113261912113206) (lf 1728707) (lf 1728707)) (node (lf 1135041812513980596) (lf 97860293378060) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546503) (lf 12214255651) (lf 10671546503) (lf 10671546503)) (node (lf 3825655861) (lf 1008898681950502940) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388744587329562) (lf 8265096208204882935862) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3293449) (lf 90170691289124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 107763548586026) (lf 4630618117)) (node (lf 303139) (lf 1135030259721961507) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 98966650126366) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 14161313828) (lf 15906676933) (lf 15906676933))) (node (node (lf 80396297311661228071944203) (lf 3506553) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 9298059812248247402512) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 9297978760649094119464) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 74770549178376) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 109964249595932) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 7084369463003828371480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 138551351017536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389615723) (lf 104458973855756) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520954929289) (lf 13826023502) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 13825064988) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 9298059838636526469184) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 129753110380592) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 13153894448) (lf 4765048839)) (node (lf 99517145063557) (lf 810727101253779472) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 9297969747952281223198) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1728560) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053936882281627786) (lf 954846689523630104) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 9298167911833444024360) (lf 1695823) (lf 1695823)) (node (lf 1941737) (lf 8560172030501967134728) (lf 1941737) (lf 1941737))) (node (node (lf 83417800140907063963435012) (lf 819741998096760862) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 9298023787849274884120) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728663) (lf 7527091336166825705524) (lf 1728663) (lf 1728663)) (node (lf 1711436585663037532) (lf 129751902421006) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2080595987) (lf 900827139937992756) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 918834384642424860) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 9298167936022699835476) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 16375873652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 15570108472) (lf 40133852274697)) (node (lf 127005875314855) (lf 94567664025616) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527523827993837576) (lf 7822284265248361283614) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638012073) (lf 14161576004) (lf 15638012073) (lf 15638012073))) (node (node (lf 113810124955783) (lf 107212584484888) (lf 113810124955783) (lf 113810124955783)) (node (lf 129753983303844) (lf 7379454317788934766616) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092016033906830) (lf 7822338316140471222316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679221) (lf 1310732) (lf 7852679221) (lf 7852679221))) (node (node (lf 1677910035) (lf 1008898681950502947) (lf 1677910035) (lf 1677910035)) (node (lf 11437233557518980268054) (lf 837756396002066460) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 5973286937) (lf 8265060178308352278580) (lf 5973286937) (lf 5973286937)) (node (lf 1843393) (lf 9932505108) (lf 1843393) (lf 1843393))) (node (node (lf 1288046537603203086) (lf 1008913531129298998) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 105015911309471) (lf 1008911876090232860) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 14966587404) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 11006312484) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335435) (lf 3162431) (lf 1044926379994841126) (lf 1335435)) (node (lf 106113677910161) (lf 1135017070347386952) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 7084306415907579953182) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 10738098232) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3342701) (lf 15570108496) (lf 110512261177481)) (node (lf 26940786647049) (lf 6863008529720864587792) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 138549740404776) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 87970057682952) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750796) (lf 92369915805724) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 113259898847256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 105565599039546) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041811574325428) (lf 458764) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1253401) (lf 12482723875) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 819749693805658140) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 8265006138411358617658) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 1062939682751217700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 134151828045866) (lf 11074084997)) (node (lf 1351843) (lf 5829855753602429288464) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 109961766567966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 122606686961702) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 127554691580040) (lf 9298167898639304491024) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827939109294114947140) (lf 7379562412976084877352) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1044909887320358920) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013756563) (lf 116561319460892) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 8264961083723387158552) (lf 31339638579237) (lf 31339638579237)) (node (lf 729111) (lf 138551887888456) (lf 729111) (lf 729111)) (node (lf 1007675) (lf 666610813934665742) (lf 1007675) (lf 1007675))) (node (node (lf 119307817394313) (lf 14228676692) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957909018) (lf 819754091852234780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 9298077853035035983936) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 104464342564920) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 16375513136) (lf 11208302727)) (node (lf 125905692565637) (lf 1008885487810871312) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 7600878300367170224158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 14161428530) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098436) (lf 878294295977984016) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055131685) (lf 86871619387416) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322785372643846045710) (lf 105564659515436) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8255332403) (lf 78069083783180) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517749035156) (lf 8265042148516679974936) (lf 99517749035156) (lf 99517749035156)) (node (lf 1630359) (lf 7822257255745224917044) (lf 1630359) (lf 1630359)) (node (lf 16980549853) (lf 87970862792724) (lf 16980549853) (lf 16980549853))) (node (node (lf 10671579275) (lf 1008905279020367907) (lf 10671579275) (lf 10671579275)) (node (lf 4362592315) (lf 1135007169977434140) (lf 4362592315) (lf 4362592315)) (node (lf 1826975) (lf 122604673695752) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 747687701318516772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 882809985133166648) (lf 79791760533807327459983364)) (node (lf 1035927981128999074) (lf 7600833256674315042832) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 8265042151815214858270) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 15571083368) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764490) (lf 10939990040) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 15839109284) (lf 9297915701458217795608) (lf 15839109284) (lf 15839109284)) (node (lf 53331750412361) (lf 102266661453876) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564565) (lf 11006148620) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080563219) (lf 11544059948) (lf 2080563219) (lf 2080563219)) (node (lf 135802505322675) (lf 954849988058529820) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368537) (lf 7084387493895012302902) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 801722102901522452) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850382935736334) (lf 1008913531397734458) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565935550622) (lf 954873077803057180) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925349) (lf 122608297689100) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 1098968476816965668) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 882795692287361060) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 918841539252813888) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441187619047669808) (lf 1135019264605519900) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 14966439950) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3228003) (lf 130849266335800) (lf 92918464454791)) (node (lf 26940786663461) (lf 105562780467216) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258756) (lf 9298167906335885885470) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846266603) (lf 87970057125896) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 878301993096364056) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 7379472332187444281368) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750395921) (lf 116560312827956) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576181) (lf 11408850956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84022336846697872777953286) (lf 900827139401121836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161174) (lf 819747494782369820) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 7600923349557583544374) (lf 1007709) (lf 1007709)) (node (lf 3326211) (lf 107762072190996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3350935) (lf 11408900138) (lf 1089541)) (node (lf 123708011454617) (lf 1135019269370642508) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042086981) (lf 94568603549726) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 10738098256) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3424627) (lf 130857722298476) (lf 7379454317793297612932)) (node (lf 31339370061833) (lf 8264979093723850162192) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634004080183119200394) (lf 7527082322370501181480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731948680) (lf 100066497314844) (lf 9731948680) (lf 9731948680)) (node (lf 102816485367955) (lf 6862999526919656341528) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704738771141) (lf 123157785346106) (lf 134704738771141) (lf 134704738771141)) (node (lf 7047159865) (lf 12751192076) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573011789929414664) (lf 12886237248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543157) (lf 1008900880973791260) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 8265096210403906191418) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 93469226172458) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882795696851320965) (lf 3457353) (lf 458800) (lf 882795696851320965)) (node (lf 29140078370853) (lf 7084234350616960499728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 6715425577628246376478) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 14966636582) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 3539325) (lf 24740957888523) (lf 24740957888523)) (node (lf 10994736873683535806474) (lf 810731499300290584) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960629957) (lf 9298023796645367906344) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648378493627318350) (lf 1062924286098341896) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 15944596496389) (lf 774706000279396382) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 8264979098121896673304) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777875) (lf 123159127523406) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 9529851918) (lf 16846250171) (lf 16846250171))) (node (node (lf 972865490711134344) (lf 16912449571) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001528610987) (lf 927840484519739420) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 9298113881832055013440) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 134151156957240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11945836594) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 7084261372214724771856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 7379535385880762466334) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 5570691128) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789794827) (lf 864780748316999696) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926403964941) (lf 7526983234382605828120) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 123156845821996) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 81367618715660) (lf 16846348531) (lf 16846348531))) (node (node (lf 117110136283269) (lf 810740302842593320) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 9298113859841822457880) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 7600923348458071916596) (lf 5973385289) (lf 5973385289)) (node (lf 25636585534) (lf 747678905762365460) (lf 25636585534) (lf 25636585534))) (node (node (lf 1279038238836817932) (lf 864791194952532022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341815) (lf 954865381221548060) (lf 4228341815) (lf 4228341815)) (node (lf 193520556802128) (lf 14966390792) (lf 193520556802128) (lf 193520556802128)) (node (lf 3227943) (lf 90163711967268) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 11140464678) (lf 1335429)) (node (lf 8191210140627843104918) (lf 1008911880586788928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 1008922871206674460) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 116008409301012) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3211625) (lf 127556100358206) (lf 84122371432581)) (node (lf 31339370061863) (lf 116557896908816) (lf 31339370061863) (lf 31339370061863)) (node (lf 1044953874296258696) (lf 102265856147496) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 74772159496200) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 878307490654584856) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381381648) (lf 9297933715856727310360) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 139104664330421) (lf 104457765781516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282175639) (lf 12080930868) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558581) (lf 918826688060915740) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 9298059833138968330294) (lf 1007691) (lf 1007691)) (node (lf 3178761) (lf 1098959680724140052) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 1062942977796014122) (lf 4630585349)) (node (lf 1008911880453079192) (lf 1135023662652096547) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747322053) (lf 7527046288075924013086) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 122606552743972) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 7600923328666862616592) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 6863008542915004121128) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 747672308692598792) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 105564055535644) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 7822230218754297856024) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 113262583201856) (lf 134704470204565) (lf 134704470204565)) (node (lf 206715166064696) (lf 15838576652) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10330573028832560971784) (lf 13423370312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 12885426204) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 7600959383852160712768) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 1310768) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 129749620293680) (lf 1543626759)) (node (lf 99517413531813) (lf 711647907975233552) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302181895) (lf 7600869293167915466782) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 14161362986) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167022219) (lf 900803493189877784) (lf 129205167022219) (lf 129205167022219)) (node (lf 129757137707210) (lf 7822338313941447966760) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040960233) (lf 127552476479496) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004465157) (lf 878300893987373086) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987297813) (lf 7600923333064909127704) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 138553498501216) (lf 1777815) (lf 1777815)) (node (lf 1711436586065756268) (lf 78070694739982) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1946378259) (lf 819754099167117364) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998078634) (lf 837769590141796380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980386013) (lf 9298167931624653324364) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 15570567272) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 12751192120) (lf 13745036271623)) (node (lf 10847144904496058220550) (lf 6862945479326081286160) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 9297996769550045495326) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 14161526846) (lf 15638241481) (lf 15638241481))) (node (node (lf 113809185431687) (lf 1008895936393117712) (lf 113809185431687) (lf 113809185431687)) (node (lf 59926403915789) (lf 6641584554839210524696) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 8264961094718503436332) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 93469226123276) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 900827139132686376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638441930775) (lf 10603446300) (lf 34638441930775) (lf 34638441930775)) (node (lf 794713) (lf 7822320306140008218676) (lf 794713) (lf 794713)) (node (lf 2072801) (lf 9002776801278559600660) (lf 2072801) (lf 2072801))) (node (node (lf 10478164980977407000588) (lf 954870335600754742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405495) (lf 918839882200645660) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764448) (lf 1071931485487521800) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195179) (lf 801730897383931940) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 11140530214) (lf 1335431)) (node (lf 88521357598865) (lf 918844288233209928) (lf 88521357598865) (lf 88521357598865)) (node (lf 581699) (lf 6641584558137745408030) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 122606956314666) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3195245) (lf 13153992772) (lf 110511187370117)) (node (lf 57728185999399) (lf 7084360451406527102992) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996939) (lf 113260972589096) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 87970057420808) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398537) (lf 1008913529116033048) (lf 44533509398537) (lf 44533509398537)) (node (lf 63225878454323) (lf 105563317338136) (lf 63225878454323) (lf 63225878454323)) (node (lf 1990867) (lf 116560447045686) (lf 1990867) (lf 1990867)) (node (lf 1135041812513849524) (lf 11945787404) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282224791) (lf 12215148598) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 1134999473395925020) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 9298167919530025418806) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 90170691354660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 11409162282) (lf 4630683653)) (node (lf 319523) (lf 1135030259721961539) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 100066161770526) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 14966620196) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (node (lf 92919873962120) (lf 8265060158517142978576) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162573) (lf 7084387486198430908456) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 9127198728) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 112163272884252) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 7379517368183718068248) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9002984002601856041108) (lf 113263120072776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615675) (lf 107757508788236) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954912905) (lf 14227767331) (lf 88520954912905) (lf 88520954912905)) (node (lf 94298575369917379513745432) (lf 14227767324) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510321749) (lf 7600977398250670227520) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 134151156957232) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79187223900077411688054791) (lf 3211601) (lf 655408) (lf 79187223900077411688054791)) (node (lf 125906229469349) (lf 819734300642738192) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 6863008537417445982238) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1826864) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 878285499884830736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 1008889885857382424) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028331806735) (lf 98967589650476) (lf 61028331806735) (lf 61028331806735)) (node (lf 15973843176) (lf 1044909887320621064) (lf 15973843176) (lf 15973843176))) (node (node (lf 83418980840614172431630340) (lf 900827138461597726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 7527172385566955733016) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 7822239241346715402292) (lf 2023647) (lf 2023647)) (node (lf 16980599029) (lf 134149948997646) (lf 16980599029) (lf 16980599029))) (node (node (lf 2080595979) (lf 918841538447507508) (lf 2080595979) (lf 2080595979)) (node (lf 9224227823600260169882) (lf 927841584031383580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471756) (lf 950340894362599432) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3473695) (lf 107762877595716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 15838576696) (lf 40134926016521)) (node (lf 127004935774343) (lf 6641602564839673528336) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 9298023791147809767454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 680016) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 711647915559436422) (lf 878294296514854936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 129753983303844) (lf 7527028270378879615000) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535523156041) (lf 8265069181109560524844) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566565) (lf 10738073612) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080579607) (lf 1008898681950724136) (lf 2080579607) (lf 2080579607)) (node (lf 11437260579666835849238) (lf 864777994168942620) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 729113) (lf 8265096207105371308084) (lf 729113) (lf 729113)) (node (lf 16913268928) (lf 1062930883168043028) (lf 16913268928) (lf 16913268928))) (node (node (lf 1288063580369010710) (lf 1135014320695902262) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105565935583414) (lf 1135012667535654940) (lf 105565935583414) (lf 105565935583414)) (node (lf 942187) (lf 679948) (lf 942187) (lf 942187)) (node (lf 3178801) (lf 855774093315080228) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3211583) (lf 127554489745446) (lf 1597579)) (node (lf 123705863954577) (lf 927853686511222860) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 7379454321087469649950) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 14161281080) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 3162479) (lf 15838576720) (lf 110512261243017)) (node (lf 57727649128485) (lf 7084369458605781860368) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 6715425583125804515368) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590572) (lf 1044923083607834632) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035389090457605734408) (lf 94568939094044) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92487031319405306755432466) (lf 116558433779736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 109963645616186) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 104457765847052) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 12483584058) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 837764092583575580) (lf 3825655849) (lf 3825655849)) (node (lf 1810587) (lf 9298023806540972556346) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 91270202916902) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 97860293378096) (lf 13221568645)) (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 112160789856286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 950357389050527782) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 127554691563656) (lf 711652306021744664) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344237589254090412032012) (lf 7527136365566029725736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 97865662087176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 123156241842204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 9297978751853001097240) (lf 31339638579221) (lf 31339638579221)) (node (lf 680007) (lf 116561923440716) (lf 680007) (lf 680007)) (node (lf 16980599027) (lf 87970460073998) (lf 16980599027) (lf 16980599027))) (node (node (lf 720660063086346376) (lf 15033172003) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11585104751532957843482) (lf 837768490630152220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820749) (lf 7822347334334842257472) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 107762877497400) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 104458973855792) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 1134986279256293392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 7822239229252087496734) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 1071972721737187378) (lf 7047274569) (lf 7047274569))) (node (node (lf 1171471) (lf 9663963152) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 6641539518842936737816) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551566) (lf 109962706092076) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13651140117478999998514) (lf 9529573388) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751396) (lf 9298059816646293913624) (lf 134152566751396) (lf 134152566751396)) (node (lf 2023575) (lf 8264979113515059462196) (lf 2023575) (lf 2023575)) (node (lf 16980484317) (lf 10738630676) (lf 16980484317) (lf 16980484317))) (node (node (lf 12550660251) (lf 1008905279020490804) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 864793387331960860) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 950357387037261832) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 747687701855387684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 104458973855800) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 8264916043329066860560) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906181) (lf 9298059819944828796958) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255299691) (lf 15839420524) (lf 8255299691) (lf 8255299691))) (node (node (lf 927828394321764486) (lf 10201096216) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605737) (lf 94568200896536) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523123217) (lf 105565196386356) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852564533) (lf 882795691481792524) (lf 7852564533) (lf 7852564533))) (node (node (lf 3691175955) (lf 13087637548) (lf 3691175955) (lf 3691175955)) (node (lf 105015642742935) (lf 1008893184392282140) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 8264979114614571089974) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 9932570644) (lf 3252619) (lf 3252619))) (node (node (lf 88521357615255) (lf 1135014320964337722) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015844192414) (lf 1008916274136809500) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990885) (lf 5570691084) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 104464611000356) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p41137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232c4649208a4c316f48ff525f82b600928ccc513233149768ff817724b722040fb87db906a1f6a92ccfbb1faa0d2c7cc52578b9a17ba405c8b1101549562de857123fe06a4929c87924a322c43de524f90ae48128e1d1c303ed493639991faa49715143dc88cb10c949264148831119621fc3e8887d03ee48f62c485e4a3f70f848fd9208a37f46fc46452298b7a48f28f0d2290fa11f663ec91e10815491e28985d10a6949162898534a48710bc29852418a2614c291fc87f10f90cce09c8332a47b15c4909d2130bc948ee0e981eaa47307ac91bc7c70f7546ee0e68177237607da91ad0cd035102ae22a8560815302a400480aaa467052c8ebc50d23ad48c619083cca45f1cdc3a8522d86420f42915c39306e548a64658874a44f17741f99225832e083a911c5e5244321d490fc8cb243b23243b3521b8b92480290cc87f0f9a07aa90bc1dd01d208328efc56b0a1a477a407c835101d485685a92138812484643e91e190fe20c242dd1e110b5483e43a920d91962322905c321070d48261f08766a40f054c8f3520587d61d9a901c3f5032e42fa900c3e323b547fe2b885e4a3fb1d9c8fdc8c9119647e64148408a3ef076439b8183062a0f941de881711821f4c0fb51f588a2123a8f9c8c1117d47c61ed81d903ed47be461885d0a4947b643b90b4a3d7218443f88c50ea13a1e06780751d0d47a642d88439182210a42ec8b110b9479e2e191e58a1a159429290f92169478e45f91e1918223328efc5250352477642d88c10f75476e39991bd23b322fc46088cd0ecd475e29291d590ba22c43e481eaa3a71d442f290e9a1d222fa8e8c18f0385473e2c98750a39b1bbc3a851cb90fe1f623e3c8c10f8d472639691c790fa21fc45a51c587be43048e1c40923831f448dfc8cb105146f63998750a37707ac3e891b991961f128dbc18b217d129625285b2a24f176489351b583ba083a8d9c5d1085e14ca8d8c3b30aee06b23f1c07f0fc622e43c751af8cb2195c2b05181847e19648c051ad8c1a184409e8336a3571844302805d04fd46a645a91a790fe1f02896c307225a1f7a8bec64f22f9469605e85b2a2771954348913b0505468e34582d2a337090c8cd51a18c721c528cfc0f7233b01842b0519b82720d6489951998b9614d28cbc0b905a9465620a84bb0859464e3f687dc907b21cc41e5191a2be1f728c7c453091d46363258616a317115401251898cf61a7a8c3c51f1a0d46162bd8560a3071a9c30b518180d20a02880c043220145fe0f181e1004945f603182828f3b22ec3ce47798ef2001a8bdc6910dad45e60838306a2ef07841e851758fc622e43fb83068ef71dec003430fa2a60c3a3d8c4150c4e147c216479f8f6222a43cf51738af614d28b8c4c7098a16ca8b7c7af0fff22e43ff516d835a1e2e3c587c2a2d716b426751698cf6190434f85f9112a22e44414445883611128b3c0690ac1459634f8309225a225a8b1c06304fd45863ce912d91761fe244ec23d22591e263c4889ca2bf22e43f1515d847a011431e82648fcf2254350477f8efe1f9a8adc5f90f12222a8acc7f70611455e34386890b65455618491538fc622e43fb51518c2e009413c8617004a1c848a7c1990715453600d82c9066d452e3fb830aa29308f431d86e504ce003419a51478dca1c528a2c7e50fdf22ec3f751438012002c13f860505a9450634582d4863704c418d48118ffe22e4408479b8fda1e6a89fc41b008a18f422047b58836011431e84428f0b055c3c287b48fdb22e43f6513d8fca200645d8800a277004c16a44d38a9e0e2a266c4d30b36133289cc49f099d44de2c1848e8f4321cc3d051358f3e20ee454883aa2671b9419b5131847a011431e82628fc3226445487e0a25f1a5405f82d6a25b18ec3728337001a099a443c77f110e17e2895c69105a944a63f688b91129449e2e585790bdd449646587d081ff15143ea88b110d103f607e801301fd448e37283570e3144861d8839b07662bc288fc39f076a2cd288ec04d0c8a09ba88dc0bf0b65446605d85b2a22f02e434582d8a22b1cbc889c40d115e22c441651119166443e4528846a21b17642bf85eea21700640048639088543762ec85130af2158286cc5d921b911fe2ed90d888f711fc23d8560a2131a4c16a46e78dce1c8a883c3d5220b1d1c3a28616a207431410a849183ba0092245c4910a96122a880c41b0a5e18e422250ff8d1e1a342d950fd8b06071287dc583038d43e643b90f79182216a87ac1dd018143ce2e1852303d243c642e88b10f9143be2de81e921db178c875c7c721d3230443b50e7892a12fa872c4a309e9438e2bf845121c319d424750df82ca071286ec49b09dd436e2ec90d988a213ca86bc7430ec1435624d84c8a1a73ab475a82971d79434634882d8a19f15dc0bb83b303f606b4866c7d111961ee2865c1d90e7a07e4864c76710af1f6443f88d29073074c1de41c98d2a16ca0dfc1c90a9e06fa1e7c8391176215a1e6c3cf0b620f32863c67d0d3d43160c881db0429430e1d38408a183073485b46a98d521ae430b50bf83be083a85ec31506e542ee04f848ca17315dc1d0872ca16f0f7c85950b58aca16dc2f250b3830607da858c5b90a0e12fa2f0c5710bc142be30885fd0082099a856c1390669092e11a824a9dff3bfc019802d1d193bfe77f80291d51) (q (ReplayFast.packedGroup 6 0x210c42551ef8ea2054c8f7537ba3d211c243ed1ff10fa21fc45a93768f8301e43e0537981d203b401252b38aee172495953778aee0ed49a653758b924c729b9c55d091d4d762b7935ca6e30e7c396536f8e6e474a9b6c3850ea1211e91c81a48f83144c2bb83b50cca4dac3978543116622d4452887f108e1f0423a81a508420504299536b8aee0ed403c8665035a46a439753698436070a9b3c5cd09914d962d78696a6c7086c90153618bb2086c8db535f8e66172437d935d917e1d429adc8ad0e514d660b292baa6af05dc0fb53558b86052c91d526f847a49ba9a9c14103494d460a09244a69f05040e151bfa37e101a9a6c6650e5d4d2e3a0873f0c2d4d262cf85b10ec121164588844a68f494c0d246a38d5a1a8a3dec7bd116220b42045345a64a10123e1c7c308e620d442447cf906a1f3a099ccdd026632249a28cda8d471a8c30b534587624ac639e92b0a6871cbc90f88aaa68315bc2de92238e7a0f74911533fa38e1cba99ec73d07ce1d9a99dc5bd0e7a4ce60e983e9266f488c29e90c8a4ff1cf41f3927ea66b033c77b533383b61242998c56f0e7a0fa4911532f873e1cba996c66500ee108c23c4a798afa29e2995c11d054e046a291c50d0a454ca606781eca5f74bec20751df8292170c38091dea64f170c0a591de82671dbc09953258f8e20aa991c3b108194c862248476a5a3171c96851d78b86475a98fc23d06bd4c760a991d6a637054c0f5530586be4c141b048c9868e07aa099c13319cd1f461f183b102ee15dc46487d08f07001c4398782a63316f40e6925c94f31c3c53c512b848244aa98bc177035114d628985d30a6904ce0998cdd250a21f443f883119124c561d8931387c61022988d0c119b14c3e03981aca61b05040f5530b86420d7a984c3eb21654c1e28681410a494c160208262a6070f648a05301813604b23dfd10f0f7d04ce3b7813290c321fc43047ad906a1eb297fc3af07462c02429c8cb10a545063a1922c835f09048a041a5835e14f40d252fd8b26161c0f552fb83524be6928882c90f714042de849525121e943d488cb114a214c43d84dd0a76178a97bc53d06ed4bd6286856902a61c042e18524a487144c9215289819e13ec08e51b38a2646ca93ec6650ae601dc22484ff08ed4846419840ea2e70f8420450d3a50a48448614ff7860a29d2298c4350a613a5628985d30e1e45ca677c1cb03d530ce2b5928894f3144c2e9927c86e3062c2ee8217041a071c0e180e906e1252680982ad21a50dc60ad92a4826733740998c2719120ec43a181df07a20f4c121831306e24b6c901832101722524119812105aa17f413090471d820a747fa4949842e29d46738947860a222e1d88809a50a21f443f8831081d0dc61b883e119b10dc664483b106e2222c6778b0d0aee05ec1b988091193232c41488ab0f72103439782ab0359222e1d8856f250a21f443f8831116a103439782ab05260a7c76190191fee0174140803d0bf6098a1b8c5dd236e085c67383b10ade4a1443a887d119621fc4048831116a1034397830505260dc453c413382660fd4613413387b232241d883b91d2a251c4a48c33185615bc942887510fa232c43f8809119220c445a876721861034396872f0e721cec30d8661052617e4099888b104e201274ac3d919120ec40ef8e9519ce48a457f4e9587b2322474a821725e93a560c58c890bba083474a92f5876229d46738305252f4a5c9424e9581da32241d8897d19ce09ec2b7928510fa21fc41888b5081a1cbc33282ab0526337c04d8e94a5e705ec1ba829903594bc635985d50ec14bbe0bb91c2a5db052c0f552eb8a2649f245fc72d070b0e1445f51f187b605dc20491c123e14ba62e4814924ea48dc0d452e787d24322963c577258d4b962bb85c90a1a052c37c852525c74a9c39652e18e664b62959c50d02964aca96fd2dd06c21c243888616a5bb059c0af8024a5b717740cb81df04294b6637d91d2a5af074c93a52d58aba156c1c352d38ba61d82968c0cf03d14b3e24d85b2a59b15bc85a870123914b2e2dd873324451f463e888c903ee4b262c98766a58f06a48d4872ca58b054c2e1870123ad0e1646088ac87070e0c2af8384a5871f3443f88c4a583170c0a5817723bd4afe39b92bd8df61d42864d0c903ed4aee0c792b98afa070a95bc59d0b3e0f4295ac50d25671be429252038bba480a958c3dd23f94abe0fb91c108194ab68df840aa557041c20552258b3e165c91252a9813643ea953d0f711594a96047808500494a8e380872ca543071c0e1803b24d5474e2b785bb23a5205e4608816a53f232c404529da41a22aa94dc44910cb232c4328544a5330c4c1b95297a422103294ac593240914d62be8534906720d4419529391a221564528854a5231acc267528f82961be48ef528d82821bbc1b0528b819e3a2603a8e88a513052c0d4526987d649a2943c6fb0e5942f61ca90bca50b15bc941c5bd0bc94a0639e83e7244504ce1b8837702660c7a93fc315107149f60b28534a4f70c841b052798a2e16ca93bc733240949d60a481eaa4e701d40d3527188463f5a937c63104c148760e6873307d246e60f591b9243949b68dc88c8a4cb1774932526b8bba0fcc9358059042549ae2ee83f3244e46d40ed8024a4d31ccc927d24f2165499e2b685090bc549961f890bea4c7) (ReplayFast.packedGroup 6 0x122c15f804328af18f422254558abe071aa29c54309b951461f281d92165513e32e8728a89b017415c544b8f76033ca12544982f60e8461954478b5a1d82a22c3e926ad510e9be874ca883462415f53a9a7521482a1fc84508e54ffe2ba86ef0a72108423c93ff08e550f62d684d0a87709d4390865aa87300fc051543781be0852a1ac7830ff950ce260884f0f954f0e0ec93c2a8630164051542f814650b600a81688faf21543eb40ab80c202aaa15d34b0b654c1e3779306a8530eb43965427807e1332a12c5c70f8e212c0f48591097d508e24e8616a8434bd438092e2a83f1274264541d8e3e0c94376541ba24a483494ad2952611506630b941789421b242765415919a47cc9d654118aee5042a09c1df06424b6c1e883cd0e8e465aa08c3ad26bd223e438888ea81f1ccc3b2540d879616ca902d205253a42e23c3c50d091e122c22384210f0e43dc12651a9a7ea46a49fd540b83be0852a04c03b0145501e00d8168a80b181c38951e9a3d209329e6c1932799500e05c912aa8034fd48d490b8a7d70fac9f59204a7ff150c39281aca7fb1cf43b353518dde4d4287fd0ff09d2129a9fdc3a10e5d4fe622884eea7ef127c26553f582f60e840d653f3889213729f8c867111d4fbe01f843ea7db12742d9511d833244729f5c8d3239607ea9f4c177039a07d29f3d0f904994f962de85e5039a21d489281f4a7c743dc43b85e4a7c3213c42f53df8b6e1c049de53dd8a4643dc9edc8770bc54dee2df842326f6148a421c471108612f29ecc19100494f5e3998766a7ab08340ef83f6a7a74bf43a853d187b21daa9e7c8c30ea14f36191813ea79718e4220471d893613b238bc71d0bfe1c5a9e4c56b278f1be42e093c5a5c614829e1c73d07ca43229e0d12d04954efe24a84dca77b178c87c8520a777064409f53b987b208529dbc539276b44fc1b253b38f0621a29d8c46710c94ebe43785770e5d4eb62e4922ea75715dc0a592b3275347740d353a78242024445d514f84e6453a9d2d2d509111ebe06f81268ef31de43d75387808a18f4133535da24a21d42f4532d88ce1cba98ec7c711494bce32e82bea4d70c841c152338086110290ec4930d32133a8f2c49f0049468e2288486a32b050492345e1873a17828c4c03b007e14ca8b9c199229b017c2b051438dde050429b513b808214da88fc6990e9944760c98024a2070e7497950f38afa4e1a86fc5bb26b9432e2e1931c9fef065c93548cb8b924872460c5c3246522ee2ee91029173143487948b18ace4cb2457c5b723c922a61cd9172914f15bc94048a58b9249d2451c3e92195228617f8ff6913f17248de48978c324622449c241234522263119194910b090489d48838762447a43fc01d22990c6e11d831a90e70a6488e48358482450a292c57d21bd09ae11b826a863b08ec18e431f84760c7a137c23704dd09b611b826c858f08e416342c384720b0a162c239058910ae20a842a885b105421645218a1a1492126c50d0a4108d611a824c849308d4124481b906a206a3dbc87f0f6d1eae43f87aa8f9b21fc3e6477d91521df23c9c8a90f25219e45d88668ef722ec3bd47df91761f7a438c8bb112d213e452884e8f5322943d446df91621b7a2a2c8b10a8921be45888ae8f1b23043c6484b9182212a403c8c1100d1e664658798816b232c05a40579196015a40ac8cb1029209e41388a290db209c449483f904e20fa3cac8730f29208e45088228f6722843d945f9917217e23bcc8b90ef121ae45c889e903b22e440e46df914e1b7a2fcc8830bf121a644485f890cf22142fc459590e216523dbc86f0b291e6643585948f1b21b42ca454590d215123c3c8670a89061e3db8186816b1e6405a40578f1a015a003c787000d1e063c080068efb1df400352e78e7a07649734271846e09c29d1c01b066d490e2bd85d124854e860c5820e8a63174c29851b58bba46d2199c243066546de2ee91b68f6300dc3d8517d847e45f28cbc241232d458e11f9162a22f090488b51238c76448a899c243226522761ab889ca2930d5c8a4510984824422872c5db21c9434612090d084cf08f41334265847a099221ec41b0879110e20d84428ddb145c376413f8a3204fa130c23d04c1098e11e826284bf08f412f4281847e0a02141c23f05050b4612082d08bdf17642f7427f847e09fa13ec23f04f909ee11f827a8a73144c29c45338a2614ca29bc5130a6d129e20f84a6887f106c21f444188361102277c5db09dd117620e845c85b3090416c42d384820b4a16bc24105ad0b5612082d489e3176c27844ed8bb613b2279c5db09e513d62ed84f4866f090c19b433984860ce219ac243066942b612190ac84271774109420d8bba083285fc5dd217d083e2ee820e84231774108539f8afe495a96dc3f525b544be120912ea18b1774862532d8a0a4cb210ac5dd04294e762298560a737164426e45e182f615c40d692530bc14e662b8916d21694e5e24d84cea2db45b44405395a42e00929c9d29d0e594e462dd873326b94e3e0bd83768a63144c3858530a71b192c33b538b8bb611442b05389869a0d3c7fa53878386071c0ae92a4a42f177490b538587ea065c1c351ef8e0647ba9c1c65d090d495e2ec9256a703172491d53758e064dd29bfc1cd24d12146462887f10a147be28685c923dd4df643088c49087))) (q (ReplayFast.packedGroup 6 0xd7a9dec5652779578e3d68880abc3086410755df819e047aaeec63b04c12a96aee80d3019a2a92aeeca5901a22f8a7f2c2ef1fc93c5616f8f14abb743ac0f655d98d220b4aaebc0952bab022401255d385323f72ae8d4df25ad573e00d816eab9b57341d083951621573658983ad19f54b162b492c4a8d718dc13041f18caa51aa0f3c1e70b1207c2ae5c64b0e4557262b785e4ab8f16e42f155c581ea03cc01255c38ae2142403a85e924a64fd29f8d3f10ccd57060208538ab7f01040228532ab7b4cfc2f155b58c06003c30a81690e2a4912a90c6ef238d535621795588ef3060c2b783eb2a421636a6a85e482b300ac9ab81fb0b1a07340eb81d5009615140ac84170ef1546e43792512b6946ce2bd924323661bbc0a0951aab7708dc11d8374ab7316ec2f155b78aee06a2adac57721724d440d455b38af2172cad286e5215a569aad8c6e52b5f18cc38a55ad8af2172cad1d2412b464912ad5c5d10a7156a60ef822cab4f1c5431c8532ab4b491492081392b47010c0b455a18b3a167c1e9485787d6215c984559f8e661cb494e8764aac74d2ca47524ba35e0a0a6f4c17b0aee112403a95631bd2492aaced0c52b36085445d85af08b213baacdc55d032a13bcaccc4a30049565e27984f10aba16bc10a55958e46192c24755938af646caac8c65d0e5d4de6ac193790923560c1098211032a1242ac7c091010e00926b8d5591ae1563604e812aa7b7108c2db90e710964f6aac5c73d244156261f881df07a1471e85c91c724c153e60bb94f8ab0f116407784eeab0b183438c5559813a5562ac1c1db0322083aac0c703115d55fe2db93e2a777076c9dd557d87e20842abdc1772a19001e06580069123199c03f8795112155e60bd950caaef076c2d9557582f6495226fc49509bd508637792c6a17b15a4a10480da17a2034a2855738afe4382ab8c463049955be0f08334a7b306549ec556da4fe205c466933caad715fc24755698df24b8aab3c1cd26ad559639b8752aac715dc03a93f4aac301b424452e3a5c6093285ec183217920368e5880caabf1bec9b750bd87ca42f28f5c5c10df247ac290555d8d3a1d4aaadc2f3222e0bf2aacc6750915555e37d86f91aed555635a82fcaaa7554caab9555204d555e16e82e91e0d55561718f0caaa73fa47f282df1df955463038718aa9f0104aa6c63b04cd552eaa58c3707d23432aa5c3e707d630e2aa0c56f2a81552635a82f4a46b05dc91a9356aa8f161c2f255458ed6550e90785e2aa8315a42bb8b64aa7f19343258560aa7b16dc2905221a442178aa9dc5dd07fd54e62db93c4aa6f05ec0d455358e0216fc9e255338846148aa98d37d237954be1f58d16aa5b1ccc37d9204aa571bec9c9c73327261d9aa94c72d238e178aa93c86f0e5d54961e891090799548e00582d4a7c3108c9f055218b12547e2c390c8aa3b0b2c30b480f901e23529e3c569278d546e0bd92c6aa3342e494e933caa2f1fbc3fc551583a617240f650ef8ade43baa89c5bd0ade5252a3bc5bd28ed49261ef818324921022a88c5bd250a43aca3b550f813e063c87d4b0f961e3392a69d4d3090d54360a49254a25319f431086a122520b1aa85c3eb263153660a494d8a3b31ccc1f491d9275954261f78321256d541e3e381ec961f33743ba8b0eaa0b48e40d3550387d6336287cd0f925e954061da94ff80e606928f6c7c723d905c62ea86b3099105b60b8800d02d953f603682bea9f7141c06790eea9f3052c92a54f78df21cb2a74c64f05052c3e66e87711732170ca748b0d161e42d4399887723e653d637c8750a9d333a495990f710ee53a2a79d3ad23e61f4aa78c00b014553be8f98750a9db05241d69254800f033c061842b107e001aa75c0b9004953a685a8ce6a9cf456c0378006a9cb0fcca0954e182965382a71d0b510ee43dc959486790ce207c1f654e187424f22a6fd0eb24c153761d692cca9b709a415e54d9872606a2987c3b5261d535e377886f21715356a0d8874a9a700fc22254d1883e16caa67c63b0e2553362db85e290af215c3b554cb8c9218b430b54c98d2a0b52a63c3d3298b1a54a61c0bf05a9482e2a7854d07de482aa60c80d1016472ca5fc8cf252952f60ef91408ce719b43398616a97718cca5cc6850c2d52de8e390b890d321a441e842aa96b44d421554b381ca046aa58c87924a221d494f817b035206b40a0806d06c20af4a57c31304d20dd2a22c1d92889178603985e0a95b18d42205309839a4c22a55c1cd03ed52a622e8560a787060c9e154a781ca4fca9f0c5bf21ce4f8412654a5849a528e9538728a9431cdc3cc549f908a151423b8173290952763e2912510a6514ea2981f4a937181c38a5499813e19d42c090e109164404a2d481b877a206c4635497a8ee525687585e4a92722d4a48d23f0bc9523e3718714a91b03947a1548b872a1cb2a44c86f0e59521e2ad848ea90b01b40e35483831e071aa40c45109d951fe90b90f2a8fb21dc9e9c7c723e64f4aa3dc58f098151e64378728a8ef07340f55475892a1e62a39c55f038551c62d784cea7bb16dc2b2850308464f72a37c0ef00494f8e9f18520a8db110c31a84cea8d7018c14154698cca4cbaa33d43d0ec11f9e2fc87e6a8cb1994394546388da3b32a30c099037d517e04c81c6a8bb0cbc376545b8a9615740e254598cea) (q (ReplayFast.packedGroup 6 0x5a8e1fe83d0ad4337ecb4dd69b1c6d5a7e14f82e9191159a6b348e70ad3b004c16a569b85d2395ab4cc7930fe15a5e3168676ac7f1b0436b4e2f8bb217747178230a7b715cc9ed4e638c6258fa159ce251c66037c20082b31cc618dcb3d80ad0bb21774b4b803d1c5e098ab4bc1272cf558e62ec85590bba1524b1c4e639c4a398c06f8dfb080259ec05685d90bba38dc72b82e905363224b3cc22f07f3026409342b39bf61004159967b015a59e41fc8631024e58fe15a961e87f3155c2ac85dd2cde0d5c1c483f92c7e1b5ab3cd67b015a59e41bc96970dae1774b1f83faad2f18c415881272c3f00f413142b388021774b4b84012cf6049c2ee83fb2c3e1004056963f0dae38b4b3982b3191158fe2d185a507aa58fcb395697acba5a5619083fcac3f38dc1778e809c67595c7384e2f813208ba6f1c2df2c3d37765c08c130ef22f726eccde31bb238bc1508ddc9bb30a9c14d8dd89bc7394c719829d1bc55a4e5278a570ef22972b48c1212cf55a3e35a8760acff31d42118c70acd31774b3f96692cfe177462c83e91af95a2e33e82c6ac9f155c2ac838b07125a0cb1a56478caa09f2b0dc15b279939a6031827a9bd739a4b0d8dea9cd30aac1538e68ac6730ec69780e5150d380e33d86a09bcf0f8c1f58d0e815b02b46f38e571c06398ab0dc2a90556378aa8bcb6f22f34cc45d64e478b4a168c9164e439c6e395c1438e469c7b00ec0524e3b8c9e59c2716ce3b1c5a390c7298289054238f2716ce3b050a38bc719828f054e38b47008dd89c870a14143829b053a390c7008de29c7b0a1471d8e3d1c02377273ec05d04fd38a602e827a9c070a3c7234de7850a395c73182a70552379c73e8e0180ba3076327827e815b307470191791c0229b405684110251385e60a8c9b17064c6457640ad9c06307420891791c0229b40569659025902b670d82db015a02e417c8e170da2586c7144e018bb61774081963301fa38028bcce03183a37ec16d833b049e0bcca8b91791c0310447005179ac8e589c3ef87f9080245e4b275517ac4a02e4b2c82b69c07545c1278e37183a545c16d8dfb0802093c17984132c560cecb1387df0ff2380c8bc8e56ac5702e4b1555178b4a168ca8b83d106425a2c738568d8ef22daab45c5dd2d1330541f58c8cad0f165c2a4835506ae4912b15c5db0bba589415b81212c555a162ec85dd020608b2701c3091c0546468c89652acaf595c72b56838bba0f0c1fd56458ada36c2896d12d2c4d307660e9644ad0316ec998567f8bba59f61f183e107ba315ab3dc5d90bba08c2b3cc5dd07f959de07e8e00ac8b1764aaa8776983b30742d285a32c8a58d41e956758ada1632b39c5a50b46155c2ac85dd2cdb0f441c483fcac8b168c2cb966d05e25912b38c27f0032185ab37c5a30b2e59163b09644acdb3074127823d0b4a168c1ab835b07aa0b242d28559027e17642ee85491c4a08bc11881c512ca4a92b35c733266d592e13c8388983b093c60e965d1ce130762ee964b0bba0f741f48c1cacd30fac1f38c64accf34741f48c3aa673172439b9338accb0134b21566380ba598632a827eacbf0db4136565d8bba0feab2dc0b9020159662ed85dd00b20402b2bc4031cc5595634082c6aca70144b2156358bba58d41fe565180ba0092b27c4111c35593664783e91829592e65b83e318355926028826eac8f104470956458bb21ddaa8bd517191d590e323826eac6b58d41fd564180a21914137563f8bb658c63489630ac7b02e4868563b839a16f40f45639838a08bab1ac5a50b4658d2b1bc56f0bd153362b294ccac6b0c841ea56338bb6177460a80e5192d58c632a86ccac5f1d843bb562d8cce21b43f5562b80b203e2a8bc5d90bba58aa183d517060d58ae60a8c9b26762e0ab14c65522c5589e0198248ac4b176c2ee80b900c6040271dce3b1cd2394c14f8e32a1174314208820c9cb70d248024e3b9c76396c1518e2e9c770a6c1548e3a9ffb3ff4845829f20a144d61af852f06b9035e01a842b226a035a125c02d0495588e034806309dd58863b886beac3f02c4b0d561da27e110401f82beac371a041859517aa2e0b1ab0cc0512c314586185916101b1586632296178616454c1375615907e1e5ab09c0b1058d58460a483a924a94d762c0822524ad41a6072850126ba07e27f9c44909fa1372510ca23144200927c1c581044e070a7bec6e506693d967b28f831ff20d0c8344f659eca3df41a48ff29ecb0cf419f8f64ac1f1b2c22b84ecac1b174424d86af0872132287ac0f321e950ae2ea942aac17120c317803f088552ce27d94b2ac13148487892d0ac0f15b427e85e2ac0b04dc05b8024ab7315b4adc56038ada17a28b4c61922d1496e29d854324b6178ab00cd15267a348aaffc19707e6087410955fd8afa023c0b181c0a42716f490955fb9e1a3fa4177905aabf30bf416955f7807e18bc2418440abeb0eac1ca83ad15e13aaeafa8ffb1fc60a5475555f5abea0a241508eb0abeb3b14145901caba7174c2ea8444a7b7140c9ed4ead9d5a3a8e14f829305563a8a756d5d3054a0a3475655d3aba63a92af9d0011e5a0ba482c55f18076029aaf7c36502720ce27f2d5ef1fca3c1c1728efc9fcb0b9c7f255ef9e5e400c171903aabdb002c00d816aabd7002400a816aabd316ccaf3c201016e03daaf2c2570e1a) (ReplayFast.packedGroup 6 0x5c8e874922e8c2b1c7c30a9722ae6b5c7c45e57338e6e5572b98c25905f9134e2a684d2ae5f37d4127944da89a028ab96c3e927f95cae34e80d109815ca62b785e510f221bca1457278e664882b92c05d014912b68f990f70b8a15a437c824d095a24ea9f3c50308464f9c2f1572388a24e2c671911cae4318ec38a571fa41a4f5ab69c3ad2da54ede9db9244895b12b43a653b78af64edab8ec05d05055c6ea478715065e0f42ac2c5fd2b095c6611e835cae2f15dc0d6872f00da197415e571587d2562ab89d31724a647fab88d18903815c3e0bb92e6ae1b10248e1882b0b2647cc95e570b8012002c07b57098afe47d2b83c3e32dfe14f488a51f987c647e4b7ed125241a5bf2b82c303081d5c0e1f191c30b2647f2a3dc58728f547e61d991f8ae031c8422b90dcadff0f8c20692af1052164c90f56fd87c65bee3b3859326ad5be61ee91bf2d854b26892920d259207e2b7bc57707661cbab7ac3850e99371e6e386fb0df235a26e3cd6d0e02371ab79c24f056d5bc620e85150ac12feeb7884f917f55bc627b850318155bbe19396eaaddb17f43028676add7062409f54738a9a51cab74c243047e0e22b73d05520ba147c7ba56e587c60f7462456e3891e12243178444a54715a495151e9919a205c1de493b8a1a16fc3c64927927624f401240839252249c0124081a3d211c2000c0810002020ab70c5c52dbf1bec8ed44dfa526137aa50c1d929415b760c7945ea5c715cc2df84230e024b8ab6dc09f037d5b661ee85bf2daf1be48ed56d58df65ae2b69c577029a54d2b68c54b0bdd5b3e90688650b161d9ab66c5ef0a96153c27796cb8b5e0832a99c5bf2a6559c611f96709c7708fc71d561985265862b64c5bd0b1954e62b79538a653171c99454d982f65362987c577261d50062bb9400a35315dc8d450ff8b3643fa9f5c18327d54f7e2b793dea6f7159c9bd561385be584a9dec5b72779422e0c8908a9cb70d3472d53fb8aee4fea9fac57727e91b7e28886de974718e45d156c78e664822af0c18b2bc143d625190f4ad8b02e416854bd87ea52f2444c03511115af60c596bc974b15e45d2554f86b6553a298c57b0a615b0e39e83dd0ecd5b0618983c105820be2947c5c9251d3e0e0c78f82a38b0e6c8e256bf8ad24dd2b56c1532d594cde39983e3266d3c8e1de8817119a3c8aaccc4f309e21164acc4cf38642095c12a8cf2ad7b086493251858a264612b5dc5b321ff02ec87f50e18aba153c87056b9917e46f2b5bc18f013e1492b5ac05f08fa1172719ce3306c94dd69ba859323dd5ace0ef85dd0e8617542d956b183be0832b57c2170316071c90b92a4ad5b16dc2b29496ad5712547f95685a0ee3c7425d907093c75a144ed86f913c55a1638086fb146559de13f8388a3d715948f55673919a47cc3a6565d87b2104aa81c5790b9649029b3c41b083e4d9aa21c41b0c2618042be85332482059438a52958e9216ca896c5b7244142ee7568eaa9e470fa43b343c5878a16ca782d5f905e939662c1841b083a38e633a90ba943f1d0c2d94a19943e13e42818a18943f287c27e8a1682e3106c20f81709c37106c20e809b1c27160c2444e099e163c8c1708f049bfb16dcaed94cc9beb093c15f4cf7876656da679c38304e609d48bf910507a133c6127835e99c703ac25184ee974f1704a218520974b172c2994ba38a5e110a5d0c00902d123062b588c08eab192434686168e9f1d3c2c38754973b59cc6714a7da4c2483c99e4a7b815a1774b508c2719e629f408180ad2d422e740e68ba314f62e842de85e710ea4494a818e591bfa041c0fc4ba199e629f408180ad2d42176c2ec85dd174233da5d1ce0719e602b471696a11912104c678809f0cea0afa5d0d50301fa03947044b9d9c0e33cc2098cf1015a38b4b508c890bb215645d38ba31742027c2928ba50b6e1de49988df517392e8e53e85db2d4202b46798ba301ca17645d385012c0621d4892920d252a2e744518df59c8e2e7a679ca7d1c0e104408185db0bba37d470d81072ced33c6b428a7dad4238b453e950305660cec72c8e39225a37f253ed65d2d4238b4159833b1bea384c8968e1a94f7176c2ec8a7b14fa33dc27f8cf294fb14042848cf094f7176c2ec8a7f14fa13f453d567381ca29d2b37c5870b264972b34c577259559762088e06ac730d943198e3386ba1b943894e2f9cae38cc7284e07815a0acc66e96a11c0e3894b2e8e2f2c7159761aa966f0b4a168c2ab855907aa5974b34566f86b602b4b3988932cdd59ce2ab85a306aa0d6c3768e0704ae08f42d285dd07a259bc34596ab003e185cb39827507f95aae05681aeacd30e1cb3456a99b8a31d43bc8d889c0f02b47038263008200f4b1c8e24ad23330c37c8cc6acaf00240058100ac9f27244e68616aa0702b42ee8c272a060fa47238cdaac6b0d541e84dd985a20b4c0058dd8ac57090c12083d4ac2f1a5c30b405180a2585a439c23710e5589e8a08776ac4b01740504e3784820b5c30780249c670b7471b4e078c6e18ecb374dd98bfa098a159c2b31c0e38946ec84011c6616942d185dd2d425a44b1296389bb337647124e71a326589a6ecd6570566100470396912c7239c42d285a30bba3764b12c3552cba0f54b12964f07f93766b4880ad1bb23224b159634858b1a0416256a78c9e09f2b52c6db063d)))) (q (q (ReplayFast.packedGroup 6 0x603e1d98b10ae1b16042f756d58e2e3f52b69c4392a0550fea1f8878aa531c5c2d6859d291e10e431984c8a93f17240f5549d8b761792a44c56f2a514f260738d42a5c705349e451a18df60e9c204882d10de436cb8685892385436e29e872c9b9752248e14a2f8a66468492240e79b9628bc2e280e725c6436aa3dc69d01a251ecc0452e38b8a073499b8d0881cf449c07350db979615bc2f296d310e93f1e96181ec9b9728bc2e286fb240135e60728495293a07b2608cb83060a294a517cd0b145e2eec518c3e321a528be07391271a9d1bfe992840e89570e9c7dd414f82820702073d82b21b6039c0a786ff039a28bc6bb8d6f0ae627642e2815907c61cccbfa9201307a2cbc86488cd119e1c942c085410a8647cc3c6949f09561d4a517c717029e0e9c37d8fc68dff17145fe8bc90ae6355a0a7d0db01ce372c5188a2f1af230442b980c98b8e07341d383e3301e5c0c86191fd0dea1bfc0be8181105220ac416873b241a1f1c437876b03d607b43978641029e032286dd0db0df2486c38b90db0df2039c9718bc30846607c42c96d3a41a5fd2971c6f9074e3f1a86dc0e725c6436a064c0c927654b8e68592398ad21c04c1a50db98022f341d392e281cf039c86d8d069ec305dc0a481cd0b8e32a691c8cf681cf039c0b68ca90df21c5c7b098391ebb2ea40a58b109aaf0e9cb6a4ca999522f34599814b07663d72654c5692da61c04c1a8ad881cf039cc1b90db179247146ab950f195260f61f1983b8e6647f286dc0e70e2e374e37d8fd481cf60dc6ea8d791822171c0e683a7145e28c41f1980f2e0610248fe86f50dfe05f40c0882910561cec90690db25921f1c3b58dd303d61b14073814f276560dec1b983b0df2486c5d4583bb06e60e61d385bf0ad25b52c1bd82f1a160e9cc075835839a432ac19c39b074e0ecc592583187be0c7ac17c7011a1560b61d8830508194efe27c93beb0571004c14c5df0eed49262b7839b2491609e3cc84951b5d32a61d883a7195160966b183ab1979608e211981eb0070f8cc015821952e0e5454f44dd892a1372c0fc5690b7e0932c0ec8b710661022bccc18d2f31600eb7f853d2ff5555ec0195571af54e76390939cb0370ec41cd8cb2b0330c1464d5817a3120712c0ac6350879604e0c781c4b02301b40df532d8a8a21bc996580f87c65c0c20494898a7a5224416580d831e602e04f90fcb0131714aae58078b8a48bac02c6652949600e19d95570e023752c00c70d0e0e185a238c5730b7e108c126872508e15ffe24a80e509b952962b494a4affb0e9c95850dba41a4b2486d876aaff7444c39657f98d2a129a873c4fb21cd5fde88285b2afeb0f8c9eb57f3864233c2bf8c6f92ce5214642884c289bb13ec26e47b38f66130aa53c505092a529abf7c6fb0df2341a8ccc57923315fb62bf84510911462e20e918aafd7119c2a257e9875a0e846a957e788422e92bf2c1a702822e92a69c4510afe534cb8457e38b261d92bf0c82d08195ede1d9857707c65eda86dc0df0d82436a3d9c42103af1bbca8141d58cea1b5a0aac05303aa075c3c087b302a95f7e1cd872cae671714b99431f876621bc928880b27f642e467b91b106e60ddc36d8131063d5f76439804d0fc544f61279554863f0c7c89e8872afb71f94400831ead2b0f54b4a83d2afb30f7c0bb97d508115f5e1ef8d1882b30ecc0bb857707c61ccc3b396fb119e234c45587b923961cb48d881a90df2056235cc70b0d721d82356c70b0d5a1d82beac577105220b494f886f24a20dcc85c834703515f4e69983db1a4d5f4603c81aca93717eca4d57cf9fea419c1a18f7e9037206c91757cd8c02184c38a57cb8c12184c39196f0a52b184c307841f252945f615b917d057d5f26304827eaf8f0e546cb53c58ad24f12be2c18f07155f0e02c80f6af830e2c1c1871f066d5efe1cf8cb8af7b48343b55457808a515abddc04104c95ee6a6083eb06e55ede39688ab2df7449490696faaf6b0504ba457b3813a0af2bd8c0412ead5ebe1278364abdf57bc1af57ad8bfa17fc3a4578d85925e32bd5c139066d5ea63908388af4f357c9e18d58af4b1b8438a85fb0e455e8e13d827d00ce46babd0c57923324f2c5d2579f84fe019c1c3579da23a1582bcdc0bf05b15e6622a9184af2f1a2c16b5795810e5e4e13982b6af2308f412082f2af1f0fac68c578d84860cb48a8578b87d20fac6bf5789a23a0e1abc3c70f276d5e1612782fcaf0704e41e857818ad24ad2580c3b516015dfe31b8264aefb15342a78386aef70e84963573f8a9e15341c496e92e7d5de63718748aeef05dc96357758bfa183438a577381ca1372bb8c177075a4b1abb7c059014159ce3999672aedb17f43068712ae3b0ae4b8e82beaed70df41bd8560ace759cc9eb57698a9216cabb3c6e52e415d962b485731b915d3eba79276aec7115424757618df65ca2bafc06d02555d76164973eaeb713e4ae35459813a5162bacc3952a555d5e31b8266a8df03aca37575585920f4aba9c69905f15d4631d8264ae9f12b4466574d87d2349a63ed36b18f95d2e3198712a97f1f54a5f5749874221bc40590b906e65d1e377974586260d82ba1c7d524a24c3aba0c5db08a24612b9fc27300495cf694e93d6ae770ffc20951c98df64722b9cc3ab0e595136a2682beae6f15bc2dc870127cd) (q (ReplayFast.packedGroup 6 0x48e46ac5327a21e1f4499383e3250a21d489281cd01362d6c0fc52b58ade4ad2993c09b0b06520c990c77917554c362c18163008d443e8878d3aa5a74c34922510f8fa2443c04c8fbb0762324a95ac82910624aae906923f2a8d47be1d392cca21f1f440df81412a222ec285bc82b0f8e4bf23e8c7870fa2173c88691f916312c1e37791988fa31f4459087d10aee0ecc58383e3177234240e6814924692d5e6a087c730952c1e3c387d116ae0f8c1d9857707722ee40e690b7160e48d468c814124f542de0bb86ef0e1e4c9c6a54b578fa22c843e897d3076605dc8f88b5723853726382945c96bb0a44b324b57839a2fa23e8cbc50fa20f8c58890d315891f465e287d10f0e2d5c43a888110660f8c964931307622d72665c4031f5d2d7606f958d15d92d5e2b79285216a179456a85b90e1e490c5684b2b848609041e64b07a16e1f541d997d92db52bd638792d28fa31f4469d8b19216a21e49288177076630cc5d847d18fa22bd48878bc514622caa3e8c7d115eb47e45ae47d19a721e1c2e9870f15ea1f44887928510ea21dc43c91250f8e49448608ccb07662cdc5838b570d66435c99d8b42960f073499d8b43064233c4c228b069997073458c817725552d6e06f812a95eb15bc2bb8b5c8fa31f445ad8bc51b911f4657a91ef16ba1f446654af587620ecc57a51ef8f0e174c38791ef0d66435c88798311a3d47be3c3910f3056174cbc3510f978a2b3a3c3c78730c5389e9ae8d329983018c0124787b0ba1e1c9ae877691671adc17e485fab0e45fa3c3c0371a5a1ddcc2e85c530de00dc42f8d310df215a43c388b308460934a5288590cca483466081cd30aa5d3c6584cc1a4ee2f423c3c5690df216042e2809b0f0e073466088ad0e6612b2660c09b0e521974954855d2ad51e1e2b486f917a2060c93b8787119e1974a3c48b397da360c0e6974e90bf1ddcc2e85810bde166c2e2986f006e063cb6e8e2710be4aa4459857330e63304211873323de52943328ca29983330c6b4896d87564d7a459d82517da36c42b4985e90bf5b740c785c503e6520c8e8806d011e021404d814102b6609c2b988b3256a108c42f910f26423304c3894a50cca25b44b58024a643112427b84729983601466048b38ae628345058cc3004a1994c3887291b7e22cc27b910f264161ce5f98b8b08466012c13c5c503e62fb46d88a03140207342868569256a0094399885930e2609a713c77730ba1604b6e818f0bde166c2e2986f006e07cc37c8dc717e628345058cc3290647440e6873300da023c042809b02b636c401285730cca61c46df849509ee4c844208e270f3161c6671960f0ab609fc1c4838b06420feaba7c7332e9d61be8938776b0db18d43199240b0d70504a3b58699ac6328c45c8d52b0bf4d7c6b1585db0ba617a3dfc7bf2641617601b985d1a69619e91b9316b0cb1724c32585db0ba05dc01b9867224e34c49d5806d0259619e01b98291a65619634e984525861d4ac31c0371a6961868cb8128b0bf00dc58b585d806e2ebac2dd4df2a2961661ca83ab19656136c2688b4b0af51e44675855813204b2c1bc3ab306d61469eb885b13b1613691f8158ae271b04a0750258d32382417382ed204953de21d84caa9df1be49b7519d80ca4672a34d277264b53bc466525d8e1250727dec5bb24b92aee2dd9712956b15a4a7b48b98ae651a2073c40b264a07b201bc0e7006e613420080e707c607cc1fe8fbc81cf614401b80e715764d64c24950f02aa16048e896dd028260e421f8ab51a86353469e8bbb019e108c2b481cd11712ad655a8fcab073160492b526da4da48ea55dc03730723eea55acabb156a108c55c58538dde33c2aa3d5470ecd5bbe0f096eeb0a300dc7dd984f87623272c26c39b1a3551b6a3684cab097171c0f55849812a611e0b081beb08b171c06981ecb08300dc6a7583987662c8ac18c3db24251e7e6a480e51525055e0ab879f01b1607e0ec8f229b97372c204578186361e160988784aebf180401256db82ee60c2955c1f5035a037cbaf4bd3887214e2524c7090dd900de01b815588021dda01bc0e7067629240ce85812fea233446788d30f8e43dc43791cb02aa4aac28685690b821be4bc0824d006e1ca43968141076247440e181730a8a2e1c23196db17a54aae2c097f5119a1f1c46991cb02aa449c5db415587c61724c0f40378df217042b4850d07360f7c0c197df2ad24f1c4558415006e449494f8865216e07ecadd815490070b241ea47858f0a200a524ca49076660f2524d7f511aa20cc46991cb119a1f1c1f19839224e610452492ab15a9610e181840aa55707342e481ed255607e2c20cad5039a07e4c1fc0df025160e62e086f92401527e06681eca2df018c07b4047886e4624adf80468fb31f640fb4b6782ae45bc18e40e796ce039c6854bc58ade0f8c0bb96fd2cde2cbe43a923d2191039e20080e70eed05662b7949c81cf2d9c07381590b02495c2c097f5119a1f1cc1e839b1aaa063c0e18141178a0734a4f49d98b825e020accb67224e056437c921b2f6e2b1a0acc9d902b22cba5b3c40116ce1ddac1bc6650e554f26182840e96cf4f242e6970d224e60dc5b353c9b06e4f225b3d1f916ce48e456c5837874e60f2c1ac5510b65590e3bf9642b0570504a8856d18b9a5b4438e581f839a07dc0f58173269d) (ReplayFast.packedGroup 6 0x2824879849f1b7111d69ae8cc5075619945fa84751413371438092f5254e1caa23ad35d198a19942ea857d248e14cc377842108ea11246e0896b893636e2305c60b03ea2d6c92d845f0f0e11e404785d50d6636e426685ad088618e43b0460b83ea2d6c04c846124b61e1c23c814f12d606cc305496b829e07d423c87870baa496c2308b5b12d602642be808f0386491c29981892ea23df420d8db90936127c95289d1141213f47b2496b83ea2d6c04c846124b61e1c23c814f031e182e22f86b31b7205c4266849b093e43cc21c860b13a225ac50486770cca0eac27e90849b731754948492f89fa50fcb0344758ae61cac888847485173b5c805828b204511860fa847926ba053c69981f508c236e43c3847924b6053c0478a7908be1754359946d099a127c221892f0e1a435cc3c492f82e202645e8892f267e4a9445596db241a4cf45ef446183ea11e49ae97d71b721e1c0fa847914f2496c2b9845f0baa053c0f986b330aa049426684cf0936127c080910b21ae61e45e88bf31c4e4cfc0c181410b6e143445588ad116a219487b923f0a461184a664e27837e07d26dcc1f516b61e1c92d845f08f2023c53c85d50d6605c4a3684cd0b5e127c22186031b724a940dd93cc96b707d423c814f1c4e2d6c0fa81bf0282496c2b993e38b7a525a996d32d11994dce2de94952c754c0ea518520a4b707d4c15925b0f0e11e4359935d029e2d6c699814f03ea160c04d878708f217542b785bd30f2179486b88790dde21bc394865d26e64aa292dc1f5031e4aa4c154db9a9064744047808502b600946c4c49f28d911e623c814f0f0e1dbc6994cc388ae158223cd25b0bbe362466181f5029e11e49818db917de43e687c90b4a607053c0fa85df1986362492d84792e6e34c26b4c66507561cba23cc56f1aca35a428185b927ba108c2f1814110f251844228ca30cca604423c525b8ade053c92d988124b607d43c385d30bbe3624661856f029e140c2dc85e310ea449498193e3039a07d404c857d038e05cc6f381f6a7c715bc2c68bd0a60721e443788770f8e15f422f856f30d24c0c3779245028251dc99fd87f17a14c0ec1b948b1961496e0fa857d0bbe3624661856f029e5b7492d8d65197e2fbc33283ab267d496e2dc856f029e07d42ef8d890f0e063c2be96dd1986496c28185e310ee1f1c98183ab038661ac5c553038ade178c43c886f10ee1f1c2e9872f2912199437793031715496e0fa814f13a2274c651866524b6111c22490f319c6359a92dc56f0a0616e42f18879108a15f4a4284769b13053c6998cc31b124c040fa4d898ade053c6c4925b1b065b245f64d89829e36b46b1856f03ea1e1c04c98251b1236b42dc856f0ba615f45f685e510ee21e43e3886f0e5a1bbc981d86b2489496e0a78dad24b636c40a78d630e0216e42b781f5037e05049f1525b83ea063c0a78dad0b7215bc2be81c117da0504a4b4d899b6254d40a98bec9987053c699987b029e34b40fa878714f2117c096808f087e0264042806d0ae6053c28185b930fa07347eb84232d9215cc2f18879108a28345058d8919865c543328d9b08ee45fc981925ab0fb15cc2dc85030bc621e4422809900da29e45f9842330fa11e2c40cd852d922fbaa2ac54d28a961fe45c8b8ab0fb19945c5587b829e34cc5ad856f2d92053c0fa982b0136160ca418d0eb0f315bcb64933b1af95f5e0a78d32a21f10840a0852283eb5f5c887814f03ea34cac1fc14b0a4107d65ad81cd02ee498443a9125307e07d28efc17723bd61de0a59476a3bf0eb48ef585d801e00840b4582b829e34aabecc3a12a3652fabebc14f162d5e1e377872cab1b02740965547a48a14e42bd913eaa4f10ec29c532d902e0efa989c63508894bbe9778af307562ca2977c3ad076a328a172c2e51f5136561d08cb096b7053c5d747d1874e34220a7c7d125de5f64a93878716b61dbc8e28099039a36541f191c3081205cc418923f250a551c2be814f216d2d6e3e8952725de5f64b6e94610b022d6a85bd1fd216e10227e4c1391c3b01040b74d95874e5184c158d5896b715f40a095112b191f463e897d92a4e4bbc04c8e1d28c205043c38a792a223f243b79511039a5f5c6ca85c303d62d6c3e24fc9adba16040f98fc90e862714c2e4fc99f923eea70ec57303060e6c8608e991c3a4cb43ea52ef8f0e1dbc97783b316425e1cbec52efafb24c4c1f18b21039a4bbac3ac39b07662cf2c39c3b3162561c6048917e9747010c5d1586f85de3ed2c31c3b315912d6e5ad92c8afb3549cc2a97d8addf1754b774fc999960fec7e4585f87662b12c2ed6db30920264b6e83212e7e078cb4a80b90245612e95a8408b04f1cb4955c8ab255622d2bf5c77915915f663c397d90ede2ee2beccbc51589454e185915304d5209e41387eaafa7050491d5313a50a22044199312adfb14cc9e59244aa4f1e1c3b7952719365bf4bc3d28510ea0f8cc1f92c8ae9f140c23856fd9706549e3e885730cca0ec41f19493a9261022a48d4911061524ea93882ca6af4d0c397858729254cfe99f92848b170ecc0bb85732dfa0f8c86488ab0f724d5c2c5872f23625fac3ea56ef8d66435a993c3a707620ecc57747d18fa2443e3b787868fa31f4488793270b06026c0f994832fae0ff47e456db82b65bbaac6cd4b2ad748e468455479b2a))) (q (ReplayFast.packedGroup 6 0x185a497c56d089224bac94d1892df9649e2e591892f41571e27c95c7316e21d2434c41510d1332e6658fbab24b193c8b156178a2a145c2d385a92c2d648e7af8fd5069a3eeac90c62f0885647e259846b0855645635b84cca323120cc8a4235a32208d2546c10f09ae2a329ead3d507f96476009800b014941b61788e62869f3e647d782871f450d0e1a18f63200a0d1c7f8434386863dec1a28f8c86870d3c1a1906cb237042477859198026002c05059178db60c72a9bc3992a6d64563178676b227160c8c5802501161222c23d379254a611ac88c0f131d9643e0ed820c8caf0c8493583870cae458a23cc853224a073423c53f7831a085c076820ca61b026c2c185d1085e564c986848902ba4fdc8c5590d86b242b2c85c62d0e29642625084f49807005400d80fa8fb316dc2dc85bd18051c0e38187d8b20f08f411f82b6b20b171c2e48dceab7b15bcade59038f8e21dc2f3590184464c02c7fd15d04ca18c424658fd843e4432af1d8b9023b578c08e58fba39a4662c7ccc9b05fe339ab0ac61d08da0004b0a842ab1ef43ac9c058f5838e070c02c803b2c095d7e11e975f04c963ce01e98f18c620992c77c61300220cdc0b79473070d5c462be81632e2163b60c59217041a04ac0ed92a483fb07640c183e503f943b62e280cf21da5452c75c35b2f7563a605c82d8b1cf4b748cc58e5a5ea054c43187cf03cd638e02c80a3311b002c07d42ef85de6232c70c07731bf141476641a18aea150c0d08476a5d715f497540478af6011a167c3ef31ba0c841e6838306ba0d7c13a827325ba1c4438482cf0c2d63761f78cf2acbf0a3cb2f58db99ce636666c8779184d635e34982d6b1ab41b4802833d20f5405618a83912029634e83b836b20d56346b1b98cfa41e5b0ac66c73307c6632ec49840ab1931be4bdb58c78aee0ecc39658c58b921f1c8f99381160e48bac61c7c5117a4e049d68b0782822c1aad3c57d0ba2569c92350e9a1d24eb2c60c68b0d0e0f4ac5fc4ed09e2116407b58bd80ba0abc05355fb9fce3fec1498fde85df0bbcafd82e91e5d0bbe17782eb1e196236801988d2bf552a68d794a8b1771a4c169447590a6449423a58b98b72141c2f358b78b7251d2956d2ad2d8514fe09b816889b314fc26c878cb16b4984440883310ee1f1c43a920d102a16f42b8873d07ba074c3b483bf2426102c0f683af1bc55b3607896cd043e166c2cf84ef2527157410644e38ed64a4c27158b390ea4834b61887902f60f8418f476d83f607e42a185910b26138c949876cb163062c10d8212b15f0f0c86850cb85e25d5a3ecc1d321950f7e1ef8183039a1f62bcfcce10ede5e7c8938ce4b15b33842e585cf19ca5e7ebcf98ab8eea3372bcfcce90df215a401b96d9184e336c901979f19b10dc61b881db2d5d62a61ec83dd217e336aa64d2db0bba144c2d980bb29920f4ac53c68b232d62960a59234b147088cb6e58a182ee53b28f0d45123c20562c4fc5bd114d533ea678360b13b1dc4674587f8df2474abcfd7df253a5b1abcdc3830c0e1c7cbcf577387c64b229cdc3e30a7714049cd88750a755b3610f96cca1ff16bc87f553d8aca54f2b8ac1e12e2950862b29420a8bb1c7ca2e57658ade5d92a99c5672a65422e0ed908aac131a54bcd551b8742546a679c23d19e556d62e1960880430084ada54658ae65192a14c57728514cde2dd9336a3670e848d9559b8322566aa3cc57328f14ea62b593a8ae4716ecb91949c8e370d5c372871aa2174834b9647d789361d0cb1586b330fe442c3b0863916b514ee0728501312e17a42c485850a7607e43eb9772a2df02e48b7589b828222bac4cc3e3243d625e28085e7273621d2c4ac6d50999624e90f8828b12318ec38d588f8e660e3c8fd588d85da3bf2c45c04104cd494e92981a6b113553cbd8876097a755345e98266b10f107c20d84d0b10b1ccc3a94f499dc204447a4588180e66202c41c57102ee0fac2c6966f0b12432255dc571157562061ce81acb0ff1d1c36497e8a737214c89280e503f607e42a1939ab06b05dc0fd57e98bb6126cc1a871cadf75fa4594839516694aae2b792aa965b0e9c1d98b2c965f59bc0bb856f2df62cbac3cc6510e4519be3379878b0fb093c1ae587b8b764afac3cc6690c2d61ae24f80c0b0d31adc267849d2f360be2c1bd80d1a3d534628a94d0b0571adc2675825836e0af2a67d4cf06b96046bde8874afef2aac2808daeafaf42a481e82e120b92abe28484fd155d5cde0449812ae3316ec8de5715865a5baab1dc2432e3154d604590fca9471af43b054978e02522aa4ac4cd099e14bca23548582ee33daa29c7370b765274a1fd0e90ea550862db824ca79b146428b8338a7230c0c1828c88a67f01b40e252cf875a1bec9c852a78cea121a948c49b09e1282628985db0936583c50452798bb64b3a92dc50101ca214c89285930b1e514a888c43b0a65442e2ed849b2c1e435435786a50c15408ebda88789ecb564c9218ed782825082713c49d05a9371624d948096b7176cb07860a941f14042dc85e310ea4494429847894135834bfb47878936583c2ed8451282e182c357843121a9182e30b910524f111e624a847581ca514a230c45709e506ce334848a829f1e1c0a781f508f24d7492d846116b601b404c860b1422283c6b58cc50cca0eac23a81b317ea) (q (ReplayFast.packedGroup 6 0x462acb1c1490b86658acf8c14933d967be144904ca83b1c1ca0e581f8e7a607acf6c3a7216d67ae1d992b0b3d30504a42522bac520e2a407c80f24554ec60bd93fb27624fd2915c17b062a48aacf3c71f33cb0cbc1c359e38d321342cf0cfeb317143ae06798b921d6079acefc1650a6d5f660bb97d8a983060ca608376b3bb07348e1447989f611e2cedc3a7254567660c583f7041d675e1ee92acb3ab0ecc97253f18dfa1bcc9f852738aea49ca9f0c0cf27c1674eadf954cb3a3177c4bf58a587666292c86c5c325d955de0678f1ca953459ca5440818ace108c27b844901013fbe7f78287207d404628c95769fd743ac99441c983920f5a7d2c6e532193e467d282a31f213f867f0904b20360a1c7fc4fe1a0223fac1478fe0a0230a2414d9010a46f48dc0d354c38bba0fc40ef85b329860f4ace7ce991c523e82ce6c6070e420cdc1c3542f807650bace5c09f0915517e111945eb393026411859c7a03a0a7c80659c58f8e4ca2c52c1cd0ad66292ce1c57129b167062b8988182f66202504c5d11411124613e8e6904f618240048490a4ff007c01181e529a1206693f81d310321f3498d59bf8c0e19dacdec221240566eeaee95c104bd66e62e38d78a5d307340bb92e8b36f073491a59b5b17e03f2c8fc4ef0d9901f6025802f0c4611acc8f810d00f921ae43586c6b36715f492059b186d609b2cd7cfa905c23ebab16d62d10e509c60268645053209c2cd6c5d12b8166ae1b38338ad4b04c4b524fa79f4e3bd2172c2e51fa13ed601f94ac956712d40898ab29f273ed47d74eef9f263bbc16e8eec9f270ba416f8f929f6b3bd416f8fa89f57183435f4fa79f560bb41738fa69f573eac16f8fb4afab5f5418f59a9844a053a37fc6ff03cd5f560bd97d4b34f085c90b93f7334b612401251cd849e0c841e8835f0e624732cd1c3a52a1966868988536b33f087c901599d82ca4662a8dc17b2a35666e1f197bcb33316f40e980cd2bb6179aa73c8cd27f901c603894e6ab830114ae05997a7b21582091c0990245138622484ff09c15cae24a972a8b0b15bc27e85851fe6214c42a887511a2178c2c38766b32b1404c6845858ade163c2c29220b3270c1464559918ad24e4e37c9392a83b1cfca0e54b7a96e5722aaec5c92ab904762de80cd06060472cc7c14b0a4507d611781f4b31b0f8c98c5811b0224982cc5c6f92afd65c60bb81cd07c643223d9c7cb0f9e213c46387530e9e163c3d9583f843a104abb0d8450b266022a59c5c92ec150361e4940ca79f170cc1f52f98766436c67b51a790ba164c9e747c982920e948d381e70f921f1c928882b034a045c20751a7822a044c20792f903491e9645688b5116e1f1c8d3883302920e940f39971034911e606784790f4a52ca023c167008d66262e1814b03d1661e27f93f2a7ff13fc22487c30349439e2e380cf21cd06869ff8141034a069c39281a0b30b174c2d95983839a4cda961d2c3113d66060ef818b042e083acbfc18b042e5ac2b8fc1cd07c607b4b8f87c4b2fb3f1c8de597ba58607ba9f0c5730df24f82cbcc095038965de2849220b2eb1af417c411d823a179a6bcc1cd019e13ec6bc597382e6070a9a6c3b1269965c6088840eafc34944bf0521fa43e2162a33c5d50d7a519acb7c63b079a0d5c8a358b1831662c2c75c63b31d565b6121823f07050a2ecb68fe105320a2acb6c245054a0a2acb5c3b10cca56f2cb4c02f1dfd659e2e8842f09915b5e2e096d6b1971cccc6550fb813e43ea9a3d3470bc96596c6e930ab2c71c041d693c4b2c30fbc209595fa25e1a2c8d282d6b2bb04140d358ad8df650a2c55c141233162a61cd91faaa0f022407d483f907e541ac17c24304820f5a71ec18f0716071c0e1805d1c79541ea838c54ae7b02ec07d483f8df61c04642407d907e1e5c03e55078df23142a64cf951f4e0b8c7785353afde60bc6a64ce79a3a30ec1f28d0e92ff339cb9e897f15fe089410d822714ea309c5cc8cdd039a53243b78ce90b924d4cc6697f5020e541c4665353839a4d4aa64ccdd07c6309a9a9c1f90fb623549eb497f99ce2e644bf941126a525fe66b973d3152309c1108cdd12fe3364c9a93538ede33a24bfd8a9184e5cf41108cdd07662e649588cdb03be087c53a85ed0bd606744bf897d297a0fd467492e50e66172467294c926a649ac13a8273220a1c4492292412da6059c21a8ce119be028c747c0cf00ea1414747535399124e44039840f105620b48f9925126a663eac54d1f931555e7e2ba9536ae7b5e7cc568aff24ae1dd42a785790ede33746728ce9006e0ecc6138ab531525cf2c56c5810bde160492b98acb2b7160411296dcb2b34ad4205595781e257fa9bec6f9275a4df44ec5955a4d2353aca9d8572e5965460068338b29b65347bf594fb29e0d041a58ff0b29f3fd41a29066b29b4e2483d594b827242b41f78336b29300948bf9754b28f1b24a40531b8b864c6aabec2212af965160c5821b2d61650e16480249e471cf40ec83e91e45650639e83e7327f0c548f4d1e9267920e639b8838b27b15bc965593b8dde227ac9cd3ad02820c4c1b1c6ef06c564d6399992ea7db4fb430b58b184361604c9a98b0b26f01a413f5935b1ea083ac99c24f32630b0417b481b8e6e206a911c56f244506a60bd83a1035164be1cc91fab25b0ecc8fe592b8d5e) (ReplayFast.packedGroup 6 0x25bc49151e394421dbc4a24a21ad8623348f9841b0022008c00f80192db217148de81d7124d25be0088023003e00644b7876f3266478c93f935d282a289c51092ad87ba5b5a93fc9190b924ab28f1c6130772183c3b787490bb2106c0ce91e30b9a4d9c93f86d5043e3f2c7e784691f9964cecf5876f0b8e1cf40e992ad282a1254b6188cd127626f2956c41b12320f744d691db03ae24526ffc42321cd25bec7681d31bfe25bc476873d07ba5b0cbfe92b1255a23344eb83b10606205c4b8898932660efa4b7c8e103a64ca44b787c49bff63b430786011bfe1dbc35f5433892a13dc2e3984501a650ca8f1d9eb122537fe34c98ed0d6a1cf40e99a050b8e37fc47991e32d8537fe2e3849509fe4ca406787c51bfe1e62d02ca272d8617248f1d1e3310963b620d841f31d954e6d0089ab0836107c49a81d3340a23ac1ee96c3255a233418187c7130e4ca4a9c8a16b40b0f74d02822533d62442d02c76f224e28744d68a1ab40326bc4d589b5138a15b4d0098cf2eb525be90696c291ef25bc47b5a01936a271427e9a011362183c30986090c0205c4b275a018e6e16ecadc887723e61d4c34c841b099a26c2cfdc5d12885677e0e99328b31702842445977843e1dbc8938a1525ca2832ca7c14b26f964fe10f9126b1e72e94aa79502a6b71d448f9935ab1db173426552a7883610742bf92a692df01d4039896eabb70334aed58d58aca4f9ac46c4fd11d5619e0888de2929f653cc6a453b93c2238c29d894eaf6b007c00c8219031603ec109568b83b2074c48d4df38e6e1724a8a93810ea600c405880d90f365a2a427c4950b8e4ca406787c51be61e623e5c7cb109e439abbdc74328f958b644f8577117d562e1178036aa73173435b84c8a9a315f4299547d8bba077ca6854378ade662aa0ac5cb28854e4e2be99de8fc30ad4c7942e585ca3e6234fce1b143118962d485a30ac1092e33d86250d3e1f84125531f839650da974c577075a4ba2982d86703cd4ae62e99240a3071ac48c1521fa4c20524a3e471b8c761c6a896c2092f85408e33e961283571dd40d5501597622ecc2118bb69fdf0024c464c9387424e4a2b3c56715da01d4649456780e601dc58c41ab88220fc41ec81ab1a4e1dc4c9e8d288357159c0c583f307b206ac68c8bb90e7a074c7f78d4b327e34e46844fef903226b69eb86f9282906ae0c581ab07e60f643b8873d1f763fbc87d89ad14a62eec5d8856f0b7665da7f7c9ad17560e7c5c14d3982ca4ae2439c73d10e526b62de88738ece483cae4456787e61dc42b3480f87b264f22b3c5671a322c841d08fba8acf0f642b3993d1645159e2b883d90ace4b2c7f74567b27a346a105c17b2ef506ae2b3877507e2349c39e820b07e634640bd89bf1386203c1ec857707421d9c9a1952b119a233c684881723e621bc928880b21720ddc5dc86f70de219142e481d30ea60efc33e915b0fd621ccbda81aa901f159c3ba88188417082c2b387751641159e4d6856704160fc41ec880f162a2c44cfd820b158a203e4d6856707e234e45d483f10ace26b469c83d9101e2eb269cd26110f229f492899c319f926b610583f107b226b42dd9015162a1cdc9eb88cd0f8e205c8f990230dde2b140e98839077e1d4c1898d38a0474f5c46691f3275a2b1280ac9ad0ace0f641d0817b0b7615bc9eb8733119e4d0c910886f24a2202cba4872d06ee050437b8645035611bc14c962c935b159c3b8820b07b22c8c4d68bba9fdf29f45dd4d3985821a641b0814103de0b9c4d9c2f915fd26b60bd83a124c2408c92a4921a63e4c122b3c20b07e62c4c1f88d0d0e7a0f643b388d3247e49845d5420b87e20fcc1ec8d391fde082c2b389211a1a266c39e856906e216048968d189243082c69c83f107b224842db85652b16488439987711a5124860c5821d25520fc43ba8d271a7634e43ba821d267a233c43788b9193626cca3045678416062c10e92a91a720fc41f983d9132e267c4d689210e7a159c2e1933d2442233c4e0886f0b0222e4a2f89629fdf34e41f883f31fde343467e85690e020e545d6815326be54e469487731a4d3fbe69c83f307b23fbc67d873d1756487c97a4fef9fde405494ec7751a11405669c8fef1752170c4534fef9a7215a499e929d292d34e6c76821d0316485c1f883d9041634e42b68fef1a4a1cf491085bd176d3fbe10e818b242e0fc41f983d90bba144cafe857d28be070c0e397a302ca057419980852ebe68048798997133e258c4c79015062a0e447f75a019336268c49199fb132534e695489ad135e43cc69c58ed843a062c90b8775138227148f4d0f31a9534de2b9935e93670f640a0985110331dc46a74237846e191c8ad420bb40a08740c5921725526824d0189b321e60fc41f998ed041604b404c92a53402206427e8d369033062c1f883f307b2344468f8d390e7a2ec40e988191a02056c09f831323d126ce4d684fd1365682610e9a0781e204a2d02c18b043a4aa490b83f307b21dd468c89c1138a34ec879812d1a9602642b38c9b0ee2353c1cf9392ac0319949a14d379a2a580469b929d1171680e4d784fd1369680664984fd192d67fe01e80a6a9d30adca7482beb3fb498457f59fb83a61cf4c9f59f9adb60092cfbc3e7101f203c99e59f58e7a64b2271c44909c55f56416839b2fa967ce247848b0866))))) (q (q (q (ReplayFast.packedGroup 6 0x490c29b9241028216d447685e310f221bc9288969143643a404149698ade06a447248ed8a0213e447645e1926e26d42f0850109f22a3c47681710df223ca2f0c9370022008c00f80190bc2249c37c8771128917864af894111ae24dc930887924a21784547944911c91786930887924a221bc2de89410ee2244c4f783a10bc24fec9fa89730cba01b46fa898b019a3c72489c6f9289227da46bc93711ae244c48a86f91d49244e377841b0af6490c29b88f51236244a49bc95f126e27ac2bd8feb12020fc420989eb0af60fc42b785dd136a106c0088023003e006410e894121de082cac985330b6a4adc2f2835710ee21e4425886f2172020c4fb88e513da140424a80cf2e5613044c2869905f9082e0a0835b2f9605cc4b4820b125125a62b79261238e495443c83b510de49444b481a70e5201b497950ef8af615bc20d80110046007c00c92430a6e49040a085b50bca21e443790b901062394874d0eb13d93fae20d8011004605a4be68536926f257c4da8901126e08747f589411eb13fae2b78e59216a21e44a0886f217224a249bd203126e3d664f791c7127924de932854f240615bc20d841d0b6e396449483a1291213e42439895126d3a963b889189ce70fc42094e59829655fa2ebc94d12be177c2eb877713d7174cbbd45d78bae51f4398977b139a61fc4de45d78bae60a24e9c6f9113d175e4d5841f0a2a5acc2eb89b10ade26d40088023003e0064bad887510a6274c4cd92db01be5aac4f58e73124d27aea5e89eb120226f4cb1899293d7160c4d749d3936a15bcbad8881106622a22ebce59136a15bc2ef85dd0022008c00f80190bae274c4f58937124e5d6c43c886f1ce65f2c494818b292e62cc47a4e73a97a47bc49249eb937a4a1443b90f725ea21e492889eb297a264a4f5c5dd2f9605cc0c589eb1201274e2b785dd140e24cc506975b10ee21e487b925125ea274ca5e97cb02e6062c4f5890e9cb3177c20f85152d661dda67bc60f0c261824300964f13562404c9a899a943742e48a181a893d7052ca248cf713d1244650d893513d6512448848f78642533a45fc8bf113d0e1637c8385113d237647b88dc943f176420f85150b9e287a726c1cd03f1285e4808e1b135d262604d90fc92e301b4497496f85520a8c752433587a224ec19a496182824cfa4afc475134525660a5953692af4c7443b4941803e006449dc0fb25b5246e0a090ea91d716f497648db87e6104a427c1410dde48ba2cbc60f0c261824300964e8b2b1be451644b98b92106c20f91f333c61d4a23ad27f138a11d44b789b512461dc42ca89190b7a074c2b7841b29de4dbc0ac89150dde21dc3e384b903d6244c0a095aa8b2b498443b85bd109e165c27c8594909f106c20f84cd09961a642e891f30f8e074c0f5814b2aca28ca2cbc5bd10ee1f1c96b91f310ea15bc1dc841b0c1e007c51389d70e6e4dbca77951527021bbc3a98a23028214dc34c857b142e112443e89712f0a0b5c4c482ed204a0b9c726819f10c9165643a81d31cee1cf4c5b44b9a3e61f1c2de81d30e6e5454ae38753097639ca23ac923097211d499d894c88eb25bc23a84b90446386c30786130c1218042ca83f3244a1dc4a219a03135e26f4b2795b90df243a22cac9b508ea386c25c85bd135e13f42b7899b0e7a0f9c91044b9a4fe271223ad27f138a11d44b784b912464cec3b8895912c267eca77895c897312e40d5896e89735ed44b74475a4fe26d423a84b90b724cc225cc941337223c223ac4750b0612e495388da897311d42c1927f09724a9c4af44b9897211d42c18011003e26d424a896f004600642b7975b10ee1f1ccef891b0bba1cf48f8859f039624ec49390ef288512e64da927f12de0864b45891b12be15bc7f5975a88eb49fc4b789b5003e00642ca82192d1603e423a891b11b6255c4af80cf09f615cc87693db12c243bc4ae4475892a106c9aa84fb01ca11d47708f5910ea12e4067893524ce25022cad27f136a106c00f80190b2e16540f980f9268223c447584f924e116562cb927f12de26d42b4850d0ee21cf42ca88d911e2074cae345958e7a146c25485d70b7e15a428684950772145427d8e590bba4a540e585952b8e1f3c4a08a39019e54522cbd27f12de26d499a857d27061dc4a21873d0b2e167c8f8968b1236213c46d5383936a007c00c81f301f24d049aac8d9267623c29a0c4fb29194cd6516893d151e13e499a50efa4fe26d420d857d0ba614cc0a092a711b613ec87752a792de17740c597cb07e65ed2877d68b1236257c06790eea4ff1dd44b751f1a44e54e272cc91b11b6255c9f0896092f3245437c891892df25bc4d589791369288637c935a92f325e45108e590af624048f8928510ee1f1c9aa89bca3e30044011801f003264cc4934e59a68223d41d9856f083610741ee938326ad288672c8a20a3c7106c008841d003215fc953998a9cb33964cf589169cb31dbccf5927e9443106c008841d0032250447a857f254e0ecc24480a123e2246cc7e85cd23c624da4bcce1b332a25e44a0876f31da2514510893692f3396470d99952d8623343e381d325620ec44bc88dd265263b44b85995a682665446c4a25892a2892d00c21703164aa21c2c385156964ce2db9222a9bf537c9aa522f8b924e043e788c7245d54e60c597ca92df26ac4da9a012a72) (q (ReplayFast.packedGroup 6 0x15cc6b4491983065ee248bc5df17f5245638f8dc88d5b4c9c977442d8ba61ab201cc0390859244ea799450922354ec141806722cd243e28395e29213033c2e287c723e64ca40f38593028263ea483c1cd293d24160c595fd26f123d63a2945c91e70fdc0d583fe91cb0bac1768eec91c7174488848dd91ba238c4a482a9054e3ac2471c8dd1d5e4034155901c91bb2374471829105263b12471c8dd1d6a0a6482648dd851e0a5c14a8ebc85470a8c46e95fb051e0a5c7f642a391c6671c14d82a32025238e7ef8fdd05523f8a46ec287051a67ba108d6c5042117a67ec84bb1fad165e7738eeb06823b922cac583012e0702108c21103ba0b42186c7fd06190cd60cb97c0841731dc37c8c7481f31adcc8a86d72c16049a065c5c3019605440f440838c021824309860f066a593c0418923041603e4cc189aa8a770bfc44540f9866a183c30986090c02593c07c820b135503e60418335124603e429d983d24360ecc4bc453b8106248c19a820b01f214ec20d95030dde486a29dc1f32b16284207cc083066a248c105841b01f2284451c83e32436468437785952726278207cc9b501060cd4491820b03e6184c00f86010032505438999a901f214ec50a8a0d11d21be40728f5b09f663b4503453bb352505429d8a8f0b2e23ca29dd4150a7617246bc98ed1446165e37c921a8a7763b40728a2709f6033c770420b8106248c19a89b50eea14ec10585e90b2d23660c7857d28bd17a630786130c121804b2781cd044617a497089928bd35f3451c89e10b921cccb5f86fb145a46f471599fb117a28943cc4597866a082c29d87751246020c0f989b5003e006407c8597147223c44f080e50bd1165e2cb88f325c2238a2cbc1cd250a21d42b78a0f24b6264c87c92d9144e67ec519420b84160cd40418923039a49a42cb420b92be0cd429d877d0eea27d410580828efb183c309801f0c1218041f7926b2a120c84a2183cd0e2659c434fc32119e20b522f4c33b0df65f347ab453b8106257c19a89230eea073429d820b147249a44fa453b920214ec2f4859725d2264a2f4c3ef0836183c00f920b2a120c849208937079a1bbc16a8597138a1724942887723e60bf4399911e8a7717a434f853b12011a7e008802302d6184c47b869e8a77550429d45e98022008c0b5861313c625e42ca88f7250a21e49288913137916562ca8a388a7717a472c853b25811a7eaa089e30d3e1df45168a3313b616f490f477d9cb2477c4f0469f922e245487c89048bd33d6451645d782861df229dc3a113e911d618198cc866b0cd43b889aa866b1dbc4af8743010626d420f8515138a15bc19a82b307c62f1423a81cb0b12164c0e685b3312e488447a88d90baa1a7a23ac9b5010627141f1856f20d223844af89b50106271419a8bc50ef20f8c2b7906902e211d429d8321080207cc0a7822f14f2386c34f85e910ee1f1c87b89b10bae237449e984513152376a99928d3045175e49a9845130d14ee49488e5120e27b44c2869f14f2034c6fe89ee88eb020c4da83e30ade41a40b88bc5041615bc4af83211246238448089b10b7a1a7c50b8a7932d626f44b2985327cd0cd64e28335178a0f8c0f986990d661ad429d8925039a11d229dc3a7309511d629d8925120a275c4c18e1b2866275219ac3e3255615bc3a180110046007c00c83350ba6264c1d390d3259a249a19ac7610dde1cb41d3899284171de44cd408388ea020c10589fd0ede020c23a8335041627f4495890913fe175c4fd99d50eea27e22ebc47501060cd410589fd125624242bb841b2a061bbc45f84750416020c4fe8335121225341d983a113f2279411088da8107175c4a6801f0032020c901893b25b5075e37c959e810723744a6833501061dd448789e912660e84cbb4083936a253419a81df1222153c23a808311ba495c00f801923c6075c07d957c83af004400c80a3121e281c49988e91d0e280a041c17303be287c10f82071282020c48c890707364932041c969076615dc20d80110046007c00c89730106675445f81d713dd25cec4783e12d8e0c7c46749698022006447989f707c2478c0518de91439250611081df143e106c4878a1513d224cc1d0928f141a2e9476b95029277087c07d4911929a077c50f83350bba5f2c2b1857f0af223744889265217e243c50a89e9141a0f646494911843e0884474890f142a27a45068a03126601d40bd93aa91bb0cd4200894d03be287c67b4335929a17740c583350bae16049b197ca8baf082c4e24335929a082c23a89fd08ea062c2ee85812de2086c30986090e461dbc4ff941513f617bc91283d92dad082e4a685d708ea082cb5e89a2841711d44d183350ade26d400f801907e239cc10e820b11ba17a443a887924a203ec96d940b122205cc224856f10ca14344de48dd8a026232105ce73043a007c00c893b13d639cc10e83f103be0cd42ee841b003e006407d940b0a9e3fac4a088dd248214cc377820b1201237600880190146174450c8ecd00321824141801101463f84a7488dc928324dc2ce92b72c6a0d5c29b4937a4820d6c29948ed86aa0d5c29c48d782d214e219ac95f066a17861f8983e866b24dc4af83f103be184c011801f0032178446b89e30e860cd246bc9eb0af63faa2f0c8d7126e1bbc4af856f136a106c0088023003e00644a085e10af6) (ReplayFast.packedGroup 6 0x58622fac0491c9e1a44120835d06ca57641908885053609b4161c2e91c690a6e28b8515299509b615c82a3191100ce01980311c1509ae28985510a8e09aa024c0491c2109ae9899815007e123a024c04905be02c4018826b1cf239fc08a867d096e03643d186d30f1239ec30c86a084d71b44024c0491cba09b4355835705be02c416085131c8a3a0c7428e61051e1a144a68e7b1bca09acb058e7484db38d4355833b00920a6c19d826c85370b7c0588e5f1c7e38c4b2a82871ce109b616f803304da1f741638249050e3902136c2df0162145c28c915f0fda59547368e4b0536584c16185f5077266ac13646ab8092397419d86ab0efe0b7c0588e831cc238d4b2a9193058d1dfe1ab8e848d5708fc16085170a2a144c342877f1cf6193c158863104d6585c30b8e7528ae1aac898477f8dde0d9236dc6d505ed1a163928e6080930124122831306b908e628b85152975012671a8e6106260b7c16085170a2a15542a3823d009208e41b08e830c76195430b85f70d0a071450689b28bef0abc73e4307841208ba11cce610626154c2aa83890092391411c836b05be0b0417c8cd884730dac11e833b0a2e145431b8e830d0a185c31f82390fca20043f796130bee0c1c18e40499cc20b7c05896550fe21dfc02486819c8a0a3c1b5864704d908e614799b0809302c416f96550fe61b0434086db04b60964024864f1cf60aa43138de2809308f405882c10472145c28a85130c2e585c35593131c2239d40188131082a1e0c024827e8db71a0416f8c8905520a9c73d8e631bc91a0614282af30ce3792313c1151cf10c1e0988e10858f00cc14d824884d71ec421086311c9e169c289859905be0b1c268826b060e37b425d82f904c633d4020851f1bad0c1e72782df05f2166421085a709a2144c1318c8900820a9c7078a111cd509ae1638e4f05be1ec401a80b11bca04441358e6b0976408c3cd80d884d7393c3d8824f1bca0b7c28985550a8e09ac0a0851f03460714585426b9c9e18c41588de5050a189c01a8415047a145c28a86810c92185c33c8e4502220b7c058804d2c260c1c3f8877f0f2609ac1cc807a858f393c16f87b10c4e1054058823d0a2615542a38a0f058e0a14158824f106e1a040a0851f038a2c2c0d18a071be2191cb2a8b0f0fe20e643bf826c8d030ac41428e4f05be02c474186812caa1fd45138dd71bb60d5411b86db1bbd289e16f80b1129a391241bcde11cda253472042c79cc21ec4727883705be289c1638c88944f0a9c6f248378a3e05042a38555038a144c7308de5141a0a9c57c47b19c9e08f473182db144e283c5168a3301621ec441b87ed2caa3a0a519c4b51cf128b65138e631c9e0b1e058823d141e0b6c31384150472145c28a8e111d060d543408e5d058e1b6c3f888870c7e460a513c2f91cc5289625d89e09447133ca2b4a1fa2be2d7250ecb5d052245d250cc1212edd285e28985191c39285630f828d0c8a199a507c649141d284628f84bb19e9283e28b85150c5652e2025c04b021601fa506ce1103463792503cddb034638324ffc5472ed1209e2e884ce8d8f191cb2988270d8d27f682d8f0d05ce409a4fdd0251c120b7c81749f9a04a413a4fbd13f31d64902145c28b1d9927ce12d835e93df0ec41cd8c1893db27cc9d949cd8b06027c8fa49c588d62aca4dec5db0aa2139c2d949b1817203da4d1c86f26ed0d2eca68e5b1ec60d2c7c6499baabe36f24c9c015003603da4a6c6812cca451416343c5878e0f12491c029022601fa470c71f2319183e77794c8803f007c00c80f709dd182649189cd1356107c041841d09de26bc4e2860f0c26182430089ef2c9e05c44d885070a06238450b80f1178a2532491c9af138a27344d58083083a107c27686c109de037c30786130c1218044f6964f02e226c42dc856f0bc621d490697730ed65b0c3b2894d07c2268c2c980f1133627aca5e88e1124626f44c9815329f527b64d789c50106107420f84ed0d8227924e6c083083a107c27686c1135e27144e689ec93cb16ec2b79543281d2736041841f083a13bc4e680f1129a037c4d789c50c1e184c304860113de593c0b889b10a06279450b49ef935e2714041841f083a13b4360856f281e234c91f928312452736041841d083e13b436089af138a23842b789ef0a0e26c40b889cd293a27d6907940e93df26bc4e28083083a107c27686c113db58dc3b88875139a4834a0749af8ede020c20e841f09da1b0430089cd0e66503c46688cf21ee47cc43789ed137a1be42e0874d0d324d9c2b48729136219744f494d3135d27b6041841d083e13b436089cd281e233c928886f0836540c5d294150eea1bbc0a0890125f226aa4f4c6f9304527962b8817727ca248a447c6190c82225c447866693c759f467349e1805e58524edc50721d91f5e2ea87d693af15bc9ab49298b8224a24eac5651cb106a62bb81a8936b1724c4245bf817244b2040c5bf0101048e1118122931715accc749878af2649a4c2c5b931a900e6314803893070d1cb52497980da65a24b9c56b279d25a6250994692cb00f4c5e495f8dc2642a4a4c5bd320924563a28914806f1d2c01b49418b4e43fa49ec0bf2ff124ee0bd9748926b65b48a846158a2e1852003c415000d24ce2e994948faf05c43eb492b8ad24c0a494c5692ad1249e2e88bd2924b))) (q (ReplayFast.packedGroup 6 0x3dac8188347205127ee4fd8f6f067e40aa4fdc34d06823da24fcc9fb13f13906ce992409c7f2cbc5634e31aa7e19da715d1af2a7e0a8a70ec1772c21386e00595ce9c1f06dc01d81689c1b4e8c16b4e0b8aaa154c1c34e09856249ba6fec03d04bd37c61d681490aee4c126f6c11702163d22146c5fb28090a261448f911f410a261468fc305123e6a146c28d052e3e5a6f4c1412e8d37868d78e7c9bb737a46ed8de1324600347be4ddb9bd2652c7d285ff2f7649624bacde912ea49648cd8dda92eb25d46f4cfbb1f720cf41a0833f1faa3e64c758f5e9bc3648cba88dda9bbf03cc8724ddb9f763e641a48f5e9b2b1d0c669c5d5294532be2de951303d925de2b7948a92eb25d4c919133001a28b24bac0412f56244e2ff8264866b560c0cb8213066a67348b147e7991a0f9c64746838ba6435a321c223011e06fa310c18d2a690a8631082a1054e3fb2310d04d053a3fea18cc6210fcd07f61ca935e80a730546478c8d0e9607cc6ca8b95195e17244ba897707ca014c669831923762bec0b281fc86330f940a081fd92261bbca2887d3102e02ceba2883880a717241f281d90e6e060c28685690df24df49d6935b103605440a288bd118a0c6489288152942219443081fd077e1a0c05980530c8609346e4c61d276536568f08c8c995f32bc6568c9f182e32840ec9268995f36546e48caf18362e246ebc5c90df61ccca344dc99b922e1c60c85c9257e442c45e4dc9a3ee55b45b54d95997630944068cb49af3160c8fa4d6987de33de1118412904f1adcc8a88b305f21ed4b04882699eb053c61d4ce780120954a744093812604b2668d5d7037d32a62de949f308604740e58ca8999f164ca7a47dd95661f72664c6ef02822aca654c0df2771273633a89cc992721dcc5c4bfba48e34825e9c5c919512f162e0873307661be49b68ab49277494449d814103512c3e9a2949e96170b54a6282d303c616ca581c3b1170d2be60998b9a956717249e94a33aa0648cc8cc4a2d86ae5d42215c623006a10aa513c0b901f528967d88e9d02223bda511ca2322422bca511d1211b2928461f18c3c93670a644d94a078baa133a4d9c0292fb91bb619586ec929b174493c489b8ba24e5a2f4c5e91ded22662de990303cd225e3889244911f074c2e48fc7275922262bc95a290770024a1648378f9a4ca2400c27507151fe60a9814916a11fd600594068fe752a41c647f1a7ee4e523f6d1af07191f962b786fb309a522a06cc39301b105360a68bf28fbf18bc31692408fbb21dc94247b1875a56da3cdc5bd2ba11e2600680a48f0b0ecc599477f8ade484a393c13100621e14c8b46a18df64af4461886f28511a062bc8a2e8c7f1bec1d3907a8c4f15f451745f58b92074ccbd93ac8a3b062c10d820e8a2b018c92543158b921cc42ce87c723e607ac9a8875084930bccaa98ce884730c1464e40d9862a419a024c3650eb658e2019c63f01b20cec0248033047209243ef87f90c4e0c2a161c115278108e60248e3481b30b0c024c6810472012472785510aa6036428a82db0efe1e8a28ac0d90c7e01247278c8905e239fc31f80d91912096c34085150a26145c2fa45159cc216642d480491c9e18fc06c8c8905e21d841ab874b04721a042d385131d06384473d8e5d111e225c393823b08be22643da883b09a239d444484150976147423491690dba1dbc3b88cd1197e100c91040d98a2a1e6c3d1824f0c7e08e42d485530aaa16643508ce90ec20d5c1c482af01b11a8612b86810a2e144c3a585f58e261e2228ac79b04aa18fc11c80491c9e090428a85190bea02e4012805901b3169c2898599144603622face610f361e8c34085550a8e1a842fa81c48d431e6c3d1824f0a261a8458745f5855e17d23d1c2ed1cfd1e6e12b85170a261e6c3ad87128f371a043c4ce7b1cc21c94742477f8c6e1aac13188350cb51a861d9839b16051a062cc87890b4e1e0c268863f0472144c3cd82b51cc60b6c73f8e111d0639d431186a1006212ec44a8899199e457c41d851f08563a143bf845f1cba3984b4b864f0d011e6e3c487830c7e08e406cce7f1bca38447418e7505da0444014862309761a8444c889b10761e4c3d0888901b20374002814b00f51e2631f80491c9e09042d385170a2a166434586ab05e241b4335866f2262132c6f28e751cf211ac25a8cc88c7f18fc1478e608c7f18fc72246a18cf612ec350463f8c7e1e243278e35053e39ea3c4c63f050a39f471a829d1bc918fe31f85f71bca0a9c73047838b4e144c2cc8a228d57090428b85150d1618dc30b463f8c9e39ec1548e60858f0a4cb2042399cc208e417686d11cfd08e611c80491c9e1a4412085170a2a0b1c32a861704ae096c31d964724f65762163c2390092393c34882410a2e1454163861704ae096c318829b19110b1e722863f0c9208e40248e4f0d56500c16346ab8536012472782410a2a146417882590592009416380590b4e144c2cc8e7b1cfe37945068111144a288c73a463f8c920124727963d0beb3914163ce050d0a39ea14dc28f0552392211cc0491c9e09042fa82db06ca0bf411c863f0caa0a6c1ae80491c9e0cec1e186ab058e38d2355c7dd22be3914b2f8e6e8537012472782410d220d9414d85f505fa08e432a82a30c7e0b6c19d963d1c6a0b1c3ee915f1c0a59247224685820e) (q (ReplayFast.packedGroup 6 0x3576b5e8c40996f1de468b4af195e22eda650c64106312bc66928ca10bbe1ddc6508b1f15e234fc65b94bd0d6634c4930887510ee21e490687c71a0e05241d293af25fa1974b1f8764996f328465b8b1e99db05241d28f80996f34c4cc68c40994334943b88b1f15e234fc1f78ca1032e480c96d821d196e0c84a8494e5270a0f341c182cb0cae1c7c05c80630d3e03ec38986390c66435265bcd4d0b7a341cbf7921e99431dc458f8d3f1882498443a912527d205dc90685711a9a503c36080df2522351426d84d71cee21922ebc1470bad2cee6838c4124c221dc3e381cd114a3532578cb3b19422c7c5788d17176e35349308875241a5b1c6984af195e23492658c14124e52bc668b8af1176d329627a855d28152bc658f849115e12d160bd83a12e2d12461f88b2b24c221e4928886f0ae2471c1d093fb27ea1bbc32e94b1193267041558299151e08742488f9e95e32bc458f4b3b9a7e1dc46508b3b176d1f661f083990ae21f6259dcb3b1a2e0cec5a28f6b1b35328e39c82912fb659925a2c5d50d66548486b4b3b96762d145a885d50bbe1acc86b95410dde0e6c1f09826994332845db497d87c215c4204897d325d328658f8b679a2e498443c92513386341a577caf115de317a578d88318812bbea97931893ef03340f349cf9b522f9c5a294b31ab92606a7283ef0642382c723920b24d6077c0cb92db07a246bc8b1910532ca18ccbc247d98fb210344bec5872921259eb60836080e34ecc03881792361240e04d8d7891f3086c2c094831fee00ec7c1472783a620e42e493ad270254544648726826304c45b347d9a4120e648df461fa81e0ecc90888d48c234d3c9c0439187460e421e3c3f326f10e061bf838129510e8e89f8936872756fca204335a4060cd21c8d5bf13ee5d44aa341c18b02086c0c581c08687173493c423580ca15442d989bd2e7904960788eaf340e0e4411a8af1078e04941a1958f0fb10d0e30182410c220d0c17986d10eb64a4435f412581e23abc11a83c7046a0e440788eaf024a065c1c982b9056e1b3cac784f30ab65ba21c9c0f1046a3abc11f83a2824b08d40788461072204947578393047e563c15f86cf09e61164141439385720adc32e806d2b1e273c8d48902846b03c41c89a07043a0494b66897d11f22bc411a86cf2c8e0e744c083931edd08d60788af1043a3abcb66929108fe13cc8c089810daa0e741c98c9f12ce329457783992b323fe48428f4f2036421c013861f04690e4e1a583931efa5f3a578ce0f024d23e60929a070722087447c498193025dfa230c6cb08c1260601e87d891f303c496d81972d9a040c36a86d109e213cc2cd854b0ab6116422b827f11f20e74ad18ca102da1ddc1a586b528d525f60929a070722087407896cd0daa1b44279845908ae25f496d827f073a328c5798b8b198a1e6c65b497d85020e746588ca315e62e2c66283932af123e696d91332ced0e7615188dd007a5dfa1c8da07024a0e4447c87d9043a383c3f082ef05fa1b4c078897d1912337497f87e11d5e5b34948959709e211fc279959907b2166c2a584572d2e46241a5839d19d925f600b800f014e1b4c23f48f98722681c10e812501e23abc3ec8e0f2b1e1f8417782fd048625f447c8cdd074a5f3a4bed58f05de0bf44c04391872203c47578af101e23abc1c8812705de0bf44be958e8687090c11e834295e303c41e3c23d0747563c093439195e21b5c1c88397a1a20be21c8c125340e2bc436b82fd22ba645411e82db043a03c475796cd02064b6c7b987d91c1e00f417c959d2ebe5d441ec98af078e561c2cd95470ec20e5c1c88d6d165259a46b543919bf605341d1839107250e8e7b38f852c323cf21cbcd6f072e0e4c1d14d6fa08e41d480b96191e952bc63ec8dfd0dae0bbc3658c890ff339f4151414d8ff20534566491f8a06580a092c0f11d5e5b3410b818b32fe3d741068213024a3d6c0d585af09de04942a5958721a24f54b6e975f123e55243bb491f8eee1b447f28133123d0496047812490633abcac7812a8747327c5778ca3170a32ac1cc922887270e4c1d2838f15e10e4e658839315e50e5e1cb83a31ee11f660788126873b1024418923f0fb248542f38d6f0a0635ca1c8c39d07520e4459a439d9aa60e745944f73ac8e46042794f71875e2c927b7cc9f15de328c5c28cab1ed762cc9424ca199422bbc6518b85316a32aa7b4c571268d3d7607884f109e616bc9494f5b81e20094acd96cb2b0d3d66802905d05d23cca652ccab194a140c65347238dc21c8a7abc5ff337d3be61119460861f0a4c18796409123013432288909de31d0c1ea4eaf883e3aba777c41d083e13b40414eeda08e3c7417690769dcf0c9c8bb4ee5883a107c76280829dc35e2c63083e718d93b5e3a198ba9d8b13b475ad403298a13ba758d52304c50b767fa902d05ba411a757c41d09de020a72bd74d1885394682e8f3305be40f26fdd0471eea0cfc82049fd9cae394416f8dfa85c327f41708ea505be3cba752d03b05c30bb41708f069d3b144ccc24e87802a00240b74e71b2da655c04193789cdb65b44cb4e6b8afa396a472ce6b11ca3e741748ef89cd73e54c378ef09cbf3d746834e5d85a25b1405e820c9cb7174c9c399d3257139662e985389c970b7c7b88f7906823dca724c18f038a15341c349fb93f6) (ReplayFast.packedGroup 6 0x48c495b83832efa382c16591af1a891c3638689f2a2676724c09512d85960bd2890c16104b20d7288fd37f1a31444604c9812880b63e420250ffa6fe2c4a877c3e3188543b61f08d189af30f8454144e181a62ada24cc4ff08924fcc27084dd093235e2812c3e101ce409420550e995220c0c4bf50b98c120092843c0cf2586079a842c6c30d8a456a834c0f132fd419e54c8aa12ada2a9a827c58d1a19413620083e11bce30da81ed6c916492a761f083dd153925f61cc897c8c2323343e38610a0772914c9a8a9ca06313342678431284540be35d99d0a057093c6789029a60e0d72813c561235e64da460c5c311814096414859324c525ce1f0895907325f823dec3e10f79230646091a712e5408e1ee8d28a03b0f74693501b95424dfc5345013aada35ea401c3e1162506660cc911d22fe200a806d1d52a651486a988520830709d415c40ffa612060c07f49598ad625623dec14b0ad61ef267cc7c7102e33e2802c51f09853fee2fd86712e393fe622484f726f53fde0b099789f9717349cb4c338b8630cc8ee898a9ebf3d7c7e5851f1fa9357628d8d5c99f347cc67c436da08e414c1b6900e9fdb46bc8b14fe3a622309a7f0c05319a93e960a995809f0b0f046f9c2e71be535760a98e5e8f7b0e643de95369a8b5074c0086a321ad33e641c993927012c7e58f8c831f0a2c7c7f08c8319f235742488d4b1f4a4a1443a88531fc6345c90192db297a037c68394ed0a864efc11980f11a893f8e43c92510aee5364c594fe1990633e46ae84910eed35763b785df076626dc4dd8d4d0e6664d4a08992d1a2e341c1ec8d5d06422a3c0388ce5256e3f5cc1595771a7d33e66418cf9163d187e35b86d689bf137ca0741cf8b921a82038c3b30aee22fc37b86f10b925c140668303105620b430f87c723e621bc92881ed03ce6214b7b81cf03a2051c34d864100e13f7e10b96dd0a96518404c818f242e61240ad93792e7e00941bc8fa781da01aa7c8c1d303d93e168fc8c409abb667c6a54cf9b3d6349211ac2350ac132de0f9822b006d320e2488d3095df48743a9496789421a5a248cbb715de12446ae896696cb0aac9974aef92ce12447d38d3f15de32dc0e68d6916c931ae38f838692cf349457789671f212d9e0b0864292cf124459d896696cb67845474b3b8432236a577c7751a95259e3b88d250eea259c5778b3a92cf259c6ea4b3b9f4e34fc7c2873d0b8e320c1f4972d119a205c8f983bf2e661d4c160975319f112463ba849095df07340e98c6a892312445db49cf875253fa487c0cf121d2606116841289231dc458f849113022d9c6a54491963e352c4c08aef139e124468b4981963e3e9c4e78aef13022cec901821d151e34fc683814921d52cee4e78aef16ca26060cb92db07e25394190865716564e14678871f0e2618044c04aef963e2cec5778d4a967735346a58b3b1882273c1f783211f4e34fc6a5926110ee3f1c8f985710b8e05dc9f280df19ca3abc3998fdf19325e6c1da88f7028249527efd9651fbb1bbc3a68fd98d325e127ebc5ad0b5e0f427e3d1f30f8e5d824e7c9cf0ee235327b7c21d11b535ce0e99844939f2edc6a5874b1ae63dbc4e74d739a4a352c7d38d3f163e1cdc0e985c524c2619443a8877102a35cc67242eba0ee0bac7fa4fa78eea3e9a108c211335d3e362e4875291f30fcccb688f89aef10448294c0f8356104a5b2cc0f16ca05b438b95571aee05247c64fc385825d4a7d3c4a91a963e9625c8bb69f3f1a64c9846bb819a0c0c07342f78d6e062cc8a821705ed12e635d84b91f3d3e762ce85ad09950bde9548f9d05ed3e7e2de92231a613e7609681292c163e5eb1e86d692cf4cec64244b99a7e1aec4b385bd1f0a086439e8f9107e6489c912996d0b5e1dc494288770f8e47cc6a684b927021d4c0a08699037e134401f8ff69f23627c68b42f78f6a0bda7c2d33b18813e060888fac9ae747cc3e3873727021d446f481d31ae60f027b9c1d3293d328633d8ca092cf1aec69f89671ee667ac6984f738b7a488c5a8496783a616f41dc8f6f163e498443a8877102a48343e391f327fa5cb439e83d918821dc46a6936f270254543a986ef02821a644b38ce5019a2a3c10e82111f4d259e35b89669ae70b046b94f6f963e1e6c68346bb8d762eda79ec217240535e6362831890cf1b1436186f70de2219a35dc6bb1a492bc60c591b533491aee5788d3f0d763cf46bc4f678d4a64aa6bccf67031e16f47b78d311af20c846208d4d03be480c96d83f5270a4a1410b926b25aa1c8443a887711022a3c8b1920d0f8e47cc41991cd281e33943608ca90a021c746a24f71874e103a7b7cd311882480ca5e856f250a085c683887911022a3c1d3886f10665c143968ce51ed71bbc6ca4f679a623d9c6a68f5b32793d9e2ea86b321ae1bbc68b8f5b255615bcbef4f5d9a2e623c6a64c5198be3144c478c849eb70f8468b4f3d8d7634fc6988d9b1a62175435990d70dde15bc942887510f221bc394865d2c7e666a6cdd9831a9935bec8a915d116513d627a80828d7734fc57896bd188235bc1f7996d031e366c190920b24d6382c1e683870826391c8d7871f04461dc447b877d02822a3c2b79373019a3394165861704b61aec17e4d9b8ee235e66a6873325b2341a6b9d1f32ea61d4a6b7d6bd196e31026b5c7b51165)))) (q (q (ReplayFast.packedGroup 6 0x81e1d3980e81b301a441d87f50282087c01c85790b9600847f595b3306641cc1a186c701b20f6410343438af260cc839883b0fea05042e5983b07b22a74103c2071d824624050942f27b222ec33a842f047f468c5d04207822e044c37f40698072172c2bc80211fd617642898ba523321a0447195932a521b9437093bb040e065c86e8069040616cc8b8960930d267444938fe480d3065c1c680692952009407988ba840f46642e586810dca1b84a94949b0dde564c2bc88e3174a087c01c983320e6081c06c83cf116e20cc207810f022e3d2ca188ec0840f60cc103906f2c5a200a103d073043e144c1ec82070412080c20490dd1e960d0c41596b5318a3b04086903a807312a42ef851b0802142c1158103047e117cac9842f0072490a11fc4010a1608ac2bc8feb0b96008439a823f0fe60e0422e85cb0af2176428995a5111223d4b6981e103261fb222ec7f50b9615e40108feb29365dd4297991505aa2a8a1c0c83b0fea15e47f585cb00421cd42ec85130702117444488f52da607846518721242911762e585790bb2144ca4d97750a5e54a422e99152ed60b541ea85af09951fce2e5857900423fac2ec8513174a466434088e30872526cbba871f149a4a3488e917321ba0194093423f8a1608fc0a0904d0d8d08fec19823f0a16466437783cf10de1fcc5e98b3f1ab6413467647f388020ff2285c4010af23fac2e580210e6a087c28595931536142cac981412486077cad98b5f24e5142e10f84010af23fac2e580210e6a142c1fa87f325b5142e0ef821f080215e47f585cb00421cd4ad9850b02822d7c93991df111149cea9483d096bf0f64363d833216d142ec1995b3047e077c2bc85cb00423fac2ec8ba52332238c9dd84390dde526cbba97a5149a4f6401290dd00ca08541ec981d079f631c396857316bd08fe20085791fd6172c01087350952177c28d823f08be564c21792430d8e08ac0818039a9aa1ab4c758ff520e641c428583cf00711b1e20085791fd6172c0108735047e564c10f86c715370fd45d092da8d8f10042bc8feb0b96008439a823f0d8e564a39aca090b62077c939822a847f2a6c977823f0d8f077c10f95b30b96176428986c707b2477c44497750a5e54a41eb84cd0d6e2c2a363d833307508fe97781df153660ccad985c90af2172c0108feb0bb2144c5d2919911c64eec21c86ef29365dd4bd28a4d047e4f6401290dd0d9a5ad4032821507b21024415882d23e621bc3a8872b0e6a41cc80b90791d823d2c14c84d70d8d4bbe54d9833209a60ea54dc5cb0af200847f58a9b043e077c1fa92db14121fce3f98ba18fea477c5d080fa8fe7172c2ec8ba523321fcc21c949b2eea293254dc5cb0af200847f5840104562a6c93985b114112a6e2bc85cb00423fac2ec851315364bbcad2888911ea5b4c0f081930fda4bfe1c097a919451fb60e487210fd94bbe0a085790b9600847f585d90a261bbca4d97750a5e54a45599915119a2c2c55183d927ad2a8e26683cd065e3d9a54dc5790b9600847f585d90a262e948cc868111c610e4a4d97750e3e1b9452687f3223a0e041c44a4d83c6127c30547f38b9615e42ec851323321a04471871f0dca44743f940d9949a2a8c54d80d915514bb61f183a733da430ccee92d7828220b429e919910de5e1a969c39b074e311a966c39b074e33ea953c39b074e2a527b0d2a72d8535866b08da51ec231ba8eec1cf2b26490c42781410dde31248ee94849a6f0e9c69b52c1a70e63ca5e9c7d5218231120e7c3b30df6073c0a4859315662f4c45690daa57b0504bf384bea5531c44b6952a7a41a630a94ac32727754a4e0b388e2a51b144cac988e308ba5e7290dd181105546e62e481cd07c6486c39986ef233205048dc527f82ba5c52939c5cb0a26126c1a1958729ee45fa8c0c5c90f8e47cc8c098faa4e31acc661d26732cd259e36482cb12cd176e2ed87211985499e24f9593085e0574c89520f892a483a7cfc1d30b921cdc1df8f9f0ea5498e018978089eb107420f84f4a4b71c3cbd752598d522bd290fc42f0999487617381ee839344140e48616a42b172c8cc88892b4a04d41c45213844a449a908d211151d46563779194a423678425c520f89ee4fca1d2c149074a43bc85b48518d3a034cc32955d0b2221428fcd22f187147de0b188e2a3e30f34ab783d2a3c705dccd1439987c20e6485b51df980643128eecab30f75473e3e391f3239e4ca2809d0131b554756c5c918d21d621dc210814123e664ec29b518d819e62e4cf088770b22212c8584ca3a20a4fb218ac5130b22124c18a85b28fb310dc29b41ada4c221e49288875241a4a7c2b883e1073205ec3ec918d06ee4824c088373035a050c6514ce38b3e072c969412599c604928e6c149074a43b485b4cef829233ba8dfc3dd1a4946c6022848aa34f34a43cd8d0aa2774e1c89d5193886a14da427d593109e490a8c6c3992ae908fe04185dd047e4f64a54500d8b8640326b5d915273e35aa4b0c961023146060a081e6a2ef1734c1541c1844a062c90b96cd01064a940128161038145d6c878124a2cf167c2d8968e9a8b16bc8bf86971a8a185a8adc24f19e20d74c0081610cd6009404482bea2a306f48d75029a0520d7a8a2c32124620e0cbbe8e0b059646bcb38514385960b2430b80251a8b1c84b2549f38642) (q (ReplayFast.packedGroup 6 0x10840f8857900e2346cc09806d0d8e0ec437f96b71a5234f4ceb92e72216228c2b985431082043c23946ff997608e4ceb46c7a56234a2038d3c31a5100e6010849902ca2e942e592eb0e121c440f894150af201c41cd83b11a36063cc09918913923274b5b973700721102285c72108b901c6038838c893307c41c692ed1a150f3e8c5848e871b07c4010821b188907c6010821b23723d8461c8021282a07c410d85c90b964bac37791db07b241342e592eb0e121c440b285790bb2144c0c783211656604c93587ed231201748bf41f1a372008410d921314c246e4010821b03e20e9c61a41f18e6646e4010821b282a15e428981f10e6647f42e485d90bbe4134103894b12fe063c37d935f237a15cc45e88c3118e30f4906886f10664e74a07872b1ee21b0432e83050dae305435b9183293223d206cc6e50c4d00e619085cb0af21764289917f079e282497f4021804200e459199eb1a510086010838d0766036401c8c4480430e341d980390042087c24c850b1a864b6c2e58579152626bc11f80cf0e22225ca818167086a34f4a188e888a174aa4c76823e893300e468d838d0b9615e4a8d882d11510e3601c8b2280e30f8cb8190b725ae102201cc02100720e3403891b9073367ac61c4071843e0ecc2bb88bf0dde46640b381412a0667ac2e485df13422674542807112fe12642178d211212033c45688cd03ce1cbca0783990f65126654285770b9615e468f87c100ea323c0d2824f0f16513445b9590871b00e439980690ece2334c628b148073008401c838d0aee0ecc2e485cb0af21ccc8dc9935117e64b461b894b135e1bbc1ec950311ea10842858c3f10a2309c91882cb05921a7c24c8c148a1746640b388f507b226bc4a585cb0af2176428992a924860f3c50887c1182912663e08a11086a126430b44a784ea0e0a24cc5790bb2144c3378453090e4e7421b911c879f0c841c1827504e645fc651438d804200e41c68577076622fc37795030842106c399821f0b92172c2bc83cf047e61b421a863d09322a2c54488510f8229d4bf98a6c89330ecc2ef81f105fa25fa1e7c577076622fc377919902821cccc9699350b92344c6bc80cf1212079c45688cd0f665bdca0783998d321974b1f438d8aee0ecc45f86ef23320504a81842108361cccc969935043e4aa4921823f0802265c6888d790e6a01d49ff8d14847f077c2e585790bb2144c190819707ea2cac3f681c98e8a497201cc03923722b7201cc21f007208fc51f83b10e6662a40ef85cb0bb2144c4d78b1b11fa2c4c576890906420fd496d938507061e9c46680df0e421c7c13993d70392100c388928931ce03cc58e423f947e55dc58d4039843e1cccc5498ed255215e494985c90b9600e48ed93d731961bbc46688d12332490c8f9918110aa057c4da8699272e133c24f849d047e290c1fa88f5126908fe17686f1020e23ec47f8b1909322c7201cc1df0b9615e42ec851307b2200c73680390642065c38487ec83e35c14066921a8073077c47e8b130642065c1e740218072008411f850b071a07c4cf58d6083e3008401c823f0a160e3410f99eb1552369481181f0871b4ac45a4423f847e073c1c0d9eb19f908fe03485c90686476cc6286fb164d01a61ee8b14804301a42858021047e311406cc577039a5edc1f186ef315648d2010c0690a1600e42e5857900423fac289821f01b21bbca8191992b4a22240a0823f03221bbc0ef85d9216e0e641ec8d1b1526350c68588f50f92033c3f68f190c7a0d14780423f80d22c8a06cc21f00d203620f8c50b071a47f44158593338903662858b230aee1cb454987a51a1501a603480d903e21becc1d820787c630d20f8c06901b258b403480d930760f8c56e4069840e172c0f8888900d260ec1ec90c52a0608fc21a85792b4a077c10f85cb0af200847f58ba112d23f5c5ad423f847e1bec0348039043e0e04a178d011a063a3c5404381847e1bec588423f8b9607c444481910af25694a81821f00d205040ef80211fd617642898ab3307620ac45687bb07b2103c97c8381086a08fc1e7c8f50fd908fe7929089022a493452141f180d2050410f80390dde2acc45687bb25f207c41d38b2d210e29020f8c06902821bbc559834307b222b429797752936087c01c85cb0af200847f5872b0cba07c496d823f070301a40a08ab3115a1eec97c8381163107c60a086ef156622b4395865d06860f643dd92f90a5e1fd40ef85cb0af217643968573079e468c253860b30da18ec36b848b1076087c2e585792312028470790c503e20ae21e7d24d166d0d0e46693d680d3077c2e591990d021d1437286e100d260ec1ec83d080d34e14c194039807201a41a1850b079e050495890b707c631ba1e7c3430a1600e48cc959320461bbc1e7450b874e1e121e7c38d105a21bc1e7434380d200e406c850b028260ec1a186fb2dc90d0e1a1922f23ba46e4571450b80d203648cc95930dde60ec50883818ae622fa06cc3a7076646e456f4069807201a40a080d920460e041c6c40921861e121c0c829105648343e392fd0ecd0d0e9178ab3115a1eec97c8b271a6e2d0a06cc5790072087c034814101b20d0c0cb85cb0a260e0437795a51112076c8ef838d24f111762ad871f28310e3696a8387282e1c7c3a44381a45e2acc45687bb25f22c521a1c3d93076) (ReplayFast.packedGroup 6 0x33418181cd07c6039cc218587312501a636e88570b7a4a1491188811066191c5828a4500d2610a42bc007080208cc36e8b0d1496033418199d7168e480cc3a8b3d23f620fe2c390248dfb1bf4a4f81cd15b91bf657f86dd8dba1bf43dec5bd24462c5237ec6dd000e2d1c0e997fd0e7a5b0c1ee92b1166223341d8881723e62bec1df824f05823e7caa48b688dbb001c20086dd045e1bf43d5c14f15b91bf63089285110220cc43c886f10ee43dc2de856f0dba1eac3de874315ba28fc37e86b507c62c4457a982d06422c7c8158aec8f7b2b740978b228f571844942887515ba506c58946dd83be001c20086110ade4a1443c886f0dba0fd437e962716211bf61d3935f25461cb459186f3963e1bbc341c6b50d051b76308928510f221bc43a920d0ade200cc9e876b0d822c4c59186b507361cbc33fc65d0dad191e3089285110220cc00384010466480c01cc803007118460038b208933059c2e89526807300e42044155800e0552231c7e515c1105e37794a487bf0f8c0e6873d0932675c3e388171f220b7c1df431f813e438a02ac50d07c607341cd88571232493c1ef867f0dba0152137c5c30b8e34fa07fc32919e103864ac817b0f7230cc94f84152b760c7a065c303161d001e3b780068043170c4844007800e04bc20080cb33520f8c0108941163d032e003812f1526032c07f85c3000e04bc1378d2901c21262137c007025e675c69440cb800e04bc549800707c6073407f85c3025e40bc06583b10ad2118c1378321193a40ac678987d10b21bbc0a097bd259256d436080df0f3e4a446a1426f800e04bc41f8d0a8197001c09792b11a52001c0978a93000e0f8c07f85c308c604bc0e6883f1a1640bc19089c71396032c11c87ab30fa1bbc0a093c481ff0084483800681c3228c3e381071f21032e1f181cd2dfe600cb83840d02fa060437986fd105220ac90697bd25921f1c3b3864101c2032c39d93b280ab215c3f98647297e21bc2b4872d0e5e03fc37e8293082e015411b87eb04dd118e003812f1a364714003444d819e0f842e185692ff6445420686f3105220ac90687c7109648243b585930b1e45a480292d086ef086cc1c431f82960ecc2e193c533d615a41f08973289205ec18f87b90f165b3c61988cf253e22dc904876b06ee1cbc39d86410526118a0e0c5690df21482003c83f0382001c2c0844d188a2724685860906e111360038581038200845498d4d188a170c10d844d26c64744694814111c511362c0821b24ae350c0678d1b07363bca003c00700422c7c2e18569038220fc62289c713962c8cb66821f02960ecccf58d49278a34a49018d1b07c225cca24817b063e1ee43c596cf119e4a7c45b8449089a1d9c1bb93fb0e760a4c9f8400780422c7c2e181c1107e184454989c71a162c8c0a583b333d64f1469486ef000e1eae18182392fe66742231c46327e118460108b1f03822c8c3de8d1a838318443d582250b0220fc01085ef0b3e0704cad83852d9a147404183d92dae26e41b88d06870b31041c28927876230520e0c581044a17bc2cf840103820fdc28e967d2dae31020e0c1c12dae0f649b0904c838331042c082250bde167c9fb89b90382341a3d5c021163e6754b6b8069124e200a308c98b14360d9c0c787ab0c121844b6b83d907ba39b4c588c388c2316040108c411a4a086c30896c28f57286c9b18a6126c6160439985c9107e00846208c350ad20e1437c96d706424d6c1d8889f0a42100c60a88c5028261f43d5886130266034613824d00da30f40668469023d286e3998021143662a468b92ad1a19286e39980213152345c61b89afadae0f649b0498b8e6617240108b1f0ad20e1437c99d52dae4d6c1d8889f0a420f64034880308062bb446281411aba28fc56e92db06421eac43080df30fa4b541268aff019a0464036846d2ae62c624a5d11311712506c528b22924f667c56e490982960ecc9e240078766052c2e1856925f6103c0ba8179105620b49e287c721ee49449d786fd03ce1e9c0d2846d000d0706b6d81c0907f1dbc010883f2472241e0978d4c907f20fc1d38021217a2a3c58f876f1882160411285ef0b3e4d7469f851d07b25b846a6483f8ede241c01083a7217a34fc0678b1f2ffa0cec38b883f043624246e98da8907f0e9c85e8b1f067620fc6428c5126be227c2b988c5118e31ec3e6883303ce3dc40a08305301a3082484c021074e42f458f93631eb9241e1d3833b0042173485e8b1f0b0217bc3b7821b107e3214399889f117a230c463920d10de20cc3b2872b2e0a1b0432e861f186124169a5925891c749b4b6148bfaa3a0f4a11ac6170e4208d2010c76f00412226a1789869083085c48247f387d6530230ad2a73041184e30986148f933bbcacc44bb8c32380a215c4bb08551ece1ab97668b7f04842df47a78b86262a3c6c49117e51b1e2be91f682af16844a0412f8e6617241f193d7119a47cc3a986c7039a43242a0878d0962633446991cb03f2041c3e381eb00620bb40579971025e4684b6b8156863f05ec18f47a58aee4ec20d0c57303411e1601198ee8e6b15dc50d46ff8b8a1eca363c5c92e3d195e1f7865689330fa4a7344738b92241a1c6c39b30e507c62e496de8043008489340719a525ff4685403987362c4a010c02103e2484c5498039071a008424c8165174a))) (q (q (ReplayFast.packedGroup 6 0x1c41fa996d25b6037c0ef83b1074e4a1444087ad10ee1f1c0c585dd0c12322c11c8d0b121e340c18a8cd7023a258428485831a010c563a183f532da3cf496d81df07a20f4c19782cb00c6395411a42398c124a1443b91f310ea214cb8c97ef0dde144c2be91d511ea340c92185d11a02490418a8ff3087234142ed8ca280e316f4911823919fa08e4942887910de15bc39686ef0e5e220441988770f8e21d490685bd2446434c85e935f1ee21bd41ec91bf00e225cc542899d134215f42e9970519c6491466d93a1028206dc35a81e725fa04443b291691d8d08e62ca8f3d04722a04942887910de15bc39686ef10120c0c66b87a91b2a113468185d3231a461c87547a9931a2644942887910de15bc396872f10ee47cc43a920d1a164d4ca0789b50de215f48ea8ca0847316541fa8f3d25b608e4cb6920303be4a1443c886f0ade1cb4377872f0cba177485e935f0c121ea45478a930a2615f493f85d30e8649142d98393304a02ec66047a9a50a22044198f710ade42f42ca8f3d047221e4437872d0dde480c397865d000e100418187770f5233942be85d31cb6241c92247a98e861824942887910de15bc39686f526be42f41fa996d0dde23d479e92db03be1cbc43a920d1cc20f4c16586b5046a41dc90889b7137645a4bf142398472322c4a38a8084734a1443c886f0ade1cb43778881106642f49af8f71047229b45478a930ba611344504239928e08e49c88683193116562ca9285110220cc2de9223115234322cad2cd250a220441987a90b2a22a4207830315051ea69428881106666041ec84088b2b4a1443c886f0ade1cb4377877f07c2336467d90bd26be3d6c3418d1a889b1ad486b440787c23232202c73922d1032e8098d96802f00e40c58007002e0b6c0658405042e485c79e89c3203a270469396c311aa20cc2038d091fbe63e49918c9a880f001c4e083a7080d1016065818b000e10044e399d71a4e4b6c06f80e7000e271c5488d09074e42f47b88d4b105620bc2be87c70f522582065c2db0316001c20090ed01960fdc22682171386560c10980ed13823464693839b2ada5b0c68488d515e220cc202444d8196001c4e399d71a4d032e00390ed05b6062c0ef80cb2db6113410b921713864fdc4e08d19004a0e6c0b098490b2a63e464d894b1a75113600390ed138e3464548839b019a20fc8fe40cb800e062c3d580cb042e485c4e189c11a12101e85e91e88197001c3d590ed138e101c414920d0ece164c2c380cb1521005e01c8007089a1f4442088ef203a23c410b9a0126b25d944e180171a4e34ec64d873d0cca0ec49a14017842e062c90b89bf10ae005c7ef49c3810603c475748f1800e00e42268a9091df062c2ee832125b63cf41fa926b2efa382c53f88f111de46bc4dc916290831f44226818b000e100487689c307ee18244bf89c11a32349c548884107361cf4b618217242e352c46a82132b064de495285691066612412c9343080e326c7348ea293871f44226818b000e077cb6d860912fe27045488217242e65fc9fb8857004a326c7348259069d215e04c9849320e00923e8c44d0316001c30489c11a122a441d390bd042e485c8f4444d800e1f4442b83b1089a25fc89e8c9a937f056c19193ba889b215c1d8844d0fa2001c4bf86091382326c6a7824f1372407469393d719f223324dcc18b2db60c841fa977d07060f347fb975c90af11343e8800725620554a5e8d268fa3001c3e8885680c71d0c66987d70e32448c513867100c60ae211ac18b0bba08d242bc0072562349c2268155031617740ef92db07ea25fc3a1982f0206001c1e983d105960cbc3048d09217a398411a8d4a8dbb1bec44f444d800e1b744bf92b1000e349c4dc844d02aa001c876860903be1d0cb1596db049e062c2ee8ffb2a920b24165915b06520f0c30b91b728163994335917d22a22422226c9b9000e040c3238a4314f2001c0818647148643b4c0d8d19080204cc00381030c8e1034414920d0ece1cc49eb882d10de001c4e189bf1a9615a422688570e59290e876981b148610324dcc0070f564ac46938a451372001c3d590ed12fe47f42c98587081220ac3e381ed105248343b586c12652214c2c780070e86077c35a9047020e04546a085d52fd207546a393f31a752a2e75b81051e8d291600387ab21da291420449b9800e040c32389b8948b001c8768a43905248349eb8d4e9483037c9df4a1b83ba08524b0c0cd12c2079a4e5c72520b1271e1818a9089c3033427049b9b036411a4c5d4ad05f925ce4cf8609250a21dc87b90d325ea0f644208d24851306dc14449599b2a344a4a0c293202d24662e892ea9213093c15c488ba50a2204419888b1ee2327a483c1b7057d238e06f890e916f002c6c442358afa174c216823490af1bbc6698d408f7b001c68c47ab874e0e6c6ac46fd800e342236ec39b1a31191ec0c8a908c23491c89f40698d661b5a01cc401000e00e411787ab00d100e600380390f7a2c8201cc5dd00d21b7400381df00720fd496d80df01e22c842b7928510ea21dc43c8b1d10a643dc437861116220e9c9af92f50e5a2c8c58f86ef0e86144c2e985b3092653147f983d7163215ecad246118802039ea5e87768073200c30892b5007101a60738069147e4a1443b87c70b7a1bf2073c069000e1b745868a4b15d2) (ReplayFast.packedGroup 6 0xc84386914507b2092a203c12f19d1100e02a928510ea44940be90c1110220cc98a8c8c87bf4a1443c886f10ee43dc2b791e70e5250840a88dc8870b0c848154315a27a018a11ad12d0c2d05f602a9285319e005c61c8063007205f40038401046a063c190831507b265b4935977d0c1209cc7fb917f2c4d0c560318055250a21dc87b87c710ea48342de856f002e00e4c9e87670b260c5453c8385184e182462086bb308a29842ca8c3e870b0c84af2941d14f2063cb6d824f20564484aa4895d12b6450a18ac017188908d600b904d00aa4a144408833002e10241cd8c3682fb005c61c80630566015400b803902fa0d9c0c78321046a0f649358e6d1c165df43048c15235e14ec73e8c27038a27cc0b283851889092e031803906421c3435a8055250a21d4906876b0d82063cb6d887910de15bc39686ef11ea0d841af8161047a0be47779142846b015494288811066005c493840882fb015494288811066005c82689ef0811018e11a817d00c6015499d8cfc82fb05f411ac063002e01549428875241a5b0c61c40c984a60bf2031c24b046a032401c8055250a21d489283e31c9a037c18a83f900aa0324942887533361b040318039031e08d41258315224a0f8c72680df039a07dc2a18743110220cc43c884510ee43dc00b8007080208c487d898f0c122a04680939b30861dfc2848d0519ae4a4435a8d0312ce11c42168d06862b4a1443a83e30802666c3608c8b076214ec4eb8af90cba1ad436b424b819208d40978d0a846b03240beca3100a904762be91332575032608e80c900aa4a1443b90f725ea0e9c43c886f0f8e21d4906856f002e00e4620872d0afa174c39786ef248a19742268141184e079c97e80d30eca30fc36080688193005c61a8055074e15bc00b935f1889018e02a928510ea449403180c9218205f499d8d5082fb015400b967d21a5047600b8c3480c7018c02a928510ee1f1c43a91250b7a00e406481cd218207b41f192c921a6656406f810707f22a52064c055250a2204419801725a64134204406380aa4a14440883310f221bc43b90f70ade005c454888b00c60f8c2018c19188e1cb429d92f512da1bbc6158c5f0d06318a031d285110220cc86984090762327a02ac235007205f403180990192047402a818f0a4a092c00383150b860f7c693424b92fe00e408e817d0192018c11a809908020a141f1812f002e0b6c12782bf07f63b247ff86d50da64244125909280ab04bc003843914f201549e18d1880ab001c6bf80551b4d08d6064823502fa00e408e80630c12026437a83212bca29e40e68007062a15a42e18595080e10f469d84171a81165619096db0baa1acc89c90d70dde475c0a0911106ba0954b9f44178846403484b8ecb028211bc20b927a81ff1c1c07f4439800e47146cb4063802e001c200823102fa0324031913d000e43a47d74063800e100403140c981920e9c37e442d831e1d0c289857d122a10b42ed8616819300e4064811c862b001c6a5417d82fa0ec40038c9a82fb00e408e8439238a0f8c0e68017000e100495891fd08125c0c85b8dcb0b0e1cec39c8829105620b40b9853d02fa06040a086ef33364b243e3886f292607b430d8641006202bc2ca8fbb0462262493d83148deb04bc0038d4e8873047401c80070872032606483e3039a001c8fe84092e0642dc6e585870e761ce4414882b0a7a05f40c081410dde666c96487c7292619040f6861b006202bc29a86f52472277c4ee93b28deb28a451593b28b2b27c44f640c987c604bc0e68007146a28dc6bd923933ba67b46e58dd50a7a0504377857d0192491c6e74439874e0ec46554407a8b2603218acda1269a32e211ac235023908e60038c42846b47143de411d800e005c62140638462610462140178072005c2de922300c604741d8839b046a08e43048a85133e323c7ef8d0c847308d408e839b07624a14440883310ee1f1c2de92230316323c686823919b6033465481e70a120504c1b4239847208d4031811d062a408c2de9223076244f46474315a50a21dc8f985bd24461cccb8c94f50dde46fc2be91d502ca2fea11cc235023a0ec40319285110220cc2de9223327a610c6478d29227a336a11ac11d0736018c003840104720c541ec8234862b08e403196db03be04741cd83b1031664f43048315297a265c64699a715050c565498f3d1a3508e60ef811d07360ec4031928511021eb443b87c70316040c11c83d90806502c06f890f02aa52f43a184071a260f4c2ea80b9062a3364a6289ff12c10c5612787d72a0e45f211cc11d07360ec40319285110220ccc9e9843047252f4646913d19b108e63048ce9139232744dc8d1a823b018c2de92230316047411c877f07b20f843048a85133e343410b9217137e611a11cc11d250a21e4437856f0e5a1bbc397865d00c616f49118809060a0c0c6478cdb049e5ebc15f81b71f7504760318007080204743bf83d907c208d6cc080e715050476404928510f221bc2b7872d0dde018c18283030efe0f840aa874b297a101c66c807112365eba038cd1b12b23362031c5bd244601c41d38cfd00e20e9c2ca8f3d1502165403883f532da4b6c06f8f3d03be0e9c9428875241a062c2ee811d0806664c181860904721d9c66b8d0b0b261cc4cf08e6f07a20f4c681832f059608d4031411d8b2a)) (q (ReplayFast.packedGroup 6 0x4bc3518071002e0ecc0aa81dd05a227e20aac2152d8a27e2097c7211001039e00b99eb191d038600b99eb035a3432063c05500e2005ccf58cda80ab01540ef80070802039c94288811066005c1d9840f060648a41ec853b10f2494443b90f70b7a0acc038819d02aa1d0c1e994c51d3a2c7c0a594490f4e4ebc7b48a83191a108423695591a2101561dc833b00e2005c0038401035a039c66c403980420604003840101ce0ee400b80071a3243b407040218042005c1d98039018e48a402a8206818f005c1c08071250a220441988770f8e21d490688790b7a005c1d9950d21a605243cd83151ee205cc1ec8f69275e4bf40f381cb0556085408887652d8a378c66d95531eda5ec47524039804200e461a8055800e005c0ce8401045e4a14440883310ee1f1c2de83b302923dc47b481e700da04440968a608073005c942807100aa00e40038401033a480c1198cd70a760fd40ef85dd10f221bc0aa874319165bdc097928510ee43dc2de80170766067458f8e5f0f4e3da4210846d2ab2340201cc03919f501560ef85dd250a22044198877100e1f1c43c85bd00e2005c1d9819d29ba434c0a48f71163e0f647b493af03ce01b432e81550e863a74a6283d706260d4412282bf2d3d008600b800700420e946294021802e06740038021018e097402a874307ea077c03885dd025f531c74e4071802e0e5ccc6801704960e64003817502aa0e5c0979167250a21e42de824b00e2005c1d9819d02665fcc8a08b1f07b2052c9d792971ed20aac70b4397872e0f8c1cb8401000e005c0ce824b045e053c0bb81cd02ea05542bb83b3336e62949578141163e496c3234397849608e20bac401000e005c0ce824b045e0f6c0a78c35072e005c0ce83db020616f40aa82db29ba5ca458f86ef0ba611340ba43db872e0f6c1cb824b002e0ecc103877e87b74a14440883310ee1f1c2de824b02aa005c1d9819d29ba478c0a4879b2e523dc458f8f6903ce1bbc2e98111089a29921cbc007049643bc00b83b31a12052485b4315a50a21dc3e385bd24ea005a010cb1f00421c04684424b82aa1ad40388197002e092ca5e8315250a21e4097886f26925bdc32e83db07be0f6410a80e9072e1b5a1efc017250a21e443796f70cba21d4906963f0ed50f6e00b8315250a21e443796f733d6055412586b5025e4d2443b87c710ea48342de8071297a065c1d9819d000e1004119820f07b24a5c3b385930e622bd458f814b33123da408882ab227a29ba18ac15500e2092ca5e8181800e060400b424b82aa01c40cb82db002e0674003840104960c541ed810302eb005c942887910de5bdccf58881106621dc3e385bd0766103c67e899d134254340a4817502f23da40f381eb055600a40e8840287b7005c0ce8007080208cc00b99eb250a21dc3e385bd076648a41ec820f19de33f218ac401000e005c0ce807102aa092c12ec007203a005c00399eb33e2357a125c6b5032e1d0c1fa81df25b6480c59583d107a608cc197832d10fe0b2c4e180ed2aaa0094128825d0c2e1c84915838b1c761b5a0e7d4b319f90606cf58d2680e3005ccf5807082fb093c15d412f802e0674377870f13aa2c7a070c17b07665f54204407182aa04bc070817d1a1a0b6c3a5801707664a1443c886f0aee1cb437780712dee19743a1887721ee16f40ce86b515ea2c7c0a587a727ba3da42108d1100da122a0bec33b035a005a070c33b02aa005c1d9819d000e349c68c80e1163e04ce3878682825f005c0ce81550aee0ecc063928510f221bc01c8cfb1a1a1cb4a6e86f2818f005c00391cd1a11018e1298ffa80ab005c0038d09039e353a01cc97d002f05f41f1805502fa4a1443a91251c9a037c01c813307f2005c0be81cd00aa4a1443b87c70b7a018c06383db150a527c66d40c780aa4a1400b817d039a21d48928e4d250a220441988770f8e16f40f6840b020e488c542406382aa0c540994017849605f40e6805500c600e4099928510ea4494190812f14f20a14304887910de21dc87b87c70b7a15bc00b9845293e54440f684b902820514063902924f633cc37783d928421ca40fb841513c20604c4c999b0e761ce432083df0476237c04c8ebe802f05f412581cd00aa00e4099928510ea44941f192c903ee037c2a183f902fa04bc02a8063007204cc942831514f2339443c884510ee43dc00b8007080208c453a8b9d2a1e25ac66f8ce1019e5d3c7794403a86a0c2a125c12f00aa4a1443a817d07c64b2406f8133224a43040e688770f8e16f400b8039062a3f8ca4f83f9150504be01c813300aa4a1443a817d039a21dc3e385bd0496101ca4f812f07c64b2454980df07f1092e031805502fa07349428875224a43041258321007204cc43b90f70b7a15bc1c2987d02ca366a125d3371a3504ce125815502fa01542008403026614ec99d8c8e8807055416d86b5049605543a5817d00aa16f400b840107f6100c1d89223191d100e94288750ade60c44ce89a107c66264ccd89d7080a4202125c40300c60c840aa803914f205f40e68055250a21dc87b87c70b7a15bc200824b026614ecc228c99192a40a435991310999092e0aa87430806018c1908039031e5b6ca0e860902fa01549428875002e100438691210d6a092c1d889632286666cb4a86c11a89092e03182b30072100c0c78155283a) (ReplayFast.packedGroup 6 0x84069824905b6144c2e8853b0446104c16d969b2aa653141e242499b9e375c6c84213831243ca0aac0e10ee20552103c0d91885055606c8021074a05542708ef482ab036454880d91a9e00841d2840b01b211c406c8d090b92008407080d9040e0554124849082ab03342be99fb257605040aa81f10df60f642fa996d042631b2103c0d91886038406c8206874b03641d2894900420384205843d039a13840f687cf118e0fe454c86dd15790fe606c80211a9e07343999865081235d21d2c0d901c2102c21e81cd04320e9454c8abd20364b1424885d107f10e9601080d901c2102c21e81cd019a0e9424885c303da1f3c46389d331ca35ea239c73329e90e9601080d901c2102c21e84731af60e9428e8d968a7715f49c399d3336511ce01080d908e31024684443d8432310a205c0d916410f7e24d885f24f1038607080d98eea0362124c1530381036601080d90ede09221d2c1cd2836102c3e28587293d092600b99a9000e09241d28dc70e2e11c21d2c2db0492105c00b800725820e9477e8f2b087a35b46b283df08e510f60038247081236f466399b90a0a370c4e68db488131bec2034249802e073400382491b8e1c5c21e8409258a2a3a21ec0cd1e65101e96184728493005c2e682db25820e9406682db000e37dc77e8f2b080e09246b68247198d09261248dc309fe36d433a842f339509269cb849b0da20924c5384f0880f07342e4873308e61f143e78799118e2bba1d2c1cd000e10245589269080e0e9206cc021002e1dbc06c4417800e10f206cc0d9000e371c38b84171fa911c60038f33087b03340698aac882f001c10d8c4b18ee5afc63a40d9a24e001c10d822514ce03343b780071896172c63b85c90e6607c437d888f0ea20f6463288c50f9a079c0f681410396036431391990dc60f42202c6c719850f7e34e86fe842708640c592a0830363d4109402192fe0f7c94e8417004206041ef8775087a05240f98e57080910f66a7814902ee0734bb887b10dde1eec6ca8b56882f00849748180882b1eccad243df83020f7c070440582ee0734a8f91ba87bf001c67f876f03750ef60e699551a3106064bf8415004206041de956b09210ef620a81810042105c1de8d0907be11c42be853b039a349c39e83e92e5a442c451981f085a23343e28405067e205c2e381e7077e0b0422e82f9020e1af455b43df88e215f421e82233202628c95d814107be442c46588ab1b9a249466a43df9b5632e41ef8da0887b07342ca83e9087916565538dab0b921ccc37d875107f223142e887cd2652368a29dc223314625d2238d7a70afa5e2c2168395075635fc659910b303e4b9c45187c5067e05cc22e81e728be041c83343bd968e1cf40e683e92e5a233440b83bf05820ef459881f116d210142e3997516c1105e20a80210302105c3b884711ad2342428ec1cd1a9e2a4437d83f9113e174446288371a8111c6684978f085a0e5468c445d9aee3eba06cc57d01b110f60f88d4e887345fc01291052ea9036606c9244885b3eec208906e882f0604590441583020382207c347069a0dca0c0c76f0301102e1f5924e881366a454b4405ae5a233c43788cd0f8e073497388c924760cfc86d4403800e34ba0c0c0210eea06b40038181002e34d40038403080a371c44f88c510c24bd4cd48a8e880b001c9098a868807073400384050806371c44f88c50f9a4ca498d8d3e880f172c1fc44038b96100a202c007039a10146e3889f118a1f3498d8d30880b1734201c1cd07f317240f886fb07b2227c07388c5028248621efc57312d90f6e88598c2874b2cd4cd48a9e8303001c69a81cd000e49a4687402180421dc40c0802087330e64538807915550e6603a807319790ace0038d1c80430acc3ba80211a110e5e88288be866b0fcc10e8334870306acc1f402180420acc3ba94111a9d0d4637c88c08687001c6984315800e34d2159c02104bb06ec0d6424b8e3e0cbc9c24239aa36233a0ddc007282234d2010c0210ee206ea103c2072d7a349a103d56d1a3106ee01081818ede03820bac45d2e810086010897e81cf15f40c78627248a1c7c372838680ab1be40634021804201540738b2101c2310c0c7821907e6489ccb692252b0646d419a82132f8209cc0ba878519a263d4b0281bb2efa01048d682bf05b21b6a0bac57d288663d2073cb2102aa038202ac05501ce05d40d68181186906b60038cfe82eb05d40c08c451f06050437d91f88303089c0c783f311f250543c24175800e30ec0038d35043616040f883d9244a17ba073c775002d0156073805507de089c2094055a6c60152073c017337a2b72010c02101ce3464684956d1a4d039e073802116420556b5e8c4281cf0084070c0071a6500860108775000e03840738c5918ca55b462540e787ee001c28e81cb1a1e3474ca08cfe81c3001c5a08b292ada2cd2063c5c923b501c61ca90bc80431dd40108017000e484c67f8d352d7e34c2010c775002e008402ac007187500869b083d906ee01540038d2d19fe34d42e386fb004101560038ab103e22a5a010d1cf0685005e58b8007802e001c0bb81cd07660f8c8e1400780aa001c00b819d0802008411783b3199648a202ac021047100e682382e91fe90086010803900aa0cec00b83b3000e1004063853b24520f6430480e1032e039ccb68777283a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c0456b839a05dc2b54a8ba872132a544d3fd1b31017e02f90d894ff4cf46c24a71add2594406e49b78e7a0efa38ed3970da21c72415c9b71055271e00389c694df51d442c49bb800e26ea533c14b162d291e0038bac8ad715acc86814b246d06f6b5a81bc81970504065439b87362c0a4c3c5d9174a261c23e9184948b001c5db4a4398ea001c5be4a3994ce001c527425d98e2001c5bc419f8a1a170449386f90a42257412e819f117a231443288612ae128de4938490946b0eb46b34883833a220a518c1cd18c928865108b549457044408b8f3494533a5c7d982a51f29289e39e932c9443367ccfb8d8c941b3a647c08ef293f32a3c3808a9693e747cc4ae49f1a98a16ca4f7d1c1306927b6003985e92c710044b14595800e16524f0c0071765277e21a817493bb127c8bb49d987d65d624e9cde7039a43224e4d05f1e1e044c75c49c7978a2eda4e0c00716dd26eeb6b8bb693733f6c7db81171d4126de8f998088a4315a437c85c10a4126d61d9800725622eb24cbc76f12e526260898eda92eb220c51148518b9221424b9c007177525ae1f18b6e92c7001c56c8cb7157d258658f878c92bb1704a7a495badae2b524acc0071589252e27984f10a96166c2f74949800e2e0a4a3c0071761249e2e086f90ad25ae2491c56904b924463328d2a91f3117c33b48c782ee15c49f243498692231a478c5fb0c0a1afa477c68b05e218dc75848df82be3a52171c2e31d15222e445850309f236ba464c4fb0a0e3702463d09d1d9a11b484b42e39d660b8c75348bf918e22fc46448cb85be3caa463c8c71dbd23267a3810920ad228634588a11125231e786810f1e55230600994f0917f04540838f5285a70fbc16942e99c6a39541748df891431d0c58540338066395244dcee91e52147c799488f851e0a4c83a46ff8dfe3adc786811320ad222e6d984f71b81218e37097208dc71b8c82c9047055a3ada35dc6bb1fd23adc152905890bf17ec2fe969d04fd215e1178fd090830b6c16a47bb8dfa1eea41fc5b3078a02f4868483780ea3a6a085c10b1f5d20be543800714a52066053880980b64532014c04d00510a567818f1d052a3a2a400d15d0e1e515a3e8c59d22d51f3e2cf94708f8b34cc0038bb88f7b283473045678f0a467a28ec5670a3a28fa1a4c349213211bc765434988d211ac767433d867a3fc419f8f62867b0cf41a48f7a84fb09f413d85fb0012098a3cfc79f18890e462bc83908f772a2c78647b1813e08b20dec1bd036a15823d5c0130016029a3d4d13f11361ed23b9cc11175d1bfe3b986fe868b0d145fb47a185b60b4a3c2c5dd332d1dfe9ec82148ee7045c0888f2a8ea3192431886768e7758f43489609323d042e0858f4081cb00f4b1240dda23a0e2206dc0e516dd014e0298b968007036c00180dc805300a403f47078df21242019c0331bf11bfe74581151d991bf66f68e8b020e3a4237ace851cea147c70846f3a2aa2d72085c10b1d351b8e3718ecf054e41d2371c2ab05523b0235dc6bb1d4e0aac80046bb853e0a7476744b388be110206bc4b317f1035601487a10f2a1aec06a40af815e035a36ec035022a12d4a5a80dc81af042406b46db855e598a35dc0051245035e23484b50c3a035a350c28532491a0e5288ac100ea2e32323c5c50e661a82216c42d15a9189e8af914a8beb2ebc2cac3dd1759161e34998e88a53291c5a5807715e51476544807914d910f6cc88b96885b664456c40e594a603945da440b958a0e845d544098d1658248d282d8868b1be43c64335819a034c55c43338d261d2212ec733144107be00385c70b9236f20ddd67f18e505562e189d910c621743e788c3199e07ba065c581019503862e4997c8197062c9b4402181b20084684877303590086070802105b6032c0aa97b1033a1fd40dd424982d214fcbc1415581b2032c0ce816d0ba61fd40aa802083830ba47cc415585b60b8417798890e86635a06cc0cb02aa34240e080d90042032c0aa80e104920eb421683d904ba3ebc1998a39033a61740a482db02d24de409c8c871f725dc46f8834505da3e64bd88fd0866700ec096425d875a0b6c10e8c871be200e4bd88eec8493504406540e1819605240708f7e81b3032c010815501b203341d68f1c8383097406541bb835e554a0aac775000e33fc3ba81ba81c30eb406540d9a8222af2065c0d91a120554070840b0382008416d80cb0492628c77c857d0922386c16895532a9e5ec421e424982aa038406581c101b20cd472b824885af37f412f8041037d09260f888188197102c0e0815501c20364010822305b6102477c833308260f640f880cb0492553cbd88e6b215e124470d82d7087b1c04beb42498446104c04c94551df2092415b82bf087a253a204c2db30b242f4248857d0812091c7fa8471abba44ec12f443d8922193c29485131221102665c956d19650e967169026838303843b881c08493054c2e18701125642f432e985901320afa0e0c15501c207041f78cf70815081e10e92028383055407080d900422c84b5e8207038212441d2843d049233dc111840905b63c742388f2f0d3a5f1a238d85528d510f606c80e102aa2c840e08491074a008416d85d10a7633dc204cf1d1dfa0cf4aa983c31e2d0fe62ff8faa8383170c0a980710382365a1d2c0d901c2055459096bd040e) (q (ReplayFast.packedGroup 6 0xb6c2f080b502f652dc1d093fb27ea06a4377851d028218248d987d90af6546c95b95a106260b2488183750efe29b464a86f311c502d60ac8875241a503cc9e887721ee4acc248887907e215c4928886f077207cc0038a8307da32344ca89992a02207c41183b513464c3c0a381430fde1cb4688817302f20b14377924328161e0468980df03a2125c06280b480df04640ac887721ee4acc248887924a221bc425805707e2195c13d85bd0bc201bca5b93fb27ea06a4377865d00da14740a091b30fb22be42bd82630e6a47d47568421192e29b48738c9480df21e49288a83191a3364039930f02e601ba08cc05707e208dc0ac88810f5a21dc8f9884b0f8e21d49068853307e0a142b78b2b000e1ccca0786c1120204642eb88ff11f628fc4108b1b0a0e3f1c0678aff188201b408d811f01be0c24a0587fb0a9e05cc2ae819509822c746ef8ca508fe4b742cd99288983033c28385bd21ce1b14361849509b6130443286230a22221a410c05707e260fc51f8b2b03be282458e882115fe227e35b978490430334629971903ce164437781412486491c58c854f18a23fca2ebc15910ee47cc003895d12c108de2b780570cae24041f8827b0e66056443b887910de08dcc3f849116262bb49b888b9265e1bbc58c865d24862c6c7e385d715fd1a6e06785070ade243c5b2811a8baf0fc459581df08262374151991904b2112e50c877e85cf27cc43b42378bc2015a08cc05707e22cac3a5800729ca5fcc167824b0dde2584c4d88f6816709541b2406f91021eb443b87c7019a314c180931f0231015e44f82e7016632e4173805707e6065c097996d113e498443b90f70c124acc248806f0e12030a037c60914e9015e65b83f3032e0d9c44f80b324c221dc8f990f70f8e21d490681f30b7a001c4d0899d19b664f49598733281e03345988c5307da12440f397190ea634840e581d11042209437786f70de21a6c92182150bae08dc68f80df02f201bc2258056996f3dbc44f80b3150929d612783f3032e04bccb6835f064a030e8c197848167030c05947e790ee0562330c6070c1a5c7436a8f0485cf198444f926110f2494417380c3327a1f9cce08d0c85cf227c05981ab307e2a12059d26110ee47cc43a88150ae20b9c5af93ad307e050437783d90165198644f83f3307e29d4061866097a7141caef4661a4c221e4928886f10ee43dc1f9996d032e0d9c2b885dd03e616f4003860913422674647887d25660ed4a8096691a3e1244396872f02820fb42bd85130dde1bdc378866110424e741b08af9110e0c9433c8616818715c42de81d30e6e276cb91926116be616c377887510ee050406680c306c220548f983130ea644a41e04a75950a0b9e930887723e621d440a85710b7a074c39b8b5f30b64eb43a981410dde0d8418983c105ce32dc53a489f9986332c58a81d302062c4c5e9889e99970e0451f4cc78e6e1d9c46683bf902e47cc1df4cc387e660fc51f815910ea21dc40a91f319862c5465bc56f0b7a4dbc5af8de9196d330e0ac88770f8e16f458a8f7315fd33066558d1a997332ac6864cb783a61cdc3a98fc3078132ae9308571238e1bbc654c87910de0e849fd865d29612ae62e48ab8960b16ec5824aa38afa2a8a38ec5cd0e39328e1d692e28de70a443794ca1893e389a638c41f18e122460b88890993f0e849c74c99b0665bea1c8c5cb0721259e3a3896699271dd4cd44c59843a3162521c4911485039615780e4990b29e47354a7bad0e29ea526c2412285007600e8a4c98f7621c8184c77810e4e9a63ac33b1bb531c6363926691231b1c938429985322242634c2173221317e8938d6a873b0a141ce4c5987e639c2340c5cb0d01314e2e4949e8737001c1cd4c5181be502a625c87319750efe39981d3310a3f0c1df4657832e195c96d4c4187e2093ca74917d188109ee734827b18830654a054ae18b062b82475cd7311d51196286814b0f4e219423281a698672e040a58aea986315dc1da97d098571adc3e7489f83a617241f38733267a23343e3881723e64ca4a8a89b7113e1d4c06191288303062c0c093a098434dfc6bf4c1d8b762c148e9869d123231a2608c1a117c130362488bfb8e6661fa5a1c1650afa5c8c377924716852fe60488ce686331bc418c4bf38a0236da5ecc6cd0dad286eb628a1b05a1084616d8210973b2e7456e4bd3961e28fa5cec56517392e86630956716790f1e10e83c6973b052c5af4b7984464d625afd8f729392d5e0c58d3896971594b224b49848253ac45d48eb8972074c4754b439a5a276c417450f983a1b5a20cc4190a1e2ae25a0c5090a0e36b259bcb7d24922f62040c66501012cc67e38c9283eb07cc0fa49198dde1be448c4b2d828205949be849096533dcc5494b27828205948f58490923324642484b0f8b92576c0ac44998dde1be424c8490834301d40d047d98af61f620d0c50903412c36a778490960b50fc0ac4b03aefa490257cc57b23252bc60ac936f0a1201d443c884524a20682577cd65152e2ca49458d6295c717ecaa84ae1831e058404b81c495731cdc0e987988d072ae43418077159d105e20b8cdc957306740398682956f1ccc39e8bea905b20b4b824ab3800e34b2554c57702920eb4cdb4aa3836e64a2415c82b2e092a760a095a6953707645ef4a99981a001c6e14a9598ee) (ReplayFast.packedGroup 6 0x4fdc2d7859f28d9113e50093dd14090fb63e397d32b250dd60038d6700e2361a1b8c00703fa34aa184c5e310ee43dc97a8cfe85cf062c10b9217137e270c0df963b25490ace9408d5283d7074c0fe800703d648440a98cfe83d716f40f591ed242109a610b99d88423054c9ef420f8e6608420fec0170432303a0cac6610e2657ba049c1bf02c2270c1b8854b0316485c0df8fa724bd015e3049604802f001c02b8195002e498404985710565024e2ef809300ae08cc9018195002e001c107401780ae005a0cac1fd00af1dc402b4147968a09a464f411f8c120e5a08cc2530c2d015e0a3811f02320b9c930887924a221dc3e38057029227dc4e78ce907e22cac930887924a215c4a6c814903be346c3048c9d032e04bc12583ad072e0694338825329f9015e02b8d0a828f047c0498a92823f0b9ca598119032a0ee4173926110f24944437887721ee21d4906929f0ae2015c959940f0922047cae68cfb089e55d4397872d02f6570cce0861b0c825c5c3338269111a0dd43ff8982823f498443a920d281e64f44c7898d0c12264439981df077221e4437887723e615c40f985bd000e0d9c96d83ed01be207c412881d10e21fdc08f83091a0628240a38d048613498444087ad000e033c283890f023601cc184411f931e263430489910b7a2cc48de8d03023e2824682444f99f66704645419585ce52cc04980571501046608c8057234e0b9a08cc2e70126015c1e394b329c6124467e873324c221dc8f987c710ea48342b885bd13b610647b998850d322634681940f0ba219ec9cb81190d8a06521e3c73325b22a021b9c51312990b9e3b882e686331b0c9d98185089e1512173cb2325c20c62108c2e7250905e687c849081270dcc0498007042205e42b89261056721e492882b286e7065c04980570bba05e41b981df25b60fd44e180df01e206b41e3874324c221e4437887510a615c425794dd163e3a742498ff30ba624542898743305e16f40038d2b2e5214c42bd86ef2b4a1fb2257c743000e28d439692a30dde36fc2e98e9d089a531a1e3c007296634d21b9c09302f2001c1078211812607f602b81ac82f3001c58b809380ae0874049817903fa49940b994ec83fb498443c92510ae253643cd81fd1a1905e602b809303fa0874739817883fb498443b87c7043a1dc41039227039607f43cd88a51a5107f610e9227039657fc06f83f3040e04943b8926110ea48344298877032a16f467e8991131a342c39e8b05281e084433d84d90d8a4efc08c40938632024c3b88b13164606462b781fc824b0dcc2ae819102490dce078921722e9024e4e183190ee2081ccab8b1d043a16f447e8b23162a0f1c95f88c5012648fcb038b188633015c58842b3a9b2343a107c79b1a390656691879b1a0905e667d8a7d19f9015e0bc837309b652f40ca926110f2494402b813306322c7a0bcc057000e347426d837300ae083c15986b507ee12bc58f870f0ba62bd437991670e823c14127954702820be42c3821502e605e492a42b380ae083c2de8007114e2cd2107c0570566136c1b9819700ae177c0ca8765046612bc58f870f22ce083c1ec85bd10e51d9626d819506e61ad4a0e819700ae16f44e182c5095e2c7c38785d315ea1bcc3a08f05047a551c48283550e420e1c39ac3d910e512be930887721ee1f1c43a81d30b7a001c28689d533121e9c377842128ce1cf43cc84af1a591bcec8a842f104d15060908232898744fc4c544c1938623a21b9c54103be001c02b8cdd0bba16f42eb819524c221d443b929f241a1f1c42598290e86130458f85130e1e174c57a8e9d2dde1a6445084931de20f4c1ec83130e1e130c0bd83a106e5130e0038d850ece034c2618593084207a40a08e588baf0fd4a09454189b6065402b800724c2347443b87c7000e33746b988eb0e1e174c69685118d661d84c5d82e089b7015cc1444c1a4c221e49288319800e5124687419580ae005a0bcc8831445015e3b88179032a015c6608318832b05e41f981970186065224bc60925b9030e180812f32da182406141958ee2015c0bc8319198233a42de94e51ede498443b87c703290c6602b8b2286030c9463542c58bfa096c11bc6b11e0905e63b880570b7a05e41f8865704f62c8cae4887910de494464e80c51a3505e611b817900ae2c8c694926110f249444378875241a15c42de81d30e7a1d945498c9d0d824c3c1da887d0a821cbc69e87990cba187c2498d432902571c6a442378bc23dbc3b880571a3616f44538d2882f3015cc4e817907e2015c209821d0ee22c8c54980cd193a0ed41808f0a82f3015cc4e805702f21dc493088770f8e16f40ca821d307e3eec1ec83b5189506565948d2882f31dc45914147823e1d3425d8728823f1bdc37890848233474c18c8b0480df44c447640578232015c1f8806f24c232ac08f82db11021eb4c1f8285077207ccc9e8147188201b444f800715060fb4689881d22b22f4a0a3c73300ae0464037811f24c221dc8f985bd1fba5fca08fc3f124c221dc87b8875241a2cac0ef81f329ca4acc655849119b2503cc9e91f3000e3f1cb8c86f70de20ee430483ed132a266468988251412421468a40c5a7ea01b49fd80b58cba2372037c11902b221dc87b92b3092221e4928886f10ea483494f80570cae15c41f88b2b03be16f4003940f00de))) (q (ReplayFast.packedGroup 6 0x522c30b85db1a1d054e2de800703fa2d042f3887910de21dc00b857d0a26077c0c585dd140628046d682f7019e07ac3a18a790dde1c2c3828e9d1ac612842b786172916176c6c141258a26126cb5982f68167003c00b8309031607f40038b4b024a2d04059940b07b20dc42de85e510ee212c0038d311a5a108c06790b10b1e4882059c00703fa0c24092800f012616f45a585e510f221141b8801703fa001c4d386091a6234b40a988b1130a4f74b6d8c910dde050405995c482a7001c6988d2d19fe054c9ee4125801e024c17b81df0fad024e00781df061207f4081800701260bdc3a185dd02fe3a74249801714f216f42f3887910de21d44298877024a05c46958cff1a5a15b47f9831901be1bbc96d948b1a1d05c62ee817f0612040c00781fd000e024c17b87430ba6005c0ef8e9d092616f42f3887910de21dc4258daf1b6e15b40678319097e3bdc3778aa328c61ca2092c00f03be0c240fe8103000e024c17b87430bba05fc74e84930ba6005c53c85bd0bce21e443788770f8e21d4429818b02e234ac67f856d1fe6037c09292db0282343c4fb948b1ed633720bfc1fd000e2d2c2de83090206024c2f38877109634c40bf8171000e34ac6ff8d2c82ff143418481fd0206001c04982f70b7a179c43c886f10ee43dc43a800f25ea05c44d289a91a5633fc94d94bd2dde343c377818502fe4ef4396824d0e5205441b784250cbe1614aa2922101c61b0c39c93b28613003c0ef801703fa16f4003830920d213044738aab05ee01c4504856d14f22ab454b85030bc621dc43c886f06864b6c54f948b0dde0c621a1c5bd03fa001c00b9069155615b40ef88e714122ab428185e310ee1d0c2ee85d314f215f4289818b137a158418c86ef0e16522428586148633174c00381eb089a105a184c1fd000e269c04181fd002e001c13c807084231b1418c41eb8afa14d495c814108425092092c57d0a66108426c4071802e049400781eb20d201c20f5c1fd000e2a3c54b89f9240d01c600b9a0103fa001c0388a8f152e024c108407183fa005c003997f33023cf406f83d903d60dd42c28d6300e2360a092c1fd002e001c0078125002e003c17b81fd0612680441743098106005cb6d81df03fa001c1848161150e062c10b87f08613001c2de81fd297a005c6958d2f2c0e20bc6878879042e21bca3088b919210bde2ef81fd0eed0b9e2de80071a5e34b46488501019e21ec08d932b055656f213cca870316085ca3f41eb83fa0d0a0b8c1fd080504968348a86801f001c0fe8d1d03a607f42de8007001e04940b881eb11ce4a14cf0887707da28120f5c171024a07f400b82b306124a1443a920d03d6074c00399e114fd07ae0b8812503fa07ac00b82b3061209e4942887910de21dc3e3856f03a616f4cf080071aca48ec0a0980d0a6a0b9c65f427983a6001ccf0899b04f10b9e3779738856717442178c71099507ae0f58171024a005c0b2959314f215bc0fe80071a5a276c18a41eb83fa001c0b8801714f2003c558856f168505c62b7800f03fa16f40038171048608f45059285089e21dc4e890f7205105c60f581fd05ce0acc2b78017024a160c00781d303fa062c2de8007137e2b84543928510ee22043e390f70f5a3dcc66e81711a5a033c28392d10282604c310806d0236037c4d58735117505c62de84a902e212e417b80130c42443cc8942f78d6a05c48f28a068567003c0e981fd242253bc18a4279800e35b44278d64824b005c1b1857d000e07f425785bd250a21dc3e38f7319ba21e44378875241a0fdc2b7827903a6062c09282b32abe48eccf082f7028229fc2e986b50a6a14cc9cb86ef0842522c6c384d9a67e24ba257c3f704f2003c0fe8007152e55b454f43f7800e07f418485bd250a21dc3e38f7319ba005c1b1857d06e20fdcaaf923b02820c542e986b50a66108425793973252604a257c1411a5e25c4c09444fa50a21dc87b81d325ea48421fbc1fd04f206b21b1c27903d7003c0f5427984f2005c0b2857d06c61bbc9c9924727690d8e0fe801714f24dbc18a427983fa0d0c184800703fa16f45a585e510ee1f1c7b98cdd10f221140e9827929f60504695898511621bbcbd78c9084f3001c0fe82791a590c2600381fd001e2a1a17bc007313e3632173c007313e343a13cc1fd000e2d2c25484b929de09e424d8db9062909e60fe800f000e16f4a7785e510ee1f1c54383151ee633743598879108a34ac697927d2f0a3242092c007313e360a049caaf2fed003e0fe8007134e005c10b8093024a020c0078269831651fa049c017042e2d5c007c0173402024c00781fd0686005c10b812503fa001c696856f0b7a177c003888b0611024e1dc8017042e062c17b8e5d03fa001c66e800f0bbe1ddcc2a85d50d661444aee8fe4801f07f400b8007012609e41218603001e08f45058a01088609a42278a0502820d8c4c24269800e279c1dc82690b3e16bc1f389ad09921acc50942798126005c1dc81fd042e062c90b826907ee270c0ed9846812707f400389a7002e0b9c0a081fd06864df40b089c3137e062c10b92170772177c00396af26f20094952854b07b203b49fb80930b3e16bc2d8827909de12bc26c941d0d461d84377953d10b243dc90688771512222ca6644d99b7a4f746da44af802e270c4df82e702c2062c10b9217004a) (q (ReplayFast.packedGroup 6 0x1bbc0ce833b095216f40038367063a5194a3c872d076e204c4388733281e12ec3a6431d83da04940b285d125d61bbcac9936f1a3d054e09281650ba2564c97586ef001e4dbc633928510ee21e4a3c87c70cca054c60d889f185907b60f6831d267634a218ec1ed030908ee2b785bd209d07b62ef800f0062040c0e7c22d0323203c20941438ade413a018c1431a5206440a18031150a073c9708cfc839f088c2b7928310ea4494092857d02ca65ccb2e94aa8323050c09280310afa15bc0078a6518de0dc462481cf0322315a0e7d8a312da306a0a1d33b001e31140928031026315f42b78372816731344b68c1e806300c46948143006204c40599319001e552a098c0310286073c0a1803101664c641ec928510ea44949f480df02ee21e4928856f024a04c468f81cd250a21dc8f987c710ea4834a0786c1252216f43798d2319b613f41734143962a00c699d8185267604942b7803116be05042e8936f0dde1cdc5828699272e050c37886f724c221d42de8419109e21e4928886f0f3612a400781ed062608ec18e8361188e313c1d087a509fa399a18ec361189908ee11d831306ce0c744028361189a313c27e908513c900c6591856f0952049428d873706b24a0c8f0955f26de2d7c58288770de21f1c018951486b3003c2b784a92abe4dbc5af8adf0dde05041b0831303d904c62bd9593085e490c0a08358806300c439b887723e61f1c43a881503a637cc09883c083db074c2de928510ee1f1c0f691f310ea205439b8f8516090d660d3835900da4e921b9d723232a2d7a1b8c22326b25cea173c1ed310a0846176905682e3255c93041258ee2038a00ac0150f11038e24880e32d5a12440718fa50309038e07181711a15038e248856502e2038c00785bd188a04662c68d1a81c705c408c812506420fbc0c7877d0602533c0a083ef2462038c00783211fae542424885650b7a179445788770dde43dc1af99650a4623bc21084d1188a0734a7d8d42841f003cc6c41799a225194646412582e234a499d812482e3083c2484125801e04946224153801e314c2c98c1c824b003c5868c3882330464092849101c6177c0078103045a65841f64125892215940718119216a049459184910aca038c85a812529de2c52092c87924a221dc3e38875224a07340a5817727d26574cc441198232124407185df001e040c116996102e216f42488565001e179443b90f725662b7208cc491001e049461c40e3892243e408c80e3150104660bc8771092208440718119216a21dc2b296c905ce356a08cc77109220844071815307de33dc85a887924a221dc87b88750aca0dc4a7c92b30f4e0ed408c84211ae232b21b8c2e716650c66b648cfa8423038c0bc821081c712440a983730632038c1ba83ef031e0c043b888f7028250dc54940e386e6038a18cc37106320dd654185652d910dce0a9849106ea42d443a81cd0ee20dcc1118d6908260f6489290b3241a4f5c68d437386ea1dc424885bd06e60fb685a887721ee1594b648d1b25662c4a1b9c3ef06e50dd63b883750446104c1ec800f327a31121bac49106ea0f641f7993d02e10dd6248800f0b7a0dcc0b886f913aa2b721b9c4910aca0c84905926b1c8e382c2f2887721ee0c24814979b11ee57ac020827f02d6064c8d743718bbe003c1b1c22d32c10d0e47785f721ae0d6cc094319801e177c1168a3d0296498443c996124a206a45314309864240a41f79231070a0bde77298dc83d700f401d836482e3003c0b8415382a607ac24842e7a3e616f423941eb8ee22fec69441bf87b24c6458a4153a6761dc40a98491001e159462287031869054e99d87710922003c0a981eb001e088c20983ff001e3114111818f08260f640e984910b7a1cdc59386f91df206fca39881b010a0c4c1c4836104f30a3413f4211801e30d20f5d4ef14d506160078c4482e330cc5758c63074255d20a9c00f024b0494a6f8aea824b003c5ce411982ee1192071c00f14c102ce0078c388127460c4b3811880e315f42928ff72ba9005e1b984592665003e00b85dd0b7a003c0ef80930b0601c405982f70e86174c74e849301c662e428380cf10ee212c25f8421123614ca071c017001e077c049807105ee04943a1962b112102ce0388017001e07f400382f713d6269c13c407183fa001c69880170126038c4e680b300e242d444087ad10f221bc43b90f710ea483400782f7031607f40038c9125ea33fca5e8d0f0d36037c23f940b0d824f42059c0b3024b07f455940e383fa001c6988071216a21dc87b884b10ea483443c85650a1a0bdc0598093001e005c0c581fd000e34bc69689a51352439c97a8427085233fca5e8d0f024a037c071940b07b21d9c3b585930e7253ec0a28210824b07f40038d2d10ee212c69790e7084222043d6887510a6005c2c184dd05ce111c71c40b38126003c17b80b30baa5dec0ef81fd000e269c3c340b3801e024c03884a9097242d443b90f705ee02cc43c886f0aca005c0c581fd000e4bd467f94bd2dde343c37793bd26e20504c058c90816707f400385011a5d01c60fe8007134e01c2049c00f0612024c0598125000e07f45a081530ada05c20bfc3f5165505c62de85e710f221bc43b80170afa144c0ef818b03fa177400389a70c1234b417b80cf03d61d0c53c86ef0e161c1474e8cff0942) (ReplayFast.packedGroup 6 0x130637c96f5156912fe0e6873324d24b6467d40c5818a30f225dc3eb175512e69678ba889634b8464544af877a310a250c5bd02f2046223cd2e1186911ce5918e1d1a1511966118cb3172a4dfc66a4463ad1a2e1a227c0d917710c66942887910de16f42b781190ade1cb437d856f06310b3601d8248846b15f41668234885328a414f829d1d3d1066212856f0832620c9678bdc884b2f6c56b952d1825106656489d915b106a6a2581a887ef003c1fb8571001e16f42f2887910de0fdc0a49575315a318a1fbc46315d50b368ae98eb2ea214cc0068f7d256d08d62be915d336614dc95b8163122642b20b8c031059a07b40b885df001e00c4209822d046a07b4092860907ee066417e81992f2a2cac35886d52e3661c415f41999656094c12887b310c6523c0cc838687ef2cac47a83f703060bf220bc2bf0ce20f020c1c6d50306460a1fbc8f51656094c12883f70fea14fc88e812f072d0fde12988f506ea1adc17895a12a8d0f0659586d30daa19ac7778617072e44141acc2cb26c908d601882cd03da08d40b8c1cd21fe05c41ac4235806207b41e0823531d610a211ac83b0bbe003c209822d1656049447a83f70832109477786d72306113caf88235082d113e39087f50af6114c243852b00865694bc443f7a2ba01040b48249065a167458143c1806207b409283f7078210a621395af05f9109e197979a878316f41a58419162247fc463887901be21bc7578425078223d42bd8af90fb228bc36b92b72b421a9cbc644258da20bf220cc6d505f90fde01881ed07ee5c843d9979a87ef45746b781cd024a14dc47a95470a9a153c2b1857b2b420e2ca4e82cb12ca21e443783f7078205c420bc6e315d9100eb1896232cc10fde3188e3a859b0f641f782cc87830f0458843ed8f8e1f9a1e0cc8b26ee34021bacb2b05f20bf416482cb04a2185c88e812e86b30c642b89269164907b60e68031024a02d40b28179047607b477c9269150607345878cd883db049405a857d02ca05e410786ef03d908ee0b2963b0afa0c84a84877d30260d7444b82cf2c3d07b60ac887723e65c620bcc0b5024a0594018823b02f2093cc3e81ed07860bca0f6c12502ca5ebc377824f015a15f428984130ade056443c886f0e5219744848df52e3a06d48d74179839a05e41ec81ec82f3049401880b502ca08ec289857d08260b9c9bf80ad2f46056443c886f10ea44942b786ef06b206d4be58179191a513c151417982b221e443786ef2c765b6c12c996f05920094310817886b315bc00781c502e652acb44944f11b90b9eb6d81650afa4bac9c9836506c2167420d8259063a18841b9423b87de0c84c3e8018841f0d9411d836083db16f4b3540b5816a07b487f40b583da00c405a85df001e07347de83d90b7a231c06f8413045a083c1b8806d024d083e2de85df23fe21dc0e68fbd001e0f641078fc7118e037c209822d1d5e47cc3e38b2b024a0ed411a968917f2021c04e917f039a16f49bf82e71a22344c27e8a091a2908d63d788c6816b073400785df016a08b41ba8412816b07b4018800f039a16f47de88c707b2037c5958eaf016a01b41b88359076a0504b448bf9049e61f404382f3064e650a05ac8c701be3abc0e68fbd07b22cac05683c107da2aec0a082350b7a47fc43c886f039a3ef42b88125001e5a2403c937f01690316062857b2f4502d62898d110af61cbcbd180b487db003c1da96891bea1b54bc243c187b22cac00785bd06e20d640a083b52d1208d61278df530fa3fec36a866b065208d21bac3d91f790dce595994886e315c40bb916d23fd0d662b8817724a647fa18ec3550c2214da166c1cd1f7a43fa11dc355334107b6018815910ee04941f78321070648c459581851dca0b3c41a885f04c62484664835c837f0ed455d418587de2cac00c82cf1dde1b44bc2401986420e0c0c280192f91061691882cb05920c840e4815306ba0d7c0b3815f0e2224d20a9d2310592391c595825904b644748a2411b87de0c847eb923116565424c158ee509960b3c8989134806300c40c2933b0235050e04f94da823734a4018c143023600c40ac88770f8e545443a8737160a04c425884b71cee2ae20a1c00f1872046e99c92e119fa4ce411d9339024a050c9ac8223006234840ac887510ee48347e38cdb0c120b149eb83d9031e0c040ac88810f5a21d490681650afa604c036963b0a262a1428380cf08f2503c08d8d230d82037c2ed81752306185cc9484a1321216742cf855b0d2e586c1c582cd00e246aa0a1d3390b7a050c0f6928510ee3f1c43a920d224a06fccb69713162a4fa418e8cdb01be13d416284f308c213c42ae84a102a50c760f681bf1a46020c9428875241a21dc7e3971332da049466d83590e120c9418e835e86b3073427c8733316e0d64647824f2f0a1b548c182b90cb250ea1acc3b51ccd0c76127979a83db00c469041538602185a098c00f187d00c60188d2925c200c40a98cfc80634cec0078c39001e31140188131024900c60a98031024a1744007884f2abe31345788ade82a7054c694933b02a604940f681650ba2564c97586ef001e00c46378c7f250a142443c999928f233a433286b72f0a30920a9c1ed024a174497586ef006216f40a9936f028600c40f68125250a21e4437887723e621d49068153039a2c3c2b785d125d6)))) (q (q (ReplayFast.packedGroup 6 0x8645ab823703290e562f1858f10e50d665dc835902f3050c02985bb2b9215bc5d5817915890d665dc96bd327a12ec5b741439772050c29841f7ae6a61ea0a1c14317525af40ac887910de62b456241439772050c37b81f68287050ccb0822d00a665840ac887723e621d490683ef031e04bcbc885bb0e66503c3048ba90d821bec13c874d04a6066434c910511ea185c1ac839684f3063c13c871724fe0e5415f8095011206dc1b9859d01cd0e56338895f33ca0f0213cc8f5069606dc20b414380a609e45ed8b7f179649dc1f589d9084a0e54467857310162ffc97b8675028509e65d585bb0fca15bc2c68b70844f0d9409c835e82f321e4a6b8ca880e72cac12982510871014e0398c9d0eea09e4039822700e6014cb26861080a701cc029827919360fbc09280190961014e0398c9d00e632340bc805300e609e4110937f182905e60398179033a014c1168279044f07f464d417980e6014c0bc822715d905e6039805304f20b14039817918290b1610c81fd15f505e60398c9b191a05e43f28c8a84f301cc5c141f796fe2e045b881ebaabe2dd20a9c1532bd609e41af40738eea01ca0bac3f1165644141cb83292b1101ce0ba81f703fa353c0ba81f703fa014c10c85c903d60b1459083b525ca124454880731a4e074c4238ec1028202a4ac995771a8107ae0ba81f703fa07ac69383198d2e09ee1f38d1883d75e440ba81fd00a608641f895a904f62c8411a8a9100e6182468c91a92802197437788dd03d6646422542c583fa195c010423583fa00820fbc23502ea07dc72b8d270d2e353a0fbc1f707de014c1168235084e063c0ba8021015a1df48a281530d620bf211ac1f700a608b40ba803107de049400c823508f2311211ac175250a21e4437856f00620fbc0928019039a08d468583ab124a1cb43778a931a7a490ccf08d42846b05d40e6928510ee1f1c01883ef024a006421392e115026784a3b8a9d1a0507de0ba81f7006212ba0fbc175095e014c0ba822d08220494942856f10f221bc11a81f7186e346c25084be83ef15f4289932f03ee19747148deb2f4508d62088235073e0eac2b78c37094233ea11ad28510f221bc2b781250afa144c72997a303ee30dc2b784a1063107de99793710cba1bbc11a82a282eb1dd45dc8bbb00a607dc3cc822d07e6294ccb681970bba16ec25c8ac50ae2527443a887910a6483443792510c1214c41da887d281e4c3ca8082c5156a1cb43978bb10d82150c0a084910dde197430f85130af62ecc9db939d0b3e05d410a8a41176912e611686570972136a3ccc1f700a608645b78bbb0f32164cc9e8bb88f332ee42dd860902b215bc43b887921ee21bc1de8ba90e6f0eac94346f78b7645e22c9c3e917590ef61f7842700320c840a99029092107de3ba8bab03ee2ee45dd8a5302b215bc43c925131022b120fbc05304321bdc5b7405380a607dccb083bd08260f641f98b8315da1cdcab387db11aa164c9fe8cba8b271a5c64741f78eea014c46d859300a60ef4cb0803108260f643cc81f71b562da4b878c8683ef1eb40fb869718d907de0e681f68f5b1a5c5a34799954e292cb878a688b271dd402988db0f5a1e643eb8073076a164c3ec8b7f2e1e2fa22c9c59317d51f662dd837116dd1f5e52c8a4f14be5a0452e47adb2c2014a3ccc3bd1589136e56383ab09b506ae8c4976e80a71dd40d587990826014c20983f108c91e660d583bd0f32003cb44879b0ae24c649658c248f37003c56d817115f91e660d58b828f130fac621473d801e2b740b88b2283570ef40d587890e7a2cf41da8fba8f130e7c7dd4787806214aa39ec031175506ae73981ab08260f6439e87658eca1e06630911f1b2d1d962de856f327a0464631473d873e12bc7d6856f250a21e4437872f16ca0a4cce741ab9772104c1ec993d1775014e0d580528e6b16eca8b47038062353a308c611172a64f45cb43bd8eea1c0c59d8703077a104c39e80311a4e353c1ec8735257626b4248473d97760f6439e8bb92d022dba39ecbe9327a2faa39cc0311a4d1cde60d8c250d2e2daa39acb2d01b11ca60d581808e070ef4479841280a73f8401880528d2f172466343bdb2c25af43ba841307b20ef434b8c25327a308a34bd6bd0eea0ef420983d90d2e318cc9e8c608d2f5af434b857d0a261dd41de841307b20e7c7108fad2f463e8414989d718850ef620983d90dee31d41de8703327a447a381cd971ab615bc25043bd839a42cc8928875250a0ef237bd321177108d617382348d2f658434b46f38b86248a34bc69709225af420983d90eea1a6c2319991073e2dcc0718c608d2f1dd420983d90d2d118e23180e308c91a5e248869701c60ef234bc569177264f434b46f187d62a0a34dcc87024a2e0234bc5b7023119ee37c985727ad19862dc9488846f17f4129823683ef05dc98790cd03ed19666108c6c8c8300c401046118062326a301c00f0041179e5bf93c317b5178e5f48bcf0ef22dd22c9cb81288a05dcba1458f87d20f9c5b9452b8a562eaa2a2cbdd179a67dc56c453f806214c65d68bbb2abe2ea2295c3e7175910a651484291d260aac7cd45118b7a3da2280c0430985118e2318b9483af15a40eb44fd8bbe008227ac5df01b1137643798ac89b716ec563856f23925722260c733098113664fa928489a32e0456c988317b9) (q (ReplayFast.packedGroup 6 0x1a5ccc897bf1afd046605980ad0eea0fdc08c81710f12447c63041718e660dd43b3411987ee031605980ad0eea0e5c399801f00221dd4111990103ee104c1ec8d190ece233c4378c9b117234ea059c0b3015b0044056821d11b60fdc17340ad815a00443b8811900622fac5c081d9003e0314b9683e911a60fc491f8ad9044664049ac8c010922209ca668503180d03160568771023200c45c08beb003e2f741f280c505ea2b62062c011018a046600f80ad0ee2107c07185bd030a0462056c771015a00c439a40d78aca16ec37c87330cf64f5cb399221119a43dc126846901ad0316111973a815b16ec00f8775002202b46b483ef0642061493592311fae1244aa090b510ee43dc81584031dde0ef2056c01f0ee2064420e8171015a0c6456e40ad8ee205c4071856f15ba0e5461b815910f2494443785bb10fa144c00f80ad018910769908b6e83230044111819083ef093c04c917d0255007e00f81eb8eea1dc4227401f8ee2007c6858771003e10740f5800f02e230d20f5cba9003f1dc42128031177600443b884250062007c21c81eb043a07dc62c8091025907de20e84250ee200c4295856f03ee54ac1d68aca88731dc42128031083a164c5978ac4884b1074970877107ee107c622877131422c8a20fc77117751076008801f04f3088cc2a40b38eea2ee200fc01f083a1dc406c401f883a00443b88031003e35a40598d0b250a21e4437856f0ee2003c13c83ab124a1cbc32e847315d631fc0a4851100da0a94155848b22ba3f9a059c0110ee21074018801f1ad205c40078478803f1dc420e8775003e02cc0078323046e342a059c01f083a1dc40b8800f186a15bcafa935e803f004420e82230826007c3b8800f0ade31d462a96c91ab5007e0088223083a104c1ec9901001e31d405984bf003e305a059c56f001e12fc39980b32c02305a20ec77517722e0c3b88bbb1752105e0ac887910de15bc39b42e791e660fa0a1c14305cd0fde2f0801087e7078c1648ef087e305dcb3790c887835fac55f4193ab4656940c98386877f1744cd943599dc20d621cbcae926fe2cf21cad6892595008e0068023027203721bac8d32396559c62143598cb20efc3e988cd267a2e82191cb69167e2bac2b796c8863332ac61b42f58ade24ec3ea8879247a42ca173cb711c7e2f2a13cc79b3142309211bc3ad2af60fda11ac3230705073e2be915d2b7e5d44cd94183ab7e0bf2039ca57001e2a82008c7710021014e2bb83ad2a55007e1d5839f188d00463ba82f500221c0c11b801105ea014c00f80730e065b6c1f7832124621df4cb6926b22425d72039c2f5002208d4039801f002208b420983d90306365c6438b69127652fa0c1c01f00a601cc116841307b20bd4008856f0eca12846558aea80e70b9c039401f85ea13d400f80738022073a00fc18332c2007c11680111a9e003c5dd401f830600446a796bd00a665841f7801104f2038c00f80731a1509e61f78053031e04bccb0996d00220a1416d8401128a2f34039827909221c5c129870111ea185c8c183c10cf2417485290a90c3245920e7c7031775060e00881cf03050bd60088bba839f073c00882e70c8215f44a189451bba086439442e780225af46ee8d4f0b7a5af40088119988a15bc08c4183830608de008823707b20fc46a7801117761cf498c8c44846f0044209822d177608d60fe8d4e8307060c018854517d5073e0088d4f033304945dd41838042304a0bacfd70995050e5de83eb16e103ee0469762818744148bf802507a20cc41cb40118eea0042041c6f114c100460298083049e03ec008819707e60c04cb683948023030c00880310632030c008873881f7030c00880310193395c34b87388023020c02980c92d7a0fc40a1926b241648c412592db04e60b2407d81750c02004420d823682eb0fc41258b2b049e060a0a1c08300a6032406181fd188201b403196bd03be093c68c81430c122c840ba817b07424fd4377866b0f7233c415c929f295d050ea008b208193020c02980c907de6584190926b32da48c4116912104e60b2400f99f88193030c02980c9045a104c1ec993d0f02447c0a38ae88193014c061808301920f6412785c900c6050c0b297af06ba1bbc1e182f50d3259ca0bcc45721c9050e719814130a21242064c08300a6104c0a180530106030c248824f00c638cc0a081b71bea19740644143882602b4289857d05ce1c4438483c11bea242404481b5249503262e486f91255020e0618641018608d4029814332c2030c116802107de049493f801f02f2058c06487450e3e453c1b9401f883a107c00f80828193063c097996d230603241ba41798afa49fcc0980e72e6e02542ce837280e709e4039819911e901ce2be927f031e04bc13c825300e60f0413998252e6d050e06181430041051e9eb88cf10de494440581468287030c00792e1028612fc6234143801e4dfc61a40c3977205e4029814306b2073c0cb83f301850e56304818383065e121acc053028605e41ac8b3b0e690d66bc8824f07de0c84bf9920b30fa1bbc0a088af0922059416781c9226a1c440b38083046f0f048d1972e82f3014c0a1824f06b208dc0bc8be917b62b5c1f3933d02f60e84a8c88cf0dde202c94c835e82f305e411bc35900a6050c0ca85e30bce0d640298143032a16ec1ca4195849e) (ReplayFast.packedGroup 6 0x54247239231002202a4674835d06be050437788af01921242059c0a902e200440598185015205c4059801119d2342c062819082e335a403e40b381662e5a03ec0110bbe01f4a72817106c60fbc1908e0b2a12391c9359231241629e40c78491235e15942db90b510ee43dc1848343205105c603e801129ca177c1b1801100fa02a411d819880fb1dc403e80e781522eea03ec00f0bbe01f41b140c587522c8a059c00f195a3094c508afc80fb02a4008989d0ee20fbc0c799e7024a15f40ce800f01520044059841304924e1c16681532e420efcad0913b0a6e0cd48658141036e60948b788991e523a2c797807d1dbd02ce00881250afa11c41f780a90166167c2e895a105de1b54c6086bf193a217c1ce40b387de02a40929961002215f423880e7036e0bbc36a86bb1939007e2be801e8153303400880a9018a06547b780b307de48c45958171034102ce00885bb0e9602ca0d0c0c50022322405481951ede2de41f783212a1204641ae814103422db40df8ac283431d2c00881ed184d06560628011032a07f45cc4195818a02a42dd874b0022177c059801107de08ec4c040c5818a3dbc05480c5002253940fe8b3b158a056443c9251108a21dc8f99719032a5ccc5d986ef2486174452981a1176106560ac887723e65c64377887924a221142dd8a591596621434e8be30ba2490c608411985ce01bcbbe40c58152031408c87348323411c0d28ff50daa0a7c83a411980220fbc9188b2b023205c677282ce82330fbca8483211c8e48c43a580112416144c173835f01931c4408d80c90e8e1afc17740c996161a2c17740c581521d2c008803107de482c19095091656031449b82e708360b3a062c35f06ba1bbc0a087dc81531d2c00880a9018a00c45cf955f1735031606480a9023200440b888d903ee03120b8c0a900222e64054811907de00440b881f6819302a408c8011191203240c2cdfd24de1b8a08cc01103fa5af406240c981520fbc0c280110826088c06280110446322408c8ff5208e0a7c14e828720ea3b0480b86d50c9e4644266968501910616054801119120044054818507de177c209822d02e3063ccf3857d0e9606440b895a683234b8467591d514ed061620b8b9a82e305041f68190815302a43a5853e81531d2c00883ef01525af496d8171270e0654166818528060a9436b419580220fbc238825f04c200242fd827f09a505c605492db00220bbcc539552815b02e4a6291090b6502a600885df015205c40ca938732c20a841169559015a527443b91f317521becb8c41718022065415083ef0e960a9415c81710ac6527443b8fc725c2340a0b8d38702a616740b842cda70e382433884d331160d620c2c3cd2b420cb40c242b9a70e1332152c011270e0fbcbab800b001a06bc1e695a10309065615085df32c208b405483ef00220bbcbca996d0b761d2c34c86d10daa3bbc15c82bf04ea02448bf819531821afc1668563293a21dc8f99884832b65b428985d10d5e1a947b3910503290a8605483ef0e9600440c7857d3146679ccb082a10a764e1cb908537036e42bcad0919705c90a86cb083ef0152063ccf3874b0493063c097996d05de15f436886d52b5e3bbc15f8f67013e06dc7da853683270bb477a40a981520c74008824909b60ed40c9946b1dd9064e054831d0492136c1da8193034b0bac8234193863a02a412484db076a0b742b8949d10f249441f785bb0e96004436a868b03261afc3198ffd034a0a8415582a51fcd06960d2837127122dc2054cd6901510c76054801132c2088c18e938708e237f4a35926f0ac6527426688771f8e1b8c65394b315ed0c7618e82ee86b314cc29b859f0c5a5c6a18ec69906310b3631a863330da1674166853683270bbc2e885130b761d2c34c86a50da23bbc0c985490ac6527443b91f30ea6554c3988b0a8327109c2e8996d2b5e3d9c390819286331ccc58240a98bbe0d8c054996107de063ccf380110afa11c43a582ef2aa656bc34586bf0c6a14dc0db81af01720b963dd83c681530fbccb6874b0bbe02a4116818f33ce0b94cfd831c85cb17441f7818f33ce073c17799fb0afa063ccb685131ece1c842ed838b2d4252a2054c5d107de1d2c00883190152153c2af847103265dd42138a2f2b5e1fd416a82e481531d2c1f799e70152490cad7921e81531d2c18c80a90a3a3a6a18cc5d107de65b42898011031e15f416b971133f6679c18c831d880a56bc921431987de063ccf3948332da004471e97250aae1c841c18f6705ca0f2c1e489f085eb0d5c18e42e7a26224da0c2c7b30309092656092cf170907decfe88770f8e335c0c8814915fd065619799e707ae15645854191a8ee4bf496c8c28830b570446b4171a56e1ecc29b913b0491054e9c38e4082330eac58040c9985e33ac9748b08818b2e6c9678ac2816700c45cf933116d902b62b8856d159d007e0b19816802302b43b887751a9e00443b88775015a0314059801f1ede032200fc011003e031405980ad0eea35a40c28b1f2a822c840a5873302325fcc3778fd9174d046600f83ef06423f5c0088185246249ac3b88d69084e100c47b8eef02a50316062838100210316062819d023202cc2e480ad0eea0d62062c119016602b43ba8011018a60fc1ec87ad0022007cc1f83d90ee21dd410e8119016602b40ca8b570922))) (q (ReplayFast.packedGroup 6 0xf5e0f5844b0702081c0a380550eea2ba41a88491059f046c72b41478eea112c1c082cf00aa2ba4630820707424b942488147184605ec8d98c7c828f01541c08775059e2ba42258c610f12051a167c44b040e1dd488f420783d61dd402a8ad708960e045bf8207172a0ed40bb936b17fe3d9451b42078eea24fc02a8ad700225c3c5f4844f17b60fbc190923107ae09f4167820706b9113e1f5814688971dd46a741858c120612061c6090185024e3048092802f182400b44398c125712038c60900e10dce3048372884f18245a441818c120602212c60914e1107e30489de883b18242b340dd8c12037220dc6090f091066304877e882f1824285401d8c12007211fc609047d10163048a4c880718247b343ff8c1231da1fbc60911c10fc6304918287db182435143e98c12563a1f2c60928dd0f7e30498b087af1824cb243c78c1260021e0c60927b10efe30498dc859f182416743bd8c12644a1d2c60931cd0e76304866e86e3182430543238c122d6a17bc60914110b5e304911c854b18243aa427d8c1233ca13cc609285509a6304917e84bf1824ab142398c1219ca11bc6092695088e30492a48427182496f420f8c1244120fec609117507b630491068287182435440e38c12185a05ac3810ade1dd402a80b50166050c07181fd064607b456e41fd80aa02d405983c08287050c20c8abe82874b8419140e395be40f456340b5826207f43ba80550166083c39980b50286498426c8b0510f21b0434c886f0dae19749fd8cfa816b04c410780b501c62dbc399926109b22c1443c86c10d3221bc33f93fa81c718242dd8733016610045b9895312aa254401880e30772144c2e8993d09b22c148e986c10d321bbc24c924318b61b5c43e8c190cd619c488283df10ce317205ac131041e01540598b2f016a12ea107c0550166134410783a11a35083e942887924a221bc43a80e30ade1cb439786ef2486083c63f8c630f4a4fd42378e66841f038c942887910de15bc39686ef24861cbc43a85bd310605dc1b88d8f08de119c733886483fb015496780b3046e1342098c775041e04c46e78c07001e07f2098c1310eea3502098c20f0e66097c02a82230262084c5bd413180aa1ccc12f8131044702ccc418bd5016a3552109c00f1765083e3ba805516c22d8c56880b3001e2ce49bf8ae683fb373c6038c810166542c6c94123b322300206bc5c12fe1015613c82232cba015406b827d0eea048c24893d7054a2e5411c8b8480ab048c06b84910b820154111841307b224648ed412385ee088c02a812d010a04a4363801103ee083c30786090172084c17040d780aa1dd43b8827d19aa25ec5cb80e30b7a003c9868c2501663334b3a8cb480ab088c20981230ee2124411193010eea09f41ec80d701c6015466a40d7972e035c5ca4123824607f4107c57d0446004416b8b6702ca083c388826283fb088c00888e503ed048e11181fd260215f43ba877104fa048c32181c3257652b40c5853704d2119464e81ed182909a600883f92b5d048e0b28163024507f630487750ee209f4111891d26022e5c5ca8b8f04d22e340598b6b0a0615b45c383eb03f9048e1118011073a5d5c85782d702460a8213ec28500220e946b4827c874b0ef45b383a504c6376431b82a084fb0a141118011077a104c5b383a504c618c42fd85fd0c6e09f4304823d07fe31a45ec427d84460ef414283a52db600445b382630c6209f446e80850c6e0a841708128877b0a14111801105ae0e921d4c01105de07da1d2c223073b00440fb955305de1a2cc3042d5850e0bf416a4397867600821cac0112c410dd6639800716f5009630485590aaa01848bf911900490d8e08a8de2865b27ec1968358868f1744ad78538865b0d341a3832c86b3392c2cb4343942234aa091d197024501f6b44807d19350cb678a903e863b1ad40fb4309aa9207da17dc2f7134d0be6120824307b20f341ee899e85d7090411e979105d50bde120823d00220baeaa981f685cb1674a1e42e18c120904a7541ad835a2ea216ed19b2f561bac3b042cda81e0ae642d89e8854b049401042a185c20a7e17c81f6850f0bec7f281f684db12748ab84c884bf0eb437d90de84930f64cf342398e661c042db932483ef2e640fb823933a2636a11dc3e9144e4ff211ccb99000e3374059897e840f5db4af682d483fb16ecb9341f7801e25fa0dfd7f52f6e233c377925133d246620d2c2392d8d0686392902c833311f42408560832b36ec0038c048323174c35c4185848254720b8c00f1751046624f8a0681cf252464840c98e42181c302818f0afa29e428980c9190a039c1c58389023254fc13695530786383208cc18f0a2615f40738e432d423224335826c81cf1c848d78275074a5a8464440c98192004435a85d30e42063c53c955505f2073c13a812f2d060e22064c6b505fa29e42e981cf0afa063c28991af0e420e2409786b50c0e181453c82f9078621fc16c40c5818a041c0878f20818b3d3c08a8edc81671dc403e803101cd02a60908eaf2b1d01f63b883ef002202cc03e923105ee031403ec0a9177601f4054820702e2342c5919261029221dc3e39477188902ce054807d040e05c41f780110bbe02cc190920b2a124b5406291310232038c248869b15b22e5c2db817710fa0ed46009561273103161f783211c16) (q (ReplayFast.packedGroup 6 0x2e2a3c0c04d0fc62d72324c26907a9046e324811a83ef0c840fb477f800e324c909876f16d6290c5c083b1124d1df6190835c8ecb362c0078bd08eab147409447498bc604a23a3c5e3024d017e545805900bd1cf685d82bb01cd1ce62be99b32466491239ac6eb0e911ca622f80a68e1b06dc11945dd951e2aac2118aac876f17741db44e3863a138a346c48b20ca3c4c83189c51d791956234861d0db9043669f8a8f0a0e13ec6e84105821a041208bcf49022e2622320c50309f231e2301c50309f22d62271c6e12b5d041e7d88ef7020e3d0a13cd1570c6a119a136d0f113ed046609f90b8820b37b47a481051e2103e66ce800717d103a6302849d04f102a683a90191e9a5864824406981d2138c0348129043e09b2034c4e308e21f4407481270c06178411e85dd0baa046450383c10b4e1274034915d15ea1d8407c87b5078e19440cc406989c61a9c11e80e90c0611c408c8419024e04a42f080a9013a0ad43da806912660a84c5793ba89c703a432086b3024e13343e885bb09722bd4271464181d21ca40944603807a049a2c2c6310dad138e04e87b48993196c071432b8cf604b2074c0e90baa1734254873c84db00443bb40e9865603a400683ff04da004435885e10b5a12748ae82a131d23b9c94a820906b61904b17426d865603a400683ff03b6146407885dd0972098c13685fb0c622f621ffc63704c611c2074c23d01da03a485c8045007a1ce4266432b81d203b411e832b07fe42e402284cc87ff08f419583ff0dae19ac31884c9056a03a4076800d04ce04b4104870c899303b4074832b049e095411e90b903b6177428c80ad05410ffe19583ff049e124e28e82a087ff1b0419580e901da08f426485a70d1e09441e090b90d1a19ac32986550ca2106c249958307fe0af2249c5e100220cac264849301e2037c1ec82090c826154ac687770f6a149c22686030e6a16145ff84e3181516163a3858517c267d4567474797ca67d4569473597ea2fb42c28bf08d1b1a3407886cc8e1b030c2ab468f8b761332264c6b10b761322346c0e901da1a3c346870c865711c4359832b0a9200f43aa432b8daa0caa376c0d717ed0cae3598747065615fc39a432b8e8e08f435980e901da095485c86ed06560abc3aac12d0e53087c3944753a0a63c9c16f90328ddb0d6c3d993ba865703a407690b903b6151c35286b30bba1bb424b93bb252a14e4195874922e11bb62a6854b28da16b4368865b0dda100a3a3c6b309521ce409092570e7b02d43bb4739825a087c10e87378d661dda386c5dd202208f438690b88e6b02740968729843a1dda393c6d10cb51c3602284ca8e07187423682988e0361b423346f782ee4ea2378d67902511b1e06f88a286cf15bcc1342db85b60d9a0fbd87d03ed1afe16d8ed687f30b6c1fc43f387e607da056c2db01591af616d8a1a8d770b6ccdd4191832207da173c2db05cd060e0c181f6830b06140fb415385b6054a280c50103ed030e06181f680c7018c0fb46b9af2207da35bd55b03ed024e04981f68d6b5cc40fb46b1b05607da037c2db00dd0dce1b981f6803300640fb4011802207da261c4c303ed175e16d85d68d5f0b6c47846a9af0a07da353cc2b03ed1a8e4ee81f68d370b6c42f469785b62282169c2db05a519ee16d961e8cf30b6c650467385b6622a29dc2db0a7505f60be81f6823f047c0fb444d889a07da338d12103ed0e161c281f681ff03fc0fb466faf5e07da099c13303ed196692d81f6880b10140fb4657afe607da321c70d03ed190662f81f6835f0b6c0d7462d85b63ac230fd17703ed185e6b781f68c230b6c75a460f85b63b12305c2db31e5182616d8b0a8c030b6ccaf45e785b65e5a07cc0f903ed0fc61f881f68bc70b6cc5345e1b22a07da2ddc2db270d16de16d94c28b270b6cc6b458d85b662ea2b6c2db2989159e45981f68acb0b6caa6456385b654922abd86903ed152616d97568a8b0b6cbd8454385b6224a29fd6f303ed14de16d8e628a630b6c71b451f85b6576228ec2db2805144616d912a8a170b6ca3544f585b65b1226dc2db2a9d1366aaa81f689a70b6c49044bf85b6465a25dc2db110912e616d913089630b6c89744af85b620d2250c2db1139126616d914888f30b6c8844143828607da128c25103ed096612c81f684cf0b6c13342f185e207da165c2cb03ed093e12781f684c30b6c130426385b6098a168c2db05a111ce35381f688e31adc0fb446785b61afa17ec2fd03ed094e12981f688cb1ac40fb425b84b607da179c2f303ed0b2616481f6889740ac0fb43ef99a607da1ebc6bd03ed0ede0cb939c86cf24dc0a9431b86d20c6c40883b6859f1044ad0427b9ca25b9c44d82df1eda147c81a423b9396411a103c52b001e07ae13d8d2683b35b9c44d82ed1f16426c28f90a8828f076411d411b8d22038a05ac131016a112c39981eb0eea0154103814706ce0b3c1eb8767018e233446986f90f8e205c8f991cb0922559c08d8727168d0f5e10381eb028e112c1c0877500aa0f5c08d849106a22c821ebc7751cad0b3e0f581470896081c1c0877500aa2ba41a8849107ae050416787330ece031c46686ef102e0d841898321107231b21ebc44b040e00440fb805507021dd457483510922051c2e4873303d60f5c3b388cd0f8e205c8f98753023631b40e9921d136d) (ReplayFast.packedGroup 6 0x2a1c61d810f175e05cc0c789d2821f1ccc37c85690a3634b45d7937523b24dfc0e681ad1a3a343c25695b5064223340a094cf04924f5a07bc05905c1018607b81170eea08ac893876f00c22a1c087810704562a1c05c916f2f865c2451288dd0fb5043e08380b922de5f0c0be87171b8e26e2083c107021e3b6408a8f3e821f043cc8d40f78eea08ac3b781170ada03dc3078013001602e422880a312961b443dd8aad15621a747e840f78ada1444c5f40618eea1dbc03087690fb20bba030c76f022e01842b685370c1e1164228913f0c1626c427887bb0d9e2ab455885dd0d3a426a030c19b017203dc030811a83371dbc08b85df0482048c0cd803d0da6005623f80150f91066e08b87bb150d048e33a82b5049e03645f78bed14b60414c6f411b8ede045c12080b901ee5f0c032941731d2046cab9866b049e024c091851701ee0194b8597c30c62176420e886307ee1ba451983fd1d0e4adc0e2822b0bdd048e2bc85810e2e371c1158fd4823702e407b8065282e63a4b8589932f8618c43b781170bb20904c78812309860e447ab811b030a66d4325828d0b4e10742c085ed12c205ac7af41238afe0e74b7187d7224d045e2ec82410802045c21e80b904d6066c07b97c32e160194030941710820b54091825d0da60bf4cda85a7057215fc33a910d2fda11ec1ce98ff2dc608ac370999c857310f4135819b0172045c09184010da666d42d785ad0b4e0b5407b8065282e210417e863131d201848b7876f2f861fbc06f80070bb20ae40c2866b2a7e0e443b9858112c60e341d7842c85735c2c26187ef08023d5c12782b911ea0ff41c986150fa50ae63d988632cd90976091843d022e02e4135819b0b361b4cc5f412385aa10f408b80b904d6066cb8597c30fde5c2409185cb087e0f942e597090ede17ac003840109b22e041ba8b7d04ba0ae49eb44d9800e00dc6008c070a0a17a21f2c4010ede001c52f8a390bd600da091c43d0172045c135819b2f865c2416a80f700ca505cc7488410ede5c2c3f780070bb2090417e86d709861b2c274812304a6024c1078517107e294c1c9c007139228ac5d898df1765048e3f7800708020e443b9868d129219940038bfd0762048a16ac43d0172045c135819b01ee0194a0b884122de1dbcbe187ef000e1a6417884650daa5c2415d90bb05aa2e5c5c78a330b8a1bbcb3942d5857642ec5cb80d7172509ae21e80b90b9a126c30f81af272d066e08b87ef087a037c0cd82250725066e3b7819b022e1f720cdc19b0c2610f408b84010ede1b5416a826b0c160bba16ac5790b961f7c51980b90482060c17e83e509865bf41d1839105621ecc4318137026a1e94a47966c8337184c21e80ef017209040cd84d90b9615e43b791270a66484ca818121092e1e94bba88410a020b5436b81830c7613a413483228a0310f405c85cb0ede5dd4420949b022e1fbc200824105e211942c595b109c6083c2d784e71fae5a8c86e837f0e79136608b87ef087a037c3b78393044a1f721c9c39330aa1dfa216c007085a10344f789c0871b001c56083b307190e4e0038401025a191c03690cf1381066e309843d227e09ac35b819b05fa15e4c0a426ba27e02e40d782ee8337184c89f843d01de045c3f780070bb2090428084c309b20b2c17e800d007e1194c0a826b0b96484c51986ef0b16139c317870907e21ffc7eb832103360e4c7158b6b2f6e2b023ffc3c3226918be2d785ad000e10042ec84e32b6215847eb96a306fe0aec85d93272f9e2e122c5c4652c1e0c8c1f881cb0e1218bc00389c1234230042c58ad88c5f001c5638b710b162f0a309c43d01de02e408b8401048215fc4b4884131d2184c0909127221a166ca4086d30da2468ca2b82d48c2725a42bf97092fda18bc1ce86690c2601143b4c6d505f9184e061861307f910f63b780071776045c3b7843d0ada13c43f786c10e661da446691f3301222fc3f8c007037e2ecc529935d15891ce60b2801f2f4110f63b781170fde10f422b845108b215742a58007080209045dd8b6f037e4f5c01b91a1158a233446a81ad044a43dc4198a53305a039c7fb824f0bd61ce494886a30d220b64b6d90b88e732ec45d982fd13d211941f88bb70e121ce23f7c00712d51f9e12882fc887b045c3b784ef0b3613cc36087e70da210f23f6cac7044a295221ec5ef000e10045dd8b6f07c6666c8d08829175206fc562822514a660b435480e6837f001c5b78bbb037e10f23f3c76f022e15e42c087dd800e10f45624647829e2afa21ec00717762edcc648b6e871b10f45c941178ede25cc08b8581043617bc893859f27420f6410d8581000e2edc0c582f7a69e614208bc007022e2b14cf58bac822f25cc08b838d05ee001c5db8bab07c2664217bc0070b9615e456281a5834a2eaa08bc1df04824b6c05c80f5022e0bdc0ba81d7800e10045628bb30c8e06b20bac3a50e2208fa08bc3f5000e100452285c10ad227b46ab81d7125206b4360842106424adc7eb817529024052082c105022d1f6e65e8505197d07067d781c11de91f66345862b08cd1f5e115878d8e126672376c6ed0f191f4e78f8ec320fe271483e47b9827a0d822f3c5e705e1161631b85848f5b099c2a485848f4b0904b0490d105b213c4276976d2eea019424b8ba48f3702e42b184f48f330f5c2664785801e))))) (q (q (q (ReplayFast.packedGroup 6 0x300c36590d5271649e421884170dcd054602780f300e208242b3824f0b9a155c12984710fce1dbc038837702063f2c601861f099a3f5c22187b32b5903ce038804f08e20ddc0799427143103ce027861f093a11c43e8807106ee091c35182090ace08f40a881551fae3b9c19480f282ab013c238861f093a1a8c16c829e82a3013c0388377048e08242b3825b0c3e169c23884cd040a17643da857905ea38c47eb8f97053d03ce2bf839d33e5013e03882010eea0ddc2e680f302a2013c50c80e502aa554c0c382410c0a18343458c7a830f12fcaa94155a8da22dc24e815502060924003868282ab210417140e589720ffc266404f809e0bbc070c5e32aa5013e0aa807102a2080410480f301c21dbc3ba837703e6173425486ff00da039415083cd07a615241ab83210b5a39442658421033e25840c383450296013a0cfc0070606102c82340e58ede01c43ba837702a2040c37f80e500b201b40aa8201041203cc07081f30b9a12a428e82e10f5a4a5411a8ee7028216b42658421030e001c181904706da618a0c3c961009e061c5e883452801061e06681e721e21e9a027cacd169e242c486804f16a9055603881510402082407980e10eea0ddc37f82b502aa02e428e85e70dad05560818753180617d42ca816b019a2c7c5338ee882a303840818fee828b00f437f40f381c2040c7f785130b9a176407985b3093a0514aa9860b22e20a820a2c5130bb21822079c10300e20ddc2e685ad099610bca1886fe81c301c41bb81030b9a126c07a80e1099610bca1c86fe81c301c407980e1093617349cb84cb035e10cc3da955281c3126c2e6814528d901c6038849b0206038430f8061028a126cb0785cd272e132caa987b50a761e34175840281c317343ba80e1272d0516228871c81c31b4411596d080bf126c2e6805e818f1ccc2ba819e809f1be42b4851b0a1a1ccc2e480cd0de625740aa80c7124e038445e88c5118605040a881450b2207449068861281e093436286c30c3a013c43486d90dbe0c4ca67404f90a64a6ccc3804f06de1dec0c341f9813e55ca0b9cc01000e36d2038c1730ede01c43ba8d3482e71dbc038897281b7093c044979280e3040c13580070fde036c17f93d711aa20ccc2186a316de4f5c46a8833305a610c46991cb11a2215446690f70e66001c8d088a327d607e40fd858902e614f41598939178e2e445f28bd72db60c84038844b18110ace0fc859108e21db4cc386c1176207545c1426b82061dd4b1982ff04d630ec5d787750b921604451937f134e343c68e82b31a6215a437c9375035a2b84b6d8333080e1a8a199d0b9077a462c0458421091e1974a52426b8eea34ac3ba81032c6634bc07e826a85ff1dd4081822b01fa041a16ac2a10a8a554a135c4ff1ea509762f087b50acd06fe3b781be848f185c27e8247158e2e141da877517820bfc823424789fa185c12e876f05aa1dd4356826b1fea1bbc38b8247327e2b045c597b716d50b5627e861704ba1dbc3ba86ad1fea091c5608b971716294426e882c85730d2c5d2871684d70d2c4a7816d027256b212ed15d0bc2457428584cc84930e64294419b87960cca087c76f021d05f669f85051b61048e6de85051b69043e2ef81170eea048c00b8dc70e2e01840be821b02da043a0bec117002e1dd46e396d482eb3bec7ed81151f6d043e087814d1f1e3bac08a8f78821f00845e0401780c2176412085130b9615e43b791270436043ca0b801702ea065c2b084170e3e61b434087f510820bf4431863d2a0505d62ef81170ede01843ba80170246043ca0b8579224e086c28985d9193256cc06280f52bce63a41028209021215841e886cb0dcd048e06c8a5a821313b427982091fad005e08794170af2172c0308017224e086c3ba8513022e17641208123021202e407a95e731d202b41028209092e0e9419181750ac23f5c94a8ba50e12492c1ab84392b9610dc01f817d150e066c4888eaa83372e2c65e8cbf15e6288c945410989e61b2c39d92db0211048e2bc85cb0482225c388815f02ce540c21c863d024613ca084c017224e086c2e587750a26045c2ec82410336184439d812303be093c12d820f2d762a1c4ba80c5818a3c2c7a281092095066e89385790a2617642798ddf040a158439180f50749048e30886d105f9043e2bc85cb00c2005c893821b0eea1dbc08b82410aba156c22c845108ae043c2d6856d0d2a139c251960928164b6c1e182830246125c524889701c5048e2ef88891932048c0cd8aef1781048e15e8123056d066e2ef82490722253cb4b825d01b22e2a087c45708b215742bc85cb00c2449c28985d90482043c0cd81df078a16cc10a820f09d661b43ef86d684bb1994755424981b22fb20cdc2d921a21a4caf484f0821f114422c855d00c2005c893821b0b9615e428985d90482002c00d80b92dfa109c3e487f5078a1b4428f83a305f9005e89385cb0482126c265960d2c1e10ec08780170d26083c3d086a305b1043e24d960f04824364a0b860f017203d4c74820901850186030810f08b21c72087c49b136213c43688fca80c3045c3ba810f1a62045c3ba8baf022e1dd461d85cb022e1dd43b78d2d00c216042ef81cd1a6a4dfc1ed87331a1e3474c32818f2e02036408dc1650392225c0c2410f8eea1dbc08b8d3500c21dd43b781170e66) (q (ReplayFast.packedGroup 6 0x19ec0fd82f3001209fc7988f031e3a0a540138b831e1a3ba47458b5d034601343f48aed02e61e5402a970b1bda01ea181ca53152202cc0078082860318dc17fc25f01e5079e0f38335180d097e34583950c6e18ac319822780223d64af98725007300e478e413984be089c09c894f02e10bce00882f30d161dc423386370382004217cd0371196415a179cf9300210bbe14282e79fa611747e68fa906c63bd2171c01109c20b4e069813085a303cc00895c1008a0104162c27b09210ace13480b700ae1ee40f242ad82ca5342135c2ad12dd097e1b2824a84bb1dc4126c4a90169092e1a5817084930d7c0b841378a3204dc8b8419fa12a067c83742479012028211ac5930b6501ae2a5854f00d507ee31b81f98082098a0f3c33501a2297a0ebc3f92e950746345863708cd06fe2b6858d234a0b4208dc68b023506b633985ff215906960d7800b219505c60d6929d034a05c461a41a58ef202cc67d419f8e4a423a0cdc9690a2615ecba085db0e3e107c1ce91a2830f4b6c2a0920281d317f407440238036008a0c1c7ef175d05ce11082c482cf57e41434163805e1c0a0afc2e702a501be03786ba82bb170426041558cf200420a8c2eb04bd04be375819a823f0b4c008411b90820042089c2430dca038a06ac5cb1485031e0038b3680e3044c06a405f9656047a01bc2ef05f9007e02f876f009e01c40638037333a484c377912704360bac00f812f2932001c55b87ef02361d9c46691f3309e601c1d88b88825f05943c685cb0b020e8c55197a106ba604cca8411b800e10043b998032df22dd2079d55305e5007e02f89970b8a1ccc03880c72db600dc893821b333a1bbc3c685cb0a26160402785d901e6007c826811b2b7e4f5c46691f30e9a602434c82870ce2045c49e940c823701c406380370bb2013c2c085cb0f1a5b6c079801f132e449c0b288970a265bf413490b9025e114c334848f036a046a097c20f094a038a08dc071006e031c893821b209a017c2e2873302ca2e94cce86ef0f1a013c4c395f730f24f5c46691f30e9a1a6436b401f8b0205942e58897333a144c02785d9031e0c843be801f0e7209a4a4c939d04c6046c0f640f382ca002400996fd2316022cbcc98132b2900de3b78007177601c401b89bb07b20be41ef40378fde1ccc063807100be1dbc003840127ae233446a91f310666024b6b8a43335200dc547982d1726093c17e86d5120e58e2063c07100be001c4cb85c501e6031c09786f90ad2355c5df89af24022dc2097c5c5000e2f245f386fb2dc248041ec93611485031e03885810b96031c2f740fb8b962e94bd0913f05de060a063c0c700be265c2e280710436054407d9199174a1bbc0aa83e32dc259cc34c812e82ab001c5b887ef2dc105463998007105611d41d38b7081f701c410d87ef0bb21dbc0388581132e017c2e28513043606c407d8151018e001c02793d72dc2234446a8b7110aa20ccc168b8529322f0ca538bc7022e0a820a8c6ef0d3256c427196730ac20f6496a904c81f701c40ae8e0f02c6086c06389970b02017c003804f2a0618fc5b8812f2fea1b54a5688d12e12123c42a80fa825f01c410d80c7132e017c003804f16e20f8cbfa88d111aa2154419982d170a0bf489f89cd03f203ee5e384472ffd03ce063805f132e171403880072db20f74b7091db17921bbc8cc815d224e086c70798cb16e21b1c37e40c7932e01c42c0819d000e031c3f68a55006e484c5b885ef1792062c2cf82f707b24e82063c00708020e9c4938bb7242620ba038c0070ede2eec038804f03ad01c64ac89b500e206fcc9f80f3000e05fc1fa80c681e701c44cb85790b96001c0d240c78af2172c11f92db246217f444b87df0e2202e434f816702be5dbc1e78b830f822ec2038c9971376001c1f08bab000e265c5db85950a4205041f1876f000e0c845e28abf0496533a02fc0071766013e027805f00e21dd4543405f8eea1dbc0388d3500be031c0bb85cd0eea01c43b7873301e6274c5e89205068a15e4bec40f380e2017c0ce80f312c20d443ba8071175d03ce3ba8071175e017c3ba8071282233fc063805f02ee17343ba8733039a43241ec857925ce07cc03885d925264aa40798c9132da03ec2ae82d722721a9436886d52876007468e40fbb2da4aa42e68301025e038c201849d099d03ce1da87c11eca0d0a063c07100be067406389610eea64fc0388c3a818f1dd4038876f1a6a146c2e6877500e2017c2ec80c701e663f410f81df04ba495c2a3854f217e5ac41ec80ad335e035a079c35116ed031e2e6877500e2017c06398fd16ee653c63240c786a2031c5f640758da21b54201943b0aba04ba038c76f009e12a43f8876f000e2eec038993f138e017a038c007009e294a02fc77500be013c3b784a900e20ddc3f840718eea017c003804f0ede12a40388ad90fe2087cc9f925701f6153c1ec83dd217e2b2a038c77500be001c0278a3a80bf013c58b935d105d013e038877506ee03cc58b80f3009e4e7c893876f00e21dd41bb896100be05cc1a88bec80bf449c4b0939f020601d47e68e9b09fe017c5f88351153103ce0388377009e03cc45f40fb800e256a079c007273e040c4a380f3106e2b12079c05f31c5013e45f8071020617341028201009e11c435180f30d721f9c0a8857f0cea03ec0ea90b90a32) (ReplayFast.packedGroup 6 0xc9c85c41e5896208d20d0d05d05da3cca0ccc7050e16038a0b9c78917b5047e0b98f2c81af00447c980111c4638940cc8193025e009c34c868b02aa06840f2877503f6167495b85d12b120f6408d811f092202e40839693024a035c55e41fb878a104a0f2c0110ebe1a5a0d0c0110a86064a0ccc01103261d2400881c1032618dc19580110326104c1ec82850da20b9a0c9cfd103263eba0aed457273e1ed209ec771034104be3b8807580ea1044008822702ba12e41428027098e0b14368812f0a2e0ca4375813d1c4a180209ec41107b20b9a097c011044e009c1a382c506aa057402284b900ea1b54368812f027a10441ec8011044e0bbc25c413d87860e62097c0270d4a1314263824300220c9408f837906f60df420189fd04be0af432d81990a96491ca3640758022089c0ae84b9058a009c121812f064a01d2097c227058a104c008815d0972009c26384a90daa1dd436886a5027a004c00d812f0e6a4f3419c86070dd207ec4fe827903ba02dc9488283057a06f405a822c825f089c162815d0daa1dd4368813d0022009c1aa834704860ca4201812f03430934013412f804e1a942638413002213140978e51034208ec16f8f1d0e4a3cb20d0c1a1207104be0f18011097204bc4ff92470f6a00cc22985b70f62123a09ec0270d4a104c00884b9008a090c09e8329064e100c85c845b04ee196c15e855f01120fa402c940b045904f601380110e6a179c9e689fd22e204f40f28201043a08a60088753117e0c0a0aec227004e0b141ca835500220d1c248827b02ba08a4008415d844e0b141aa8011004e0d1c1ca849104f60e4c1cc83c3058a089c1aa8011004e0d1c1ca849104f60e4c1cc838d02ba06ba0cfc125157905762098011092209ec3ba86d5004e1a64009800b01720ffc0cf821d2bc2502caa0854f0aba121c05187bb147e01cc65483a102b9067e25480b5033e22fc04143998672006c2f343958ba223b21c9c2c5065207ea0aec15d216a2af2162c027044e00441a38549335a15142dd82c5034b0694008434789b61b941ab875b312216ec1a342278022089c079803705d25a84345875b004e18cc089828d025e174430442278752009c1c984c7312a089a1c9c01101e60e4c1e5858c87270ea4079868b00225a841748608871b16c42d285ab0b3e0f2430043778eaa1b5a1b7c03d0a910db62a88517099109e68b8827886c711641344271809a1f8c138435f8d66009a1adc77101690d66566800f16a50d46699800f175d0d2e1a581d314610d2e54d8b76868b0a749e0434397a22f7c4068b76867b0e9c1d68acc866f42e419ac0bd22350cce662800717290cb6823834120810c4e86b82dc860308f4120828685ff0fb43b042f3807a46c216ac29b06ba05c2169c8c903290b461cf876485831e1466242a7abda533a14dc33d2f9d09fe7c38f89096a3ba2060c0892171012e0279456806700cc06084b90a26012a060c0c10f0600ca060c27f0066144ca2b85a70b321ac42a8855304be030439386aa84ff15442a382b1055e123a114c3210a85030601984b904be19b4355404ba8ae169c2cc86b080673954730803305520a9c1478e7b1c8a193c2fb8de480670304114827f049e0044019835b0a260b4c22f827f0182012c0038e750c4637e436e8e78818316a4114803304fe0d6c2cc80b1863a1d82025c27f00960a6c727404b9caa3984114803306aa02c413f824f0082117c11e85510a8e39fc24382c10aa615541c485ab0b4e1464507864f22c60304212804a81630b440588e4e85a309fc14dc2f11cfd02c611e822900660d6c13f824f053615442a396a7090d012e73a8df91bca3a0c702803501620a9cb2a969900950a6e00882d11cc20e6c72a829b0a260b4eb488e8485a30b0414f8a0f1caa39846fc8e451d0639e41478362859f0b3c6fc427f8a8e09fc2a88486859f1e8c72a427f80660104318867504c500ce01982298aa2151c13f85470aa212343188a170a2e144c2aa90fd0e32144c37a87bd045109fe3f0848684bf393c6fc82df1ca908a62488b51000e2b520fdc543002105ce81c82df20b103461a68ee880f70cb44fd835900f60b7c822833f20a101ee19681731e49009e013801105e6097c03d817107f256bc07982d51ca218dc133800d05a20cb4167833680f70044079863704ce1d7c3ad82d0804f09fc179869904be009c3b8801107f203cc31b84670d0e0344114821d00aa04c4208807b182602cc268407b802203cc17c84b503f612e4022844112d20b4c2bb82ff016613e4a29807b17c90bfe5bf970f089e2fa413e8bda85a72b5c27c8ad2852b2f741d08ad884ff0bcc34c825f004e1dc400883f901e618dc233868705a6034620880d083f7415416f903481a300440f380f30eea0344059856f00f6514c55240d189c230140688a5c804f1b440134173865a165c19f8f1a804f1b5418082ff03f602cc008825f004e3c747968f0704fe1d4c3b8877507f205cc0b883bf0e4a39442508f170776349a0b9c33b0e2a05ca0fdc2f3082207ea13fc41105e507ee008825f06020bfc78e86990ea61dd43b886d507f2119c343807b03f63c1c7988f1706d20eec6c08d7f0ec62c120fdc0111e5a1dc478e87b302e71c94728407b80220f34ad091f10f660d549db849128ae09ea013c30100220bfc3b882630d5e))) (q (ReplayFast.packedGroup 6 0x2cc03d8491002216ec38d8fc904f606940ec407b80221dc40b880b3092216ec03d8011019a1c5c0a2407b8a8a152400587170022046c03d40b384721dc411d80d1016605c40d68397182506b6008877102e21ecc37d813681a308e4066823b00223bb424c81ad02e204dc1a680d105da3dd211dc23900223bb4066821d02e2051419f84db1eea0bb477442398ee200442dd8031004e15142e885390f6602bc13583cc84470044248912303b10846176800281a3034409b41eb8e4a03120b1c00304223caa018c0af04460044018816303d500c601880d7015e07ac0aa80b31cad08a63928f2d05da4162111c0310541087678b82ed208107ae01880d7015e05543b8878701ae00c405781eb02a906f61718d9106d23c5a0d0c0110e0e04da0b5cd9707422da20b1c1970d79055600880cd1aee0bb479341459dda04dc196834105da3c5a018c0110d32051419d812f02aa0d7c2dd854900621b5401e82f30692300418c8bfe82ab0a6c00e894e828b0d7c0138011015e04bc0b586a50daa00c412e81450f420e0c2958752828b009c34c8011028a0abc37f8a5d0632297a018c0110a86009c3528637047a04bc057803101ad051631b83ff0cf612e417981450dc60d24539403180221d4c12f89fd006205540f5821d032e0e0cbbe81631fda08a20aace57006202cc0aa416b825e0044124801d05a9058e0cb84a7070e1c7c07141558b1e2eb2060c2392f6502be20880d680ff1f14007840a80bb1654b33405185de16ca026c775003e2a1a01ac02f1dda096c0c2402f87360b44160402dadb60302001c0cd0006416c84f81151e5d00a62b69480800720bc000c0290006000401690a3324a049a016c65d000600040168f552c521b5a016c7af005300a4001805d0002143a014c00300ba0004b304003800640840148ed1005a426cafb90a320b60a4c3228001020600dc25c805102a900b6810802d214600a476880010006416c149802f1eaa048479782a106ee427c32a84b50022001c65f402f8526187432282c70fd621b43338469213d00b601b902100523b44081905b1e5e14dc84f84b5006a1b4c8538005051e41da002d16106160014b2187fa805300a4148905a80530004081802d0052117c017909b000644fc01b402f88d6427a016c04d005e00b4015909b20063e2c8ae84b906aa41dc835905b06d6454a014c04d0002040c03f879710da00a48518163142a0a64138909b2006186c02290a9145a634a014c10320b61e040d04001806e00040b590a2800302bc768800105423cbc82d82850006040c33a82b1227e408484d909f024e11ac28e8029214e287c3c7416b815e0004150865d02d6049a057c00105423cbc82d80030206027415782b5227e4084851909b015e0c3c7aa816b8a3a1b5a057c0071fa204847aa80af213d0006797905b00023b4415782b52042428c34281559eaa04847e84001849e05c412987e720b60a140018103037a0c443fd879320ee00040b590a2800305541d68000837b41dc12783a702e1068636990a682ab117c23684412135000e01b804f00d206f40d0905b000605520dec1bd097213320e8c67521c244dcc05815b231506f60de8e7f1d020a8426687cf0476049c02286d703aa64842e880ac837b01a402781bd013205520dec03d01c90686034823d009e1784353824f0fa206840de90a32c16174457a815522724bac3d981652dd6088a0dec0690342416c15085e1009e040c32e86d7037a3d54b0c9663204106f602c80b90202055448187a88343416c797909f02063b4409381a121461b5c2379629136640820d0c1a10da6649485390210c4e2d720d0c29105564084c9290a28007067484f84a9020605c434786171e5e0a1404c8ed102d6428c23780010f221e543ce87fd0006001c188416b850a1b4c15890a720ee408450e804d071e454a0aac857019b1dd406b841102d603341819090819b055400880cd1e5d05ae0aa80111e5e034c1ad41558eea1dc45dd8319177104de0d090a880eb013c0e840398b8609b4291401d8c66136c17580f32d420ba4345875b08ce00e4199832b02aa01d41e28413051a1c4c36a86d104d6083c00e86e11746010c09b8dc5231605ac0de913680eb1d6c01c832b00ea035c20892b68657136c2a180f284d70554265403989b603cc34586330eb6119c17496a10072117c5d18f9d04d61b5401c845f17460ce41a4403989b603cc345875b0c66119c17496a106562e8c7ce803904d714b430440398656136c36a95f300720ce415f826b171a001c65e433989b603cc1a385e3035e04a40db95ec86570ccc19c834709b61b54af9803904d60caa199c4db01e61a2c3ad863308ce0ba4b50852f0a5a3e74304432b89b603cc345875b0daa18cc233804f0dde050419c832b068e0afc199800f115e2e4a1a3c4db01e61a2c319875b08ce013c38681c08673136c079868b0672026caf688408673136c3a380f2865708c40e04325809e1dda0a9c5d31d3a27fc70381531c5d0bbe2a9836c85cf05aca6742df929e0922120c24109da1f2422c82e0858b08bc034823284f3181c2ff823707dd09362a6948683c3007c69a41bf803615b40df847903c216ca08dc01102360762121c489024e0114170423b8a3a049a07cc0f913c508d65e883eb16ed03e62fa8007001e1d941f380f883f7) (q (ReplayFast.packedGroup 6 0x582409f80910ff201f209fc001016615cc27885af0b5a13cc22c8551088e156c2ae804f0bb21f2440c80c306620f641fe813f028205540b8805302e62a52029c00103e2014c566417380022fdc5548b5482ab000452489610dda07bc1c2885930a25b3c54a817716a903a634588410bc6002c00d87c880d3000413f8b4c8063000401886b3064900c63e78001009e1cdc00080370b76381c0198045047a055402787d101d201a401882a1045e1bc404c80b903a21ed457a85d125d6059429281e50f665bac01240e98002013c0748231032503a600087d1006e16ec7038033008a08f40aa804f02f24bc450380e9078e2bd426d8357093e19ac3da93bb078242e4c05808d04ee05cc126838882f300041924173800208cc03f8fba82ab12e40aa816bad4200dc174917082ab12e407987d1009e01ac2a14145800234ba019c51300661ed209ec001144104c604d80b2825f0d24092c48b0165048e16b83fc8237027c05940fd83be0fd491640e78002053a06bc24f057d01fe000807e81a35bb47ab864f0c62038a066c0011a39032e0008a471a390306000882e8167251c05940b581964df2059c0011a5502be00082328107172cb86407d8002039a03dd0571d6e11ac82a407380020d42037c03d006d01ae00087430eed01560008776808f0004169850717e50106b0482a0807300046874031806e0a84096853706ed009e026876f009e0a84aa9858508ce25a489f860b2eda394400f801d8002048c37c817c8027000469a401180021f12004cbaf000302bc020802701ae05543ba8031003a004c03d800100720f3495b8771002201f400482630cf6134c31684af2eda237402396ec8013000400487750062007401380d702aa01f4009807b00720f3495b877100aa00442fe85ff0c621a6c42088dd054e1eac2bd815e800301bc01380090eea004c03d841302aa0044776983f04ae00c41df80391fae0f343b8823d01a201ac25d851d041e5ecc32984ef02c604c4000891702e500063ba87710012015400880b30d3a0002037c7750026009c36980d080831dc425480b5001100761c080098012004e113801105aa0b7c00e803680131dd4018801100261dc405780410c761ecc131800b0012077c2b1400980260044020863b04c600243ba8031015e1dc43d992b70cf6136c03d80d7097208b41568e4928b60a34231828111ba384c33b40418eea02bc018804100724ada020c775002601ec057803101ae004425c804100de4e4c92083cd2b5208b42a7879b0429010624880af0eea004400984b90082098c31b807303b2035c10c86310062004c0088355036e0f34041869b24d5020e00987710dc6118a039c0130022010413186370bfe17f43b8803905420a9c4204041808200e41b04013815e1dd403d8257006201ac3a285b100720f341df833b07721dc403980d7050a004406084db0e26146c116819d019a1b443cd8013117e020c84940cd81ae00442008eed02aa0334092811b208603f47bb41259e120c6c771411b843a3c347ba80fd86d2498a066c01108020334176821d06363ba2060c07b04ae00c411e806b041e19ac01c85a30b5201cc06b8361045a06e4c1281b1235d01ce06b80110442086401880392b520f343cd80d7044200c403587450e6200e41e6807b077e095412b82192b5208f4008908b0832502c2a7807309760a9415e88c101ae08840188039256e1dc403d821900220b9c36882db085e3bb40aa84210182102c0078851037901ce06b82210062502c2af855d00f6086411e825700d6083c1df80d100261b5432d82af0f7601cc51f83a10606420a009c013027a0342009c0d1006200e41e6807b00221dc495b802704d61a6403586931082004c2d8879b0e8a1cc41df80fd2d7a502c153854f085e50e43dd8073147e546c4618a53001e3e3455e40fd806200e41e6807b04ae004411e806b041e16c43cd8693108205e420983bf117e020c8468f51151a35da068c07b04ae00c411e806b041e19ac36b406b807200c41e6801107a2078c28881af0dae0ac4008807b006200e41e881e3079a06bc77692b70b561694304860d047a1dc412b84132b123b9c12a826901fa144406881cb1fae0efc120867502c6133c220811b055a0b6cad4806b0262037c0928603118e1902092c16b0e66619208dc03100f60efc12a87710072049417382e30dfe01540418f2681fb0fa4044822c81a301ec008803100720f440f183cd035e3bb412a823d04d23b9cac48fd7077e0904205805501125a4c07e87ba80731dc401c40c1852a003c0b5403980f600c409782a107960f240088eed059e0c8401c8a7b0182034408d856d0b661744205800f019a1a745b083a11b21046e01c80c101a201ec53d8031025e0a841e583c901ae08b400882cf054215b42d985d102621a7406640d180f600440978eed06ae4e4c2be84b905ea19d409b82290199030601c812f054201ec1ab835500620c9c00880c100aa5af49c9857d0972011417a9247139a18840f3879f05c23b7a060c07b006204bc0088eed06420a54059c16b1a3615bc00783a12d922baa01cc01100f604bc77682a106aa00c41908329047a088c21084b9008a18f422181d50cea1a4425d82bd0182027c05982950072067a059c07b06ae068201cd5410922004414a81250072052c5b4407b8ee2) (ReplayFast.packedGroup 6 0x24c2049c001125901de0008cfe80eb00046964069800234ca033c001162d014e0008c3a80930004572402380020ff200bc00d002a1b5c364800b047a008c1298251002e13bc1b18322802f0004024800b001a005436b86cb047a008c049851704a6083c128824f0d921dbc02785d90b5e128c2728017022e014c38b8dc711ea0ff41e880c306621ba403385610bda20c40ba804c80cf016c03382bc80a7000411e8a3310c6044c86e81231fad01260008023001a5c2404e910d063e08aa011c001001a005436b86cb0d92002c11e804f004611442bf93f9090e515c31e915d01c6072419483fd1fad008e00680150dae002c0108023044a5c32011c0010ede007c09386cb0d9208f42ec802733fe096cac380e30b4e0ca47eb83fd0252105c2f688088043005403082a0803b000403b8ebd31c20c14696400b801a005402785d90dae1dbc36486cb05421cec16c96090a3e152c2a8845908a2002c05e85ef0b665de4bd68a33003a5b3410d804d01461eea00ec04f227e0054150811700c2049c11280a7049e00ea006c00d003a00840268023056a1eea011c6310cee1d4432684f280430074006863108c219dc15a8126803b1b4c000800d003a013401081170172008c3b791270bde5c342a59417108263a4030810f2406093c02489751419008e010801d001a1764030810f040203d410480230b5a15b4b0482591dce0dca011c6312c1e13b433b8551015a093a010c0150541007600080150ede03bcb66823d001a0074027913f0c621764150811700421f8409685ed044a009c335803b2b7e28cc07d82e102a2218cbba811300ae008cb5198e8807700040b8804f03c225840a6816d194601a2013c00102e2013c1c886ad03c225840a693c68043000407580ef047a00743188021271a19dcb76862d2c1e63a412c85ad0b5e0b8419380dd2d4500863548255059e15b40df8240801b18c411e8015009e25a4334839d0cea11442bf910d0da613b427984a305425824010812101de090cbf6800d06621114109915c80431b4c22884ed002a25a411e839d221a0a84b048061021e0ca4084401d8562034200ac6d50029005e00083d507a60cbc1fe4015809e0054b8480b30076036425185ad0b4e166c02780152e12014c3b785d901e621042048465002e043c0968127044a17b400e95af2936451c0708fd6803b013c5199815004d005e00a802101b2166c2ec85a701e616b420486d1002e115c279801d057e39a200ec45709e616b42d380fd064201847eb812d0bda0072010d0bb057601f200ec00108ae08241fe87210bb60dfc32d401781b2166c2ec85a701e616b420484a3009e0054b84805310820bac3b786d107e20ca47eb80210bde0384093804d002e0414c0a801d00e9038600080e0804317b415f8020803b00042cd85d90bde0074070c20901c21c7c1fe401d800203cc08b97090166013c09384f3009a018422c821b25b6258400e828308460a2c15d8cbe81c300042d384e701c208242b0807d07fa0dfc15d40d9802a5c24059804f00761b44278960f002a038415f807c80eb03cc08b9709016601d406c40e1850a458c85d40d99dfe3b547468ebb1da63aa43328663058501d607981172e1202cc4bc807501b21994331846f20c23cdc803811127810366b8480b301e6045c4bc807509aa3ce480490632156044414e831127821fdc2f885f310d501d6235846d20ca3cec80581110c520d12029c0b30d1603cc01dd13f0691009e3b7817102da0ae2010c42900f90056013803b05e200f4368846500a6013c00a802129a6028ca18845909e5008602785cb0af200841d18888804300041759127045643d401e83c10af2172c026847f033606ac1278c9920e63c7408a9046802b00ec01e82eb0da2009c18e804f002a449c2e581b5036e2a8c8cc862129021ecc2d784a30231005601d86d1004e119418e80530d32013ca69801f05d600f400a824f009a012410d8020802b029402c80148043000401e85df04ca0abc01086ed046a0f6420b97c48093000401e894b00b202941278dc70e2e05d201dc2eb0da2009c2328053009e1764079803b224e252ca698059222e26c4901810f009216040c5970d2db6166421c8515012a0d3c03e4049a812012201dc0f305d61b44013846508e6014c2f685eb00ea00ec8c48049021d007600080b30a0a00745a694011b0901d603a80590b7e579c88b82e1064616b4773810e80eb11fc27984f108b25824051994500c1009e01386d10ede17b42f582eb00ea03a4aa9407585d6013c2ec8637007a0dbc03a846704be1a244b4941722ae13c41d184590402075c15940278da2252c013863701c1009e3688053009a1dbc027912703ae05d4233868b023e009c392907280a7000402796cd0da21dbc0aa863700a6119c33d80750d1225a4b0e84f10c1604840eb8e51029e2704105405382aa18dc17586d10d3211cc00f8001007a1dbcb6685d901b2324c0a781210bda11fc23084f309e22594071855d0ab61544251813f10320fec02e824f071605c4029813c81b30004b66804f0bbe2ddc06c824f00fa05cc8938391024211fa0b9c001152a31cc2e294d3148606ec10598050165055600082eb0da25b3434c80f3022e1a2c074846502aa048467a415581e6045c175876f2d9a04a423f846109e217b411280e3017e)))) (q (q (ReplayFast.packedGroup 6 0x57dc00b82a1001a040c04e880104ca1d8486b88df046e03dc094802d0ede1b5c07d86db076e081c47980a8805b039c03e400da27e11f401f863d2ba6515c01995f7005a2004046800d0e1e0304150876f02e202bc1d383ad020e061c4d8400d81820a8406280f7001a0a8405c86d7136259640ed96ba805b15ec11e80170ec2551c2d18237005a05a409a86250ca21b5a016c0c1049e5dbc12380c50e4205ca00bc031006e00a401a8eed00de099c08482630a6e054c16782a10602005c023876f022a022439281370eae136c08b8335005a14c49dd813e806b00c401b863b021e00c601a80310a8500d617c80f30c6e00a401e8263002e1acc3b780c10232046c01a403182ae18dc014803d04c60dbc175801700a21dbc018802d006900c602880170eb639440148031023e097c0ab836f02121d0c060804703c616cc05d81ea80a300a40ab836f021218dc01e8263055e1d0c01882eb008e06bc05e8050806300a40238030806b02bc7c940318a6e017200bc031021a005a018c031002f011c02e80168063005c31b803102fa00a2018c0b302ba005c3ad80351ca200a40188725014d04be0ff812e8063005c0188fb4806b005c3ac82eb006a011c3b7815482bb1dbc00b811f0eb20bac01a804702ab00a431b836f02da259408480fb035e0774028c6370d1602fc3688050802f00dc087863b02aa057400b82f3024e0274131415d821a00da0aac03702ba02cc89f815502c604340a9410f821e0a820b1c46902c5057601884cc806b064c0e0804702ba00d47c9417d813a19ea0b6c0990cf50576084836f005104be100820303f9045e1ab8564821f011c35f8760808f1d7c2e985d5022e515c087812f008e02cc0a9846902ab3ca4108905482a741641088f2c808f045c3af812f0052011c2cd81930242027433d85fb0bfa4fe45ec412f822e043629b8028808f1d7c2e985d5022e515c08785cf0182046405981150eba160c02385370c621224228810d0cea07e40ec4047818204640599457022a160c2458487013e114403e804707623bb208cc5090a0a055208bc75f006d043e3af81628203059408940e182fa2eea06ac2250181030e06180d501c2416205bc583016502560038abe80f700c47ce402d812a00b202bcbb5000e051201ace230d2d00a601480b3016e015c001811702c601ec23582ed1e5100a602b8037016e04bc31881190542049c0148675036604b41308263054202e401b884109ea595c306821f0bae00d2014c51d005102de05b8057006e12e408c81270cea005a05bc057006e00c489f40ab8cd202ca02bc6d50232049c08780f30c6e097c4fe82eb025e01142dd815d227e515c126857b231e02ac0b680b71d2a015c24b80bb02a502de08780f30c6e05740979457227e15ec12f89fd0232049c12680ab23ea04b423380b722ae172c02a40b7816e0804080416d8b3a1a1c11b870082bb00c409741578ebe0172087c6d5021e046209fc1050325046637f80c0822f3adc1768e8a822b02bc0c9410f824e178c00b40f58016596a077c129020e0302073c3b50762019a070c88f203d03561548297201d030e83a8941208d029e838907308d241d2052c14b0ded0186893815c80bb03ccb5082e90d2d013622880b28077174c06482fe804f15fc059402195a2001c070401d93c201d200ac3b902cd00363a185868017002c00a80368017008400585eb025a002c2f58021001a02cc2cd960f002a013c02682a1021e064c127825b00fa19dc332801c8043002c2cf859b002a0084277855d0bd60834150812900c1008601e800b0b36583c2e585cf047a005402c8021056a1b5c00b82a10d92094c12780b92c7a038c087871701865b3447a80228043002c01e800d0166172c2e785b5009e01f405380a50cca007c64996cd022a0464a5280d4801b013c00585cb28ae166c228857f29021b4c243400b801a005436b80270016005401080f50542013c00581570d961b24013803b0bb258f409f810e804f00ec005800d047a005402785d901de1b5c3b786c10d921b2c0ab805d02420894b8482a1022e58f409f802704a60944073413f847a096c12c80e784d20dc202ed6cd224e443407380b302da04fc1668a428077002c0068015002f124c36b400b8076013400b800d002a1b5c005823d0bb20a843dd82cf0c2215b41e2803d0aba11640fe80608077017400b800d002a1b5c364876f001608f402782a1024e04a408b88410ada026404e85ed03c60c8c89f82db04ae00ea02ec017001a005436b805d0d920054150812702521844420822508a21eaa02ec017001a005436b86c9009a0a843dd861110821144c8e40178016005cb66994525b6013402e81730189017600b96cd002a093c08782a08003000402e4035800200d207cc00101f1068600082c4805f000401741538002054a0cfc0010685066e000834a832b000419e418780020d620c1c0012d5105f6000831482eb00040c34173800225d20b6c00106e90556000819482a30004b3d414f8002060a0a6c00103e904fe0008a94827b00041834123800207ba08ec0012c65046600081ba822b0004105411380020472088c0012d4504260008e06820b000411840fb800208ba075c001045503a60008c7281c300045a640dd80022f7a06cc0011af903460008bd0815b00045f740a38002) (q (ReplayFast.packedGroup 6 0x2e94a8184970dde0b24000967281130204003808b00ea13dc007806901aa019c00a84490296108c7fc80890cba01b406b4089800e014c03381770aea1f0c0d3408180ae002c007406f802a0232034c015001e001c893808b04de014c03a8c8300d20384060806d001e001c00580570df20294033806f020e020403e4003805201b40218b1f01a61a7437c800301b23cca023c09b00b5010e00380e9004215ac69f401580860054044800f0ede03840038039008e53840334089801e040489380888117013c0074089800e320a041c00700cd01ce04590b88087003c021821b0106001c6418047801e1dbc07080b5135e032a021c00f009e002c00a80070086011c8cc95030282108403380750072015c27d81a8808f003c027876f02460054377800f0b9615e4027800b000e019c03a803900ae05ec27d80cf092a0e84a8d92c7109a4af2021c015001e001c58f8067007205ec1d0928f00a1005603985c9008e001c03380151906052cca792b30df2032c42c885d01fa48344618731281e1d3436086990cfe24aa00ac073000e003c2bc85cb009e01d400a86ef0e2208fc06581d3275a23143e69329020217ba00ac007001e013c03a800b00ae172c2bc804700ce4664a818043011212cc2fe86350c7a005406585d70cae1f0403e4089801e540c21091990282172c2bc80990bde08fc08080cb0f964e02039c051001d01a63b7800e808f065c00780070b02086c9ac8c8305d606041ec80888033041c06040138b36511a007c00700d201cc029800f1906006499d80ca801f001c034807300a6003c03390b510ea506c023400f8022004c03e800f033a03ec01e40138022067400780fb24c221dc3e38571001e001c02993e330ee05040a48c8302e2006406580cd0026514cb9186990dde064c33740a181e20432047c08f1012028a04bc09d0dad016e03e803d807a3e4c08c86d5053d011e0238038807b00f474d810b1f460a447d7403d807a042c1a7403d821600f402d8e151c320a3c70f403d850a04643f0803d0c62025c47c860501de016407b80b90e525b6c16c405b823200f43f086310212028402d811f01ee03ba02dc119050a1ca402d811c814304643f082850a6e00f4836809501de016407b811f0142039c7d68fc51f7e3bcc7e086230dba10ac003883d0619047e0ad818903850476a9f88f88217047408586a10231042e085810c823b0a1470081199f5e3eec1548fce822f03ec060407b8fa201ec23841158aee21bc928872d160e4c5a089c04d09e5040e31c80a68143040c050410582060412057c103015d03ae08180ea818304b4060410f82520302086c12b0181026e04d80c0820f04c4060409181220302080c21f0181021e04380c081db03b406040f181e20302042c085018103fe10b80c081f3048406040e5802e1c0206ec01f00a9036600b81d681a3005c07f40cd802e196200cc00f0031032600b8278817b005c3cc40b3802e1132058c017061102b600b83f28153005c1eb40a788be110a051c48f0165027e21780b2813b19d4059409b813a02ca04cc4350165025e24280b2812b120c059408b811602ca049c0970165023e22a80b2809302540244077802e015201fd41d0642005c32184048033006400380390ef2014a00cc09301c2056443c9251011a023c2ef8007007e01dc190801900ce053498c88c702ee03041ec80df023a4c3c7eb93f900fa02cc65881f680330234049808f01c207342ef85bd020200641ec966a807f177c003833b314200fc033408f81c200a400382fb039a177c2b78b0f195e4f8c06080d3028205340428099011e01d413485d101ca01ec0b594d08127023400380170bbe04cc0b898a1008e019a046c00700a502262c0876f05ee0382037c0990181017639980518ede0382023c03f00aa002499d80cd283a063c00b96db0642190c3388405008d00fe0b88055007e01443bc80d080a3014400b81f3250a43e443c818310de174c22686ef12ee00e2028c1f3033603e40cf928510ea4494859910b01b100fe0b8803f001243e4641403f80aa005c18e80c9007e1d0c48a8191030a0a7a023c017063a0a8201fc055019215f42e98017063a05c41758047007e1bbc95c85350ec20b7411b863d129d011e45588b5247e4a1488580dc807f015400b831d0e9605c4175856f000600fc06e80a30126654c0a38f232662186433e90c7062e16e444a80ad0bf2224432f80b2807f15bc0f9928527c621d40a09125022601f41d590db000252aa00dc017046e050c3b0400da27e003400d86751001006e022863d2ba6006c00b80b0803744fc006823d0e821cfc1ce400d847a515c89f857b001a006c3ad918f033245ec150401ba8ae011431e95d3227e003400b831d003500d63dd8031824e030200dc23d0af61d848c78236801b00fc006801b0c7a515c89f95d314f2027c0e7401b801a57dc01f801b220218e49e595d3088a12043ab875b05d6022c01881c30a2615640c48337050d00c604d809f00fa144c0da81511bc20a8a00dc00d007e006c53c843f013e01f422285fb2bee39f414483648037005c18e82eb001a00fc00d8031011604e485c4031801a4fbc2e980310a69006e01f801b049605bc2e9803186260b7a006c02d001a005c17e402d802e0c72006c017063a44fca2b857b007e18f4ae98033047a) (ReplayFast.packedGroup 6 0x3c40268113282e13bc36086cb0b3616b4012805f01c2012c37783c703320d9c0b8880329ba3d6a02fc9f502b10176001801c80ab00640788056803f0024008c01f0021001600284730541013e027801f0011013e001801d001200442dc92228007013c02a80170152000a01fc03f0195009e01380ca80b74c2c065405982ea032a025c0b3019501160bf80ca808302b40654039830a032a01ac373019500ce06880ca80633bc4065402f91ea032a015d26b01950096b1580ca80435b6c065401b84fa032a00cd2db019500563a180ca8027077c065400f865e032a006c3210195002e1fa80ca800f48c406540058596032a001c4cd006e00060038015001e0014000800d02e2000c02780e102e21bec0059088800b00140078061000e000407585eb0c7a011400d85d9002a00348ae8033047a14bc20a8863291e4eec009809d011e04bc85c85b3017622fa009c04f09650016025800e8003003c0258005002a003407081710df6001c001800f00c204048ae863d008a006c2ec8285006608f483d904720e63c744319147291e013c259809b011e3b0401a805d01ea1ff43248311000246844e04005802a0034003800f0c7a457407081710df6000c14282450cba0ac43f08ec10e5622b440391f3002646648a38dfb0e9e3dfc80b90731e3a12dc01580050da641e2009c17102820d4a007c015001a0152003c015002600548ae863d008a12cc04e9457000e172c00a915d0c7a0114259811b001a03840b880212e1a028c06a945b0df6002c88090a0800f003c00a915d0c7a0114259811b001a03840b880210df600641d3809d000e41ec88081c48033005400680e102e2457431e80450966046c010823d0022557c3f280cb0072604c88088f50032027415e401984e609d4134818503da0de402f400f802a05c42558008801b003c0064015802a003406e80088017002c00f807509f6051200ac07b049e01141ff8019002a1f3c0848033008216ca00cc5cd0baa015200ac0252db6093c02283ff0032005416482a0802b18f40228021047a42e40c681c7002a34e40534019809e093c02283ff004a18f4010801900d6041415080fd2db600c407b802f018900c60188209006900c60c581df2c6a0712012c019049e01f402780af007900661278031003203e402d40198032093c022803107fe0a84164804f00d608f40608025217204f47734025803200c402780ed022d0066127806b0062013c02283ff0542009416587cf021218f4019823d020e0084b6d801905c203fc032919d014602ac1fb80e30dd20442012c0450c7a08f405385d100b20084b6d816501ee00940e2405980b2030409e80fb1dce0814076842680b301643944031849e0114087803107fe013c3e781a100d60424022863d006608f408396db010a029c1b990b900da174405f83c480db1924c3581fa80d71d0c0bc4069805a0152001c0030329019e001814e80bb000c038405380062eaa028c0031589010e0018bb68053000c5b7402780d60f4200dc0270af2029a009c04f00aa003e00d800f0cd600a2007c0bd015236e4009801b15c6149c21d849f0b42169c17582a10dae434432886530836158400782d700463f5a00dc5d501520bac02180c92dde4bc400d874105ca18f40b3404381520bac02180bd1b7212740cc8103008a00da021c043013a00a2021c5d501521b5c02193970d99010e2ea80a92b0a027ca0f4029815202f48ae8036804302dc2be80a68013000c004400f85d604ec16b8f7c8007000c27e800e8007003c0278002802b024c03940078aba06d40514003801e002c001806f000e01d4cdc80568007001c0458075001e00840148043000600542108050802b003c01080290086000c00a8051aa062e94377814100a201f41da977700dd014604d8050802b0084021800300d200541da807d00a3027406b4015801e1dbc0708067281e01440218081092a171c00a800700ba1f5442684bd09ae014a034c051001e00843b780e10086171c04d807d076a0174461988480bb003c014805d0085019e00780290086233c02ec11500dd0146010808109aa1a64028809b012a0a8403e86d72c62030a028c6990042010c2bb801500a21b0436b865d013a01f41da872f115644940334051801e0174014876f01c2010c04084950b8e000ca0788cd119e234c3e3805100de073408a81e90f6e0ed40d18def00fa1b4c06b4067800e00c406f8053a7d2014a028c4b70062037c26f4043801e01a406a80828053003c03480d5163e001c033801500a60734045807504de0204028850d25661ccc5374003801e0084013808b00d2035400a80170052038404d80030b96057c01b80f30d160392010c08b0102003c03480d5002a001c03c80170052048c036808701d2008402181cd02ee15d42bc85cb231254140a08ba5112e12ca043c0d309ee3caa03cc08b0102003c03480d5002a001c043805300ce01d40bb84f700f215d433287bf1861021e03e824f01021124045800f00d2035400a800705d6014c033807502ee15d42e3849509ee02246418087011a00dc127869910861084a818709056e035c32783f0811b172c2bc857500da024423b8037109261b43c584b32fc9021e007800700fa022464185cb0af2022c03a85c705d6093c00a92f3010e024401b80f30d3261b43b784b301c2))) (q (q (ReplayFast.packedGroup 4 0x4005810d007a3f3403e85030135002e004800b00261fbc06f85b9000200f47e6807d0a06013404d809d0146572400a80b710ea5dcc024400b8002004c007800b0002011a009c01300ad00562ef80010ae200f42f2807d10ea48343b586c100d2025a009c4f900023f32007c5031f99002e00080a0800b174c02540018012007c027800101fe019cc9e80e1002e00b400a80050046002c01086b5006a0214007824f0a7e018c13b8033007202c2007d2b5073601f420689d7052600a43f980528017001400f800101fe019cc9e80e12556013c0b892cd33b60d9c377804b0ba6031a002c00b000a05c2005c001031e007c07f8067327a03840168301002e013c010800d0d6a010401f90b90062036c9a4807d0dde0ec41b34005800203fc033801f327a03840168301009e00541d391ef06ce1bbc017803b0085000600f85df01f6001403f800100ba140c330891f10f2494443a929f00a2014cbcf817b07c2103cc59400580060004027801f0bbe03ec00c80df01e2007448f887510a6483c02b4001803e0004028897d00a5000601284d5009e007c2ef80fb0026011402c800b00ee00140138037001e000436680ab0249009e2ef8068801f1b5c01b86310156009c00780e2804b007c2ef80fb009e015402b801f0bbe03ec03f804f0026) (ReplayFast.packedGroup 2 0x172001c003000b000402e98b9110220cc45480528007000402e80130a0e62e443b8881109647cc419800b001e000c0028171049e4f2403e40138002017428398d08007000c3778001003a141cc68800500b605c2002c6ef33b61bec021800501c1003e2b7872c8017000400b947b01c1000600f8003003a)) (q (ReplayFast.packedGroup 1 0x1f41d381710766000cc9e80e1002e00b4354400387b20f741f18007003600ac006802904e60d740288197137e058421340018002000c45a923f3172) (ReplayFast.packedGroup 0 0x12004400280010762)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41137 : (runProg 6 (evenMask 217) (s41137,get4 s41137 0) p41137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 54] [40] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h70 h78 h87 h88 h92 h94 h104 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s41137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R (R Z7456 u30 30) u94 94),(R u1 Z3 1)⟩,⟨Z752,Z4554,Z752,Z752⟩,⟨Z1625,(R Z5163 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R Z6108 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z166,Z3764,(R Z7744 u92 92),Z166⟩,⟨Z986,(R (R Z4813 u23 23) u87 87),Z986,Z986⟩,⟨Z1878,Z5290,Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4068 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1213,Z4953,Z1213,Z1213⟩,⟨Z2058,(R (R Z5512 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u60 Z2962 60),(R (R Z6940 u70 70) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u43 Z530 43),Z4318,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1404,(R Z5071 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2275 107),Z5661,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3323,(R Z7249 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R (R Z7535 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z813,Z4626,Z813,Z813⟩,⟨Z1731,Z5202,Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z188,Z3823,(R (R (R Z7785 u30 30) u94 94) u104 104),Z188⟩,⟨Z1003,Z4844,Z1003,Z1003⟩,⟨(R u109 Z1930 109),Z5341,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2757 u56 56),(R Z6777 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z384,(R (R (R Z4134 u23 23) u78 78) u87 87),Z384,Z384⟩,⟨Z1281,(R (R Z4974 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2176,(R (R Z5534 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u107 Z3045 107),(R (R (R Z6995 u70 70) u92 92) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z573,(R (R Z4379 u23 23) u87 87),Z573,Z573⟩,⟨(R u60 Z1423 60),(R Z5093 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),Z5720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,(R (R Z7310 u16 16) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R (R (R Z7634 u30 30) u88 88) u94 94),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4738,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,(R (R Z5229 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z6362 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3875,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1042,(R Z4905 u78 78),Z1042,Z1042⟩,⟨Z1967,Z5375,Z1967,Z1967⟩,⟨Z2787,(R (R (R Z6839 u30 30) u92 92) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4172 u78 78),Z459,Z459⟩,⟨Z1311,Z5002,Z1311,Z1311⟩,⟨(R u43 Z2218 43),(R (R Z5561 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3139 109),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z613,(R (R Z4402 u23 23) u87 87),Z613,Z613⟩,⟨(R Z1491 u30 30),(R Z5117 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2335 45),Z5769,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3437,(R (R (R Z7356 u16 16) u92 92) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R (R Z7667 u88 88) u104 104),(R u65 Z125 65)⟩,⟨Z931,(R (R Z4770 u23 23) u87 87),Z931,Z931⟩,⟨Z1838,Z5253,Z1838,Z1838⟩,⟨(R u60 Z2637 60),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z302,(R (R Z3996 u23 23) u87 87),Z302,Z302⟩,⟨Z1099,Z4925,Z1099,Z1099⟩,⟨(R Z2021 u47 47),(R (R Z5423 u23 23) u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2921 113),(R (R Z6895 u70 70) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,Z4248,Z499,Z499⟩,⟨(R (R Z1356 u92 92) u94 94),Z5031,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2241 107),Z5606,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3209 u94 94),(R Z7186 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u109 Z663 109),Z4452,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u63 Z1579 63),(R Z5139 u78 78),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5990 u92 92),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3491,(R Z7405 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7469,(R u65 Z19 65)⟩,⟨Z758,Z4562,Z758,Z758⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5172 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z6140,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3773,(R (R Z7757 u92 92) u104 104),Z175⟩,⟨Z991,(R (R Z4817 u23 23) u87 87),Z991,Z991⟩,⟨(R Z1885 u104 104),(R (R Z5313 u23 23) u87 87),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z6721 u70 70) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z4080,Z357,Z357⟩,⟨(R (R Z1223 u23 23) u56 56),Z4958,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2067,(R (R Z5516 u23 23) u87 87),Z2067,Z2067⟩,⟨Z2982,(R (R Z6971 u70 70) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u107 Z542 107),Z4340,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1410 u92 92),(R Z5077 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z5666,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3328,(R (R (R Z7259 u30 30) u94 94) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7578 u92 92),(R u1 Z36 1)⟩,⟨Z823,Z4673,Z823,Z823⟩,⟨Z1749,Z5209,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z6284 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,Z3854,(R (R Z7792 u30 30) u94 94),Z192⟩,⟨Z1007,Z4857,Z1007,Z1007⟩,⟨Z1943,Z5346,Z1943,Z1943⟩,⟨Z2769,Z6786,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z4144 u78 78),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1287,Z4981,Z1287,Z1287⟩,⟨Z2197,(R (R Z5540 u23 23) u87 87),Z2197,Z2197⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R (R Z7002 u30 30) u70 70) u94 94),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4383 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1427,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1427,Z1427⟩,⟨(R u109 Z2323 109),Z5741,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R (R (R Z7323 u16 16) u30 30) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3660,(R (R Z7644 u88 88) u92 92),Z88⟩,⟨Z904,Z4745,Z904,Z904⟩,⟨(R u43 Z1789 43),Z5236,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),Z6382,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,Z3880,Z256,Z256⟩,⟨Z1076,(R Z4909 u78 78),Z1076,Z1076⟩,⟨(R Z1990 u104 104),Z5382,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2816 120),(R (R Z6848 u30 30) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z471,Z4195,Z471,Z471⟩,⟨Z1321,Z5010,Z1321,Z1321⟩,⟨(R u107 Z2227 107),(R (R Z5570 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3153 u127 127),(R (R Z7112 u88 88) u104 104),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4414 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1509,(R Z5121 u78 78),Z1509,Z1509⟩,⟨(R u45 Z2339 45),Z5802,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3454,(R (R (R Z7362 u16 16) u30 30) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R (R Z7691 u92 92) u104 104),(R u65 Z130 65)⟩,⟨Z936,Z4779,Z936,Z936⟩,⟨Z1849,Z5260,Z1849,Z1849⟩,⟨(R u120 Z2660 120),(R Z6552 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z328,Z4012,Z328,Z328⟩,⟨Z1107,Z4932,Z1107,Z1107⟩,⟨Z2038,(R (R Z5429 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u113 Z2934 113),(R (R (R Z6908 u30 30) u70 70) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4268,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1361,Z5049,Z1361,Z1361⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5611,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7216,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4476,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 Z1588 63),(R Z5143 u78 78),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5997,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3505,(R (R (R Z7425 u30 30) u88 88) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R (R Z7506 u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z774,Z4572,Z774,Z774⟩,⟨(R u128 Z1661 128),(R Z5181 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2517 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3799,(R (R Z7772 u30 30) u94 94),Z179⟩,⟨Z995,(R (R Z4821 u23 23) u87 87),Z995,Z995⟩,⟨(R Z1889 u104 104),(R (R Z5330 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,Z4088,Z365,Z365⟩,⟨(R Z1227 u56 56),(R (R Z4966 u23 23) u87 87),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5523 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2992,(R (R (R Z6976 u70 70) u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4371 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1415,(R Z5081 u78 78),Z1415,Z1415⟩,⟨(R u45 Z2310 45),Z5682,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3352,(R Z7293 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7595 u92 92),(R u1 Z40 1)⟩,⟨(R Z827 u78 78),Z4687,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1769,Z5216,Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z6306,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1019,Z4866,Z1019,Z1019⟩,⟨Z1953,Z5353,Z1953,Z1953⟩,⟨(R u120 Z2773 120),Z6801,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4151 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,Z4986,Z1299,Z1299⟩,⟨Z2202,(R (R Z5545 u23 23) u87 87),Z2202,Z2202⟩,⟨Z3105,(R (R (R Z7006 u30 30) u70 70) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z592,(R (R Z4392 u23 23) u87 87),Z592,Z592⟩,⟨(R u60 Z1431 60),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2327 109),Z5755,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3415,(R (R (R Z7337 u16 16) u88 88) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R (R Z7650 u88 88) u92 92),(R u1 Z100 1)⟩,⟨Z921,(R Z4752 u78 78),Z921,Z921⟩,⟨(R u107 Z1815 107),Z5241,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R (R Z6416 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R Z1089 u87 87),(R Z4913 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1994 u70 70),Z5392,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z6852 u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z477,Z4205,Z477,Z477⟩,⟨(R Z1328 u30 30),Z5015,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2232 107),Z5587,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7137 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4430,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1515 u94 94),(R Z5128 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2360 109),Z5838,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,(R (R (R Z7366 u16 16) u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3741,(R (R (R Z7734 u30 30) u92 92) u94 94),Z152⟩,⟨Z960,Z4789,Z960,Z960⟩,⟨Z1858,Z5268,Z1858,Z1858⟩,⟨(R u120 Z2667 120),(R (R Z6572 u30 30) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,⟨Z1128,Z4940,Z1128,Z1128⟩,⟨(R Z2046 u104 104),Z5474,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u60 Z2947 60),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4284,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1382 u59 59),(R Z5060 u78 78),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u43 Z2249 43),Z5623,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z7227 u88 88),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4493,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1601,(R Z5150 u78 78),Z1601,Z1601⟩,⟨(R u49 Z2490 49),Z6018,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3521,(R (R Z7435 u30 30) u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7523 u92 92),(R u65 Z27 65)⟩,⟨Z809,Z4596,Z809,Z809⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5196,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6246 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,Z3813,(R (R Z7777 u30 30) u94 94),Z184⟩,⟨Z999,Z4833,Z999,Z999⟩,⟨(R u45 Z1904 45),(R (R Z5334 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2734,(R (R Z6769 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z374 u16 16),Z4116,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1267,(R (R Z4970 u23 23) u87 87),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5527 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2996 u124 124),(R (R Z6986 u70 70) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4375 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1419,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1419,Z1419⟩,⟨(R u109 Z2314 109),Z5709,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3361,(R (R (R Z7298 u16 16) u30 30) u94 94),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7600 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4704,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R (R Z5224 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6320,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4881,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1961,Z5368,Z1961,Z1961⟩,⟨Z2778,(R Z6821 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),(R Z4162 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,Z4994,Z1306,Z1306⟩,⟨Z2206,(R (R Z5553 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7017 u70 70),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z604,(R (R Z4398 u23 23) u87 87),Z604,Z604⟩,⟨Z1466,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1466,Z1466⟩,⟨(R u45 Z2331 45),Z5762,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3432,(R (R (R Z7344 u16 16) u30 30) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R (R (R Z7655 u30 30) u88 88) u94 94),(R u65 Z115 65)⟩,⟨Z926,(R Z4757 u78 78),Z926,Z926⟩,⟨(R u107 Z1828 107),Z5248,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6464 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,(R Z3980 u78 78),Z270,Z270⟩,⟨(R Z1094 u87 87),(R Z4919 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2008,(R (R Z5419 u23 23) u87 87),Z2008,Z2008⟩,⟨Z2893,(R (R Z6885 u16 16) u70 70),Z2893,Z2893⟩⟩,⟨⟨Z484,Z4224,Z484,Z484⟩,⟨Z1343,Z5022,Z1343,Z1343⟩,⟨(R u107 Z2237 107),Z5593,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3186 128),(R Z7152 u104 104),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4445,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R Z5132 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5972,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3465,(R (R Z7384 u16 16) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3760,(R (R (R Z7738 u30 30) u92 92) u94 94),Z161⟩,⟨Z982,Z4801,Z982,Z982⟩,⟨Z1863,Z5278,Z1863,Z1863⟩,⟨Z2681,(R (R (R Z6578 u30 30) u94 94) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z348,Z4062,Z348,Z348⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4946,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2051,Z5494,Z2051,Z2051⟩,⟨(R u60 Z2958 60),(R (R Z6928 u16 16) u70 70),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4296,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1397,(R Z5064 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2269 107),Z5641,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3317,(R Z7236 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4516,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1621 u127 127),(R Z5157 u78 78),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2505 49),(R (R (R Z6066 u30 30) u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,(R (R Z7447 u92 92) u104 104),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R (R Z7457 u30 30) u94 94),(R u1 Z4 1)⟩,⟨Z753,Z4556,Z753,Z753⟩,⟨Z1630,(R Z5166 u78 78),Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R Z6124 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z167,Z3765,(R Z7745 u92 92),Z167⟩,⟨(R Z988 u87 87),(R (R Z4814 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1879,Z5298,Z1879,Z1879⟩,⟨(R u49 Z2700 49),(R (R Z6590 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,⟨Z1215,Z4954,Z1215,Z1215⟩,⟨Z2060,(R (R Z5513 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2965,(R (R (R Z6950 u30 30) u70 70) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u43 Z531 43),Z4320,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),Z5663,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,(R (R Z7251 u92 92) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7552 u104 104),(R u65 Z32 65)⟩,⟨Z820,Z4628,Z820,Z820⟩,⟨Z1742,Z5203,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z3825,(R (R Z7787 u30 30) u94 94),Z189⟩,⟨Z1004,Z4847,Z1004,Z1004⟩,⟨(R u109 Z1931 109),Z5342,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2762 120),Z6779,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1283,(R (R Z4977 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2177,(R (R Z5535 u23 23) u87 87),Z2177,Z2177⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6997 u70 70) u92 92),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z579,(R (R Z4380 u23 23) u87 87),Z579,Z579⟩,⟨Z1424,(R Z5095 u78 78),Z1424,Z1424⟩,⟨(R u109 Z2320 109),Z5727,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3380,(R (R (R Z7311 u16 16) u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R Z7639 u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4739,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R (R Z5230 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2578 49),(R Z6364 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R Z1063 u23 23),(R Z4906 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1968,Z5376,Z1968,Z1968⟩,⟨(R u63 Z2801 63),(R Z6840 u92 92),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z460,(R Z4182 u78 78),Z460,Z460⟩,⟨Z1315,Z5003,Z1315,Z1315⟩,⟨(R u43 Z2223 43),(R (R Z5564 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3141 109),(R (R Z7062 u16 16) u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4403 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1503,(R Z5118 u78 78),Z1503,Z1503⟩,⟨(R u45 Z2336 45),Z5772,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3439,(R (R Z7357 u16 16) u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R Z7668 u88 88),(R u65 Z126 65)⟩,⟨Z932,Z4772,Z932,Z932⟩,⟨Z1840,Z5256,Z1840,Z1840⟩,⟨(R u60 Z2642 60),(R (R (R Z6536 u30 30) u92 92) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z304,Z4000,Z304,Z304⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨(R Z2022 u47 47),(R (R Z5424 u23 23) u87 87),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u113 Z2924 113),(R (R Z6905 u70 70) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z500,(R (R Z4258 u23 23) u87 87),Z500,Z500⟩,⟨(R Z1357 u92 92),Z5034,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2242,Z5608,Z2242,Z2242⟩,⟨(R u63 Z3226 63),(R (R Z7193 u30 30) u94 94),(R u63 Z3226 63),(R u63 Z3226 63)⟩⟩,⟨⟨(R u109 Z664 109),Z4464,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1582 63),(R Z5140 u78 78),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5992 u92 92),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3498,Z7406,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7474 u104 104),(R u65 Z20 65)⟩,⟨Z764,Z4566,Z764,Z764⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5173 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z6174,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3774,(R Z7761 u92 92),Z176⟩,⟨Z992,(R (R Z4818 u23 23) u87 87),Z992,Z992⟩,⟨(R Z1886 u104 104),(R (R Z5327 u23 23) u87 87),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2714 113),(R (R (R Z6722 u30 30) u70 70) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z4081,Z359,Z359⟩,⟨(R (R Z1224 u23 23) u56 56),Z4960,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R Z2075 u56 56),(R (R Z5519 u23 23) u87 87),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2989,(R (R (R Z6972 u70 70) u88 88) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z545 107),Z4348,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1411 u92 92),(R Z5078 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2307 45),Z5667,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3339,(R (R Z7261 u30 30) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7586,(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4675,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1754,Z5210,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6285 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,Z3858,Z7824,Z193⟩,⟨Z1008,Z4859,Z1008,Z1008⟩,⟨Z1946,Z5347,Z1946,Z1946⟩,⟨Z2770,Z6788,Z2770,Z2770⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4148 u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1290,Z4982,Z1290,Z1290⟩,⟨Z2199,(R (R Z5542 u23 23) u87 87),Z2199,Z2199⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R (R (R Z7003 u30 30) u70 70) u94 94) u104 104),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z589,(R (R Z4384 u23 23) u87 87),Z589,Z589⟩,⟨(R u60 Z1428 60),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),Z5745,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3397,(R Z7328 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R (R (R Z7646 u88 88) u92 92) u104 104),(R u1 Z89 1)⟩,⟨Z906,Z4746,Z906,Z906⟩,⟨(R u43 Z1793 43),Z5237,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),Z6390,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨Z1077,(R Z4910 u78 78),Z1077,Z1077⟩,⟨(R (R Z1991 u70 70) u104 104),Z5385,(R (R Z1991 u70 70) u104 104),(R (R Z1991 u70 70) u104 104)⟩,⟨(R u120 Z2819 120),(R (R Z6849 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z472,(R (R Z4198 u23 23) u87 87),Z472,Z472⟩,⟨Z1322,Z5012,Z1322,Z1322⟩,⟨(R u107 Z2228 107),(R (R Z5572 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,(R (R (R Z7128 u30 30) u92 92) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z618,(R (R Z4415 u23 23) u87 87),Z618,Z618⟩,⟨Z1510,(R Z5122 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2356 109),Z5805,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R (R (R Z7363 u16 16) u30 30) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R (R Z7701 u30 30) u94 94),Z139⟩,⟨(R Z957 u23 23),Z4782,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1850,Z5262,Z1850,Z1850⟩,⟨(R u120 Z2661 120),(R Z6554 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨Z2041,Z5435,Z2041,Z2041⟩,⟨(R u113 Z2937 113),(R Z6915 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4274,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1362,(R Z5057 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2246 43),Z5612,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R Z7217 u92 92),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4480,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u63 Z1591 63),(R Z5146 u78 78),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u128 Z2477 128),Z6012,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3506,(R (R Z7428 u88 88) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R Z7507 u88 88),(R u65 Z24 65)⟩,⟨Z775,Z4582,Z775,Z775⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5185 u78 78),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2518 113),(R Z6236 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3800,(R (R Z7773 u30 30) u94 94),Z180⟩,⟨Z996,(R (R Z4824 u23 23) u87 87),Z996,Z996⟩,⟨Z1890,(R (R Z5331 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z6764 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z366,Z4092,Z366,Z366⟩,⟨Z1254,(R (R Z4967 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5524 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2993 u124 124),(R (R Z6977 u70 70) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4372 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1416,(R Z5082 u78 78),Z1416,Z1416⟩,⟨(R u45 Z2311 45),Z5685,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3353,(R Z7294 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7597 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z829 u78 78),Z4688,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1770,Z5217,Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R Z6312 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3862,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1025,Z4868,Z1025,Z1025⟩,⟨Z1955,Z5358,Z1955,Z1955⟩,⟨(R u120 Z2774 120),(R (R Z6809 u30 30) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4152 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1301,Z4989,Z1301,Z1301⟩,⟨Z2203,(R (R Z5546 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R (R Z7007 u30 30) u70 70) u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z593,(R (R Z4394 u23 23) u87 87),Z593,Z593⟩,⟨(R u60 Z1432 60),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2328 109),Z5756,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(R (R Z7338 u16 16) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R (R (R Z7652 u30 30) u88 88) u94 94),(R u1 Z101 1)⟩,⟨Z922,(R (R (R Z4754 u23 23) u78 78) u87 87),Z922,Z922⟩,⟨(R u107 Z1818 107),Z5242,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R Z1090 u87 87),(R Z4914 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1995 u70 70) u104 104),Z5403,(R (R Z1995 u70 70) u104 104),(R (R Z1995 u70 70) u104 104)⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z6863 u104 104),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨(R Z1333 u30 30),Z5016,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2233 107),Z5588,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7139 u30 30) u94 94) u104 104),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4432,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1516 u94 94),(R Z5129 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2361 109),Z5841,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,(R (R (R Z7367 u16 16) u30 30) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R (R (R (R Z7735 u30 30) u92 92) u94 94) u104 104),Z158⟩,⟨Z970,Z4790,Z970,Z970⟩,⟨Z1859,Z5269,Z1859,Z1859⟩,⟨Z2670,(R (R Z6573 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z341,Z4044,Z341,Z341⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4942,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨(R Z2047 u104 104),Z5476,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u60 Z2949 60),(R (R (R Z6922 u16 16) u70 70) u92 92),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z512,Z4292,Z512,Z512⟩,⟨(R Z1383 u59 59),(R Z5061 u78 78),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5626,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u128 Z3306 128),(R (R Z7228 u88 88) u92 92),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z724,Z4495,Z724,Z724⟩,⟨Z1604,(R Z5151 u78 78),Z1604,Z1604⟩,⟨(R u49 Z2491 49),(R (R Z6037 u16 16) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3524,(R Z7438 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7525 u92 92) u104 104),(R u65 Z28 65)⟩,⟨Z810,Z4600,Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5197,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6248 u16 16) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3816,(R (R Z7778 u30 30) u94 94),Z185⟩,⟨Z1000,Z4836,Z1000,Z1000⟩,⟨(R u109 Z1918 109),(R (R Z5335 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2743,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2743,Z2743⟩⟩,⟨⟨(R Z375 u16 16),(R Z4124 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1275,(R (R Z4971 u23 23) u87 87),Z1275,Z1275⟩,⟨Z2155,(R (R Z5530 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2997,(R Z6990 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z559,(R (R Z4376 u23 23) u87 87),Z559,Z559⟩,⟨(R u60 Z1420 60),(R Z5089 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),Z5711,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,(R Z7302 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R (R Z7601 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,(R (R Z5225 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6332,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),Z4892,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1962,Z5371,Z1962,Z1962⟩,⟨Z2779,(R Z6822 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R Z4166 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z4996,Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R (R Z5554 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7022 u70 70) u104 104),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z606,(R (R Z4399 u23 23) u87 87),Z606,Z606⟩,⟨Z1477,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1477,Z1477⟩,⟨(R u45 Z2332 45),Z5763,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3433,(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R (R Z7656 u30 30) u88 88) u94 94),(R u65 Z116 65)⟩,⟨Z927,(R Z4758 u78 78),Z927,Z927⟩,⟨(R u107 Z1830 107),Z5249,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z6476 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z271,Z3984,Z271,Z271⟩,⟨Z1095,Z4921,Z1095,Z1095⟩,⟨Z2015,(R (R Z5420 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u49 Z2902 49),(R (R Z6889 u70 70) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,Z4230,Z488,Z488⟩,⟨Z1353,Z5023,Z1353,Z1353⟩,⟨(R u107 Z2238 107),Z5596,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3195 128),(R Z7161 u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4448,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,(R Z5133 u78 78),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5974,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3467,(R (R Z7386 u16 16) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z162,Z3761,(R (R (R Z7739 u30 30) u92 92) u94 94),Z162⟩,⟨(R Z983 u87 87),Z4804,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,Z5279,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4065 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4947,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2053,(R (R Z5509 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u60 Z2959 60),(R (R Z6930 u16 16) u70 70),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u43 Z522 43),Z4306,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1398,(R Z5065 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2270 107),Z5645,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3319,(R (R Z7239 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4532,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5158 u78 78),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2506 113),(R (R (R Z6068 u30 30) u70 70) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,(R Z7448 u92 92),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R (R Z7459 u30 30) u94 94),(R u1 Z8 1)⟩,⟨Z755,Z4558,Z755,Z755⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5167 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2511 113),(R (R Z6134 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3767,(R (R Z7754 u92 92) u104 104),Z172⟩,⟨Z989,(R (R Z4815 u23 23) u87 87),Z989,Z989⟩,⟨Z1883,Z5301,Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z4072,Z354,Z354⟩,⟨Z1218,Z4955,Z1218,Z1218⟩,⟨Z2062,(R (R Z5514 u23 23) u87 87),Z2062,Z2062⟩,⟨Z2978,(R (R Z6961 u70 70) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z532 43),Z4324,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1408 u92 92),(R Z5075 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z5664,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R Z7252 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3612,(R (R Z7568 u88 88) u92 92),(R u65 Z34 65)⟩,⟨Z821,Z4632,Z821,Z821⟩,⟨Z1745,Z5206,Z1745,Z1745⟩,⟨(R u49 Z2529 49),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z190,Z3830,(R (R Z7789 u30 30) u94 94),Z190⟩,⟨Z1005,Z4851,Z1005,Z1005⟩,⟨(R u109 Z1936 109),Z5343,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2763 120),(R Z6781 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4140 u78 78),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1284,Z4979,Z1284,Z1284⟩,⟨Z2178,(R (R Z5536 u23 23) u87 87),Z2178,Z2178⟩,⟨(R u60 Z3067 60),(R (R Z6999 u70 70) u92 92),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4381 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,(R Z5096 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z5730,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R Z7315 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R Z7641 u88 88),(R u65 Z71 65)⟩,⟨Z883,Z4740,Z883,Z883⟩,⟨Z1782,(R (R Z5233 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R (R Z6366 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨(R Z1064 u23 23),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1975,Z5377,Z1975,Z1975⟩,⟨(R u63 Z2804 63),(R Z6843 u92 92),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z466,(R Z4184 u78 78),Z466,Z466⟩,⟨Z1316,Z5006,Z1316,Z1316⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R Z5566 u23 23) u87 87),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨(R u109 Z3150 109),(R (R Z7108 u88 88) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4404 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1506,(R Z5119 u78 78),Z1506,Z1506⟩,⟨(R u45 Z2337 45),Z5774,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,(R (R Z7358 u16 16) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z7673 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z933,Z4773,Z933,Z933⟩,⟨Z1841,Z5258,Z1841,Z1841⟩,⟨(R u60 Z2648 60),(R Z6538 u92 92),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨Z2034,(R (R Z5425 u23 23) u87 87),Z2034,Z2034⟩,⟨(R u113 Z2928 113),(R Z6906 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z501,(R (R Z4260 u23 23) u87 87),Z501,Z501⟩,⟨(R (R Z1359 u92 92) u94 94),Z5042,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2243 43),Z5609,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R Z7196 u104 104),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4472,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1584,(R Z5141 u78 78),Z1584,Z1584⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z5994 u30 30) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3500,(R (R Z7414 u30 30) u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R (R Z7502 u88 88) u92 92),(R u65 Z21 65)⟩,⟨Z772,Z4568,Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5176 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6178,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3793,(R (R (R Z7770 u30 30) u94 94) u104 104),Z177⟩,⟨Z993,(R (R Z4819 u23 23) u87 87),Z993,Z993⟩,⟨Z1887,(R (R Z5328 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z6724 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z360,Z4083,Z360,Z360⟩,⟨(R (R Z1225 u23 23) u56 56),Z4961,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5521 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2990,(R (R (R (R Z6973 u30 30) u70 70) u88 88) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4369 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1412,(R Z5079 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z5670,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3340,(R (R Z7263 u30 30) u94 94),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R (R Z7588 u30 30) u92 92) u94 94),(R u1 Z38 1)⟩,⟨(R Z825 u78 78),Z4676,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1756,Z5211,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6296,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z1009,Z4860,Z1009,Z1009⟩,⟨Z1949,Z5350,Z1949,Z1949⟩,⟨(R u120 Z2771 120),(R Z6794 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z4149 u78 78),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1292,Z4983,Z1292,Z1292⟩,⟨Z2200,(R (R Z5543 u23 23) u87 87),Z2200,Z2200⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R (R Z7004 u30 30) u70 70) u94 94),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4386 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),Z5753,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,(R (R Z7647 u88 88) u92 92),(R u1 Z91 1)⟩,⟨Z907,Z4749,Z907,Z907⟩,⟨(R u43 Z1801 43),Z5238,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),(R Z6401 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨Z1078,(R Z4911 u78 78),Z1078,Z1078⟩,⟨(R (R Z1992 u70 70) u104 104),Z5388,(R (R Z1992 u70 70) u104 104),(R (R Z1992 u70 70) u104 104)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z6850 u30 30) u94 94) u104 104),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z475,(R (R Z4200 u23 23) u87 87),Z475,Z475⟩,⟨Z1323,Z5013,Z1323,Z1323⟩,⟨(R u107 Z2229 107),(R (R Z5575 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3179 u64 64),(R Z7129 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4416 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1513 u94 94),(R Z5125 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2357 109),Z5809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R (R Z7703 u30 30) u94 94),Z141⟩,⟨(R Z958 u23 23),(R (R Z4785 u23 23) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,Z5263,Z1853,Z1853⟩,⟨Z2664,(R Z6558 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,⟨Z1111,(R (R Z4938 u23 23) u87 87),Z1111,Z1111⟩,⟨(R Z2043 u104 104),Z5438,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2942,(R (R Z6917 u16 16) u70 70),Z2942,Z2942⟩⟩,⟨⟨(R Z508 u78 78),Z4276,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1365,(R Z5058 u78 78),Z1365,Z1365⟩,⟨(R u43 Z2247 43),Z5615,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R (R Z3237 u47 47) u59 59) 63),(R (R Z7218 u30 30) u94 94),(R u63 (R (R Z3237 u47 47) u59 59) 63),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4484,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1593 u23 23),(R Z5148 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u128 Z2480 128),Z6014,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3517,(R Z7429 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7512 u92 92),(R u65 Z25 65)⟩,⟨Z776,Z4584,Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5194 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6238 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3810,(R (R Z7774 u30 30) u94 94),Z181⟩,⟨Z997,Z4826,Z997,Z997⟩,⟨(R u45 Z1892 45),(R (R Z5332 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z6765 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z369,Z4100,Z369,Z369⟩,⟨Z1255,(R (R Z4968 u23 23) u87 87),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5525 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2994 u124 124),(R (R Z6982 u70 70) u92 92),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4373 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1417 60),(R Z5083 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5693,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3357,(R (R Z7295 u16 16) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7598 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4701,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,(R (R Z5222 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z218,Z3863,Z218,Z218⟩,⟨Z1031,Z4874,Z1031,Z1031⟩,⟨Z1956,Z5361,Z1956,Z1956⟩,⟨(R u120 Z2775 120),(R (R Z6819 u88 88) u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4156 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z4992,Z1304,Z1304⟩,⟨Z2204,(R (R Z5549 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u45 Z3113 45),(R (R Z7010 u70 70) u104 104),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z596,(R (R Z4396 u23 23) u87 87),Z596,Z596⟩,⟨(R u60 Z1433 60),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2329,Z5759,Z2329,Z2329⟩,⟨Z3418,(R (R Z7339 u16 16) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R (R (R Z7653 u30 30) u88 88) u94 94),(R u1 Z104 1)⟩,⟨Z923,(R Z4755 u78 78),Z923,Z923⟩,⟨(R u107 Z1819 107),Z5245,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R Z1091 u87 87),(R Z4915 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,Z5410,Z1996,Z1996⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6864,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z480,Z4207,Z480,Z480⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨(R u107 Z2234 107),Z5590,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7141 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4436,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),(R Z5130 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2363 109),Z5855,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,(R (R (R Z7368 u16 16) u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R (R (R Z7736 u30 30) u92 92) u94 94),Z159⟩,⟨Z971,(R (R Z4799 u23 23) u87 87),Z971,Z971⟩,⟨Z1861,Z5271,Z1861,Z1861⟩,⟨(R u120 Z2673 120),(R (R Z6574 u30 30) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z344,(R Z4052 u78 78),Z344,Z344⟩,⟨(R (R Z1143 u88 88) u94 94),Z4943,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2048,Z5482,Z2048,Z2048⟩,⟨(R u60 Z2950 60),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u43 Z516 43),Z4293,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1384 u59 59),(R Z5062 u78 78),(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R u43 Z2251 43),Z5627,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4496,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1610,(R Z5152 u78 78),Z1610,Z1610⟩,⟨(R u49 Z2495 49),(R (R Z6040 u16 16) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3525,(R (R (R Z7444 u30 30) u92 92) u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3606,(R Z7526 u92 92),(R u65 Z29 65)⟩,⟨Z811,Z4616,Z811,Z811⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5198,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6253 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3817,(R (R (R Z7782 u30 30) u94 94) u104 104),Z186⟩,⟨Z1001,Z4838,Z1001,Z1001⟩,⟨(R u109 Z1924 109),(R (R Z5338 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2754,(R (R Z6773 u16 16) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z377 u16 16),(R Z4126 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1278,(R (R Z4972 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2173,(R (R Z5532 u23 23) u87 87),Z2173,Z2173⟩,⟨(R Z2998 u124 124),(R (R (R (R Z6992 u30 30) u70 70) u92 92) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4377 u23 23) u87 87),Z565,Z565⟩,⟨Z1421,(R Z5090 u78 78),Z1421,Z1421⟩,⟨(R u109 Z2316 109),Z5712,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R Z7303 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R (R Z7603 u30 30) u94 94),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4734,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R (R Z5226 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R Z6356 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4896,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1964,Z5373,Z1964,Z1964⟩,⟨Z2780,(R Z6824 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z449 65),(R Z4168 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,Z4997,Z1309,Z1309⟩,⟨(R u43 Z2214 43),(R (R Z5557 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7043 u92 92),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z609,(R (R Z4400 u23 23) u87 87),Z609,Z609⟩,⟨(R Z1489 u30 30),(R Z5115 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2333 45),Z5766,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R (R Z7354 u16 16) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R (R Z7658 u30 30) u88 88) u94 94),(R u65 Z117 65)⟩,⟨Z928,(R Z4763 u78 78),Z928,Z928⟩,⟨Z1833,Z5251,Z1833,Z1833⟩,⟨Z2628,(R (R Z6498 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z273,Z3988,Z273,Z273⟩,⟨Z1096,(R (R Z4923 u23 23) u87 87),Z1096,Z1096⟩,⟨(R Z2018 u47 47),(R (R Z5421 u23 23) u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u49 Z2911 49),(R (R Z6891 u70 70) u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z489,Z4232,Z489,Z489⟩,⟨(R (R Z1354 u92 92) u94 94),Z5024,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),Z5602,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3196 128),(R (R Z7178 u16 16) u92 92),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4449,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1576 63),(R Z5136 u78 78),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5984 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3488,(R Z7399 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z163,Z3762,(R Z7741 u92 92),Z163⟩,⟨(R Z984 u87 87),Z4806,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,Z5280,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R Z6584 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4066 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z4950,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2054,(R (R Z5510 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u60 Z2960 60),(R (R (R Z6937 u30 30) u70 70) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4314 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1399,(R Z5067 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2272 107),Z5653,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3321,(R Z7242 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z750 u47 47),Z4536,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5159 u78 78),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2507 113),(R Z6072 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3550,(R Z7451 u92 92),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R Z7468 u104 104),(R u1 Z18 1)⟩,⟨Z756,Z4560,Z756,Z756⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5170 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6136 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,Z3769,(R (R Z7756 u92 92) u104 104),Z173⟩,⟨Z990,(R (R Z4816 u23 23) u87 87),Z990,Z990⟩,⟨(R Z1884 u104 104),Z5305,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2712 113),(R (R Z6715 u16 16) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z4076,Z356,Z356⟩,⟨(R Z1222 u23 23),Z4957,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2064,(R (R Z5515 u23 23) u87 87),Z2064,Z2064⟩,⟨Z2979,(R (R (R Z6962 u30 30) u70 70) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z533,Z4336,Z533,Z533⟩,⟨(R Z1409 u92 92),(R Z5076 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),Z5665,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3327,(R (R Z7258 u30 30) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R (R Z7569 u30 30) u88 88) u94 94),Z35⟩,⟨Z822,Z4644,Z822,Z822⟩,⟨Z1748,(R (R Z5208 u23 23) u87 87),Z1748,Z1748⟩,⟨(R u49 Z2530 49),(R (R Z6269 u16 16) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3837,(R (R Z7791 u30 30) u94 94),Z191⟩,⟨Z1006,Z4854,Z1006,Z1006⟩,⟨Z1939,Z5344,Z1939,Z1939⟩,⟨(R u120 Z2764 120),(R (R Z6784 u30 30) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z4142 u78 78),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1286,Z4980,Z1286,Z1286⟩,⟨Z2195,(R (R Z5537 u23 23) u87 87),Z2195,Z2195⟩,⟨(R u60 Z3072 60),(R (R (R Z7001 u30 30) u70 70) u94 94),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4382 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5097 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z5738,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R (R Z7320 u16 16) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3656,(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R Z87 u70 70)⟩,⟨Z894,Z4741,Z894,Z894⟩,⟨Z1784,Z5235,Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R (R Z6368 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,Z3879,Z255,Z255⟩,⟨(R Z1065 u23 23),(R Z4908 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1986,Z5380,Z1986,Z1986⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6844 u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z470,Z4193,Z470,Z470⟩,⟨Z1317,Z5007,Z1317,Z1317⟩,⟨(R u107 Z2226 107),(R (R Z5567 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4413 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1507,(R Z5120 u78 78),Z1507,Z1507⟩,⟨(R u45 Z2338 45),Z5777,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R (R Z7360 u16 16) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R (R (R Z7688 u30 30) u92 92) u94 94),(R u65 Z128 65)⟩,⟨Z934,Z4774,Z934,Z934⟩,⟨Z1847,Z5259,Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R (R Z6545 u92 92) u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z315,Z4010,Z315,Z315⟩,⟨Z1105,Z4929,Z1105,Z1105⟩,⟨Z2035,(R (R Z5426 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u113 Z2930 113),(R (R Z6907 u70 70) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z505,Z4262,Z505,Z505⟩,⟨Z1360,Z5045,Z1360,Z1360⟩,⟨(R u43 Z2244 43),Z5610,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R Z7205 u92 92),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4474,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u63 Z1585 63),(R Z5142 u78 78),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z5996 u30 30) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3501,(R (R Z7424 u88 88) u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R (R (R Z7503 u30 30) u88 88) u94 94),(R u65 Z22 65)⟩,⟨Z773,Z4570,Z773,Z773⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5178 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6194 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3794,(R (R Z7771 u30 30) u94 94),Z178⟩,⟨Z994,(R (R Z4820 u23 23) u87 87),Z994,Z994⟩,⟨(R Z1888 u104 104),(R (R Z5329 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6725 u70 70) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z4084,Z363,Z363⟩,⟨(R (R Z1226 u23 23) u56 56),Z4964,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5522 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2991,(R (R Z6974 u70 70) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4370 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1414,(R Z5080 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z5678,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3351,(R Z7281 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7593 u92 92),(R u1 Z39 1)⟩,⟨(R Z826 u78 78),Z4685,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1768,Z5214,Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z6304 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,Z4861,Z1018,Z1018⟩,⟨Z1950,Z5352,Z1950,Z1950⟩,⟨(R u120 Z2772 120),(R Z6796 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4150 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1293,Z4985,Z1293,Z1293⟩,⟨Z2201,(R (R Z5544 u23 23) u87 87),Z2201,Z2201⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R (R Z7005 u30 30) u70 70) u94 94),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4388 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z5754,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R (R Z7648 u88 88) u92 92),(R u1 Z99 1)⟩,⟨Z920,(R Z4751 u78 78),Z920,Z920⟩,⟨(R u43 Z1802 43),Z5240,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2605 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨Z1088,(R Z4912 u78 78),Z1088,Z1088⟩,⟨(R (R Z1993 u70 70) u104 104),Z5391,(R (R Z1993 u70 70) u104 104),(R (R Z1993 u70 70) u104 104)⟩,⟨(R u120 Z2867 120),(R (R Z6851 u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z476,Z4204,Z476,Z476⟩,⟨Z1327,Z5014,Z1327,Z1327⟩,⟨(R u107 Z2230 107),(R (R Z5579 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7131 u92 92) u104 104),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4422,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1514 u94 94),(R Z5127 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2358 109),Z5830,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,(R (R (R Z7365 u16 16) u30 30) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3739,(R (R (R Z7733 u30 30) u92 92) u94 94),Z146⟩,⟨(R Z959 u23 23),Z4788,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,Z5266,Z1856,Z1856⟩,⟨(R u120 Z2666 120),(R (R Z6570 u30 30) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z333,Z4030,Z333,Z333⟩,⟨Z1114,Z4939,Z1114,Z1114⟩,⟨(R Z2044 u104 104),Z5449,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2946,(R (R Z6919 u16 16) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z4280,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1366,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1366,Z1366⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5619,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7225,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨(R Z696 u30 30),Z4492,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1599,(R Z5149 u78 78),Z1599,Z1599⟩,⟨(R Z2483 u104 104),Z6017,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3519,(R Z7434 u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R (R (R Z7522 u30 30) u92 92) u94 94),(R u65 Z26 65)⟩,⟨Z808,Z4592,Z808,Z808⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5195,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6244 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3811,(R (R (R Z7776 u30 30) u94 94) u104 104),Z182⟩,⟨Z998,Z4828,Z998,Z998⟩,⟨(R u45 Z1899 45),(R (R Z5333 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2731,(R (R Z6767 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z372,Z4104,Z372,Z372⟩,⟨Z1261,(R (R Z4969 u23 23) u87 87),Z1261,Z1261⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5526 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2995 u124 124),(R (R (R Z6983 u30 30) u70 70) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4374 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1418,(R Z5086 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z5700,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R (R Z7297 u16 16) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R (R (R Z7599 u30 30) u94 94) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4703,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R (R Z5223 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R (R Z6316 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3864,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4878,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1959,Z5363,Z1959,Z1959⟩,⟨(R u120 Z2776 120),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4160 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z4993,Z1305,Z1305⟩,⟨Z2205,(R (R Z5552 u23 23) u87 87),Z2205,Z2205⟩,⟨(R u45 Z3115 45),(R (R Z7016 u70 70) u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z602,(R (R Z4397 u23 23) u87 87),Z602,Z602⟩,⟨Z1434,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1434,Z1434⟩,⟨(R u45 Z2330 45),Z5761,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3424,(R (R Z7341 u16 16) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z113,Z3690,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z113⟩,⟨Z924,(R Z4756 u78 78),Z924,Z924⟩,⟨(R u107 Z1827 107),Z5247,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z3976,Z269,Z269⟩,⟨Z1093,(R Z4916 u78 78),Z1093,Z1093⟩,⟨Z2006,(R (R Z5418 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6869 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z483,Z4220,Z483,Z483⟩,⟨Z1342,Z5021,Z1342,Z1342⟩,⟨(R u107 Z2236 107),Z5592,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3185 128),(R (R Z7143 u30 30) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4440,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1518,(R Z5131 u78 78),Z1518,Z1518⟩,⟨(R Z2381 u78 78),Z5962,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3464,(R (R Z7377 u16 16) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R (R (R Z7737 u30 30) u92 92) u94 94),Z160⟩,⟨Z972,Z4800,Z972,Z972⟩,⟨Z1862,Z5275,Z1862,Z1862⟩,⟨(R Z2678 u124 124),(R (R (R Z6577 u30 30) u94 94) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z347 u87 87),Z4060,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4944,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2050,Z5489,Z2050,Z2050⟩,⟨(R u60 Z2957 60),(R (R (R Z6926 u16 16) u70 70) u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4295,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1385 u59 59),(R Z5063 u78 78),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5638,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7234 u88 88),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4508,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5155 u78 78),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2499 49),(R (R (R Z6065 u30 30) u70 70) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3545,(R Z7445 u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3608,(R (R Z7534 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z812,Z4624,Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5199,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,Z3818,(R (R (R Z7783 u30 30) u94 94) u104 104),Z187⟩,⟨Z1002,Z4839,Z1002,Z1002⟩,⟨(R u109 Z1925 109),Z5340,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2756 u56 56),(R Z6774 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4130 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1279,(R (R Z4973 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2175,(R (R Z5533 u23 23) u87 87),Z2175,Z2175⟩,⟨(R u107 Z3041 107),(R (R Z6993 u70 70) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z568,(R (R Z4378 u23 23) u87 87),Z568,Z568⟩,⟨(R u60 Z1422 60),(R Z5091 u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2317 109),Z5715,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R (R Z7308 u16 16) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R (R Z7633 u88 88) u92 92),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4737 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R (R Z5227 u23 23) u87 87),Z1779,Z1779⟩,⟨Z2575,Z6358,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4904 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1965,Z5374,Z1965,Z1965⟩,⟨Z2785,(R (R Z6830 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z455,(R Z4170 u78 78),Z455,Z455⟩,⟨Z1310,Z5000,Z1310,Z1310⟩,⟨(R u43 Z2216 43),(R (R Z5560 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3137 109),(R (R Z7056 u16 16) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4401 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1490 u30 30),(R Z5116 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2334 45),Z5768,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R (R Z7355 u16 16) u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R (R Z7661 u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z930,(R Z4766 u78 78),Z930,Z930⟩,⟨Z1837,Z5252,Z1837,Z1837⟩,⟨(R u60 Z2636 60),Z6522,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z300,(R (R Z3993 u23 23) u87 87),Z300,Z300⟩,⟨Z1098,Z4924,Z1098,Z1098⟩,⟨(R Z2020 u47 47),(R (R Z5422 u23 23) u87 87),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2916 u59 59),(R (R (R Z6892 u30 30) u70 70) u94 94),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z495,Z4236,Z495,Z495⟩,⟨(R (R Z1355 u92 92) u94 94),Z5027,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2240 107),Z5603,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3198 128),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4451,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R Z5138 u78 78),Z1578,Z1578⟩,⟨Z2435,Z5986,Z2435,Z2435⟩,⟨Z3489,(R Z7401 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z164,Z3763,(R (R Z7742 u92 92) u104 104),Z164⟩,⟨(R Z985 u87 87),Z4808,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1877,Z5283,Z1877,Z1877⟩,⟨(R u49 Z2692 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4067 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1212,(R (R Z4952 u23 23) u87 87),Z1212,Z1212⟩,⟨Z2056,(R (R Z5511 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u60 Z2961 60),(R Z6939 u70 70),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4316 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1403,(R Z5068 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2273 107),Z5658,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R (R (R Z7248 u30 30) u92 92) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z751,Z4548,Z751,Z751⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5160 u78 78),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2508 113),(R (R Z6077 u70 70) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3553,(R (R Z7453 u30 30) u94 94),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41137 ok41137)
