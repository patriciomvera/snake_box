import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s16847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298167918430513791028) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 12752126008) (lf 1482805) (lf 1482805)) (lf 1892515) (lf 3293461)) (node (node (lf 11476787339) (lf 9298167931624653324364) (lf 11476787339) (lf 11476787339)) (lf 97926681115943859833552900) (lf 9150666052579047833768) (lf 1008905279020367907)) (node (node (lf 10805797007) (lf 114358336749576) (lf 10805797007) (lf 10805797007)) (lf 8117504253868195217548) (lf 62129789829224) (lf 1144046259834699888)) (node (node (lf 128104984289417) (lf 1441952) (lf 128104984289417) (lf 128104984289417)) (lf 396363501956268052) (lf 8523800631) (lf 8264916056523206393896))) (node (node (node (lf 7158066364012550996100) (lf 7822347328837284118582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573477) (lf 15839133804) (lf 134702322573477) (lf 134702322573477)) (lf 6778560549) (lf 3162467)) (node (node (lf 112161729912970) (lf 8855446078252865290324) (lf 112161729912970) (lf 112161729912970)) (lf 15503843527) (lf 68727060930661) (lf 927851487487967304)) (node (node (lf 1351717) (lf 1062946278478807052) (lf 1351717) (lf 1351717)) (lf 1071971074416623758) (lf 1085498367919390896) (lf 954857684640038940)) (node (node (lf 59926403964965) (lf 103365905514532) (lf 59926403964965) (lf 59926403964965)) (lf 6510288981) (lf 136905708437736) (lf 9371900844932887904296))) (node (node (node (lf 13221601413) (lf 7600977402648716738632) (lf 13221601413) (lf 13221601413)) (node (lf 135252682399922) (lf 15972810808) (lf 135252682399922) (lf 135252682399922)) (lf 15638257863) (lf 107214463729692)) (node (node (lf 10403094675) (lf 9298276037806919712880) (lf 10403094675) (lf 10403094675)) (lf 114912455598217) (lf 139104127590573) (lf 954876383787122766)) (node (node (lf 3691307015) (lf 93468018163726) (lf 3691307015) (lf 3691307015)) (lf 62128917192781) (lf 68727597867061) (lf 1116992771199516700)) (node (node (lf 103915460010125) (lf 8781587017975575740452) (lf 103915460010125) (lf 103915460010125)) (lf 1728667) (lf 2072701) (lf 9298077842039919706156))) (node (node (node (lf 4899282953) (lf 9371954905720602493000) (lf 4899282953) (lf 4899282953)) (node (lf 139100905971885) (lf 130855843250256) (lf 139100905971885) (lf 139100905971885)) (lf 108807751488355205487820840) (lf 136352529055772)) (node (node (lf 954862087049461892) (lf 950373882530496562) (lf 954862087049461892) (lf 954862087049461892)) (lf 1679437) (lf 132507192090831) (lf 1080987066810892384)) (node (node (lf 31338833158153) (lf 846774596413046804) (lf 31338833158153) (lf 31338833158153)) (lf 132506252353737) (lf 139104664461525) (lf 1117009263874179100)) (node (node (lf 11879678120) (lf 129753513033766) (lf 11879678120) (lf 11879678120)) (lf 53332622901328) (lf 140204578889919) (lf 8855256909476329340980)))) (node (node (node (node (lf 1204357) (lf 9372026952319524274228) (lf 1204357) (lf 1204357)) (node (lf 29140480991253) (lf 114361827197008) (lf 29140480991253) (lf 29140480991253)) (lf 1990851) (lf 3309861)) (node (node (lf 1155085) (lf 9298276018015710412876) (lf 1155085) (lf 1155085)) (lf 125908377247941) (lf 7315742763) (lf 1144013272338382900)) (node (node (lf 10738679950) (lf 882793497290637324) (lf 10738679950) (lf 10738679950)) (lf 8707854109071898083468) (lf 132507192107217) (lf 774711497837576220)) (node (node (lf 1400875) (lf 1310776) (lf 1400875) (lf 1400875)) (lf 990909030104334484) (lf 16712130743) (lf 7822230227550390878248))) (node (node (node (lf 1409392645) (lf 8265096208204882935862) (lf 1409392645) (lf 1409392645)) (node (lf 1098981675319574676) (lf 1098976173398360114) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15638241445) (lf 3228009)) (node (node (lf 122887) (lf 9150666041026793046100) (lf 122887) (lf 122887)) (lf 1646665) (lf 110016824868412175078228012) (lf 1117002671837872200)) (node (node (lf 88255274414891845003001860) (lf 9395699724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 53331750412365) (lf 4501537042520552914994) (lf 1135001672419213340)) (node (node (lf 103915728511147) (lf 801730897383931940) (lf 103915728511147) (lf 103915728511147)) (lf 8120967257) (lf 16712106216) (lf 9371954888128416448552))) (node (node (node (lf 1006706695) (lf 9371864833728054919240) (lf 1006706695) (lf 1006706695)) (node (lf 3825655861) (lf 13960183888) (lf 3825655861) (lf 3825655861)) (lf 16577781927) (lf 112155286593564)) (node (node (lf 1220629) (lf 950373879980359692) (lf 1220629) (lf 1220629)) (lf 936859236700815496) (lf 8855504637150434525356) (lf 1144027568137027662)) (node (node (lf 127005875314855) (lf 12617629710) (lf 127005875314855) (lf 127005875314855)) (lf 6510223433) (lf 112434528969722038816768052) (lf 1117002666804314140)) (node (node (lf 8707709976289488486564) (lf 130852890460196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1126020867216195738) (lf 139104664527037) (lf 9150539918246993887276))) (node (node (node (lf 110512261111943) (lf 7822347340931912024140) (lf 110512261111943) (lf 110512261111943)) (node (lf 138551150149804) (lf 134156257230956) (lf 138551150149804) (lf 138551150149804)) (lf 136904835915945) (lf 139651063988252)) (node (node (lf 10738630792) (lf 134154579509304) (lf 10738630792) (lf 10738630792)) (lf 59928820162573) (lf 140203773485263) (lf 1117015860944044099)) (node (node (lf 252224121671548936) (lf 1098959680723943444) (lf 252224121671548936) (lf 252224121671548936)) (lf 1080987069898670284) (lf 9298276040563618513108) (lf 1117015860944044060)) (node (node (lf 16107577512) (lf 1062946280492073002) (lf 16107577512) (lf 16107577512)) (lf 123709823778976) (lf 140204511772862) (lf 9150485879449511854132)))) (node (node (node (node (lf 1204359) (lf 8855337975369133785142) (lf 1204359) (lf 1204359)) (node (lf 64325255864357) (lf 1044949474571255888) (lf 64325255864357) (lf 64325255864357)) (lf 7852597349) (lf 3326259)) (node (node (lf 5167620109) (lf 8855392031758801862734) (lf 5167620109) (lf 5167620109)) (lf 8412670170696942895236) (lf 16040943819) (lf 927848737836482614)) (node (node (lf 1843361) (lf 90169349013516) (lf 1843361) (lf 1843361)) (lf 4058707078016750108686) (lf 132507191877809) (lf 954855485616750620)) (node (node (lf 129204227498123) (lf 15839002732) (lf 129204227498123) (lf 129204227498123)) (lf 974937) (lf 17114783927) (lf 8264961092519480180776))) (node (node (node (lf 4630683653) (lf 9371900852629469298742) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 134152364916786) (lf 31339772796967) (lf 31339772796967)) (lf 16443547845) (lf 3244397)) (node (node (lf 113259295359110) (lf 9372062998708729348180) (lf 113259295359110) (lf 113259295359110)) (lf 3837319128084159971396) (lf 139104127639725) (lf 954875282128011340)) (node (node (lf 6641602578041397330052) (lf 107761535320076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 62127843434569) (lf 16846315699) (lf 1008905279020367900)) (node (node (lf 103915460059277) (lf 104464610951204) (lf 103915460059277) (lf 103915460059277)) (lf 1007643) (lf 1040507) (lf 9371756731943835041836))) (node (node (node (lf 13355786375) (lf 8265096218100487585864) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136297) (lf 16376103028) (lf 66524279136297) (lf 66524279136297)) (lf 62129454243913) (lf 116561319460892)) (node (node (lf 46731190509573) (lf 950373881590972452) (lf 46731190509573) (lf 46731190509573)) (lf 5302231115) (lf 7584211047) (lf 1008922877850550356)) (node (node (lf 8486322021408760414342) (lf 6567779561946705330196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 123709085573325) (lf 139104664576213) (lf 1117004865827602460)) (node (node (lf 8707709976289488437388) (lf 96768163774502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832804045) (lf 1139548161054572732) (lf 9150593961442522431532))) (node (node (node (lf 1138699) (lf 9371873843126332932172) (lf 1138699) (lf 1138699)) (lf 614467) (lf 136904835899561) (lf 1008913530189774888)) (node (node (lf 237595) (lf 1062965524495695952) (lf 237595) (lf 237595)) (lf 112713566560397) (lf 1080995317913796814) (lf 1135030259721961539)) (node (node (lf 97318121824421) (lf 107762072190996) (lf 97318121824421) (lf 97318121824421)) (lf 942163) (lf 9298262528114529304756) (lf 1135039055815114780)) (node (node (lf 3691405331) (lf 1062952877561839658) (lf 3691405331) (lf 3691405331)) (lf 1892581) (lf 3162371) (lf 9150503893848021368884)))) (node (node (node (node (lf 1335435) (lf 8265060179407863906358) (lf 1335435) (lf 1335435)) (node (lf 522448346657734676) (lf 1062977067220303976) (lf 522448346657734676) (lf 522448346657734676)) (lf 7315693637) (lf 3293509)) (node (node (lf 112711552835717) (lf 8855446074954330406990) (lf 112711552835717) (lf 112711552835717)) (lf 4899528711) (lf 9224444023324234301610) (lf 1008913531129298998)) (node (node (lf 1351843) (lf 846770197829599244) (lf 1351843) (lf 1351843)) (lf 131405532684431) (lf 132506789224625) (lf 1144006672784883740)) (node (node (lf 1053936882281627786) (lf 792727003911766052) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 974871) (lf 545000433883217976) (lf 8265096200508301541416))) (node (node (node (lf 11074084997) (lf 9371954895824997842998) (lf 11074084997) (lf 11074084997)) (node (lf 531455546046595094) (lf 1556536) (lf 531455546046595094) (lf 531455546046595094)) (lf 7449944167) (lf 3252619)) (node (node (lf 5435924489) (lf 9372026976508780085344) (lf 5435924489) (lf 5435924489)) (lf 128107132035271) (lf 139104396091597) (lf 1117004870861127756)) (node (node (lf 8412526040113556504708) (lf 10738581518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7583965263) (lf 66528306159701) (lf 918834384642424860)) (node (node (lf 130304007577765) (lf 1098981674178215972) (lf 130304007577765) (lf 130304007577765)) (lf 2056413) (lf 16980599027) (lf 9298059827641410191404))) (node (node (node (lf 891803995215036551) (lf 9371900862525073948744) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 3355787290) (lf 134153572876356) (lf 3355787290) (lf 3355787290)) (lf 66528037642313) (lf 123158389325852)) (node (node (lf 14295408787) (lf 14161510576) (lf 14295408787) (lf 14295408787)) (lf 13758980235) (lf 8523735147) (lf 1117009266760155220)) (node (node (lf 22542605918217) (lf 90169885884436) (lf 22542605918217) (lf 22542605918217)) (lf 132506252353743) (lf 139104933028021) (lf 1117005965339246620)) (node (node (lf 7449403407) (lf 104464745168934) (lf 7449403407) (lf 7449403407)) (lf 778319) (lf 2089087) (lf 9298239971626505338924))) (node (node (node (lf 10403029131) (lf 9298113888429124780108) (lf 10403029131) (lf 10403029131)) (lf 1613893) (lf 9150666052579048063176) (lf 1008913530458210348)) (node (node (lf 15944663597068) (lf 11812274184) (lf 15944663597068) (lf 15944663597068)) (lf 121510062301325) (lf 62129856946281) (lf 1144037459110920259)) (node (node (lf 128104447402121) (lf 134150351650836) (lf 128104447402121) (lf 128104447402121)) (lf 1728659) (lf 8121147447) (lf 1144052852273938460)) (node (node (lf 819754100241744018) (lf 130853293113386) (lf 819754100241744018) (lf 819754100241744018)) (lf 1876131) (lf 3293449) (lf 9150539922645040398388))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371954894725486215220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579237) (lf 127555160834104) (lf 31339638579237) (lf 31339638579237)) (lf 1990891) (lf 3326229)) (node (node (lf 11476885643) (lf 9371954907919625748556) (lf 11476885643) (lf 11476885643)) (lf 117111747322053) (lf 9150666052578913616040) (lf 1008905283517022260)) (node (node (lf 12819112091) (lf 134149546344456) (lf 12819112091) (lf 12819112091)) (lf 8707800064226900869260) (lf 62129789829200) (lf 1135043458626453624)) (node (node (lf 1044931881915957412) (lf 11946688562) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 522465940991524884) (lf 16712130803) (lf 9150359772062875484200))) (node (node (node (lf 872488965) (lf 8265069186607118663734) (lf 872488965) (lf 872488965)) (node (lf 134702322573461) (lf 15973351534) (lf 134702322573461) (lf 134702322573461)) (lf 15906709733) (lf 3309923)) (node (node (lf 918828891447050372) (lf 9150593983432754987092) (lf 918828891447050372) (lf 918828891447050372)) (lf 13893165191) (lf 68727060930637) (lf 954873085252239432)) (node (node (lf 88253503491431971867082756) (lf 11812306956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1071970524325265550) (lf 1085498367650955440) (lf 1008900880973791260)) (node (node (lf 59926403964941) (lf 1044931881579905060) (lf 59926403964941) (lf 59926403964941)) (lf 5973385289) (lf 16712122612) (lf 8855446054063609479208))) (node (node (node (lf 11074183301) (lf 7822338331533634011208) (lf 11074183301) (lf 11074183301)) (node (lf 135252212596902) (lf 16375513144) (lf 135252212596902) (lf 135252212596902)) (lf 15638257831) (lf 100066497314844)) (node (node (lf 12013707411) (lf 9372063014101892137072) (lf 12013707411) (lf 12013707411)) (lf 128106595131529) (lf 130307497500845) (lf 1008919579315667022)) (node (node (lf 6912663591) (lf 11812323342) (lf 6912663591) (lf 6912663591)) (lf 6510223437) (lf 66528305913909) (lf 918844280247222300)) (node (node (lf 130304812884133) (lf 114360215797796) (lf 130304812884133) (lf 130304812884133)) (lf 2056395) (lf 8389607540) (lf 9150512896649229615148))) (node (node (node (lf 9740205152082650513412) (lf 9298276015816687157320) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12685050028) (lf 134154378182736) (lf 12685050028) (lf 12685050028)) (lf 108807456308923179341512744) (lf 138549404860444)) (node (node (lf 3691175943) (lf 1098994319501459506) (lf 3691175943) (lf 3691175943)) (lf 59928551710733) (lf 140203907735783) (lf 1080987068958376032)) (node (node (lf 57728185999397) (lf 9002812830075578630164) (lf 57728185999397) (lf 57728185999397)) (lf 8855446076609906966728) (lf 139104664461493) (lf 1135023662652096540)) (node (node (lf 131953275011240) (lf 96768432209962) (lf 131953275011240) (lf 131953275011240)) (lf 6510329944) (lf 140204578824383) (lf 9371765743541136310324)))) (node (node (node (node (lf 1335429) (lf 9372080995515052818484) (lf 1335429) (lf 1335429)) (node (lf 64324987412517) (lf 129754989985900) (lf 64324987412517) (lf 64324987412517)) (lf 1990819) (lf 3326245)) (node (node (lf 1946263563) (lf 9372062994310682837068) (lf 1946263563) (lf 1946263563)) (lf 117111747289221) (lf 16040960235) (lf 1144021519816441908)) (node (node (lf 12751995034) (lf 10738565132) (lf 12751995034) (lf 12751995034)) (lf 3468348217263261270030) (lf 132507192107185) (lf 819747494782369820)) (node (node (lf 368683) (lf 1540256) (lf 368683) (lf 368683)) (lf 1098999269653364884) (lf 17114783987) (lf 8264952085320225423400))) (node (node (node (lf 2483134469) (lf 8855392018564662329398) (lf 2483134469) (lf 2483134469)) (node (lf 1098977826827436180) (lf 11945836594) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16443613413) (lf 3309929)) (node (node (lf 647183) (lf 9298239993616737894484) (lf 647183) (lf 647183)) (lf 57729796874309) (lf 139104396091627) (lf 1135017070347386952)) (node (node (lf 88255274414894044026257412) (lf 1062952875548573708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 62127843434573) (lf 16577896691) (lf 1144008871808172060)) (node (node (lf 97318390292621) (lf 846774597486788644) (lf 97318390292621) (lf 97318390292621)) (lf 8120901705) (lf 2056315) (lf 9150666016837537234984))) (node (node (node (lf 2582715319200744800263) (lf 7822347338732888768584) (lf 2582715319200744800263) (lf 2582715319200744800263)) (node (lf 66524279136309) (lf 15570796648) (lf 66524279136309) (lf 66524279136309)) (lf 15503777959) (lf 112161125400604)) (node (node (lf 29139004465171) (lf 1062965519932293132) (lf 29139004465171) (lf 29139004465171)) (lf 1044945627757707400) (lf 9298240007368015970476) (lf 1008922871206674467)) (node (node (lf 819747502366670982) (lf 114358739402766) (lf 819747502366670982) (lf 819747502366670982)) (lf 7583965257) (lf 139104933028083) (lf 927853678659469340)) (node (node (lf 8707655931444491223180) (lf 134151425392676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101305045) (lf 139104664395965) (lf 9298113870836938735660))) (node (node (node (lf 11342520453) (lf 8265069198701746569292) (lf 11342520453) (lf 11342520453)) (lf 17114325175) (lf 136905372803301) (lf 774711505823563816)) (node (node (lf 1310868) (lf 1728700) (lf 1310868) (lf 1310868)) (lf 59928551661581) (lf 140203773452495) (lf 1117015865977405536)) (node (node (lf 468396903785332744) (lf 9932570644) (lf 468396903785332744) (lf 468396903785332744)) (lf 1080987069898670280) (lf 9298276040563618513076) (lf 1135030259721961500)) (node (node (lf 131953275011240) (lf 11812552746) (lf 131953275011240) (lf 131953275011240)) (lf 15101296800) (lf 140204511707326) (lf 9371846808334429126708)))) (node (node (node (node (lf 1335431) (lf 9150485880549023481910) (lf 1335431) (lf 1335431)) (node (lf 64325255864341) (lf 1062963873080770640) (lf 64325255864341) (lf 64325255864341)) (lf 7047258181) (lf 3350935)) (node (node (lf 5167751181) (lf 9150539936938691559502) (lf 5167751181) (lf 5167751181)) (lf 8412670172895966150788) (lf 16040943787) (lf 1008906378532012067)) (node (node (lf 303139) (lf 747674507715854348) (lf 303139) (lf 303139)) (lf 131405666967751) (lf 132507057856721) (lf 1008898681950502940)) (node (node (lf 94569476931722) (lf 16375873652) (lf 94569476931722) (lf 94569476931722)) (lf 729111) (lf 16577781943) (lf 8855256902879259574312))) (node (node (node (lf 4630814725) (lf 8855446061760190873654) (lf 4630814725) (lf 4630814725)) (node (lf 252231819058266134) (lf 12752224312) (lf 252231819058266134) (lf 252231819058266134)) (lf 16443547813) (lf 3309933)) (node (node (lf 1006739465) (lf 9372081013107238862932) (lf 1006739465) (lf 1006739465)) (lf 3837319128084159971336) (lf 130307900154029) (lf 954875284275494988)) (node (node (lf 8412526040113757855906) (lf 114358605185036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5436465225) (lf 9224480056519836713138) (lf 1080962874132037660)) (node (node (lf 130303739125901) (lf 1098968476816965668) (lf 130303739125901) (lf 130303739125901)) (lf 549490837089239066) (lf 1007731) (lf 8264961094718503436332))) (node (node (node (lf 11208351879) (lf 8855392028460266979400) (lf 11208351879) (lf 11208351879)) (node (lf 3825639465) (lf 114362363281476) (lf 3825639465) (lf 3825639465)) (lf 66527500754985) (lf 123151745048604)) (node (node (lf 46732801187861) (lf 1098994318561935396) (lf 46732801187861) (lf 46732801187861)) (lf 99740291179273090748661770) (lf 69826572574799) (lf 1080980466318344227)) (node (node (lf 1035927981061849222) (lf 738671706507608084) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 132505178595533) (lf 139104664576181) (lf 1135019264605519900)) (node (node (lf 2886000655) (lf 1044931881714122790) (lf 2886000655) (lf 2886000655)) (lf 16980353237) (lf 1139548160517701820) (lf 9298167914032467279916))) (node (node (node (lf 1006739467) (lf 8265096220299510841420) (lf 1006739467) (lf 1006739467)) (lf 1614019) (lf 136905372803273) (lf 810742501865848876)) (node (node (lf 221195) (lf 13959323728) (lf 221195) (lf 221195)) (lf 121510062301381) (lf 1144046262788374734) (lf 1135030264486920288)) (node (node (lf 92919941079177) (lf 114359142055956) (lf 92919941079177) (lf 92919941079177)) (lf 1745107) (lf 9298276040562678857908) (lf 1144046255204073500)) (node (node (lf 7717969971) (lf 12617859114) (lf 7717969971) (lf 7717969971)) (lf 1925349) (lf 3293443) (lf 9371864822732938641460)))) (node (node (node (node (lf 1597579) (lf 8855355989767643299894) (lf 1597579) (lf 1597579)) (node (lf 103915996995749) (lf 1071984266475061352) (lf 103915996995749) (lf 103915996995749)) (lf 7315693605) (lf 3342661)) (node (node (lf 94567463469188) (lf 9150593980134220103758) (lf 94567463469188) (lf 94567463469188)) (lf 13893181639) (lf 1941613) (lf 1080963977066709046)) (node (node (lf 1368227) (lf 855777397084340236) (lf 1368227) (lf 1368227)) (lf 1071971074416656582) (lf 1085498367919587536) (lf 900814488306286620)) (node (node (lf 128654337392778) (lf 846770199440212004) (lf 128654337392778) (lf 128654337392778)) (lf 2023635) (lf 545000433077911608) (lf 8855392010868080934952))) (node (node (node (lf 13221568645) (lf 9150666024534118629430) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841255) (lf 13153894456) (lf 105015642841255) (lf 105015642841255)) (lf 7047274535) (lf 3187075)) (node (node (lf 5368823820) (lf 9298276029010826690656) (lf 5368823820) (lf 5368823820)) (lf 114912455614601) (lf 139104396091565) (lf 1135019269370642508)) (node (node (lf 1368103) (lf 792724803412082702) (lf 1368103) (lf 1368103)) (lf 53331750395977) (lf 68727329415253) (lf 954863182198259740)) (node (node (lf 103915728511117) (lf 12617809956) (lf 103915728511117) (lf 103915728511117)) (lf 1810587) (lf 16980599019) (lf 9371846803936382615596))) (node (node (node (lf 1122313) (lf 8855446071655795523656) (lf 1122313) (lf 1122313)) (node (lf 8187691050) (lf 8781695128555888640080) (lf 8187691050) (lf 8187691050)) (lf 66528037642281) (lf 131952334995484)) (node (node (lf 12147925125) (lf 14161526960) (lf 12147925125) (lf 12147925125)) (lf 15772278987) (lf 7449960527) (lf 1117009268907638868)) (node (node (lf 57727112241189) (lf 93468420816916) (lf 57727112241189) (lf 57727112241189)) (lf 123709085556937) (lf 136905641205973) (lf 1144027563506122780)) (node (node (lf 2818883598) (lf 11140530214) (lf 2818883598) (lf 2818883598)) (lf 1040479) (lf 69827176611934) (lf 9298276000423524368428))) (node (node (node (lf 11476770955) (lf 9371900864724097204300) (lf 11476770955) (lf 11476770955)) (lf 46734412161093) (lf 9150666052579048063144) (lf 1116987276527599660)) (node (node (lf 1946370068) (lf 104462731902984) (lf 1946370068) (lf 1946370068)) (lf 130306155323533) (lf 62129856946257) (lf 1144037463741677664)) (node (node (lf 97318121808009) (lf 11007164452) (lf 97318121808009) (lf 97318121808009)) (lf 1744981) (lf 8523800691) (lf 6641602578033813061672)) (node (node (lf 1089971177462849698) (lf 134151828045866) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 1925351) (lf 3244301) (lf 9371900851529957670964))))) (node (node (node (node (node (lf 1106053) (lf 9150666023434607001652) (lf 1106053) (lf 1106053)) (node (lf 31339638579221) (lf 1441848) (lf 31339638579221) (lf 31339638579221)) (lf 1925315) (lf 3178789)) (node (node (lf 13624500363) (lf 9298239989218691383372) (lf 13624500363) (lf 13624500363)) (lf 125907840344261) (lf 1925227) (lf 1008905279020490804)) (node (node (lf 12819112079) (lf 639588116658765836) (lf 12819112079) (lf 12819112079)) (lf 8707854109071898132620) (lf 62129789796432) (lf 1144050657881211000)) (node (node (lf 1044928033423917192) (lf 12617777208) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 134704470204565) (lf 17114800375) (lf 9297933724652820332584))) (node (node (node (lf 2483101701) (lf 8855364996966898057270) (lf 2483101701) (lf 2483101701)) (node (lf 134702859460757) (lf 16376004724) (lf 134702859460757) (lf 134702859460757)) (lf 16443580645) (lf 3342691)) (node (node (lf 112161729912964) (lf 9298167936022699835476) (lf 112161729912964) (lf 112161729912964)) (lf 15503777927) (lf 68727060930605) (lf 1008916280780783688)) (node (node (lf 88255274414894044227608610) (lf 104463000338444) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1712209) (lf 1085497268139327664) (lf 1080958476085461020)) (node (node (lf 59926403915789) (lf 1062946280089419812) (lf 59926403915789) (lf 59926403915789)) (lf 8120901717) (lf 136905708437736) (lf 9150593959243499175976))) (node (node (node (lf 13221666949) (lf 8265060189303468556360) (lf 13221666949) (lf 13221666949)) (node (lf 135252682399910) (lf 1556668) (lf 135252682399910) (lf 135252682399910)) (lf 16040911047) (lf 107214597963804)) (node (node (lf 12013756563) (lf 9372081032898448162936) (lf 12013756563) (lf 12013756563)) (lf 128107132035209) (lf 139104127393965) (lf 1117005970372755534)) (node (node (lf 88859811120682653817520134) (lf 103363622928398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7583965261) (lf 68727329300565) (lf 1008916274136809500)) (node (node (lf 130303739076749) (lf 127554355527716) (lf 130303739076749) (lf 130303739076749)) (lf 1663131) (lf 8389607532) (lf 9298086849239174463532))) (node (node (node (lf 11342520455) (lf 9372062992111659581512) (lf 11342520455) (lf 11342520455)) (node (lf 16912982196) (lf 134155988795496) (lf 16912982196) (lf 16912982196)) (lf 136905372803303) (lf 138551552344092)) (node (node (lf 10805747849) (lf 14161526840) (lf 10805747849) (lf 10805747849)) (lf 59928820162629) (lf 132507192058063) (lf 1117015860944044067)) (node (node (lf 57727112224777) (lf 97866467393556) (lf 57727112224777) (lf 57727112224777)) (lf 1008921229322191048) (lf 139104664330421) (lf 1144030862041055260)) (node (node (lf 131953275011240) (lf 103365905563690) (lf 131953275011240) (lf 131953275011240)) (lf 6510329936) (lf 140204310388927) (lf 8265042163909842763828)))) (node (node (node (node (lf 1597573) (lf 7822320307239519846454) (lf 1597573) (lf 1597573)) (node (lf 64324987412501) (lf 1540272) (lf 64324987412501) (lf 64324987412501)) (lf 8929278100447367282850) (lf 3162407)) (node (node (lf 1946263557) (lf 9372081008709192351820) (lf 1946263557) (lf 1946263557)) (lf 7822338331541218279556) (lf 15906726059) (lf 900827140072210486)) (node (node (lf 12751995022) (lf 792723703766220812) (lf 12751995022) (lf 12751995022)) (lf 4058707078566841499662) (lf 132507192074449) (lf 900812289282998300)) (node (node (lf 352267) (lf 130854635700334) (lf 352267) (lf 352267)) (lf 1098995421161226388) (lf 16577880247) (lf 8855247895680004816936))) (node (node (node (lf 4630618117) (lf 9150539923744552026166) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675319459988) (lf 1098981675117740082) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15906676933) (lf 3342697)) (node (node (lf 13892706443) (lf 9372026969911710318676) (lf 13892706443) (lf 13892706443)) (lf 44535120437257) (lf 132507057873069) (lf 1144024269602144328)) (node (node (lf 99517413531813) (lf 12617613324) (lf 99517413531813) (lf 99517413531813)) (lf 5436465229) (lf 16443662515) (lf 900818886352863260)) (node (node (lf 130304007577771) (lf 9002812838871671652388) (lf 130304007577771) (lf 130304007577771)) (lf 1007691) (lf 8523849851) (lf 9298239969427482083368))) (node (node (node (lf 9597689991) (lf 8265069196502723313736) (lf 9597689991) (lf 9597689991)) (node (lf 3825655849) (lf 15839232108) (lf 3825655849) (lf 3825655849)) (lf 1908841) (lf 112163272884252)) (node (node (lf 46731190509587) (lf 950357388916310052) (lf 46731190509587) (lf 46731190509587)) (lf 1044949476249747592) (lf 9298240007367613317292) (lf 1008922875703066708)) (node (node (lf 1035927981128999074) (lf 130851414065166) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 7584096337) (lf 136905641320661) (lf 1008918473160097820)) (node (node (lf 8707709976289488486540) (lf 792727004045983782) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101305037) (lf 1139548161054703836) (lf 9371900847131911159852))) (node (node (node (lf 13490266249) (lf 8855365009061525962828) (lf 13490266249) (lf 13490266249)) (lf 17047216310) (lf 132506789388489) (lf 878296496611885096)) (node (node (lf 1212552) (lf 950373883738456132) (lf 1212552) (lf 1212552)) (lf 114912724082885) (lf 9372026984762366017742) (lf 1135030259721961507)) (node (node (lf 468405150323884040) (lf 1098981673104474132) (lf 468405150323884040) (lf 468405150323884040)) (lf 1080987069898653896) (lf 9298276040563618382004) (lf 1144037459110920220)) (node (node (lf 1466419) (lf 104465013604394) (lf 1466419) (lf 1466419)) (lf 15101198496) (lf 140204243271870) (lf 7822338320538517733428)))) (node (node (node (node (lf 1597575) (lf 9371846809433940754486) (lf 1597575) (lf 1597575)) (node (lf 64324987297813) (lf 1071971072335528016) (lf 64324987297813) (lf 64324987297813)) (lf 7047258149) (lf 3195205)) (node (node (lf 81000834017453136196747268) (lf 9298113889528636407886) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1630279) (lf 16846250155) (lf 1008906383028650038)) (node (node (lf 319523) (lf 792727002301153292) (lf 319523) (lf 319523)) (lf 114912858267791) (lf 132507057856689) (lf 1080956277062172700)) (node (node (lf 128654404575394) (lf 792724804888477732) (lf 128654404575394) (lf 128654404575394)) (lf 974919) (lf 2039929) (lf 7822338313941447966760))) (node (node (node (lf 9463472261) (lf 9150593966940080570422) (lf 9463472261) (lf 9463472261)) (node (lf 531455546046693414) (lf 1540152) (lf 531455546046693414) (lf 531455546046693414)) (lf 15369543845) (lf 3342701)) (node (node (lf 5435940877) (lf 9150666047623862812768) (lf 5435940877) (lf 5435940877)) (lf 3837319128084159954952) (lf 139104396091621) (lf 1008918479804039244)) (node (node (lf 8412490009117514285188) (lf 129751768203276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 62128917192783) (lf 2007157) (lf 1116991671687872540)) (node (node (lf 103915728511141) (lf 11006312484) (lf 103915728511141) (lf 103915728511141)) (lf 1810643) (lf 1007723) (lf 8265042159511796252716))) (node (node (node (lf 13355835527) (lf 9150539933640156676168) (lf 13355835527) (lf 13355835527)) (node (lf 8120639541) (lf 129755526299716) (lf 8120639541) (lf 8120639541)) (lf 62129454227529) (lf 123156241842204)) (node (node (lf 10182981059645083369476) (lf 14161313828) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 13893214411) (lf 8523751535) (lf 1080980466318344259)) (node (node (lf 1384489) (lf 846766899831537684) (lf 1384489) (lf 1384489)) (lf 123709085573321) (lf 139104933028069) (lf 1008919572671741980)) (node (node (lf 7449436199) (lf 1071953479478394918) (lf 7449436199) (lf 7449436199)) (lf 16980353229) (lf 9335178535360133824700) (lf 9371954890327439704108))) (node (node (node (lf 2885787659) (lf 8855392030659290234956) (lf 2885787659) (lf 2885787659)) (lf 1630403) (lf 136905372803241) (lf 954857689941966892)) (node (node (lf 1269907) (lf 90169080578056) (lf 1269907) (lf 1269907)) (lf 130306155323589) (lf 1144046262788341966) (lf 1144037459110920227)) (node (node (lf 97318121824393) (lf 129752305074196) (lf 97318121824393) (lf 97318121824393)) (lf 1728707) (lf 2023543) (lf 1135043453861691420)) (node (node (lf 92487031301390908245950482) (lf 107763548586026) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1990885) (lf 3318163) (lf 8265069185507607035956)))) (node (node (node (node (lf 1335443) (lf 9150503894947532996662) (lf 1335443) (lf 1335443)) (node (lf 103915996995733) (lf 15570698344) (lf 103915996995733) (lf 103915996995733)) (lf 7852564549) (lf 3342667)) (node (node (lf 112159649513604) (lf 9298167932724164952142) (lf 112159649513604) (lf 112159649513604)) (lf 15503794375) (lf 68727060930667) (lf 1080971125167358006)) (node (node (lf 1400995) (lf 93467883945996) (lf 1400995) (lf 1400995)) (lf 936862535504150670) (lf 1085498367919587504) (lf 918828887084204060)) (node (node (lf 1417261) (lf 93469494558756) (lf 1417261) (lf 1417261)) (lf 2023623) (lf 544999333566283832) (lf 9150539916047970631720))) (node (node (node (lf 10000375941) (lf 9298239977124063477814) (lf 10000375941) (lf 10000375941)) (node (lf 135802505322663) (lf 13959299128) (lf 135802505322663) (lf 135802505322663)) (lf 16040927463) (lf 3219847)) (node (node (lf 5368823816) (lf 9372063005305799114848) (lf 5368823816) (lf 5368823816)) (lf 128106595147913) (lf 132507057627309) (lf 1144026466477916236)) (node (node (lf 3691323431) (lf 91268994875406) (lf 3691323431) (lf 3691323431)) (lf 62127843418185) (lf 68727597867109) (lf 1008906378532012060)) (node (node (lf 130304812916909) (lf 12752027684) (lf 130304812916909) (lf 130304812916909)) (lf 1728715) (lf 17114816755) (lf 8265060173910305767468))) (node (node (node (lf 2751537159) (lf 9150593976835685220424) (lf 2751537159) (lf 2751537159)) (node (lf 8187691034) (lf 127557308317776) (lf 8187691034) (lf 8187691034)) (lf 66527500509225) (lf 131954482479132)) (node (node (lf 14295408773) (lf 1728688) (lf 14295408773) (lf 14295408773)) (lf 15772246155) (lf 8523735119) (lf 1144030864524427348)) (node (node (lf 31338833174537) (lf 11812372500) (lf 31338833174537) (lf 31338833174537)) (lf 132505178579145) (lf 136905641205941) (lf 1008922871206674460)) (node (node (lf 7382286350) (lf 12617826342) (lf 7382286350) (lf 7382286350)) (lf 1843297) (lf 69827176546398) (lf 9372062976718496792620))) (node (node (node (lf 13624254603) (lf 8855446073854818779212) (lf 13624254603) (lf 13624254603)) (lf 46734143692805) (lf 8855486620552901755048) (lf 1116999921515298860)) (node (node (lf 1946370060) (lf 9127264264) (lf 1946370060) (lf 1946370060)) (lf 130305886822541) (lf 62129856913489) (lf 1117024662070427760)) (node (node (lf 128104984289445) (lf 11141382182) (lf 128104984289445) (lf 128104984289445)) (lf 64327135043605) (lf 7986896951) (lf 6715389554328785485864)) (node (node (lf 8929043885775664726162) (lf 11946819634) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990887) (lf 3293453) (lf 8855446060660679245876))))) (node (node (node (node (node (lf 1138821) (lf 9298239976024551850036) (lf 1138821) (lf 1138821)) (node (lf 64325255864371) (lf 12752224432) (lf 64325255864371) (lf 64325255864371)) (lf 1925283) (lf 3227941)) (node (node (lf 7453250302387237781643) (lf 9372026965513663807564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 125908377215173) (lf 7449976939) (lf 1008913530995081268)) (node (node (lf 12819062927) (lf 81373255860236) (lf 12819062927) (lf 12819062927)) (lf 8707854107422429315212) (lf 132507192107241) (lf 1144052856904466556)) (node (node (lf 1044931881915941000) (lf 12751994936) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1098999269653364932) (lf 16712130791) (lf 9371720700947792756776))) (node (node (node (lf 4630585349) (lf 9298086854736732602422) (lf 4630585349) (lf 4630585349)) (node (lf 134702322458773) (lf 104465550475314) (lf 134702322458773) (lf 134702322458773)) (lf 15638241477) (lf 3211625)) (node (node (lf 1171471) (lf 9371954912317672259668) (lf 1171471) (lf 1171471)) (lf 8486430125394151096454) (lf 110016382146554406048989228) (lf 1080973874818842696)) (node (node (lf 88255274378863047984037892) (lf 1071933684510556172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535523156041) (lf 7852679219) (lf 1116987273641295900)) (node (node (lf 97318390292645) (lf 11812503588) (lf 97318390292645) (lf 97318390292645)) (lf 6510288969) (lf 16712122600) (lf 9298167911833444024360))) (node (node (node (lf 13221798021) (lf 8855355999663247949896) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220161190) (lf 13154877508) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16040911015) (lf 109964249595932)) (node (node (lf 945853788618653843) (lf 950367282910494732) (lf 945853788618653843) (lf 945853788618653843)) (lf 1044949476249747652) (lf 9298240007368016167116) (lf 1135020368882270286)) (node (node (lf 100616656707719) (lf 9529917454) (lf 100616656707719) (lf 100616656707719)) (lf 62128917192777) (lf 68727329169461) (lf 1080973869248479260)) (node (node (lf 130304812884109) (lf 129753378816036) (lf 130304812884109) (lf 130304812884109)) (lf 2056347) (lf 139105067245757) (lf 8265096202707324796972))) (node (node (node (lf 13490004103) (lf 9372081006510169096264) (lf 13490004103) (lf 13490004103)) (node (lf 16912982188) (lf 130857722298476) (lf 16912982188) (lf 16912982188)) (lf 132506789404841) (lf 139648916504604)) (node (node (lf 10738630792) (lf 116012436029496) (lf 10738630792) (lf 10738630792)) (lf 44535388872717) (lf 140203907735759) (lf 1117015863829921888)) (node (node (lf 57728185999369) (lf 104463537209364) (lf 57728185999369) (lf 57728185999369)) (lf 1080978823360118984) (lf 134705544077493) (lf 1080987063388209180)) (node (node (lf 16107577516) (lf 104465417191466) (lf 16107577516) (lf 16107577516)) (lf 15101296848) (lf 140204511772910) (lf 8855337974269622157364)))) (node (node (node (node (lf 1138823) (lf 8265042165009354391606) (lf 1138823) (lf 1138823)) (node (lf 31339638464533) (lf 1556656) (lf 31339638464533) (lf 31339638464533)) (lf 7315726437) (lf 3309875)) (node (node (lf 3020136461) (lf 8265096221399022469198) (lf 3020136461) (lf 3020136461)) (lf 8412634141899923931268) (lf 16846282987) (lf 918841538581725238)) (node (node (lf 12751945870) (lf 846766899294666764) (lf 12751945870) (lf 12751945870)) (lf 4058707078566841466894) (lf 132507192074417) (lf 918826688060915740)) (node (node (lf 876587) (lf 13154648132) (lf 876587) (lf 876587)) (lf 729159) (lf 17114783975) (lf 9371756729744811786280))) (node (node (node (lf 2483200005) (lf 9298113876334496874550) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 12617924658) (lf 1499191) (lf 1499191)) (lf 15906676901) (lf 3178861)) (node (node (lf 13892706439) (lf 9298276022413756923988) (lf 13892706439) (lf 13892706439)) (lf 57729259970569) (lf 139104127639757) (lf 927853686511222860)) (node (node (lf 125906229502117) (lf 936853185493598220) (lf 125906229502117) (lf 125906229502117)) (lf 53331750412361) (lf 16577880243) (lf 954862082686615580)) (node (node (lf 103915460059301) (lf 97867541135396) (lf 103915460059301) (lf 103915460059301)) (lf 614427) (lf 1024123) (lf 8264952087519248678956))) (node (node (node (lf 11208302727) (lf 8855365006862502707272) (lf 11208302727) (lf 11208302727)) (node (lf 8120639543) (lf 15973449838) (lf 8120639543) (lf 8120639543)) (lf 66528037642343) (lf 116559171977244)) (node (node (lf 29139004465157) (lf 116009483042852) (lf 29139004465157) (lf 29139004465157)) (lf 1663051) (lf 1957999) (lf 1008922871206674499)) (node (node (lf 1035920284480454790) (lf 10738630676) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114912858317001) (lf 136905641320629) (lf 1080976068271767580)) (node (node (lf 8707709974640019669132) (lf 93469628776486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16980386013) (lf 1139548161054703804) (lf 8855446056262632734764))) (node (node (node (lf 900812293645844612) (lf 9150512914241415659596) (lf 900812293645844612) (lf 900812293645844612)) (lf 565315) (lf 132506789388457) (lf 954855490918711336)) (node (node (lf 1310856) (lf 1062965523690389572) (lf 1310856) (lf 1310856)) (lf 114912724082829) (lf 1144046262788374758) (lf 1135030262339436640)) (node (node (lf 468405150323867656) (lf 12617678868) (lf 468405150323867656) (lf 468405150323867656)) (lf 696403) (lf 9150688575524852891828) (lf 1117024657037197340)) (node (node (lf 3691421747) (lf 11408965674) (lf 3691421747) (lf 3691421747)) (lf 106994141370981130044981282) (lf 1148555360443678910) (lf 8265060178308352278580)))) (node (node (node (node (lf 1204363) (lf 7822338321638029361206) (lf 1204363) (lf 1204363)) (node (lf 522448346657734692) (lf 13960085584) (lf 522448346657734692) (lf 522448346657734692)) (lf 7852630117) (lf 3227973)) (node (node (lf 112711552835723) (lf 9371900865823608832078) (lf 112711552835723) (lf 112711552835723)) (lf 5302198343) (lf 15772246187) (lf 1008906378532118582)) (node (node (lf 417827) (lf 765688906225369100) (lf 417827) (lf 417827)) (lf 131405666967695) (lf 132507057660081) (lf 1116985074618007580)) (node (node (lf 1053936882281627786) (lf 91270471270436) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 581655) (lf 545000433883349048) (lf 9371864816135868874792))) (node (node (node (lf 10000343173) (lf 9298167919530025418806) (lf 10000343173) (lf 10000343173)) (node (lf 531455546046693398) (lf 129755123646520) (lf 531455546046693398) (lf 531455546046693398)) (lf 9003074085041038983332) (lf 3342709)) (node (node (lf 5435940873) (lf 9298240000213807661152) (lf 5435940873) (lf 5435940873)) (lf 128106595147973) (lf 132507057823949) (lf 1080976073842098252)) (node (node (lf 8412526037914533249156) (lf 134149814779916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6510223439) (lf 68727597867123) (lf 1144013269854748700)) (node (node (lf 97318390243469) (lf 1062952877159186468) (lf 97318390243469) (lf 97318390243469)) (lf 1810635) (lf 17114833147) (lf 9150485875051465343020))) (node (node (node (lf 13356032135) (lf 9298113886230101524552) (lf 13356032135) (lf 13356032135)) (node (lf 8120639529) (lf 130855037943876) (lf 8120639529) (lf 8120639529)) (lf 66527500738601) (lf 123151745310748)) (node (node (lf 12147925139) (lf 14161412152) (lf 12147925139) (lf 12147925139)) (lf 15772262603) (lf 7584211023) (lf 1080980471888609364)) (node (node (lf 31338833174565) (lf 9002749779680795328532) (lf 31338833174565) (lf 31338833174565)) (lf 132505178595529) (lf 139104933028053) (lf 1080977167783411740)) (node (node (lf 7449436175) (lf 11812519974) (lf 7449436175) (lf 7449436175)) (lf 794719) (lf 1139544861982818492) (lf 9150666019036560490540))) (node (node (node (lf 9597722763) (lf 9150539935839179931724) (lf 9597722763) (lf 9597722763)) (lf 1663171) (lf 136904835670185) (lf 1008900885470511148)) (node (node (lf 1269899) (lf 91268592222216) (lf 1269899) (lf 1269899)) (lf 114912724033677) (lf 1974385) (lf 1144037461594194016)) (node (node (lf 128104984289447) (lf 130851816718356) (lf 128104984289447) (lf 128104984289447)) (lf 1990867) (lf 8523817079) (lf 1144050653250650140)) (node (node (lf 133602945179827) (lf 129753781469226) (lf 133602945179827) (lf 133602945179827)) (lf 1876163) (lf 3350935) (lf 8265096207105371308084)))) (node (node (node (node (lf 1597587) (lf 9371864823832450269238) (lf 1597587) (lf 1597587)) (node (lf 134702859460787) (lf 1071986465498316908) (lf 134702859460787) (lf 134702859460787)) (lf 7852564517) (lf 3318163)) (node (node (lf 918828891447050372) (lf 9371954909019137376334) (lf 918828891447050372) (lf 918828891447050372)) (lf 13490512007) (lf 68726792478765) (lf 918844288233209928)) (node (node (lf 1466531) (lf 103365905317900) (lf 1466531) (lf 1466531)) (lf 1071971074416656526) (lf 8892402629997261095088) (lf 927836086473162780)) (node (node (lf 24741897609229) (lf 96768029556772) (lf 24741897609229) (lf 24741897609229)) (lf 16510501062) (lf 136905775554793) (lf 9298113868637915480104))) (node (node (node (lf 11074117765) (lf 9372026953419035902006) (lf 11074117765) (lf 11074117765)) (node (lf 104465887019174) (lf 15838576696) (lf 104465887019174) (lf 104465887019174)) (lf 16577798375) (lf 98966985670684)) (node (node (lf 3422724115) (lf 9372081019704308629600) (lf 3422724115) (lf 3422724115)) (lf 128107132035269) (lf 139104127590605) (lf 1144026468625399884)) (node (node (lf 2751782919) (lf 792727002435371022) (lf 2751782919) (lf 2751782919)) (lf 5436448841) (lf 68727597867093) (lf 1080963973643681820)) (node (node (lf 130304007577741) (lf 107763145932836) (lf 130304007577741) (lf 130304007577741)) (lf 2056403) (lf 17114816747) (lf 9150503889449974857772))) (node (node (node (lf 4899020807) (lf 9298167929425630068808) (lf 4899020807) (lf 4899020807)) (node (lf 8187625498) (lf 129756331606096) (lf 8187625498) (lf 8187625498)) (lf 108807751488355205487820872) (lf 136350381572124)) (node (node (lf 14295670933) (lf 116010422566962) (lf 14295670933) (lf 14295670933)) (lf 8634004080183119200394) (lf 140203907735787) (lf 1144030866671910996)) (node (node (lf 57728185999399) (lf 801722101290909716) (lf 57728185999399) (lf 57728185999399)) (lf 132506252353741) (lf 136905641074869) (lf 1080980466318344220)) (node (node (lf 132503030833321) (lf 107763280150566) (lf 132503030833321) (lf 132503030833321)) (lf 53332622901328) (lf 69826908110942) (lf 8264961099116549947444))) (node (node (node (lf 10403045515) (lf 9150593979034708475980) (lf 10403045515) (lf 10403045515)) (lf 97926681079912863791333380) (lf 9150634525732254580904) (lf 954862087988478004)) (node (node (lf 1946320908) (lf 12617580552) (lf 1946320908) (lf 1946320908)) (lf 8707854109071898132676) (lf 62129722695761) (lf 1135039060579942512)) (node (node (lf 128104447385737) (lf 11409817642) (lf 128104447385737) (lf 128104447385737)) (lf 522465940991524932) (lf 8523800679) (lf 7822194198753371848744)) (node (node (lf 1089970077883973778) (lf 12617908280) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1892547) (lf 3326221) (lf 9150593965840568942644))))))
set_option maxRecDepth 524288 in
private def p16847 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe8c5a4452182da07842908b5f04c627fa290c26d168d11b65b18b650f7506ce255840c82db05b43db8b4508da19dc33c80f101fa02240f0809103661ef2236c16d0f6e2c6433e867b01e203f404481e101221efc0d9c3d509720d742908525060a0c0c26f84e308da0ef458e81b28f6f1edc586c3cf16191ede3db87dd8fa21f745b2c5b107c60e442ed47b796322ca43ea416d96ca05b45a287b482db2d143db8b650cd61f4422e82570b6e2b1c3d9813d00c205b25b3c5530ac61dfa3dbcb6516ce1edc59487ba96cf19ac5a287d10faa11741d582570aee166a5b2cb6316321eda5b1c3a707c52d862d88b5a96bf16245aec5590b452d6e1ed8ae696b3161457985a296af16242d34b558b622c5a5a9c5590b51094612885790b352d461ae851a958f09ac5634b4f8b62176a1c0c36f07012d3604880fc9697116c50e4b498a6a155c57a87c68be7034c57a40fb841a03ea001c0030c3e17ca1c5c5650715133608e84cc960b0a6c582405580aa02c25a3c1e114012a8608e8aa0968b0f3c5a1c11107d52d0626a8504967f161457985a115fe18da59ec3b101f52cee06480d30f0e1f1a59cc35d06051e1e1b98786966f0e4c1c8823887070dbc1d280d30a860e0a56fc37315bd2b361b98acc961311741d58061052e0ccc15949d587aa12e42e649cd8b0e11942d0493b939a24ec0eb89d494fb0f542e64387850e0e1a3c3c5570f0d1f0e1f28a7116120c941a6833706861f243db87d70f861efc1e98283097229f259ac1d912850e2e1b983d307152cce1b9838a8bb70f6c2ed43e387ae0f8a598c2d507912cbe2a8840c965b0f5c2d685da8a8316bc2a085c2965711642824b2987b615dc2d885da964f03243bd4b258ef62c8e06480ea96430eec0854b1f8a7e2b9258ec58b0b1e1032586c36107cd1e062b283d30ba119ae3c0866b16192c6e05087838122242a11bc579049608da3c0c66b0f021c2656c87088cd719ac3c18b1987ae0ea41f14b1783de29e21c5c0df07152c561d584590b350f7e1d3834707bd0d7e1e6835f07cd2c4e235840d095616ec2e64b09874e0d241f04abd879a0faa3c3c3d307151df61b98abc8cd72c243c3866b0b461624585877c9623128c5344b0f8b0e160c2064b0d82221e02585c5b115d92c263358b078b0a168a582c4e706352c0e18b84f0960316fc2de840c95ff0ddc2de853295f70dcc1e8838a95ef0dcc1c54adf85060e1a3c2c373070d07e606181f88ef703c407d470984ce262a336c3cf0ba118de2358ade884710f421186368cd71c243c3866b0b6e1e1429a8af68cd71c243c3858515c619ac2f3866d07ea153c29681330ef628bc4dd8203146919b638487870b0a2b8c335866d15f61dfc21285a695fb07bc5174afb83c6283257cc54f0aba103257bc5ab0b852bce2c2854b0aaa16dc5794af586de0e0a579c5e70eff137c271840c8e131c2429a8af30ef62bdc3bf80d315c21e040888ad915e92bde29a855715eb2b4c3c24af38ab21e1429a8ad295e311cc2d34aef87aa12e42e94aed87b616042ed4aeb81a62b82574c3cb07d52b9e26a85dc859b0a6c1664ae58b5e170a570c36f15c12b8e133855904c52b861d0838295bf1614232840d0b7e137c2f34add8a9615542064adb8b12168a56cc3cf07d52b5e2c8824095ab16142f44ad38b5a170a568c55f0b452b3e07b810a824f00cc0934acd87a20a0c1c44acb80f61332225c44b08920e7a564c49309dd2b1e2c885e8880f100c20380c503fd2b1620383fb009e053a545c42508f506ce2138a8b08fd0666246807b03660662561c0830791029621585d08143028400380a4958312340ca4223823e088a55fc44302ee2ab2111c0c304462a5255ec3cb07152aee2c48ab988ee169255bc081032d186630f8618895312242544ab5887e1032559c1ab03312ac614f8020950b01d404a4639808a0e1407046378a0e11f2314c045150917de2fb86368be318e431445d7880613ba20ec5f100050a06137841d06fa0a022e7c5cf0772175a149c27305252abe02b839e955b014c0a74aab8296053400783fb033518d62fb86348c1b18ec3064aa98232011c21a8136954f18bc253462587de17dc3124aa584ea015418c8445054d2a8e296856a861305c408c8aa3026a0fc41f9830895470014003814f07f6065a550c48d032d18061398047086a0a3a2fac0d50bea1802184c14f001e065a181c309076e0c0a54fc4a9012a18cc2fec61f0bf92a762fd86178c72185a54dc119008e10d409a4a998c62181e31c8606805f106c017812a952f125c0428198952b14b40ff44cd8926065a265c4cb07e61332549c42d0b99088629682210add1eb63d687ab0a7e1e6a241c0850791120624183f109012a461b9839e951f0d4416a831c951b01ec0d5809a95170adc1cf4a89892613c2543ca77021e03dc0104a8584e60e142188292891f124424783c89507037c0764a8185360b541a7831c86430a6c1904a7f86b60f341f347f586e60a0c1e8838901be1ebc3fa8801098a0d3c53ec2d505fd29ee29881fe89eb124c0cd44f389ea0fec2794a7981e2097253bc0f5021d13062128478895f12bc25f840c896312c4260840c94eb092411bc1ef046d29ce1ce806d059508660f7821894e30f5c1d083e294df01e403e83c883fb030c0fe4a6d8226049a535c03d0139) (q (ReplayFast.packedGroup 6 0xe3203fc0c100fe0082505c3a707c1247e48f89a1034a282a4f8c4710b4926de2c485a501da266e01d842705860a3a495c65d08b2191a48cc00b0032026a487c92b133624640d0890e9337068c4cd492b925626dc0cf89f0981303840764c078dd611643524c05885e04d2601cc03180a1a9c1a0869e980b0d1c19d86b698071b8c35283310d852f6e1d083e0933706944cd4a9393fa28141038205040628944ae8bdb134d28a61e9856115261e124d6c20312f526a62498194826305ec09849638ffe07bc41a495f802e03824a8c95f12c626b4109895092c70844107896292bf28a44af82151351300601e80e0896b0f4c25a85610b9902be0648acc815b02bc056802097ff01045fec07701392fee02180470711174e1ff840509e112ae2e984ab0ba112c625885d29583043c54383c505460c72255c5b709562b025ebc03f17ad2fe603b80b097ef118c30e860a97eb020427a4b2d880615ba2c0c58116592eee5dd827e818f03d40634bf387aa13142e94bf1898a0c1a5f7c31706d12fb60e481d100f6066a5f5c4bb0ba52fa626b889697cf126c2e24be5894616bc2e24be384f614fc52c4be184f6263a5efc6070bf52f760d08a0a97b7010c5ecc43302712d0622c8b408527011414942b985720e7a21fc441087e0e7a5ebc42f038a04e20cbc007032d2f561a683d697a7184431a84a697a303c407e4bcf87aa12e417f4bcd8a7e16625e5c473058d2c862c285e9164217b23ddc5ad0f752f261a9831e978f02ac1874bc5887a10942064bc3807e04e25e0c2d30c3209fa5dfc4770b4d2ef6251871c9777186c3054bb989d613a4206442d885a0a3a5dbc02101ee02b40844bb5854e0e7a5d9c2d9060d2ec625c84b5051d2ebe1e9855713992eb603b809a9757092c2cc4ba980da03ba5d3c29b06352e9625785a10b992e8e03280ec895712d42554ba185a20eca5cfc3c506092e7623a8b52973710c41484aa788ea169a22ec45d04a10fbe1f78aa6973316142d34b978b6e2e562c285e6972716045b64b9188e210325c7c43505252e3603680ec971709e429a8784971309ac0854b8788ea16a25c2c3c3060d2e0e2c8826b0bdd2e062d083c896ff0e642cc4b7d807600d41814b7b807a026a5bcc2d708192dde2c681f70a652dd629a8af696e710345b8c2db09c20c6a266c0810999181620e860496df00ec14645778aee2db62d685da96d72cf42e14b69889a16922b9c431051d15b62b983f50ad92d6622381528bd716dc2f54b4980060b4a5a3c14704892cee03d80a29627011c21a8138960b16dc2f34ac193fe179a559c39d0b4d2aae26a85de8c7b0a6c163463b806e00ec1c4405180a20e7a316c2890f09188e2328b128433092410c462186ae2c12093c421024d187e08d8ac08c2b047455543e5823a2b020fac11d156500be089802e822f045c0fa427f84de09fa092c113024904ae089812a86170f64185437f86de0dfa1ebc3d707c917761ed85dc86230f64188430f87b20c3a186c3d9061904a608981288247044c09146138c7a18520a2c61302891876309862c8c37184c30d45f98c3e17e21f7c63b07dd107631d841c87df18841f742d38c460fba0a2c61d05a5045621d811502890f7e1eb83de87c30f5c1f04b23832a100c0c9801703fd2b7e1e88ade8bbf0f6c2ef438787a60e1a0fcc11f03f10a060188280956f047455b4aad82362ab2565c11d159508862198220952b047c54a4a7b823e29ea27ac11d09e904e608c8138826f046409b429184e60a42299c3770a65031e1bc80c6826704640994135823204d2098c1190261054608d815082a7046c0a94193823a064a0a7c11b029d053608d814c8297046c0a5438986e60e221c6c37307190b7e13b82de851b09cc146428f84e60a3a153c275054d066e08e819a832b04740ca4197823a065a0ffc11f03fd07ee08f81fa83fb047c0fe4ad58b6e2b5257fc58b15fd066608e8198957f046c55f4a97823a2a5a184c1a7061127362d185a9139a160c5894b218b7e16f4271863715f216a214ec29d073d2bae251899095cf0b541824ae384d62c821c3c3730ac20e1a4ffc5610aa21dfa3eec5b7158d12ae2558b1c8f870a6c1cf47bf857a0e7a167c2cf01120c123ddc5470b851ede088867c8f630f341ad83e88cfb0d841f6467b885211f2339c13d13b9153e2c285a30b4e153c31b45218a6a168a0f5c11101d5078e06f80ea82db05b429081eb0b0a078c33d8a0c83d719ac33981eb04ae2d143e841eb82da1484339867d168a19ac3e8845b03d61ec41358a008f631f4433587b304a227fc1d2826307161f1a33ec16d0ce62d143e7467387ae2c643e145218a4219cc0b68521168a16c41ed8ae70f9d19d63bd8111164519ce5a287d48b4316ec2dc840c8a430f7458c87dd16ca1dec53880c90a4111b609e89d082db05b4236867d08e62c342c285a10aae156457185350f6e16dc2c285e70f6209d45ac867515d619ca33ec16d0cfa11b23dbc6770cf22d6233ec5b70b0a179c33d867d0f630e7c1da85d30a16236233ec5b70b0a179c27384e304ea0a9c0098b588cf72b8c2d141b3896a06ca236c46d161a05b42398b5316ae19ec3ea87af16aa1eca33dc47316a62d943d8877b0192034c290c7870f9911b60b6866b08da14841268b450f6a1ecc2c48b5f0b461ebc2ab8b3b0f8e) (ReplayFast.packedGroup 6 0x48e302812287d304444d58cce80ab04442c8826b17122b8c6678acf07820fa41cf831500a918de02b814e8b7b18dc2de8b94935701fc085496d8312072a4b0c2651469026604b8099004109be1378bc0810f0b7424c83c7010d17de21382908a9317dc2a4412b953204aa03cc07902112556007800700dd08364b08955137208344d54961945a2584105896c945b08541048a2c99e713ec61740d5817e0352293c527022d04a620a812899e333441e3810e8b3b16740108067059125964b2820f041228aa4b2c96b04062592677c8ff055e291a676c2db064533ae0088017016133a6175852899cf0e941d487f680ff03bc075804d006e01fa672c039026f10a409b4ce386f20dcc0704ce18a5a07ea634c09117a12cbe1e984b5165e1732113c22718d1337e19b83d699bb001c0584523866e148a66dc3a907c11df63bd8ae501921df266cc13d03b932e62c38583081a2b7465c495392a608344d9466d88962ed224ac5b70cd9065624a819494cb09845324ba186860f5a1ecc3d91741335e1e985b70b9925e64bc8a43041e272a66ac37306ee15c2669c26d199d33462c885ee999f04440864ccd855e09fa62fc585154d2bce035802095271624627462d95e6324a2adc55b0c59125e1d48c5e810b125c042484f84022a4a15ac3a30569148e1a68349109d0bd629182f50a39332e16b84989993155c56f4cc78a5a15c2564c447159133160bb81e8998709dc1398306998316b42e24cbf8b5a177265ec295064532ee57c89f085a714ec2a282d2997311ac2d44cb79936154c2068563193532d61e080509717095c5c54cb3869a0f82658c30706060b541b54caf933a271c0d18910967312e459c4cad86ee15ba655c05100dd32a603380ec979313142ea45438a862eaa412c34d066e2092433c2d506a60c12313c2d517910a2e1458388815f02bc43346138c26189a1a7c2d5069e2e9a653c2d50c413296150839e994716dc25a89ff15fe1dfa128c45b04a132862db8aee96cf16dc6498b670bcd08b6130822c993f106c092425b808a096a64ec3890ae62bda64dcb77095e175264cc1d312fd325e08f811b048d325625d82628efb14d43be4059828e0162649c5b713a92f361d28bcc99230e94647c53f18e911761d5845c991b009409440e780d6036c0734c8b83da097263bcc570f8d17d605f85f50c1d04fe04780fc800704fc001431b98ee139c1ac83b707720c6c1ce85e699130d441f44c8795022272642c3a90b312dfe1c98b7e856311641d582b1072a2c52641c26513150f9e13d83e695630b445584c81924623e40598942853b164c14e4c7f914e0e2c4014c7d84ae093c3c8463b8c7603b263dc1ef03f628aa1f3c3ab06fd0b2e2ce82ca86ab0d541f341d1825a07425c5c45b0b2d07460ef81d095630cb4185459d84ea2ac2158c59d17160ac263cc44d030931de1ac83e698eb15e4127859898e7158457b4beb8b6e2faa638c03f18b931be1fb83ff08f531b61fb83ff08f131ae21f8478986f05ec61b4b8f848a08fc2c681fe808f011c5c745098a12179a634c043026d0a8e1518020845b04b41164c67818607fa632c44b02990216042819a986f10cc0db8c3698c7060c62c8186967706ac59d4c618b2217b262fc3a50756214209cc42f02713176219813695230a6c5484bab8af22eaa19dc33b07c1316e18f832305360db262cc04f02a52cb61f98b2c98af062c12f4c5589ae1412629c27506ea0e7a628ca3b147e0bac4944c4f823e046c1214c4d87360ddc0ff824280b30a7c02c4c1b809a00d40374a3d8c9e194401046458c8a190c01045978b2e0e442ce46df8a7e2b4a294c1a51835123624686de86e3210451e432b866a0caa138c3710a510516138814484b710c412d4131807204c2093c0810325044e08981268c3f06b430f43e5835a0f92625c37504ea16141cf4a658ab2173a4b4c53f14c915ae139840907ee0e243c280df0ad5255e4a889690406255a624c17b0269301e60386e2988f003400d809a979f0dd413a86af8b220e7a350c353179d0ca6357832906761a82357c6af065e1a7a5e7c27304ee2f3a622c27304ee0f5425c8306988712ec13085ce979709cc13a8bca987305f461c4c4186ea09d461fc589073d1b7e0d684c88c7b156458341f58d7e1ab413d86de80f701ec0fa43b186ae18f212dc3850521096612d83b104b12e462348b90987b054c0c24c05807e301261dc07b032530e62148c37807e04d261ac443029930ce0bc8443009e0542618c4470299052e029814a985f121c2534c2d806e01ba615c04f029d30a6027814a984f013c612c443029d308e0ba8aad809e111c0a749b78872118a259c4b308190e662af89b6846b111c55641238056048a119c235073208ca610c02514d9307e02b80530639307624681ad156d306e20d8c1718332a642534bf7887210545fb8c169607122c22385091605305e0158a6c8c031804147803b030d30561608600982713742ee4c118d661ac40104bfd806a2ff251eca3d108e0cbc436484186822102195c32b06622112420c335068e210251ec3290676213a4a7c94f12f6083c4c4497392e6270c1078a3c981f0f4c2ab878489cb1394150831a896f0f4416a8353096e0a2417f4b8187aa2e02606c2b30a0a0a54267832298170b0c213803b052126de06f8afb136e))) (q (q (ReplayFast.packedGroup 6 0x170c14b830b07aa09cc006827700360dac276432983ea1a4437586fd0db60cd45ed430b8b8607d414b869106160ca41ec840907ee170c0fa8297061615a4636832f180e1bcc4b486d0865f1a4414b85c306160ca419a849707c10ca635386e30dae0cbc5ed430b8d220ca4353830b0dc50ca60fa869106520f6637586a9066a282a194c1f50652242407881f518da1a441b18c0311e6297422c86ab0d3e16bc1ec432983ea31b42b583d10cb224ac194836314b915ae0fa856a8b8707d414b86910b861ab45a283cb0d1a1c0c5f286b90d8b0f345a1468d84ea0dd43578b450d8a1aac3468c910d451b1622c833186623152356c37504ea1a9c37e83ab168a1abc1e586ff0d36323c36b45c383ea0a5c2e1870116521bf22e1c1f50d22170c36287048b870a5c0fa8c6d0d222d1459486ad0662116452e8a4b04ce0d9c1e68a1d037a06ec66143af938e24d40cf89f6852f07d414b83af0b860d7c5a2864d07961994330827308120fdc328856917c5170e078835f0b862d3435c45c398d20d7c2e18b450d75170e006801f003600542d7877d0b8614fc6084671968a0f2a1d7c2970c8e03c41af8b4d0d3d0a5e0fa82970d4a2c6435442978d220a5c185c32f14150a5e0fa86eb0d220a5c19980ab06160c3c5948b09075e0eb437d8671099e101400d83ff002a066c0588c570cf21afc0ef8153127e075449d490987a215aa363c09d012224ca35fc26b19e113b618082ff098a026a269c3a1067508261048951040e082c4a941f58d92134c6258c4103ea1b8c37d86990cb203c45a686b516aa1a1c2768b930de513b63028c47188907d66208c4b001a007c00d801502222b640fa86690cca2e4c32241f59896044456c84ed188207d40788b4d157a2bb434741f584e6003400d870106be1b1c57486bf013a07d4048890889db16c42d7870689a713dc3648691080a0ffc6258c4109da134c37d8b0b0d31134e0888c4b09a62c9433444d38222310462584d304da2632364ccdf0d211b1e1b08bca8d8b16c426985dc8d8709cc3798c0f0da11b06139800d003e006c00a8a3d181e1992348c6910d92255c361811115b21b1c629857516d91a464ab86c306ea09d4357869102222b646258c530d8e1b141e58575049e2f34360495792ae1a4458c86c518961b244d98a710d8126ce1398c0f17261b1a4abcb1918821b121e5c3cb0ad508264a88957040a08244d94a7b82fe3392539c55f071926f61df839e910f0f4c3c24871842230fa424c1a7050d20fe070800519b920f61f1839116d908c65178231146920ee1ea8b308fb72cf457647d9968a1af23e9c157140516e62a985b88f970d2c5a047c189e6288a3dcc589154d1ca62d885dc8d7b1af43948a710fa51af639487d30f961af45d087c08d7b20ec3dc82830e521f4c41d87b916320f5c5ea87db066e1af43ec483b8e522d8c3e9438d81be0e32394c1110e511af623986bc8e7f037c39f47298e520fac1e68b1b0f8120ce1ac83ec905709ac630482597f62f62336caaf0cd9206e09e824d13a10d961cd848f0792146c16d82d708260d923f0c179184d11962c384650b4d104e539806d0c5203b2013c02708251ed65c687b48b7b16142de85a68f8b30c463283bf17290a36022828c8d7b0ec43e244ab829a30c42c78b04885b0f4c2db84aa85a30a5c16842878072312210dc03b0859078e10d8a7a81cf1f840f18b451119035e0738ba901de03ac1b3806501ae2eda0f1c1e30a821fca0f1c28703c62c7c43d4287850e044444142879632222c35f86bd17aa221c5b18a7107ae337c424887b064a21c4239829b07622a445b88287161d1f8658c8882861f0a5c199830e8f2713741874169827a05a22dcc5b916ed1cfe2af8afa8d3b0f341a883008d371e4c34e869b0fc21cfc41f883d148a09a45698a0f036a26f41088a388f271a7467e88330d36320c082879307ad20460888ae88d3b1a744088ad910652046538882b16322d8c5d0883b1022332440d469d822220cc34e8b1910751a7608888330d3a2e8440d469d822220cc538882b0aae2b7c5b188108d371cfc41288330d361a7413683e8904b209419283d68f271e4c1a48810904b209467f8ae3106634041a483431022206c1a784cf0e7e20fc2ee85df0b5a15d45ae883c9a032b8c1eb8832904b2b8c419882507ad33fe39f883f165220ea3c9c343104a2a0440d473f8e7e33f44198b1916c620ec4088585177d1cfe67e88330f262c6441d8b070a6a1cfc12987e10c7a2b9441e473f8e7e33f44198b19107616142d3877b16c6032440880ed057a0e7c0f488d699fb1cfc08883eb079a31a440d4bf187aa2fc2666c31709e5089e21982268827104c66642d185a20c2a67dc3d105060bfa67cca4f13e633de0ea89dc998f16245ab85a3084a331a67ac0d701d5333e1b48adf06d532360098019016132261bb81fe953b2a7404a49998346266261fc41f19192f7607780eb006e16241f58aa70cfa0ed465549e5987e11ea4d0c9a117ba2792612ca351376055c4ee42b581ee042213dc33f04f60ad25d3c4e1174d2f062c2811107d60ed41dc83bb073e2e54552810895c704441f64acf836a04c254cc41b034a305a532c3cd191104360bb8c2480ff01fc0864a2d81e2315a4dcc5af18ad26ae2d78a788c0b12ec532422b95ca03240f685350455) (ReplayFast.packedGroup 6 0x20c441e882e8f2b2d8c1eb8325066e1e545c987ec8f3f1acc3d0883d0f3d1ace09e824d0d65205e2ac89cc8fdb216416688968f2b215c16688948d672cdc1f14005829e30ac0028c088d63215c1a788948c47188c2d443c7878e2b1a07dc0fb10e61ac45b2887a8d6303ec43986b1163221da358c0fb10e61ac43f688168d631acc358826b0f2a21d4421cb210bd11e5607d8bd510e503ee5a280fb02222b8c35986b1131626040f480d704c903ee088867d10862d1407d8ae3102e0d64434898b10f221ec5e0826710ee2c244c081df0f2921e65a28b9310f11fb64a387ed07270f8c1c9839114e9251e1ee8947161621ea4a3c873163221dc35986b117aa153c43a493f8b5e2c5a49dc1e1141903ee5a2887900aa24ec43d40bf81e226ac572877b17a203ec05f493b8b5a20f42ee887309aa137443a8869126b044441940e9822203a20b2c8ff13760594525493393de074c4a34197832e0c02051c0a318011c1e3838a2b135e0844518423b84760812498c1970cd51c1e38389b50416290a0cbc9a7032e30cc502815713ad24ae33588f9934e065e47c8161140904d60cb813489cb0f0c27285a08147005c00480a29243002c00e80e0922b119456e8cb90b4523f6008800501c1221e0418108904b0f4c5898825110d23be47789a68f6f1edc47e81a5133123f648681a1122923ce67183c8840b2594102895891e314d456d48ef93d6067c49148cd800e257a103c2071199211e34c8846842b25e410a82110426256210ac96b042a26d2476c433178521c654b88639586064a423c0c5079117de02085f689032b7c24045d787fa175a422c3d5179120fe1d48baa8bd316142f085e8905b0f0c2f183228f2713141ea8cb087df02ac3c9410b882e0fba03fc07f0215180e25386350c0520861e88bb2901b07ec670852f0b451f4e675883e8f6f26944f4819f12411e0e33682428efb20d4538882c8b37093c2cd47078406081c4e546c78d8e1e2a382c3d318e51c0e1cd848f161d1c0627c8c2e8dff1064016827e8dfb020405846f3882a059453646db87a22b9a23ec42902fa11f22b3c56715ed1b5e12f808912d907be0f7813d04651ae65498694840b26d410289ae8d6b319c1214427884e10943c246ad801201ba2fac111131517862db82650d6a1ab42f0898b077e291435c81050dad02fe05f80290bea149a36bc3cb149e2524364c1d913b90f2e22583ca8d8f07bc3c846bb8222042a09bc043026d1ab62db86ac8d73178c522405380a6112c0a746b7874e218a35ac5b704d61ab61328a448d330de464446918d221a64478412b883604ac253402f8836306401746ab8b5e03c412f46a9801e13d21bbc37706ea2f12348c2e70d2115262a486028d4f10540ad843b08c5122e285848b09e11a960ba8c26807b00f467146a3830207a2350c37706f208740ff469f87460dfa34cc2eb11d913be1f883f309dd1a4617488ee8d1f0d241a68846859b01b4166468d868a0d3442246878d0e24c452982e914a91a1e3438a5f05ce24d2343c2e505d624ca338c0e7111518b6658836c8bbf163455a45d385560cba2e1c1bd03cd16662888bee8b0f101c5b3432f80660cba2b5c4070c5915961bc8c4c8ab70584438454385b62e9a276c1b7187107160e28c04892f0f442ad44078d42023a1f0c20118f50f7e1ea8cb687b30f5464d4069874a150a02cc06900b10f2e557815286b7161c22185a68677161c23485a6866b00d45d6432f88422eec0894329883629b2062c21f018a2a52185c407091d0a2e1e8828a86030c2c180899f02be268a185c99513a2058c4e9430182b61f4a163c8fd02b226d214bc41b184107d64998a5f034a270a0e3c0f101fa02445b183e317aa337c40b880d07221a6c4108b4f194e20c207cc08d01a203e204dc4dd0bbd023e185829703ea026c58c800d003e006c00a808f0cb22c341e58665163e28f2047c27301e21edc5a680fd0d6a0224047835d060612f433c409b86160a5c0fa86910d92071c16380f1074a09cc13b809b16521bec5e786990af2093c2cc80fd0a7e0224048808f0de61ad45f8867881370b1c04d80f102221ec45a686b681370b1c078833901362d141808b4d074a1aec647868e86032ca41948be5179e0cba163c6590cba0ce420283f7013619341638b450cca131c29f8b10858f0dec20483f7168a15a20e3c6c903ea071c32886710cb1071e364829703ea1a4407883350dae1b4419c809b169a1aca04dc273001a09dc13a801b079a0d6c18082c705920bfc04d8c6f0302071c50443358d920a5c0fa8691001a006c19a83cb0dc61bcc19c8ae50a6a2b7c66786c70d690cd6364830b04e60f4c1c487850aca14d40648b29066a2d1437d433586ea09d45a286af0d0e086434c432f8df629fc073432986ea09d43578706861707d434883290dd60c2c36d833717b50ca60fa829702221984006801b0f621ae404e878286171984185890918d21ae2185c2730cc20f4c5938388852f07d414b85c3065e0c2c37583df0d510c2e34881f5052e170c197830b066a336a185c30b06520f4c13987850a6a0e2c0fa82970b86301c34382550b2d0cbe37e8b190dc50ca62e18297065e0ca424b83d90d4e1b8c19d86b687b3170c14b832f06521a4426b81f518060d8c63683d908b2174c52d43d998061a945ed86a2865f)) (q (ReplayFast.packedGroup 6 0xbbc17c83c8803300642f08b9509be139c2c2837b023a2bc42d385a3011e2a4c48a83770f0504762c28af10bc22e5427184df09ce317c08e80130016248403780ec823b169c287850708d62bc42d1808f122a0ddc08e8265073e04cc35482a6839300445da4133839231c40e6411d84d204cc17f89311596247a00cc11d00310bfe0e489a1126104765498c410a9d00661bd84650b0a2bc42d38c5f1896153c00980190016046408e82ff054e139c5ca85ed00de0f0c07781050c4e0c7c04e85130a321edc0e5893085ff312c2a7811d0232002c00c80130b0a2bc42d38c5f073e26f41da83bd172a141c287850d05fe027403787b7039624aa14cc58504d6325c415884309ce023a001c00300bf16145e08ae316860ed41cf82b91565000e53880028097017c12240038006012c138c0a70ff9012e2c2804b0d3609c43d1824d027a07a446b83cb13a109c631e88b701e208ac4dc812d0f9d000e00185e10b0a09c41358cd115ae091456a8299198a308c2d2822301d90a661328a0684e305ac2c282710462161456a8b971896168c2d3854b0b960a640f4818105432c9c07642999302281446e8103049207742478683172109c62c28265046323ac1e589dd101a08c20eec24d04921e2a0b5c7df014f034c3bd40038006012e2c2826b048a012c02fc05f17061afc1df805280bf09ac2238235029e043c02b83c10d5d012e2c2826b048a2a4c625814900962e0c2df8cbb1601012e5498c4b105e09ac56b81f70b0a0914025855d043e088c5dc80ed171a19b40ba88d8809716141228ad70b4a176c55d8cc5043a2a9446c86ae800718f4100858500961a4c34b883701e216bc572813f01fa14d429d87b3011a022c2d2825d04561dec2268121025a0324066879101da045c02d860f000605aa025c63d0b0a012c0f4877b019203b461481dd09d5012e274863d189616145e8808d011602443bd80c9019a03b45c6805b00be1bbc37686f11102217c1d1834b009602f405380ab113a0b546068323089a115422882a10b4a2be429a8485169215f42d981f304e1017e572822b0a6a05fc2d2404b81c60504054805f0532012a274c63d0a421dec07880c9027e1af427481e9186213ae40d87a689d318f437784cf189616145c6812d10be04ec1a5889d0a0a13a427586dc8a4316140eec52115c904ee055833903ba02f4282813b00b631e236ecaf916d11b661dd81088daf093409e88e518ca27622a3c0d30a8e2daa35dc1e914191ac62628a7c8cdf128c2e2434196860eec35d422b935608ac3bd430d861a0d0408888a915b222ac07885af1372150407e8ae50122023429e877b0c0617121a0c30d0cde2282186c30d0682044463480fb14ca1ec4449885509ae15ae055830e86830c34451856b06820f5a186c30d0cff31a407d430d8d8a2c6418688290af2093c58a88510cfe1e645938b8c8cff04f459b8250861b2c641178b29114e09ac05f88a50b6e2e0c26780f1169a03ec59488a70b22091409d81dd014e02ac44780fd150202d45958850859f2d3407d40bb89ae0ce40558503061a02ec24d82ce838f071c414467397ce2b9a328c32d067e212a327c64f09ba1354448464f97d222b22fbcc3b125914965aa87f685ff149417f85f7060915ae07d82cd0ad50ea61d48cb28ad715ac2decbd50ebd15ae2b5864f0b7a188a327c7650c9e2ca43b0464f8eca15ac002883d0ec515ae1c886230e76193c328856b18be153c38887c50ce5188e58c876087231cec5858764859b03ec16683910cfe188c1358ad703da2f5407888ab0b5e097233fc62304d62b545ea866f963222a2311cbd5115a16c42ee8b6307ae133c429834f0f41176e2d280ed0fc209121e3c3c717110e46166822f01f60e443ee85bd017e2c64457439181f60b34117839110c6176c41e85dd16c61ac22edc0bf11650e4607d82cd000a2c641f188b107222d3a002c623080e0f545498589122a119455385a30b760b5c577884704860014008814e859b176c0e38b1917aa22a4166879a8bb703c407d85db0cde099c58c867f0f92317c49d467f838e03c44318aed027e1f32337c0fb0bb6071c25e867f16320e4c33788af0b5e1b5a20bc4170c051b5e1c98b190ff203c43ce81df025a1b5c07e466f9896317c36c854f0d6619ba36cc6b30f11180e12f825d0912180c06a467384ca19ca33fc0fb0bb6071c4318b190cfe2bb4458467f8bb6071c3cf84750f29176e0e38b190ff6176c650826310621b642c345db87262c6433f8875080e0f542ac8b5d13aa15d44e685ab0bb61b7233fc40704c61fe433f8aef0b7624523fdc1c71632101c1c987fb192621cc67087f90cfe2cfa3fdc1c707262c643fd860510eb2c2c45847fb96161fea3e4c7c9137222ba2dec591152631045ab856b0b7a2c1c578854f08d6139c66a8783998e1e0a439c261194121a6078813e8453322c11448638b6216bc4594527882e16bc07889b91356097c293818f17a5188e2c483d5080e16e42ac8c4f0c45215e0c68b488b0f32841308c930aa6158c2db840709720f542c3877f07362c7416b8863199520c62ac8c92905f09ac2c88b47150e1fb603580db01d91e861a6833711211ac626784dd0d6100162328aa700091e7658c86b30f390b365ea8b6307ae337c4298325112211dc166479b8d662f543cd47958f2a) (ReplayFast.packedGroup 6 0x71c2db87f701e209245a680fb0442152c1f040af81aa051c09581dd045609945d080d304f616241148231015e22340b58796815f2b6c29a8ae507c60e9c057877a84f7207c3bd83e301920e9c566881481a709ec56d853501a6099451a8b570ef6032410780ed14f626ea118c253146908ae1cc873f1742207a0eec0d5028e04ac00181dd09ee08ac1c982299742202c3f982290ef508ae100873f174222342d780f1027e2f44572808d0ef6105c2e241dd83660e4c5ea88088367157c06f8a730e7e03b44cd85a8825703540a3812b107208ac45f412b845e03c4095873f169a220a0a3c58503662b442f08231028e0a6462f8b950bd21f1427382651906277408289490156074c3558826828f161456885e1189609ec1358ad719a207b40e6804b028e07745ea8ba11356221213dcbd50d3508c62c28ad10bc208c45ca85e904ca320c082894917a2283405a82718a222922118cad107262f544038ae507c61acc29a83a70f1a2ae43f341b38b0a06cc56885e104620a645ca84cf09ce03c407e877b1046024406480ab10322b34187880e8463161456885e106e60e7c62580f1046209ac56b8cd103da073402b81dd13562d3444041dd86e60e7c2228c9715a20772118c83718d21dec40c8229819207be08b8ae483bb125c1e8830b09e2103418c854d150e03742ed41b38b0a2b44132822f0461035600180d500c301845d088a681ab000c06a814597420b3206ac003114a03540e3826b15ae07b44d540d580061b3436880d50a9e317c3fb879903ba07ba06ac003114a16bc4508b1715ca2f4404689ab0ef617140f980d509421522097c1d313b904ae45f8839127e200a090c557160d045e29a8afa81a72b9440540bb859a2292030c2cd114d01461ad869a800719d453880510006029c3ff40038006080408b8a7100a2000c58588348007000c0288a7111790146090812f168a0dec2328145017600142c48adb16ae2bc455385350a9611340308ae1019203b461585650486014435681fe80c3029c3c587e50fde018413d40bb80060484097814508ca2d1427b880d04da02ec0a68a71045228cc5008987144e276413181bb037a06d40d486c7033a249451b89b113da02340488159091223ec09580e501a6259a05dc003024204bc05d8aa70aea2d3a05dc145168a0dec0d9800515b614d41ef83a10be602ec3f941b3828a11945a283df03660534053826d0f1e0ad43f141b387422e1c29a85f3170e155429a8465168a200c34586890742168457a81b3019203dc07a80ed17462bca114c1dd0f22094c3ef41b3970e2a9c2c1847508ca1a2c344891503660d941ea84130fe6134c3f541458c0a2e74434816c825f04841bd812f028a04445a183bb02122b8c1ac87d301d505160888b430776042433e81eb01de01346168b87044a262a097c003025e29c40a280a7100105161ef82e3045104be5388271040204840978305022f08bc2d880f107b60dbc5a7825d0e5203f42bd84d909ba024404583b3028a1dec30880cd022d0c165858836825f13dc09742e391e22b4a097c201172604ba138c00304e208ac53888be82d711d40b585a484e329c413842b5849a04f44ec4271800620e413682710dae1ea2138c8bf05de0c12114cb930f761f7a0b7c473076104be07885ad07b60dbc1d98bd10ef62b9466082e3056904860978b45024104be5388003024208a413885590dc21b8c0b785890b721694078813f01fa1f3c0488261025e21f20b7c16f14e222e2114c22900062d8453883df814e200a114ca710242000c5b08228825f156442284c5077e16ec21f8b91081a07a40978bec84531564078813f04521f520a9c00f02a50f661bb824287970f545d243c188ee104c5df425d81e216c412e422984c203c45e8809111060f5426285d50ef616ac0648228860b21a43ea41218cea048215ac0cd0a4d0a1615a802082d305a41818305050a2de21bbc39f089618da090c003024208ac1bb8a71116d0dde1158a7116c222fa115cadb02d714d45724121800604840b5416f96161a6a0b5c00314e220dc58588be8243048434d8a71172622e2090ca71024205ac5c98376824300bc41c80f1027e2b943ea85350b5211343bd822b0192048409680ed0f52016c126816e86ef151c401435b967a2d6a18fc35b185500be26a8cbe800700bc001811115b2320a110c3d50d62098c2e84003814e00bc0018a710ffd01562f08ac6805f088402a802e844308840018a7105ff03c4134cb4d10fd0886538802f0b22313c13485b700060dec375886917a21f44044826b039a20ac13084c515ae111c1ec83df0442124c0e74269800600bc53880f1117616bc1358c8b15ad00be33a802e82d3130c25940bb86862f6a017ca71000620d40b4802f117609842db86eb0dce03c45e880890ef603245a6887f07aa21cc26285d50a6a158c2a980bb17720b541a7830710ba09e434f40bb916a226c05584d7017633641b58b8d0f4905a60018a7110d21f4202ec3f108de318a017c00304020dec134819d14e21df437486e517a203c42d78ae51356097c3bd85c50a8a07c4244818d01a2024417787a5049a0be427b802f094e05a4317805d08390be60f48a0485df04b41154269800629c43e885af145907362c8826b0489006601a89550139000e00c8002826713d45fa8886823b)))) (q (q (ReplayFast.packedGroup 6 0x16c150404b8052012c1358ad703da2b1c2d58a7880c316fc1dc8bcf01be0182025c22f0cea02fc45f4029828219d4001802900961ecc34d80f1017e20dc5a685b710320f5426280a7071609844148845074a14d45e8877b17160dfc04480c90f2209e45c68792814f19d40788b4d10321a6c34a8003000a08a43ef8383038e029c05d880f01a70d2c15840bb80a2000c5668adf00da0a0c05d40a784521a6c0f4879108b62e2c50185350901012e014804b014e000c127857901a619d400187cf02da1dec58a80c90f69034e001800507160c341d28c750a6a09843bd80c9045a1aea053c0d30006093c2bc80a681a7079c1338a0c814f03c433a800305f204b41778a39131222dc0828b1510be2d34440813b190d012e0538003049e19d42bc80e30b82001406986850d021ff40788b15169a1f943f7804b18ea166c29a8411089e2b7c18680f90a7203f43bd808b019a2d242da818f04bd012e1c78ce700961fd2069c003000a01a418683d301a502ee06480d90a6a03fc2cb8089089a208416540a78006093c4b040298006029c05d824f005102ee33a87b301e202fc41b8b4d10e62062014c0a7040213dc33a80030af202ec33b80f1169a1ef401485870d7902ee05380bb10e6310c1c58535000631d41d2867e8177029c11080030af219d4071820109ee03c45a680290dda1bc43d38881027a117459b823310be31d42cd81f103e6329c29a845308ae227456f80ab017633640ed80f909b6215a014c0f1000616bc5e68028814f19d40018229042e19dc33c87af04c6029c2a087c7085a1af2114c255049e1f7a10bc961146a085c110c1df1409085e2558a39131228144ed8105035224ca0a0c26d000619d441c824f1471038e0a080e283df0ae423c40bf80062c7c05f40e381c608e2014c77b17a22b942e280290a7a180a074cb6f051a03a209dc4d70275077636c8b4281a7000c12a80d3046e03245ba8b7e831b15744f8416b881e1c020a3c0250de5051617586fe82870d5c2a1413f9632000a002c595000904ae27184df09ce023c20640d59652000a067cacd044a2b7a046c39d0b1a2dca025c4d706722f1a001c08d00060014025867f06be0c32057c0ab09ba026c2ee8395075a0c42046c8110097001402580cf117a16c400188a301aa0e2c3ff808d027e012c00280cf117a000c45180d507a603c41b980af0e0a2bdc2a88143159a217425c85b10dd61b9c12f812b0312226c1a9811709ca10342708cca8287001402582fe827f012c00280f104d2000c002804b1146032406788bd0b6203541e980af097203fc04488671826226a095c4dd0ad5033e002804b0006228c06a838b0dd61b9c05785b7019e10b4514896304c612ec66b89ff160a2c740788259169a0624665887e81ab2c9c002804b117603c400188a301fa2b9404880d4811b00140258b171069012e0018145009602341c58b271742001409583930fe22b341f183a70fd104ae40e8acd07c60e9c409408d800a2c9c5d080af09ee000c04683e302562222046c0f1027e2e8407e808d0ef603c42d780bf15ca171458b841680c3159c206404b964e050c1358591192e2f3c1b98061009607345c1844b0772159c5804061800a02bc5d08b27028609ac2c885e104822e0c2738061152a2bec66f886e8287050c5938ba1000a2d9446281ef1115050e3ee8b2716ca2e84002888b159a2d8c432410b89720d740858cfa82572b3435b41178b263292085c2d9159a0a0c1ae80d90b39033e2c88b0509c6137c2db84b5085a27fc3bf8b2f16ee3252065c4ad163a1422057c005019602bc45a800516ca230a057cbd5015e032e00280cb116a000c18680cf0d3600140788003061a0e4c402838b118226e43eb82ef0d661eaa065c003000a0c3406580cf90560154025c59104d6325c1b986af179e037c076804b00da2a9441740cb800a000c186810b07160f4c5ea80050dd21b943ff883512c609240698b170196033c06485b30b6a2bdc11982590a6a050c0a081d5031a085c5a4841b082a1402085c10b17aa00143ff88bb127e20d2085c00500060c3406f8bd5000a22ec2d7866f15ca035608b887e815f001445a8b611179017e6078273175d014606e828a800b00145a2800500060444574805f015e0144459810b115502be02f811117ba20cc1368cd3011e32341f44051815e017c02880d50156225a085c86316b50356078886318d203f407d8089079a0d4433940af8b5a2d6c36a86d3015d01866758a7680a30444028835f106619f407d88970ca20b4442c4051822231a407d87b114ca216444b864f061d00160018061021603540a285c10d8604ac00285b101e21e1c06e8c0f0aae0f4c1b986b900a216241cf85a5056e1104213825d0e52168414781ed099e14cc257840d04be062466540518f0e032435c8baf00a1001609581c70b6203c45ad88a1000a0b3a095c12b0a4a1e1c06487da82570e2c2d880f116b622843028c76821701845b2800300c2042c5858373025620dc07885b10b122d6c12e8729116e07b426784dd0486227462b8b4d06ee1af444081df08ea12f41a9851e82570b8c3498697015d042e0a286cf0d962294057c0f1027e16c45a78b5b15ca1ca407e857f0af61364048810b1981018600180af00c20356593878681a72cf458b406180c2051431e8ad504d6) (q (ReplayFast.packedGroup 6 0x5ac31985fd0c62181c50689bb028e23fc05d89f303ae252407c892d01e233da07cc02b150903c60ba804d17f20d3c60d40bb80320b840b586310c0e26ec0a388ff09f2121c50680bb13ba056c54c81d9125a25240d58334817726ec0a388ff141a00641708175158a01ec49680d50a51025e5278a0d012e10a40be80bb11fe21244f98c2719ed02ee5068a4f017605f418481a713ba048c3354097949e283405d8019141a293c04b88ff0d4a27740408181009a1bf41a7806f16fa14640f440bf806a2a3204bc9bb149e025c49680f1017e2772078c1d9038d02fe0a58a0c812f293c5068097017727cc67c80a7957e02ea04bca0d0356025c031c9dd03b2018a04bca0d035605dc0b6866a811b174c523408183b2252203ec33512910106162804080c7049c4a4404799de009c309822e803300640318a0d0452283400c8047125a26ec03e8a490102067c4f98c1d042d0206040807d1492025c1a1871c810301f45248081055226ec00c8063141a011c496802b014e025c0ce822d0bf6181c0468a4713360296525841501aa305a046c42105ce076a040c01900c62834023892d012e086c07f8a470e860d1c15580fd0e9d01f650680190a2e26ec03e84cb00c6025c1ee836d0582291c023892d0102067c04989f3091a10ac1c38a5101f6262c1be80e512dd020603e8063012e0f7450680190a2e0db415d8369064a126c3928081099e140a040c4cb149e02041918ced076e0f0c05284c8810330740f689f280fb018c04b83dd141a00640d689f3017e293c0f680ba80c723fc5068019008e07444964047837e028200cca4d003224b403e8a4905d22834031808102f61c3c04b834903e6291c0238aa9036628d412b875081030064526892d00fa292417489bb034a1c740e78097069202d41a683370e8625243a7874b0102050c0cd407d941a00644968a4d012e0f74031823d1496103c03e89bb02f600e460a8a47005a0bac324870f01e20aa40a282210c3206740d1862b050e27cc219830914a2173c4ee87530876023424f845f0a6e09ba078c06f009e039e4ee809f82be28d203ec09707ba2834031823d149600644968a4d034a01f415480f105820884523407d87ba08f4525832506da13dc2888a4f01aa06945058bf680c7006449681d111fd01260b38a348083143409f4019941a293404b83dd014206ac0db89f3137601045fe803501ce027400c807d00922924031809f1496056c05480f8813f292404b899b057a291c18e82e5066e1d2a031c3430e1d0126097809e808302840db89bb035627cc0ce83dd11fe01040128a4904620a5c30485f90276252402481d7149e14441b682a900c504ee050819d036e26ec14b860b0c3a106c0d589f317fe16645238a4f027607541b689dd05522afc1178a4a81f303e44a4412f847a292c06ac1631469027e01a8b3b13e6068420d823d1496027c15482c1148e02fc0898a4f0c161874117409f806a2cec4f9836d013e306c0378949009e04ba04fc035167627cc0ba81df13ba027c0e980d4847b1464162836c84670d0c3474231937605b447f422f89f226da09dc4f70a3214445258a4f055e26da020c9bb11fe08bc523816d0082106c47f82970c1618d41a1834d167604ec253422f937623fc15682e502da0cba116c343012908ae0598948845310bc0dc82868443051430c86330832025c1ee81db02d601cc5278599129107ce0f9819d03460a1c4f983f3156e085e05a894883e7051430c86330832076c679807500e6293c4f9894903e3069c26641ed91d607544ee817500a502fe2cc8c23017d076e0168a9d04fd074605981c79292063e4c58105148905b60b08a34829702cc55f894882830aac13f413f887a05fc33d413b891227ca091c15d1469029e03a8073014e27ca085c0b9149103fe17482e7149a086c52340fd8a2a292a07cc1d7149d03c617482eb14920b0452340e793e605ec0ba81cf13ba2ff4071c1d31291035603b8948817f04bc4a440a7983a252204bc5f5141a291406a80a7012e29140ef80bf04d61db42d888eb0bba075c0ec825913ba07b411e83d881ab2524082898a812f17d404b40d393ba076452740d189aa02aa04bc98b0ece1d341a28a4906da025c47587c30aea0a6c05386550cb22aac522876d020a20b42c7858b0bca2f9462d876b076e12c2066c32b109a0cf4435409786d229241a28096817f1cf4389813d13ba30c40a58615149e252405ec1d713e502ee0eb894881571dcc26b875a8153308c4ee40a78e461d3405080931259025e1b4886b06722922048c17713b902362528bbc811728d44dd8c2502c2308c47f4051849628d2025c0c3180100a60558ab080070354001400581ee043a001c869027e00a402587dd0cea000c3ea86f50df203c40288005100631fc130898b148a283451a80fd0ef604140f4825701a203344a4812d011602a409189ba800b19d40018383114e0f4c12a88b90dee00145a680e7098a023405d80d310c102361b988b903d21ea45a5843f084e11ea028c05101e203f413084bb0cea000c044809101ce0f54433889f0156023412b81d10f5102365198985020a2512028c675100619d407880030706229c1e9837309761bec37b8b4d01ce01440858861014e227c08b82d5096e0d4c5738b81011a025c07a82a3073d029e0558333017a) (ReplayFast.packedGroup 6 0x645a18315076a0e7c05bc58904d9029603e80b70d8a2b8c1b3826515c601cc05281ea816f01f4571836104ca00640f58073009a08945c38c2c814b089416285a881232d14132407d968a024400187771022029436280030ea202dc03e8062816f044457187610d8a1d441b0874901d22f82054c6c5003204440398bfd121502464088091168a000c3b28b1f0ef102465a28003012215dc3b140918dbe0242053c589048502960018774813f000c3b8409180061dd45948778811b1d2406787608117087c2ed4081843a090203ec4a3198101ee594867080e70444077400180060002038c0030ca9018e001876e80af0dc442d887d064e2262029c8410199009e0ce81e08047009c01140518bce332c58e404980723172023c59f0f7e32aa020c3b9170900fe1dd8b9e8067000c38a402b80061d9a013c44902a6064a012c34b0d19008e0ca85e6803304440ee4001941a011c00080190372142c0f34019808e283404589bb0002011c506801905c2008c47f802513e6009c496802b033e03e42fd860714da044c20a8a47149606041618422804f308c4ee80e3037e0cd2012c00107ca2832011c05b004a277402b8001141a30740cc8022804b26ec012805b008e00045068019088e122c16a8027183e053c0bb8a4b146a187c4f98091033e24b401986190c1204a42ad820f040629444b78223145d009e000804700320bec5818023925a018c4a44001808e28340208a4b0002008c01f4001809200645068047149a01045258001081e0b8401188ff184605ec01c89dd0876009c524830309fe10d454d8849033a27cc24481d3094e2524318804d0be201bc1548462804f05ec28881e8804700645068047149a01045258001125a042c02889dd141a011c02480231292074c4f981a71351008e50680470a220064526804114960004496802300920b844758ccd03e227cc04685fb0c2e009c5238a4505da0bcc08385e30791014600c8a0d008e29340208a4b000224b40248171046a08aa024c0411496011c50689bb009205940ad80a8809300645068047149a01045258001125a00ac0d282e1153218242fe80f9012a27cc03884f4807f23fc61180e6800300044dd81b700a627cc01f88ff184627740e9807c807f00044dd81b7007e01244ee805313e6074c5d68948809305c411a8949016e09c40f2400180a627cc24482e10342012447f8c2313ba056c61189dd0876014c4f981a10912103c0e98949009a2fe418b8a4909fe129c31786310c1a181c2f88329024a118400080510229012620782e1028e182430586190c6a009c2538a4709fe0bdc5244041808e283400c850f087a01244ee807b00e6020423e8123008102060398a0d0116011a039c019141a011c02489dd00f624b421e850f149a01cc4dd842902fa11f404f89f30102010647f804105860c0a040c01905c2008c04085fb0119027e0d384930269023603a81a3012902061548617028a02e452382bf149101ce00c8a0d008e01244ee807b125a10f42878a4d05c206940158a990c1217f407c809513e601cc5448949062e1b6c52483030172302c47f407b80a6015e4f9818f01c5014e249807a8093011c21e8a0d0a1e23ac0bb8c31029e015c4f284ef0b220dda023ca0d149e011c02489dd03b2252460e8cf8809328340238049045223fc0dc8171038a24b405c8a490a2e0792024c047149e283400c89bb0092014c525808113ba02344a48c1d13e6067c49682fb05fa00cc5248a470c3213f4155862b0d4d023604080d28067105417082fb05fa29245238033028102065278053149610e44dd84150092011c506801905c202044f9819f125a0bec17e8a49148e13f401982ab04fe186431581d708c6252407881648103011c30f8a0c80c702cc47f4053808e28340298cf9141a011c02989dd149e30740404053949e2afc4a4861f017901264dd804700320b840298a4b082a018c4f9804913ba056c046892d012f03e45ef8c16811b0b8417d82fd011a2922024c047012223fc0248a0d02ea0354335409180320b840a386090bfa186407c80270121018e4dd80530092018c0234091948e0bf449640639376292c20a801905c20664550892d00e200ac04a85fb0c0e0354536405380a627cc67c8a0d014e293a029ca0d008e293c60e894900a61a943644053808e26ec0248a0d183a252452788ff00a6056430f89dc80a719ac0ec80908093011c5278a0d00320b840ce81bf035a24b44f980f90bf6181c0eb8cf912922afc0524047949e283400c8a4d00a60674023804913e6068c0d0892d137600fc2768c3702f604c41438a4b15360fc40318c2b01cd018e5268a4f149613e42e78a5119f2013c037815116ae0e345a887ac80930674024828706120fcc4ee8ab70101012652689bb034a02fc496404780a606745278a4d141a006417088ff012e018c4f981a3125a13b4525840f013e0124023409f953605c467b4063941a0c240314097949a014c4dd81a113e606940ce85f6808f23fc0238a4680a7293c5268a0d012e292c05d80fd11fe014c4ee8cf902f6069c04f866a80a705ec475830913e6075c029894881fb02ec527801905c205ac31985fd0c62185c5068027148e03f44ee81d919f225240d3812681fb283400c82e102e20c2454d89f3036e24b403a8023012902ee527801905c2))) (q (q (ReplayFast.packedGroup 6 0x9d400d80150cc228f432383e70c9a00bc5478bf3175903c61e7835480af03c4079808f080a0fdc001866500ae2994419864d0cba131c575405780ae0292078c0f315b202942e0800301e103ce08880a50006015c078ca710d81015e006801b002a310400f80030c8a312c2c08668805f023c13982770d39008e001802f0e36008c5b18722805f00bc39380230e4603fc5d08a7107ae1c74078834d050605bc392402f81fa008e07f802f0e560c6c0f38022805f03cc39385d9003200bc392810700ad00be01787d881e71f6436f80f2820f00643dc893a81ff1c7c07f8cdf0e4503fe088870881fb2c6439140f3902203c60018720819f000c3a640cb87a615842138289086d02fe001865a8157000c31f409381260dcc14e409381aa0dcc2c9839f054a024c03780ab07160ff407e40ab8b260dcc078409381e60e2c1fe85930292090c06580fd02f6024c0ef8373022e07346338787000613cc1b580cf12e602ac4e48a41041e25da055c0ab0a4602fa07ecc6701d9032e2c9814904860ff41c58c6703d5024e2c9814904860dcc08b83fd0716022c0498ceb03fd024e07981e708ce164c0a4824307162c8c1b9811701aa0f4c0658389193a2ec40f383ff080210b41b9839f052a11141e9838903ce024c28d832505ee243c001871f07de1caa065c0f303ce05240498467030a164c121838b1646039406540f98b260ff435a40f386e6112c2c9824507fa0e2c1218c6701d60f4c1c48373022e035414e843f073e327422282f5160a04143e08b3513ad03c62258242814302845088a1909f6286a050c0a109fe13f450f40a18142284a06ac3d301a903a612982550e2d039e108899281c7068c4f540df89e6126206ac0dd0c750096119802510b60cfc43e40d393b623dc0b0899680cb019407740cf8e661cdc39a87cb0e5903360ab88f4819725f464c8938817f13543b340bd80061c5a05dc223152a03b4042c0110d59014651484bb19ae15440958b050b1e17ac1e98beb06e6101c028808503622e041838103070a03aa054c9ad1305028627c8a1480af09b4522405380a6015a049c38b1049023600987808117004c131407d8026099201ec013007901760098ace80b7006424a404186f20722014c21f108d008e00c8a0c80270104009800300b6006431e876900521d3413087230fba0244127818b0142024c48b81271352008c482892703b2244a020c0030032016c00980290e9a098439180930142062c020826d00fa246a020c01900b6004c001876d16be0172014c0190026016c03880410b0e006402d80030eda0104014805d96521da2020c0130032016c00182610e4600ac1ea818b16c21db42db81e700820174135873c80bb000c009801900b609843918b610eda18f43b485b70316093c4f188d710e1016e009805b071618f4045405b80260e2c04580130006016c1c5805c8117000c538862280bb29c41c8404191b621c44f340298026101c25c83d5071609842ac8b53102e2754239846b00162464148804080270064009805d0119004e5b2805d002600a202ec0a90032004c045805c8153006404580a9000615dc3b440b199ea0a12054c08b0032016c5c98090814b000c32c409180061cf2045c013011620f40018b190eed022e41e8013000629c40d98764810305340cb407d824e00140c94061923a06944ce405d80061db202dcadb16ae1624112821f014a03b2014c0030ef1004e009802900320232014c02900b6004c00180190caa19642a7405b8052161400980030032099c015807d0e7a016c389824d15ca14d42d28c3503d211b202dc585031a04b40aa800300322b443ae86590caa067432b86530b5e080457285350a76151455c85a50e8a11342348be50b8a0e8c1a5850516021d3424d849d099e17bc19884d10eaa0b4c31282d50bfa182c02d8c9f019208741c08aff04fa2e446658189036206a412f890d01e60252014c013000600a400c876880270174009806080fb16141358ad70102022a030c58515a2000c1f183a10b790176001802900fa2e843a840138b0a168c112858515e2317c62580ed0a9e004c005806e80b703b4075805b020a32f415940298052164402e8003163200643b58b1f0eba0dcc1bb81cc8053017400c8b1918fa000c3b5873d0e2615e409e8bcd0eba037c59b823918ea117412883970a6a1d140158b3315f60edc3a6862100521d5202ec073163201742c88c4f000600643b5865904d60734040809100c22c7c3ae405d80060064391800300321dac39e8579049e2f343ae80df171a1d141d58c750b3614d422c838d15f6017401540918b222e346548377029e0efc2238b8280c305241358ad703ee16441b980610d5e19b43f68b83154a0c4c560405d81be04b45418b8d03be01744cd8600811b000c3b5407d80321da45388b6301190066001801880e7067413340198122044456c8019022201cc57480bb0d8a260405480e90b86263c175899080e701cc4c0806d03d10066088807d04ce0f1c33e807d0636023c3628ae300322d0c0398c8d009a0ee45fe86fd0162255409681df00ba032c0e540bb822201f4362864b0c9a02ec1f58b9907da0ee4226854f064a2e543a784cf0a0902ee0888ad90d8a1d4436281110ea601f457480fb078e324439c40a5848605e418f407d968a029403e8ae30682) (ReplayFast.packedGroup 6 0x3462e585570b8e0cec009800b01fa2d5c2d38b9907360f2416d826d0fa6043a050c33b0026002c06e839b00fa03c4068859f0aae03f40c3804301c2030401584130141034600985a908ee002c06e8583067601f42388115170e00641b680d081e301f406e8583002616240fe833b003601b403580a10b5205fc38340a18b0a0e6c009800b0032167c2ab85cb01fa172407080c1091e00ac28e836d0141037603e8bbf0b46096c19d80130016303c07e88cd01ba300401e80c1005629aa06ecbbf0b46096c2e485cb154e00643168cb101a3009450b40b78aa21584078407b800601ec3a840ab800600645388768812f000c00c815316321d72043cb5904d603ca025c373195900460ae80110096006c11181110171016660080c114d620ec3e9401182ba012c00d82230022036c05c4011809610940ae80a50026027c02c844302ee2a2c23f810d18561464008829f0c720b2202cc07d02ba012c00185c1014a01640b089b5147e27bc494841b00ea12240ac8a3b0c52096c16182e100e2025a02cc0a5013e02fc0aa815d00fa012c2e58059136a28fc4f789290836025c170862918a101660c08223084a004c005801b023e159407c8243047e03bc260852b022e041408180590ade123c043805e809701f40ae80a50036004c00c8707016e07e4061812518ce0fd41fe84030a62173453e83d3052623f4466804b01c200dc0af80030336027c077810d171e01c408280dd02c202fc63581ef0bae1f0c055813d01a227020b0c0e90035057e0ae801b0e0e004c6338531158e07e206eca43136a27bc4948c51083e025a02fc0dd00bd057600d821502b704ec062842500262a8c29681fb0ade1a642e580130016052c1c480ed0056266a041ca6f010502663df80ec8107020c04f4065801603040818065013102de00d8013016d0566016841905d62a7a0a9c0030ec1054600180bd16521c6209ac013119a04d4088414d80321c4c53887108143028401140838106120a0a5c5610aa2024c078406380321da45ea80628293006c10c870a828f000c389414594f6169a0a1c691118e232c17288c88283000c3bb413d864a015c1908024825716fc09e402b87e600aa04bc19f012d03e600980f8823f09540a040cb897e032a085c11f0a5a03c2046c5b7011a002c08584b50a5a04aa040c1550101034606880228283000c12487408147173453e83d3014504fe113804901d902a60548988827b123c5ca413b840a006a09cc01319c1049e2e4807c814b029403e40b78d3202da092c52f18cd0296093812500361724052411b805a0a0430d85ff012b000c04a40e9800603a2058cb290ed9017e06c8020803f000c3a4401b8026006400d807d0026007c58c801300061cd4058800b00bd041e0098054803f2f5400f40b18026000c538872e81371064254402b87f60b5c08340238162000c0118b290edd008e05880230006046c41e8770804700ac408809a801b003401140998132008a028c051004504d60ce8b7a814706740514131833a23b2097c793004504b60ce81388253067442741278386008a092c1bd0045048e0da80228243070401141138362008a088c1bb004503ae0d7802281b706a401140d78322008a05fc1df0045027e0e5802281170674045409b80561b14015809b168a027a04dc0db005602c404d87bb003d026e0888ae3017e035c04d857700c5026e088809a81b7000c3af40b180061dca04dc0030cb603ac67a80ef0226036c090806f01621ec4056874f0eae0cb404d839507dd04860268109005e32d208dc00314e22e845b1875f0e9e33243a3400d801a05a204cc00d013102b600680ac81630034058407f801a01fa08cc00d0e05045e00685de822b00341e540d7801a035a089c00d07d1042e0068ca2820f00345c040ff801a168207ec00d15b903ce0068a8681e300342064021801a0082030c3af195e068403040e78e0e07e410a40d3804a25ca066c1fd0e0d02e64d38a05040627f205bc0b7119e23a410588de816f02dc10388d2816f080c10888e28157084449b89030172298a052c9a7140a0844512408f9312039c4bd407181a60b1c0ae80cc80b723441e4405780b6015c196833710f9016e19c8345069a21aa02bc899068621b2017c585016d002e017800b00f900be00580030cc602ac001802f00ae20f433340578006047c02d8afd0c8500764f081d514cd002e00e800b00ae000c32f8a931616190a00ec00b00062ca4333400b80162c64017400b8016000c32f400b824202ac08c801d0016047c070820480b7164408d811f04d6091a017c07101560444574801902320074005811f01c200bc10640578006199a017c40b07f22b642b8401f80061cca00dc0030e6100563a08b0b0eed0036001800d00360f4c00a827306ea09d41c58785003e190429a839f022209542ba8c850149007e006801b07a60054139837504ea0e2c3c286410a6a0e7c12a8575190a2b64052401b802a006c58c80a48037006c00f80030cba19945f2864c803f015c484800c803724d4047401580ae000c330400d80b6000c0178057001a007c00d80150cca198429f8a3c80b7015c017840907ee15a403e8a50805f00bc001866900ae000c5948660805f003400f801b002a000c0178a3d14e21962017c08f00ae03c402d85350032000c2db800d003e)) (q (ReplayFast.packedGroup 6 0x2c06a80ed01b203a412a81410b6202bc5ad8759004602b405f8c80800b00340018025000a29c43b28b2902a50016007807d014a00340128009000a004c005837307a6024c502812317422d8c03d80cb01fe17340a58ccb0056124401f8307064a0a0c66d801e801f0034001802516320052006c08b00fa000c052801900260154012801b023e003c3b48091046e01a45bf800d0eb9003e0098055004a006c08f80a50bc2003c66b85351742004464283a9107e15d434d808d0bcd004600980250bc2002c3a8805100c5003e5388096801b14d466b40098012022c09040098116044400c8025000e004447c8187028e2c6405e4007801a0394004801b011e001c00680e5001e01dc03c400f800e00340728013001601fc0458009004a00440888035003229ac00780f500ca00840018067009e0c040a38b630e19003e003800d01ca004c0058025007a0424026805f0ada171c02c400d8116001c0888a0501160294004801b001a271c1078974801b003403e800912b2001c045811111aa00144ce801b042a081406280a5006a17042e585c70052020c04e82e1023a0bc44b989bf0062106404d86310c2e09fc15589c5004a056a006c01b000e022c088820f12b9002602e8a05000e0484009805d0262289400d82130026001c5eb805d024204c400d895d025201cc06181e30145001e003800900ba248a004c0071252006c488820f120e03944854007800e006c004820501ca02a2004c027000a022400e80a5000e027c0078013005a0394012807d0b96171c54a8029002e0024042800d07122cb40f48b3907620b7a006c0270026007403e8ce1005a006429680e50d322a540048085053a172c2e38029014a003c00380890016006c21882c1021625cc006849105b6146c02b40098026009c00e807d152a002467086990b9600b407280c5000a02240528007013e002c05f806d005e2e6c2b9802b029500be052801b003204bc31680d2805b009c003802e804f001c00d821501ca023a00ec007000a0224030801b024e00cc10a819f01ca25ea007c0070112001400788ef0302009a007c00701120014052809f0302003c28781e8801f001404480a5000e027c0c08037009a003c01d82c300dd003e0028089014a001c04f80390a3213dc01b8abf003a27dc4ce89f9139e27d4243800f19d1007605280890d0e0294020801d00ea1224016404194ae07544ef402d883200b425386330bfa025201cc0050112029400386a3013d00de0028089014a001c04f86a5007200dc4fc81d9139d00e60028941129a075449e4037800a02240528007013e06040f48519016a075c5304033800a267400d89fb042227ba007c15713dd001e0208075002600cc554803918ba022402e80070086039401b8a05001e0bac512811b12b900de044805d0072001c02180e5002600cc62e80a5003629a401b8974808701744c04041800a004c01c803318ba27ec02e801b12fe03944ad803784262812019c05d000a27ac02e817313ae074c4a18a0f020a2602003c013025a001a007c01b14b2084c4b84007800a28840718922800b00cc002800f000e009404580eb01b600441808aad008500ce002800f011603ac06d88f8800b009404580eb00220014003808b01d6044c06d804317ea060c2238c59190100160128007011603ac052811301b6006c00881830086061c0998ac901ca08ec002400f804a0544003c08b01d6001c06d804503060c04001804107e200dc0a6400780662fd4009800b09ea003c00380868083011c04580eb020e0102023c08b00fa00cc27a85b7004a03ac05280db0026172c0258082808b009404580eb002100de019849300fa022c0528013001602dc66b403380fa16dc5c1808b0bce163c01280eb014a036c00880810a3a00dc63180328087022c05280db0a3a008c01bc0371439010600d801301cd00de51084f9144500be00d8223129d00960098025008200bc09c858916ae14b46338699013202ea002c09f0a3a13d45fa8004805f00bc01b8465008214d4012801300fa155c076813f11fa03240a780a7000601c40a44037804a07a4012802f01da010411380b9003500be02080250036004c02482050082004c012800b01ca00dc671807f008e00bc2d34041804a2b6c009801b0b4616a42c18041026e0332020c01b002603b453d81fb0411009600d8025008216a4076817f0429010603e80250086022c052806b00da2e8c19d80130016172c07e85c70aaa152c02080c7004203dc16e80d7093204ec08c81448083004c0fd81ff0052162416d8040808703b4012c043004a01f2021c0a10036004c56d85a30b52160c0be80cc804b028400980190aae172c2e488fd026a01141e280c10c7203841838043006e0f040298aa7004a18b402d40258b96172402283c50142155c09a8013018218e418388fd01c2010c01b8053154e0f0400c802480b724040778101020624bc059894a80a70cec2c4859f1879011605085cb0aae171c09a85c90676004c00580fd00a60b5c183804511e5014e05085cb0aae171c09a801311fa172419d800b01fa006c00c8629078203440be84750b3e033c153836300a6037c06e805b02561a84470820311cd033e16d83c90c5a050c06780fb004a2f6a06fc3c101420cec00c82a706c6014c06e81f501b6037a06ec3bd073d) (ReplayFast.packedGroup 1 0x40458019001a000c012800501621da2002c005000e000c012801b04aa02ac3b040078026003400180250036001403e8009000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16847 : (runProg 6 (evenMask 217) (s16847,get4 s16847 0) p16847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h32 h46 h64 h72 h76 h78 h79 h87 h92 h93 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u32 (R u23 (R u8 Z1209 8) 23) 32)
  have u31 := (R u32 (R u29 (R u23 Z1574 23) 29) 32)
  have u96 := (R u32 Z1625 32)
  have u160 := (R (R u32 (R (R (R (R Z1649 u16 16) u24 24) u30 30) u31 31) 32) u64 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3395 u211 211)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3510 u209 209)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s16847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R (R (R Z7644 u24 24) u31 31) u92 92),Z1307,Z1307⟩,(R u113 Z2514 113),Z3418⟩,⟨⟨(R u65 Z232 65),Z5830,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1756,Z2679,Z4449⟩,⟨⟨(R u79 Z752 79),(R (R Z6873 u64 64) u128 128),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1991,(R (R (R Z2862 u24 24) u64 64) u184 184),Z4720⟩,⟨⟨Z1034,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),Z1034,Z1034⟩,(R (R Z2177 u46 46) u170 170),(R u43 Z3018 43),Z5322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5687,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1342,(R (R (R Z7684 u24 24) u64 64) u128 128),Z1342,Z1342⟩,(R u49 Z2532 49),Z3765⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5853,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u107 Z1827 107),Z2745,Z4596⟩,⟨⟨Z883,(R Z6978 u24 24),Z883,Z883⟩,(R Z2047 u111 111),(R Z2890 u128 128),(R Z5096 u78 78)⟩,⟨⟨Z1102,(R (R Z7425 u24 24) u30 30),Z1102,Z1102⟩,(R u43 Z2243 43),(R (R Z3099 u108 108) u128 128),Z5407⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R (R Z7767 u64 64) u92 92) u128 128),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,(R u113 Z2604 113),(R Z4140 u78 78)⟩,⟨⟨(R u65 Z437 65),Z5869,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1876,Z2778,Z4652⟩,⟨⟨(R u23 Z953 23),(R (R Z7106 u64 64) u128 128),(R u23 Z953 23),(R u23 Z953 23)⟩,Z2063,Z2959,(R Z5135 u78 78)⟩,⟨⟨Z1138,Z7476,Z1138,Z1138⟩,(R u109 Z2324 109),Z3158,Z5486⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5810,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1563,(R (R Z7841 u64 64) u128 128),Z1563,Z1563⟩,Z2650,(R Z4180 u78 78)⟩,⟨⟨(R Z510 u78 78),Z6510,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1943,Z2816,Z4694⟩,⟨⟨Z1003,(R Z7239 u30 30),Z1003,Z1003⟩,Z2092,Z2989,(R Z5180 u78 78)⟩,⟨⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R Z7563 u64 64) u128 128),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,(R (R (R Z2457 u16 16) u46 46) u176 176),Z3250,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1315,(R (R Z7654 u24 24) u30 30),Z1315,Z1315⟩,(R u113 Z2518 113),Z3495⟩,⟨⟨Z247,Z5835,Z247,Z247⟩,Z1774,(R u49 Z2688 49),Z4466⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R Z6925 u16 16),(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,Z1995,Z2869,(R Z5073 u78 78)⟩,⟨⟨Z1042,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1042,Z1042⟩,(R Z2203 u108 108),(R u107 Z3035 107),Z5346⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5693,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1356 u92 92),(R Z7695 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2552 113),Z3795⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z5857,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,Z1837,Z2759,Z4612⟩,⟨⟨Z907,(R (R (R Z7000 u64 64) u92 92) u128 128),Z907,Z907⟩,Z2051,(R Z2916 u185 185),(R Z5100 u78 78)⟩,⟨⟨Z1123,(R Z7434 u92 92),Z1123,Z1123⟩,(R u43 Z2248 43),(R (R (R Z3104 u92 92) u108 108) u128 128),Z5411⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1414 32),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2616 113),(R Z4157 u78 78)⟩,⟨⟨Z459,Z6078,Z459,Z459⟩,(R Z1885 u108 108),Z2783,Z4672⟩,⟨⟨Z971,(R (R (R Z7144 u30 30) u64 64) u128 128),Z971,Z971⟩,(R u8 Z2067 8),Z2970,(R Z5162 u78 78)⟩,⟨⟨Z1143,(R (R Z7487 u64 64) u128 128),Z1143,Z1143⟩,(R (R u109 Z2328 109) u111 111),Z3202,Z5496⟩⟩,⟨⟨⟨Z177,Z5817,Z177,Z177⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z7851 u64 64) u128 128),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,Z2663,(R Z4188 u78 78)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R Z6562 u92 92),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,Z1959,Z2827,Z4699⟩,⟨⟨(R (R Z1010 u24 24) u148 148),(R Z7255 u92 92),(R (R Z1010 u24 24) u148 148),(R (R Z1010 u24 24) u148 148)⟩,(R Z2099 u72 72),Z2993,(R Z5184 u78 78)⟩,⟨⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z7574 u24 24),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,(R (R Z2483 u108 108) u111 111),(R (R Z3260 u111 111) u128 128),Z5622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1322,(R Z7673 u24 24),Z1322,Z1322⟩,(R u49 Z2524 49),Z3561⟩,⟨⟨(R u8 Z262 8),Z5839,(R u8 Z262 8),(R u8 Z262 8)⟩,Z1781,(R u113 Z2719 113),Z4488⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R (R Z6945 u64 64) u128 128),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,(R Z2022 u167 167),Z2876,(R Z5082 u78 78)⟩,⟨⟨Z1078,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1078,Z1078⟩,(R u43 Z2213 43),(R u107 Z3044 107),Z5358⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5697,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,(R (R Z7732 u64 64) u128 128),Z1362,Z1362⟩,(R u113 Z2556 113),Z3813⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5861,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R Z1858 u164 164),Z2769,Z4626⟩,⟨⟨Z930,(R (R Z7021 u64 64) u128 128),Z930,Z930⟩,Z2055,(R u113 Z2937 113),(R Z5122 u78 78)⟩,⟨⟨Z1129,(R (R Z7445 u31 31) u92 92),Z1129,Z1129⟩,(R u45 Z2311 45),(R u45 (R u29 Z3121 29) 45),Z5442⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5802,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1422,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1422,Z1422⟩,Z2634,(R Z4168 u78 78)⟩,⟨⟨Z477,Z6326,Z477,Z477⟩,(R u45 Z1892 45),(R u23 Z2794 23),Z4676⟩,⟨⟨Z986,Z7191,Z986,Z986⟩,Z2077,Z2978,(R Z5169 u78 78)⟩,⟨⟨Z1147,(R (R Z7502 u24 24) u92 92),Z1147,Z1147⟩,(R u109 Z2360 109),(R Z3207 u128 128),Z5500⟩⟩,⟨⟨⟨Z194,Z5822,Z194,Z194⟩,(R u49 (R u1 Z1697 1) 49),Z2669,Z4296⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6658,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1976,(R Z2836 u87 87),Z4703⟩,⟨⟨Z1016,(R (R Z7277 u64 64) u128 128),Z1016,Z1016⟩,(R u45 (R u43 Z2114 43) 45),Z2997,(R Z5188 u78 78)⟩,⟨⟨(R u29 Z1266 29),(R Z7601 u30 30),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2506 113),Z3317,Z5629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1330 u30 30) u154 154),(R Z7678 u24 24),(R (R Z1330 u30 30) u154 154),(R (R Z1330 u30 30) u154 154)⟩,(R u49 Z2528 49),Z3639⟩,⟨⟨Z292,Z5843,Z292,Z292⟩,(R u43 Z1793 43),Z2731,Z4496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6962 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2041,Z2885,(R Z5087 u78 78)⟩,⟨⟨(R Z1093 u93 93),(R Z7411 u24 24),(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u43 Z2224 43),(R (R Z3075 u64 64) u188 188),Z5403⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5701,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1385 u31 31) u155 155),(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),(R (R Z1385 u31 31) u155 155),(R (R Z1385 u31 31) u155 155)⟩,(R u49 Z2576 49),Z3854⟩,⟨⟨(R u8 Z366 8),Z5865,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1869,Z2774,Z4640⟩,⟨⟨Z934,(R (R (R Z7067 u16 16) u64 64) u128 128),Z934,Z934⟩,(R u8 Z2059 8),Z2949,(R Z5130 u78 78)⟩,⟨⟨Z1134,(R Z7459 u30 30),Z1134,Z1134⟩,(R u109 Z2316 109),(R u109 Z3137 109),Z5479⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5806,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R (R (R u29 Z1487 29) u30 30) u31 31) u157 157),(R (R Z7832 u64 64) u128 128),(R (R (R (R u29 Z1487 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1487 29) u30 30) u31 31) u157 157)⟩,Z2645,(R Z4172 u78 78)⟩,⟨⟨(R u76 Z489 76),(R (R Z6458 u24 24) u30 30),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u109 Z1925 109),(R u23 Z2802 23),Z4682⟩,⟨⟨Z992,(R (R Z7201 u64 64) u128 128),Z992,Z992⟩,Z2083,Z2985,(R Z5175 u78 78)⟩,⟨⟨(R u23 Z1167 23),(R (R Z7523 u31 31) u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3211,Z5504⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5826,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1731,Z2675,Z4352⟩,⟨⟨(R (R (R Z693 u16 16) u46 46) u142 142),(R (R (R Z6828 u24 24) u64 64) u128 128),(R (R (R Z693 u16 16) u46 46) u142 142),(R (R (R Z693 u16 16) u46 46) u142 142)⟩,Z1984,Z2841,Z4707⟩,⟨⟨Z1025,(R (R Z7292 u64 64) u128 128),Z1025,Z1025⟩,(R u109 (R u107 Z2141 107) 109),(R u43 Z3009 43),(R Z5192 u78 78)⟩,⟨⟨(R Z1301 u93 93),(R (R Z7631 u64 64) u128 128),(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u113 Z2510 113),Z3357,Z5640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5646,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1309,(R (R Z7647 u24 24) u92 92),Z1309,Z1309⟩,(R u113 Z2515 113),Z3420⟩,⟨⟨(R u65 Z237 65),Z5831,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1768,Z2680,Z4450⟩,⟨⟨(R u79 Z753 79),(R (R Z6883 u64 64) u128 128),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1992,(R (R (R Z2864 u24 24) u64 64) u184 184),Z4724⟩,⟨⟨(R Z1037 u92 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R (R Z2178 u46 46) u170 170),(R u107 Z3028 107),Z5324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,(R (R (R Z7686 u24 24) u64 64) u128 128),Z1343,Z1343⟩,(R u113 Z2549 113),Z3773⟩,⟨⟨(R Z298 u78 78),Z5854,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u107 Z1828 107),Z2748,Z4600⟩,⟨⟨Z904,(R (R (R Z6981 u24 24) u64 64) u128 128),Z904,Z904⟩,(R Z2048 u111 111),(R Z2891 u128 128),(R Z5097 u78 78)⟩,⟨⟨Z1105,(R Z7429 u24 24),Z1105,Z1105⟩,(R u43 Z2244 43),(R (R (R Z3101 u92 92) u108 108) u128 128),Z5408⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5790,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,(R u113 Z2605 113),(R Z4142 u78 78)⟩,⟨⟨(R u65 Z440 65),Z5870,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1879,Z2779,Z4656⟩,⟨⟨(R u23 Z954 23),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u23 Z954 23),(R u23 Z954 23)⟩,(R u8 Z2064 8),Z2962,(R Z5157 u78 78)⟩,⟨⟨Z1139,(R (R Z7478 u64 64) u128 128),Z1139,Z1139⟩,(R u109 Z2325 109),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),Z5491⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5814,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R Z7842 u64 64) u128 128),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,Z2651,(R Z4182 u78 78)⟩,⟨⟨(R u43 Z532 43),Z6526,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1953,Z2818,Z4696⟩,⟨⟨Z1004,Z7246,Z1004,Z1004⟩,Z2096,Z2990,(R Z5181 u78 78)⟩,⟨⟨(R (R Z1249 u87 87) u96 96),(R (R Z7568 u24 24) u92 92),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176),Z3252,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1316,(R (R Z7656 u24 24) u30 30),Z1316,Z1316⟩,(R u113 Z2519 113),Z3496⟩,⟨⟨(R u8 Z249 8),Z5836,(R u8 Z249 8),(R u8 Z249 8)⟩,Z1775,(R u113 Z2708 113),Z4468⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R u79 (R Z773 u75 75) 79) u111 111)⟩,(R Z2018 u167 167),Z2870,(R Z5076 u78 78)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,(R Z2204 u108 108),(R u107 Z3037 107),Z5347⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1357 u92 92),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2553 113),Z3799⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z5858,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,Z1849,Z2762,Z4616⟩,⟨⟨Z908,(R Z7005 u30 30),Z908,Z908⟩,Z2052,(R u113 Z2921 113),(R Z5101 u78 78)⟩,⟨⟨Z1124,(R Z7435 u30 30),Z1124,Z1124⟩,(R u43 Z2250 43),Z3105,Z5412⟩⟩,⟨⟨⟨(R Z113 u131 131),Z5796,(R Z113 u131 131),(R Z113 u131 131)⟩,⟨Z1417,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1417,Z1417⟩,(R u113 Z2617 113),(R Z4158 u78 78)⟩,⟨⟨Z465,Z6086,Z465,Z465⟩,(R Z1887 u108 108),Z2784,Z4673⟩,⟨⟨(R Z983 u87 87),(R (R Z7162 u64 64) u128 128),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u8 Z2068 8),Z2973,(R Z5165 u78 78)⟩,⟨⟨Z1144,(R (R Z7488 u64 64) u128 128),Z1144,Z1144⟩,(R u109 Z2356 109),Z3203,Z5497⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5818,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u79 Z1617 79),Z2665,Z4254⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,Z1962,Z2830,Z4700⟩,⟨⟨(R (R Z1012 u24 24) u148 148),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z1012 u24 24) u148 148),(R (R Z1012 u24 24) u148 148)⟩,(R Z2100 u72 72),Z2994,(R Z5185 u78 78)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R Z3261 u111 111) u128 128),Z5624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1323,(R Z7674 u24 24),Z1323,Z1323⟩,(R u49 Z2525 49),Z3613⟩,⟨⟨(R u8 Z263 8),Z5840,(R u8 Z263 8),(R u8 Z263 8)⟩,Z1782,(R u113 Z2720 113),Z4493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6949 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2028,Z2878,(R Z5083 u78 78)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,(R u43 Z2214 43),(R u107 Z3045 107),Z5359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5698,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1381 u31 31) u155 155),(R (R (R Z7733 u30 30) u31 31) u92 92),(R (R Z1381 u31 31) u155 155),(R (R Z1381 u31 31) u155 155)⟩,(R u113 Z2557 113),Z3816⟩,⟨⟨(R u8 Z354 8),Z5862,(R u8 Z354 8),(R u8 Z354 8)⟩,(R Z1862 u164 164),Z2770,Z4628⟩,⟨⟨Z931,(R (R Z7026 u64 64) u128 128),Z931,Z931⟩,(R u8 Z2056 8),Z2942,(R Z5123 u78 78)⟩,⟨⟨Z1131,(R Z7451 u92 92),Z1131,Z1131⟩,(R (R (R u45 Z2312 45) u46 46) u173 173),(R u45 (R u29 Z3124 29) 45),Z5449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5803,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1424 32),(R (R Z7822 u64 64) u128 128),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2637,(R Z4169 u78 78)⟩,⟨⟨Z478,Z6342,Z478,Z478⟩,Z1913,Z2795,Z4677⟩,⟨⟨(R Z988 u87 87),(R Z7192 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2078,Z2979,(R Z5170 u78 78)⟩,⟨⟨(R u23 Z1160 23),(R Z7507 u24 24),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 Z2361 109),(R Z3208 u128 128),Z5501⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5823,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u113 (R u65 Z1714 65) 113),Z2671,Z4318⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6669 u64 64) u128 128),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1980,(R Z2837 u87 87),Z4704⟩,⟨⟨Z1018,(R (R Z7282 u64 64) u128 128),Z1018,Z1018⟩,(R u109 (R u107 Z2129 107) 109),Z2998,(R Z5189 u78 78)⟩,⟨⟨(R u29 Z1267 29),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u113 Z2507 113),Z3325,Z5631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1338,(R Z7679 u24 24),Z1338,Z1338⟩,(R u49 Z2529 49),Z3641⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5844,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u107 Z1815 107),Z2734,Z4498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6963 u31 31),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2043 u111 111),(R Z2887 u128 128),(R Z5093 u78 78)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z7414 u30 30),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u107 Z2233 107),(R (R Z3077 u64 64) u188 188),Z5404⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5702,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1397,(R (R (R Z7753 u64 64) u92 92) u128 128),Z1397,Z1397⟩,(R u49 Z2579 49),Z3866⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u136 136),Z5866,(R (R (R (R u8 Z377 8) u16 16) u24 24) u136 136),(R (R (R (R u8 Z377 8) u16 16) u24 24) u136 136)⟩,Z1870,Z2775,Z4644⟩,⟨⟨Z936,(R Z7083 u24 24),Z936,Z936⟩,Z2060,Z2952,(R Z5132 u78 78)⟩,⟨⟨Z1135,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1135,Z1135⟩,(R u109 Z2317 109),(R u109 Z3139 109),Z5480⟩⟩,⟨⟨⟨Z141,Z5807,Z141,Z141⟩,⟨(R (R (R (R u29 Z1488 29) u30 30) u31 31) u157 157),Z7834,(R (R (R (R u29 Z1488 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1488 29) u30 30) u31 31) u157 157)⟩,Z2646,(R Z4174 u78 78)⟩,⟨⟨(R u76 Z499 76),(R (R Z6462 u24 24) u31 31),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u109 Z1930 109),(R u23 Z2803 23),Z4684⟩,⟨⟨Z993,(R (R Z7226 u64 64) u128 128),Z993,Z993⟩,Z2086,Z2986,(R Z5177 u78 78)⟩,⟨⟨(R (R (R (R u23 Z1169 23) u24 24) u31 31) u151 151),(R (R (R Z7530 u64 64) u92 92) u128 128),(R (R (R (R u23 Z1169 23) u24 24) u31 31) u151 151),(R (R (R (R u23 Z1169 23) u24 24) u31 31) u151 151)⟩,(R u45 (R u43 Z2394 43) 45),(R (R (R Z3234 u31 31) u64 64) u191 191),Z5506⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5827,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1742,Z2676,Z4358⟩,⟨⟨(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),(R (R Z6840 u31 31) u92 92),(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142)⟩,Z1985,Z2843,Z4708⟩,⟨⟨Z1027,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1027,Z1027⟩,Z2155,(R u43 Z3011 43),Z5314⟩,⟨⟨(R Z1302 u93 93),(R (R Z7632 u64 64) u128 128),(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u113 Z2511 113),Z3375,Z5642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1310,(R (R (R (R Z7651 u24 24) u64 64) u92 92) u128 128),Z1310,Z1310⟩,(R u113 Z2516 113),Z3488⟩,⟨⟨(R u65 Z239 65),Z5833,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1769,Z2681,Z4451⟩,⟨⟨(R u79 Z758 79),(R Z6891 u92 92),(R u79 Z758 79),(R u79 Z758 79)⟩,Z1993,(R (R (R Z2865 u24 24) u64 64) u184 184),Z4728⟩,⟨⟨(R Z1039 u92 92),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2201,(R u107 Z3031 107),Z5325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1352,(R (R (R Z7687 u24 24) u64 64) u128 128),Z1352,Z1352⟩,(R u113 Z2550 113),Z3774⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5855,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,(R u107 Z1830 107),Z2749,Z4604⟩,⟨⟨Z905,(R (R Z6993 u31 31) u92 92),Z905,Z905⟩,Z2049,(R Z2892 u128 128),(R Z5098 u78 78)⟩,⟨⟨Z1114,(R Z7430 u24 24),Z1114,Z1114⟩,(R u43 Z2245 43),(R (R Z3102 u92 92) u108 108),Z5409⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5791,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,(R u113 Z2613 113),(R Z4144 u78 78)⟩,⟨⟨(R u65 Z449 65),Z5872,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1882,Z2780,Z4664⟩,⟨⟨Z960,(R (R Z7128 u30 30) u92 92),Z960,Z960⟩,(R u8 Z2065 8),Z2963,(R Z5160 u78 78)⟩,⟨⟨Z1140,(R (R Z7482 u64 64) u128 128),Z1140,Z1140⟩,(R u109 Z2326 109),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),Z5492⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5815,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R Z7848 u64 64) u128 128),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,Z2659,(R Z4184 u78 78)⟩,⟨⟨(R u76 Z602 76),(R (R Z6538 u31 31) u92 92),(R u76 Z602 76),(R u76 Z602 76)⟩,Z1955,Z2819,Z4697⟩,⟨⟨Z1005,(R (R Z7247 u64 64) u128 128),Z1005,Z1005⟩,(R Z2097 u72 72),Z2991,(R Z5182 u78 78)⟩,⟨⟨(R (R Z1250 u72 72) u87 87),(R (R Z7569 u24 24) u30 30),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),Z3255,Z5620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1317,(R (R (R (R Z7659 u24 24) u30 30) u64 64) u128 128),Z1317,Z1317⟩,(R u113 Z2521 113),Z3498⟩,⟨⟨(R u8 Z258 8),Z5837,(R u8 Z258 8),(R u8 Z258 8)⟩,Z1779,(R u113 Z2714 113),Z4480⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R Z6934 u24 24),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,(R Z2020 u167 167),Z2872,(R Z5079 u78 78)⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R (R Z7374 u16 16) u31 31),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,(R Z2205 u108 108),(R u107 Z3041 107),Z5348⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5695,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1359 u92 92),(R Z7703 u30 30),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2554 113),Z3800⟩,⟨⟨(R u79 Z341 79),Z5859,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1850,Z2764,Z4620⟩,⟨⟨Z920,(R (R (R Z7008 u30 30) u64 64) u128 128),Z920,Z920⟩,(R u8 Z2053 8),(R u113 Z2928 113),(R Z5118 u78 78)⟩,⟨⟨Z1125,Z7442,Z1125,Z1125⟩,(R u45 Z2309 45),(R u45 Z3108 45),Z5413⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5797,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1418 32),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2628,(R Z4160 u78 78)⟩,⟨⟨Z466,Z6306,Z466,Z466⟩,(R Z1888 u108 108),Z2786,Z4674⟩,⟨⟨(R Z984 u87 87),(R (R Z7171 u64 64) u128 128),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u8 Z2069 8),Z2975,(R Z5167 u78 78)⟩,⟨⟨Z1145,(R Z7489 u24 24),Z1145,Z1145⟩,(R u109 Z2357 109),(R Z3205 u128 128),Z5498⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5819,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R (R Z1620 u87 87) u93 93) u96 96),Z2666,Z4256⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z6630,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,Z1970,Z2834,Z4701⟩,⟨⟨(R (R Z1014 u24 24) u148 148),(R Z7263 u30 30),(R (R Z1014 u24 24) u148 148),(R (R Z1014 u24 24) u148 148)⟩,(R Z2101 u72 72),Z2995,(R Z5186 u78 78)⟩,⟨⟨Z1254,(R (R Z7589 u31 31) u92 92),Z1254,Z1254⟩,(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R Z3262 u111 111) u128 128),Z5626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1327,(R Z7675 u24 24),Z1327,Z1327⟩,(R u49 Z2526 49),Z3633⟩,⟨⟨Z272,Z5841,Z272,Z272⟩,Z1784,(R u113 Z2725 113),Z4494⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6959 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2029,Z2879,(R Z5084 u78 78)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z7399 u24 24),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,(R u43 Z2222 43),Z3052,Z5391⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1382 u31 31) u155 155),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z1382 u31 31) u155 155),(R (R Z1382 u31 31) u155 155)⟩,(R u113 Z2558 113),Z3817⟩,⟨⟨(R u8 Z357 8),Z5863,(R u8 Z357 8),(R u8 Z357 8)⟩,(R Z1863 u164 164),Z2771,Z4632⟩,⟨⟨Z932,(R (R Z7033 u64 64) u128 128),Z932,Z932⟩,Z2057,Z2946,(R Z5124 u78 78)⟩,⟨⟨Z1132,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1132,Z1132⟩,(R u109 Z2314 109),(R u45 (R u29 Z3125 29) 45),Z5476⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5804,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1426 32),(R (R Z7829 u64 64) u128 128),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2640,(R Z4170 u78 78)⟩,⟨⟨(R Z483 u12 12),(R (R Z6346 u64 64) u128 128),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u109 Z1918 109),(R u23 Z2796 23),Z4679⟩,⟨⟨Z989,(R Z7193 u30 30),Z989,Z989⟩,Z2080,Z2983,(R Z5173 u78 78)⟩,⟨⟨(R u23 Z1161 23),(R Z7509 u24 24),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2363 109),Z3209,Z5502⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5824,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u113 (R u65 Z1720 65) 113),Z2672,Z4346⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,Z1981,(R Z2838 u87 87),Z4705⟩,⟨⟨Z1021,(R (R Z7289 u64 64) u128 128),Z1021,Z1021⟩,(R u109 (R u107 Z2139 107) 109),Z2999,(R Z5190 u78 78)⟩,⟨⟨Z1278,(R (R Z7617 u64 64) u128 128),Z1278,Z1278⟩,(R u113 Z2508 113),Z3326,Z5633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1339,(R (R (R Z7681 u24 24) u64 64) u128 128),Z1339,Z1339⟩,(R u49 Z2530 49),Z3670⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5845,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u107 Z1818 107),Z2736,Z4500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6970 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2044 u111 111),(R Z2888 u128 128),(R Z5094 u78 78)⟩,⟨⟨Z1095,(R (R Z7422 u64 64) u128 128),Z1095,Z1095⟩,(R u107 Z2238 107),(R (R Z3078 u64 64) u188 188),Z5405⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1404,(R (R (R Z7758 u64 64) u92 92) u128 128),Z1404,Z1404⟩,(R u113 Z2602 113),Z3868⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u136 136),Z5867,(R (R (R (R u8 Z378 8) u16 16) u24 24) u136 136),(R (R (R (R u8 Z378 8) u16 16) u24 24) u136 136)⟩,Z1873,Z2776,Z4646⟩,⟨⟨(R u23 Z941 23),(R (R Z7094 u64 64) u128 128),(R u23 Z941 23),(R u23 Z941 23)⟩,Z2061,Z2957,(R Z5133 u78 78)⟩,⟨⟨Z1136,(R (R (R Z7467 u31 31) u64 64) u128 128),Z1136,Z1136⟩,(R u109 Z2322 109),(R u109 Z3143 109),Z5483⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5808,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157),(R (R Z7836 u64 64) u128 128),(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157)⟩,Z2648,(R Z4176 u78 78)⟩,⟨⟨(R u76 Z500 76),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u109 Z1936 109),(R u23 Z2807 23),Z4690⟩,⟨⟨Z997,(R (R (R Z7237 u24 24) u64 64) u128 128),Z997,Z997⟩,Z2087,Z2987,(R Z5178 u78 78)⟩,⟨⟨(R (R (R (R u23 Z1173 23) u24 24) u31 31) u151 151),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R (R (R u23 Z1173 23) u24 24) u31 31) u151 151),(R (R (R (R u23 Z1173 23) u24 24) u31 31) u151 151)⟩,Z2435,(R (R (R Z3235 u31 31) u64 64) u191 191),Z5507⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5828,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1746,Z2677,Z4360⟩,⟨⟨(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142)⟩,Z1988,Z2846,Z4712⟩,⟨⟨Z1028,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1028,Z1028⟩,Z2175,(R u43 Z3015 43),Z5315⟩,⟨⟨Z1304,(R (R (R Z7642 u24 24) u64 64) u128 128),Z1304,Z1304⟩,(R u113 Z2512 113),Z3378,Z5643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5648,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1311,(R (R (R Z7652 u24 24) u30 30) u31 31),Z1311,Z1311⟩,(R u113 Z2517 113),Z3491⟩,⟨⟨Z244,Z5834,Z244,Z244⟩,Z1771,(R u49 Z2682 49),Z4452⟩,⟨⟨(R u79 Z764 79),(R (R Z6916 u64 64) u128 128),(R u79 Z764 79),(R u79 Z764 79)⟩,Z1994,Z2867,Z4732⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z7354 u16 16) u31 31) u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R Z2202 u108 108),(R u107 Z3033 107),Z5326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1353,(R (R Z7689 u31 31) u92 92),Z1353,Z1353⟩,(R u113 Z2551 113),Z3794⟩,⟨⟨Z300,Z5856,Z300,Z300⟩,Z1833,Z2757,Z4608⟩,⟨⟨Z906,(R Z6998 u92 92),Z906,Z906⟩,Z2050,(R u49 Z2902 49),(R Z5099 u78 78)⟩,⟨⟨Z1122,(R (R (R Z7433 u24 24) u64 64) u128 128),Z1122,Z1122⟩,(R u43 Z2247 43),(R (R (R Z3103 u92 92) u108 108) u128 128),Z5410⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5792,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1412 u75 75),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u113 Z2614 113),(R Z4156 u78 78)⟩,⟨⟨(R Z455 u75 75),Z6074,(R Z455 u75 75),(R Z455 u75 75)⟩,(R Z1884 u108 108),Z2781,Z4668⟩,⟨⟨Z970,(R (R (R Z7136 u64 64) u92 92) u128 128),Z970,Z970⟩,Z2066,Z2965,(R Z5161 u78 78)⟩,⟨⟨Z1141,(R (R Z7485 u64 64) u128 128),Z1141,Z1141⟩,(R u109 Z2327 109),Z3191,Z5494⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5816,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R Z7850 u64 64) u128 128),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,Z2661,(R Z4186 u78 78)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R Z6546 u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,Z1956,Z2821,Z4698⟩,⟨⟨Z1009,(R (R Z7249 u31 31) u92 92),Z1009,Z1009⟩,(R Z2098 u72 72),Z2992,(R Z5183 u78 78)⟩,⟨⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R Z7570 u24 24) u31 31),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R Z3258 u111 111) u128 128),Z5621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1321,(R (R (R (R Z7666 u24 24) u31 31) u64 64) u128 128),Z1321,Z1321⟩,(R u49 Z2523 49),Z3560⟩,⟨⟨(R u8 Z261 8),Z5838,(R u8 Z261 8),(R u8 Z261 8)⟩,Z1780,(R u113 Z2718 113),Z4484⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R Z6937 u30 30),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,(R Z2021 u167 167),Z2873,(R Z5080 u78 78)⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,(R u43 Z2212 43),(R u107 Z3042 107),Z5351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1360,Z1360⟩,(R u113 Z2555 113),Z3810⟩,⟨⟨(R u79 Z344 79),Z5860,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1853,Z2768,Z4624⟩,⟨⟨Z927,(R Z7010 u31 31),Z927,Z927⟩,Z2054,(R u113 Z2934 113),(R Z5121 u78 78)⟩,⟨⟨Z1126,(R (R Z7443 u64 64) u128 128),Z1126,Z1126⟩,(R u45 Z2310 45),(R u45 (R u29 Z3115 29) 45),Z5438⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5798,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1420 32),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2633,(R Z4166 u78 78)⟩,⟨⟨Z476,(R Z6310 u92 92),Z476,Z476⟩,Z1890,Z2787,Z4675⟩,⟨⟨(R Z985 u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,Z2076,Z2976,(R Z5168 u78 78)⟩,⟨⟨Z1146,(R (R Z7500 u64 64) u128 128),Z1146,Z1146⟩,(R u109 Z2358 109),(R Z3206 u128 128),Z5499⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5820,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u49 (R u1 Z1688 1) 49),Z2667,Z4290⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z6638,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,Z1973,(R Z2835 u87 87),Z4702⟩,⟨⟨(R (R Z1015 u24 24) u148 148),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z1015 u24 24) u148 148),(R (R Z1015 u24 24) u148 148)⟩,(R u45 (R u43 Z2103 43) 45),Z2996,(R Z5187 u78 78)⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2505 49),(R Z3263 u111 111),Z5627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5681,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1329 u30 30) u154 154),(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R Z1329 u30 30) u154 154),(R (R Z1329 u30 30) u154 154)⟩,(R u49 Z2527 49),Z3635⟩,⟨⟨Z283,Z5842,Z283,Z283⟩,(R u43 Z1789 43),(R u113 Z2726 113),Z4495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6961 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2032,Z2882,(R Z5085 u78 78)⟩,⟨⟨(R Z1091 u87 87),(R (R Z7410 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 Z2223 43),(R (R Z3074 u64 64) u188 188),Z5396⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5700,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1383 u31 31) u155 155),(R (R Z7744 u31 31) u92 92),(R (R Z1383 u31 31) u155 155),(R (R Z1383 u31 31) u155 155)⟩,Z2574,Z3849⟩,⟨⟨(R u8 Z360 8),Z5864,(R u8 Z360 8),(R u8 Z360 8)⟩,Z1866,Z2772,Z4636⟩,⟨⟨Z933,(R (R Z7036 u64 64) u128 128),Z933,Z933⟩,(R u8 Z2058 8),Z2947,(R Z5126 u78 78)⟩,⟨⟨Z1133,(R Z7457 u30 30),Z1133,Z1133⟩,(R u109 Z2315 109),(R u109 Z3134 109),Z5478⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5805,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1431 32),(R (R Z7831 u64 64) u128 128),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2643,(R Z4171 u78 78)⟩,⟨⟨(R u76 Z488 76),(R (R Z6454 u24 24) u92 92),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u109 Z1924 109),(R u23 Z2797 23),Z4680⟩,⟨⟨Z991,Z7200,Z991,Z991⟩,Z2081,Z2984,(R Z5174 u78 78)⟩,⟨⟨(R u23 Z1164 23),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 (R u43 Z2383 43) 45),(R Z3210 u128 128),Z5503⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5825,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u113 (R u65 Z1723 65) 113),Z2674,Z4350⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,Z1982,Z2840,Z4706⟩,⟨⟨Z1022,(R (R Z7291 u64 64) u128 128),Z1022,Z1022⟩,(R u109 (R u107 Z2140 107) 109),(R u43 Z3005 43),(R Z5191 u78 78)⟩,⟨⟨Z1284,(R (R Z7629 u64 64) u128 128),Z1284,Z1284⟩,(R u113 Z2509 113),Z3328,Z5638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1340,(R Z7682 u24 24),Z1340,Z1340⟩,(R u49 Z2531 49),Z3756⟩,⟨⟨(R Z296 u72 72),Z5846,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u107 Z1819 107),Z2743,Z4592⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6973 u24 24) u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2046 u111 111),Z2889,(R Z5095 u78 78)⟩,⟨⟨Z1101,(R (R Z7424 u24 24) u92 92),Z1101,Z1101⟩,(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111),Z3080,Z5406⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u113 Z2603 113),(R Z4138 u78 78)⟩,⟨⟨(R u1 Z414 1),Z5868,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1875,Z2777,Z4648⟩,⟨⟨(R u23 Z942 23),(R Z7095 u24 24),(R u23 Z942 23),(R u23 Z942 23)⟩,(R u8 Z2062 8),Z2958,(R Z5134 u78 78)⟩,⟨⟨Z1137,(R (R Z7473 u64 64) u128 128),Z1137,Z1137⟩,(R u109 Z2323 109),(R u109 Z3145 109),Z5485⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5809,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157),(R (R Z7839 u64 64) u128 128),(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157)⟩,Z2649,(R Z4178 u78 78)⟩,⟨⟨(R u76 Z501 76),(R Z6494 u92 92),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1939,Z2815,Z4692⟩,⟨⟨Z998,(R Z7238 u92 92),Z998,Z998⟩,Z2089,Z2988,(R Z5179 u78 78)⟩,⟨⟨Z1240,(R (R Z7551 u64 64) u128 128),Z1240,Z1240⟩,(R (R (R Z2456 u46 46) u64 64) u176 176),(R (R (R Z3236 u31 31) u64 64) u191 191),Z5593⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5829,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1754,Z2678,Z4446⟩,⟨⟨(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142)⟩,Z1990,Z2852,Z4716⟩,⟨⟨Z1031,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1031,Z1031⟩,(R (R Z2176 u46 46) u170 170),(R u43 Z3016 43),Z5321⟩,⟨⟨(R Z1305 u93 93),(R (R (R Z7643 u24 24) u30 30) u92 92),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u113 Z2513 113),Z3380,Z5644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16847 ok16847)
