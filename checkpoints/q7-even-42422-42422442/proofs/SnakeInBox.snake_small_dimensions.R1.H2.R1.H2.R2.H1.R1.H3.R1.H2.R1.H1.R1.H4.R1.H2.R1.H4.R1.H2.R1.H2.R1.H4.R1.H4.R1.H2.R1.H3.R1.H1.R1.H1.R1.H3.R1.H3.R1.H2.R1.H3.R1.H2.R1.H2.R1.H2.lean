import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135030264486920288) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 8265096220299510841420) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465229) (lf 8707800028486463782924) (lf 5436465229) (lf 5436465229)) (node (lf 136905641205973) (lf 104466221613116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13490266249) (lf 1135020364117164060) (lf 13490266249) (lf 13490266249)) (node (lf 101717107859607) (lf 1098994317488193556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 101165002326036) (lf 1007709) (lf 1007709)) (lf 1139548160517701820)) (node (node (lf 5704491029) (lf 8264916056523206393896) (lf 5704491029) (lf 5704491029)) (node (lf 12953575613) (lf 1071971067906121808) (lf 12953575613) (lf 12953575613)) (node (lf 1990887) (lf 1062963872007028816) (lf 1990887) (lf 1990887)) (lf 3375445)) (node (node (lf 352291) (lf 112163072426060) (lf 352291) (lf 352291)) (node (lf 1044949476249747652) (lf 127552476479496) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846250155) (lf 8560136018197622521894) (lf 16846250155) (lf 16846250155)) (lf 900827138461597726))) (node (node (node (lf 7158066364012550996100) (lf 918826688060915740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 9372062998708729348180) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206733) (lf 8707601871202370748430) (lf 15101206733) (lf 15101206733)) (node (lf 17114783975) (lf 127556100358206) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155085) (lf 8264898036627138740254) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 950360687451242532) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 765702107344224292) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 12416376981) (lf 1135012670488936488) (lf 12416376981) (lf 12416376981)) (node (lf 97926681115941660810297348) (lf 6272523563778688778248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 8781397866791225835556) (lf 15906709733) (lf 15906709733)) (lf 3162467)) (node (node (lf 127005875298439) (lf 1144030865799495764) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 738678309214519308) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 8707664936990316838954) (lf 139104127393965) (lf 139104127393965)) (lf 927848737165393964))) (node (node (node (lf 11074183301) (lf 12886392860) (lf 11074183301) (lf 11074183301)) (node (lf 1581229) (lf 950349690724188172) (lf 1581229) (lf 1581229)) (node (lf 134705007206549) (lf 9003074035555431710734) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437688) (lf 129757942218856) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 918828891447050372) (lf 918839887703670814) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819259563) (lf 1062965521677123622) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 11141382182) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 1269907) (lf 105565331488812) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 10738532360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 8707691955289546227748) (lf 16577847527) (lf 16577847527)) (lf 3506553)) (node (node (lf 57728185999369) (lf 1135019269169315916) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510062301325) (lf 7674584201973245181964) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877774) (lf 114360618450986) (lf 131407344877774) (lf 131407344877774)) (lf 109964250579016))) (node (node (node (lf 1122313) (lf 918844280247222300) (lf 1122313) (lf 1122313)) (node (lf 7852154901) (lf 14161117196) (lf 7852154901) (lf 7852154901)) (node (lf 2023635) (lf 8707601874500905631764) (lf 2023635) (lf 2023635)) (lf 68727329366077)) (node (node (lf 14027071631) (lf 8265069173412979130398) (lf 14027071631) (lf 14027071631)) (node (lf 16980123837) (lf 950367286131720252) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 936849888300892216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227973)) (node (node (lf 8191210140627843104918) (lf 8265042159511796252716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 93467615510536) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 114360215797796) (lf 128108474212521) (lf 128108474212521)) (lf 3539327)) (node (node (lf 8560118005452542083208) (lf 1144052856703139964) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465358) (lf 97865930522636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 9003074055346641010738) (lf 16443662515) (lf 16443662515)) (lf 1144024269602144328)))) (node (node (node (node (lf 1138821) (lf 1144052856904466556) (lf 1138821) (lf 1138821)) (node (lf 15906218155) (lf 9150593979034708475980) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 127552744914956) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135043461982863572) (lf 8560226102284798001212) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2885787659) (lf 1135023662652096540) (lf 2885787659) (lf 2885787659)) (node (lf 105015642742935) (lf 122607493185586) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007643) (lf 103364025614356) (lf 1007643) (lf 1007643)) (lf 14093884496544902529118)) (node (node (lf 1237015) (lf 105565331456040) (lf 1237015) (lf 1237015)) (node (lf 12953559225) (lf 15571083368) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1099005863165591656) (lf 1925315) (lf 1925315)) (lf 3490133)) (node (node (lf 1466531) (lf 136352328237176) (lf 1466531) (lf 1466531)) (node (lf 1044949476249731208) (lf 130851011411976) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742797) (lf 8707745999584586399782) (lf 7315742797) (lf 7315742797)) (lf 1008895937332641822))) (node (node (node (lf 2483101701) (lf 1116985074618007580) (lf 2483101701) (lf 2483101701)) (node (lf 4228210727) (lf 9372081019704308629600) (lf 4228210727) (lf 4228210727)) (node (lf 1745107) (lf 93468018163726) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 8781713136357328388164) (lf 2039929) (lf 2039929))) (node (node (lf 9887797112474035109892) (lf 7379472335485979164702) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16711688377) (lf 1004407181514620964) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956932425629850) (lf 936838893184614436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913)) (node (node (lf 12416458901) (lf 8265042157312772997160) (lf 12416458901) (lf 12416458901)) (node (lf 112713432342661) (lf 8707493781512778776584) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 6936741473815424745508) (lf 16443613413) (lf 16443613413)) (lf 3375473)) (node (node (lf 8486322021408760414342) (lf 1135043457754038392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 855771899526365196) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 9002839863767970807850) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 13087801526))) (node (node (node (lf 1105927) (lf 123157516910620) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 950357387305697292) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 765699907515662356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 10671480971) (lf 1116998271308333086) (lf 10671480971) (lf 10671480971)) (node (lf 855787295240175770) (lf 14966669354) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353237) (lf 882798996190953514) (lf 16980353237) (lf 16980353237)) (lf 3473695)) (node (node (lf 10478164980977407000588) (lf 1116992774689718316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4899528711) (lf 8707601867903835865096) (lf 4899528711) (lf 4899528711)) (node (lf 15503777959) (lf 7231970443788607258660) (lf 15503777959) (lf 15503777959)) (lf 3391869)) (node (node (lf 15637749927) (lf 1117005970171428942) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 6936723446222775697420) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 134151828045866) (lf 7449976937) (lf 7449976937)) (lf 113262785462350))) (node (node (node (lf 9740205152082650513412) (lf 1117002666804314140) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825508373) (lf 950362884998135822) (lf 3825508373) (lf 3825508373)) (node (lf 1826967) (lf 91269397528596) (lf 1826967) (lf 1826967)) (lf 14020088513050138345532)) (node (node (lf 1712269) (lf 9371900839435329765406) (lf 1712269) (lf 1712269)) (node (lf 8523341855) (lf 1071960072789844028) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 12349341752) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424585)) (node (node (lf 1319071) (lf 8265060173910305767468) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485877768) (lf 101164197019656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 127554355527716) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 13087719452)) (node (node (lf 15771984011) (lf 9150503904843137646664) (lf 15771984011) (lf 15771984011)) (node (lf 114912858267791) (lf 7010609501709550452748) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 8560136028093227171896) (lf 2007157) (lf 2007157)) (lf 1135019269370642508)))) (node (node (node (node (lf 1138823) (lf 900806791724777500) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 9372081008709192351820) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858317001) (lf 130851279847436) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 127555966140476) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 1144037459110920220) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 116011631378500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 114359142055956) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 1499287) (lf 1135007172930797608) (lf 1499287) (lf 1499287)) (node (lf 565315) (lf 15839518828) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 15839002732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835)) (node (node (lf 774711505958748292) (lf 1008916279908368456) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893214411) (lf 6272532573176966791180) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 114360350015526) (lf 68726792233005) (lf 68726792233005)) (lf 1144021518340046878))) (node (node (node (lf 4630814725) (lf 105564659351580) (lf 4630814725) (lf 4630814725)) (node (lf 7449600043) (lf 1004403881100640264) (lf 7449600043) (lf 7449600043)) (node (lf 1744981) (lf 8560136005003482988558) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466033208) (lf 8781695128555888640080) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9887797121271134789636) (lf 9297933719155262193694) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12819341483) (lf 1062965521542905892) (lf 12819341483) (lf 12819341483)) (node (lf 8389402717) (lf 11007164452) (lf 8389402717) (lf 8389402717)) (lf 3195149)) (node (node (lf 101165808402580) (lf 9298077839840896450600) (lf 101165808402580) (lf 101165808402580)) (node (lf 125908377247941) (lf 81372987424776) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 93469494558756) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 22542605918217) (lf 1008916280579457096) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323595) (lf 1071944681640542220) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735119) (lf 8707709972986590625834) (lf 8523735119) (lf 8523735119)) (lf 116561320263764))) (node (node (node (lf 9597689991) (lf 109964048269340) (lf 9597689991) (lf 9597689991)) (node (lf 3825623077) (lf 1004407179904008204) (lf 3825623077) (lf 3825623077)) (node (lf 974937) (lf 1044923084413141012) (lf 974937) (lf 974937)) (lf 16980599019)) (node (node (lf 13892837519) (lf 8265042151815214858270) (lf 13892837519) (lf 13892837519)) (node (lf 1126003272882405530) (lf 14966734898) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 778319) (lf 1098971778305130538) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 1302559) (lf 918839888643194924) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 6567788562548890320904) (lf 15503843527) (lf 15503843527)) (node (lf 8121032745) (lf 9002857874867945439268) (lf 8121032745) (lf 8121032745)) (lf 3506557)) (node (node (lf 11342749833) (lf 1117009268706312276) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 6936741460621285212172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479568) (lf 101167015591986) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 123158390112352))) (node (node (node (lf 11342520455) (lf 954875276826345500) (lf 11342520455) (lf 11342520455)) (node (lf 7852236837) (lf 116009215361044) (lf 7852236837) (lf 7852236837)) (node (lf 1108007568218308758) (lf 9002776801278559600660) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 139105067180221)) (node (node (lf 936836692953890952) (lf 9298275992726942973982) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 106115691372703) (lf 14161510460) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709957996704) (lf 1062952876890751036) (lf 123709957996704) (lf 123709957996704)) (lf 3391821)) (node (node (lf 15100813471) (lf 9150539918246993887276) (lf 15100813471) (lf 15100813471)) (node (lf 110514274869385) (lf 8781496930589865377800) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 130852890460196) (lf 7315742763) (lf 7315742763)) (lf 123158389325852)) (node (node (lf 24741897609229) (lf 9298113886230101524552) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 8781496932788888633356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306045013) (lf 104465953177656) (lf 66528306045013) (lf 66528306045013)) (lf 1117005970372755534)))) (node (node (node (node (lf 1335435) (lf 774711497837576220) (lf 1335435) (lf 1335435)) (node (lf 12684992653) (lf 9150593983432754987092) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 846764700405825550) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 134153036005436) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624270987) (lf 6346436652957855711262) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 1728672) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 129752305074196) (lf 2056415) (lf 2056415)) (lf 1148553160883421374)) (node (node (lf 12282224791) (lf 927847087629516840) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 16376291444) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 6272640672762163413028) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 1026915284114751620) (lf 1135019268498227276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197963) (lf 6567707499954620760076) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 129753513033766) (lf 130307900154029) (lf 130307900154029)) (lf 105564660326444))) (node (node (node (lf 13221568645) (lf 1008900880973791260) (lf 13221568645) (lf 13221568645)) (node (lf 7449403407) (lf 14161084424) (lf 7449403407) (lf 7449403407)) (node (lf 102762974726248130400632852) (lf 103363622961166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554745) (lf 129756331606096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11610988677) (lf 1008906382693105694) (lf 11610988677) (lf 11610988677)) (node (lf 12685041819) (lf 14966620196) (lf 12685041819) (lf 12685041819)) (node (lf 6241820701) (lf 846768000148668454) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 2080612379) (lf 9298167911833444024360) (lf 2080612379) (lf 2080612379)) (node (lf 8412670172896167502018) (lf 846764700003172360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 8707664933691781955620) (lf 16040927463) (lf 16040927463)) (lf 3408249)) (node (node (lf 57727112241161) (lf 927853686309896268) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 6567779557548658819084) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485263) (lf 107763548586026) (lf 140203773485263) (lf 140203773485263)) (lf 138550680248444))) (node (node (node (lf 11208351879) (lf 123158187999260) (lf 11208351879) (lf 11208351879)) (node (lf 4094058517) (lf 1062965519932293132) (lf 4094058517) (lf 4094058517)) (node (lf 581655) (lf 6789140490831622602772) (lf 581655) (lf 581655)) (lf 2089211)) (node (node (lf 1171597) (lf 8265060166213724373022) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 1098994319904112696) (lf 8389107757) (lf 8389107757)) (node (lf 1827023) (lf 1044932980823097394) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 10551960982613777367054) (lf 1116998272247857196) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 91268592222216) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 8707745998485074772004) (lf 136904835915977) (lf 136904835915977)) (lf 3408255)) (node (node (lf 128104447385737) (lf 1135030264285593696) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 93467883945996) (lf 1695823) (lf 1695823)) (node (lf 202317522337872) (lf 103366038880306) (lf 202317522337872) (lf 202317522337872)) (lf 138551552901244))) (node (node (node (lf 1122437) (lf 1144026463994478620) (lf 1122437) (lf 1122437)) (node (lf 101717107957927) (lf 1004403881905946644) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 97866467393556) (lf 6510288969) (lf 6510288969)) (lf 139104127525053)) (node (node (lf 7748434236364146507923) (lf 7379472340983537303592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 14966833214) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 12751994942) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 15101075617) (lf 9298167914032467279916) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035269) (lf 107761266884616) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 93469628776486) (lf 15906726059) (lf 15906726059)) (lf 100066498166814)) (node (node (lf 59926403964941) (lf 9298276015816687157320) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 7674728317161321299980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320661) (lf 9003074058645175894072) (lf 136905641320661) (lf 136905641320661)) (lf 1117009268907638868))))) (node (node (node (node (node (lf 90117) (lf 1144037461594194016) (lf 90117) (lf 90117)) (node (lf 11611234469) (lf 9150539935839179931724) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412361) (lf 8781587004781436207116) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461525) (lf 7674728343549600366652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13490266249) (lf 1144027563506122780) (lf 13490266249) (lf 13490266249)) (node (lf 135802102669479) (lf 14161182740) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007699) (lf 8560136008302017871892) (lf 1007699) (lf 1007699)) (lf 9335178535360133824700)) (node (node (lf 14295408787) (lf 9150359772062875484200) (lf 14295408787) (lf 14295408787)) (node (lf 12953575609) (lf 14966980688) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1071971071261786192) (lf 1892547) (lf 1892547)) (lf 3391829)) (node (node (lf 1351843) (lf 113262584053838) (lf 1351843) (lf 1351843)) (node (lf 936859236700815496) (lf 8781713103371979554824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772246187) (lf 8781496947082539794470) (lf 15772246187) (lf 15772246187)) (lf 918841536971112478))) (node (node (node (lf 1089541) (lf 927833887449874460) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 9372081013107238862932) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 6936723447322287325198) (lf 15101206729) (lf 15101206729)) (node (lf 17114783927) (lf 129755123646526) (lf 17114783927) (lf 17114783927))) (node (node (lf 42333143932939) (lf 9297915704756752678942) (lf 42333143932939) (lf 42333143932939)) (node (lf 136901614297257) (lf 1004403882979688484) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056395) (lf 801730904363253796) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 12416458903) (lf 1144019869743693864) (lf 12416458903) (lf 12416458903)) (node (lf 97926681115943859833552900) (lf 6936606350433440595976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 91270471270436) (lf 16443580645) (lf 16443580645)) (lf 3211625)) (node (node (lf 819747502366670982) (lf 1117015865104990304) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928820162629) (lf 747685508469276684) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 9002812842170206535722) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1135014320024813612))) (node (node (node (lf 13221666949) (lf 109963377180700) (lf 13221666949) (lf 13221666949)) (node (lf 1581225) (lf 1004392886252634124) (lf 1581225) (lf 1581225)) (node (lf 134704470204565) (lf 129751902421006) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521933496) (lf 130857453863016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171471) (lf 927847086958428190) (lf 1171471) (lf 1171471)) (node (lf 12819194011) (lf 1004406082405629994) (lf 12819194011) (lf 12819194011)) (node (lf 15101305037) (lf 801734202898137130) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 1269899) (lf 918834391085056044) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 6272631650169745866760) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9002839860469435924516) (lf 16040911047) (lf 16040911047)) (lf 3187075)) (node (node (lf 11342766245) (lf 1144026468424073292) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 8560027917512914272268) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663182) (lf 127554758180906) (lf 139654017663182) (lf 139654017663182)) (lf 112163072270412))) (node (node (node (lf 1188972292462395396) (lf 927851479636181020) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4094107685) (lf 14966423564) (lf 4094107685) (lf 4094107685)) (node (lf 1728663) (lf 9002749779680795328532) (lf 1728663) (lf 1728663)) (lf 14020088513050675347548)) (node (node (lf 1712271) (lf 8265096195010743402526) (lf 1712271) (lf 1712271)) (node (lf 16980091053) (lf 1004417078730031164) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 1044936279357980728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293509)) (node (node (lf 8191210140627843104910) (lf 9150485875051465343020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 8560090965708674318344) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 8707908128071660404772) (lf 136904835670185) (lf 136904835670185)) (lf 107212987154460)) (node (node (lf 10994736873683535806474) (lf 7600977402648716738632) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 8707691942095406694412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 129754318340146) (lf 16577880243) (lf 16577880243)) (lf 954875282128011340)))) (node (node (node (node (lf 1204357) (lf 756691601501437980) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 9298167931624653324364) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448841) (lf 8781713105571002810380) (lf 5436448841) (lf 5436448841)) (node (lf 1117027414004498644) (lf 8781587031169715273788) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2885804043) (lf 1144030862041055260) (lf 2885804043) (lf 2885804043)) (node (lf 135802505322663) (lf 122607895838776) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 104463537258516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902398014)) (node (node (lf 1237139) (lf 900819992307105832) (lf 1237139) (lf 1237139)) (node (lf 12953559201) (lf 1099008065611399276) (lf 12953559201) (lf 12953559201)) (node (lf 1925283) (lf 15570567272) (lf 1925283) (lf 1925283)) (lf 3539285)) (node (node (lf 1351717) (lf 138551351492732) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 134149546344456) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 107763280150566) (lf 8389501005) (lf 8389501005)) (lf 1008913529518686238))) (node (node (node (lf 4630585349) (lf 1134999473395925020) (lf 4630585349) (lf 4630585349)) (node (lf 2886000655) (lf 1004380791356112904) (lf 2886000655) (lf 2886000655)) (node (lf 1728707) (lf 6936804512115580141582) (lf 1728707) (lf 1728707)) (node (lf 66528306077753) (lf 129755526299716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797121270128132100) (lf 7527046288075924013086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16711622825) (lf 950373881590972452) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 1044925284241702948) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 12416360585) (lf 9298059825442386935848) (lf 12416360585) (lf 12416360585)) (node (lf 125908377215173) (lf 76974940848136) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 7674611236765148987428) (lf 15906676933) (lf 15906676933)) (lf 3408241)) (node (node (lf 1035927981061849222) (lf 918844288031883336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 882793497290637324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 101166478721066) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 109964250497096))) (node (node (node (lf 1006706695) (lf 136351656640540) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 950362884863918092) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 801728704534691860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523849851) (lf 134156257230956) (lf 8523849851) (lf 8523849851))) (node (node (lf 13892706443) (lf 1135012669817847838) (lf 13892706443) (lf 13892706443)) (node (lf 1126004373065187498) (lf 950373882530496562) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353229) (lf 936842191719497770) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 10478164998020038606868) (lf 1135007173199233068) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893181639) (lf 8781388844198808289288) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 7674692301558441803812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 128105521160359) (lf 1135020368680943694) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629901) (lf 8707610877302113878028) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976913) (lf 6936804531906789441586) (lf 7449976913) (lf 7449976913)) (lf 116561118781524))) (node (node (node (lf 1188989886728839174) (lf 1135017065582231580) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7852204069) (lf 1044957718626762766) (lf 7852204069) (lf 7852204069)) (node (lf 2023623) (lf 6567806583544469602324) (lf 2023623) (lf 2023623)) (lf 14020088509751603462204)) (node (node (lf 1319049) (lf 9150593953745941037086) (lf 1319049) (lf 1319049)) (node (lf 12953575607) (lf 1071972722408276028) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 882808891795603516) (lf 123709958095056) (lf 123709958095056)) (lf 3457353)) (node (node (lf 12953329823) (lf 9298077842039919706156) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527527676485861384) (lf 7231970428395444469768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 8781713118765142343716) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 12886237212)) (node (node (lf 1053936882281627786) (lf 9371864833728054919240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 7231970430594467725324) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159701) (lf 8707709980683172020280) (lf 66528306159701) (lf 66528306159701)) (lf 1144026468625399884)))) (node (node (node (node (lf 1204359) (lf 918821190502694940) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 9371900865823608832078) (lf 12684992677) (lf 12684992677)) (node (lf 123709085573325) (lf 134149814779916) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 8781713131959281877052) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624254603) (lf 1135043453861691420) (lf 13624254603) (lf 13624254603)) (node (lf 9076626847213796245654) (lf 129756533358700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 127553281785876) (lf 2056413) (lf 2056413)) (lf 1148555360443678942)) (node (node (lf 10671546515) (lf 1144014372185554984) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 15973638254) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1099009161700474990) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1026915284316102818) (lf 1135017069474971720) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15772262603) (lf 6936615359831718608908) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 8781695105466144456742) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 105564391890984))) (node (node (node (lf 9463472261) (lf 900814488306286620) (lf 9463472261) (lf 9463472261)) (node (lf 7449436175) (lf 1004417075240370184) (lf 7449436175) (lf 7449436175)) (node (lf 64327135043605) (lf 8707709957593427836942) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543862660726840) (lf 127557308317776) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11610988683) (lf 9371720695450234617886) (lf 11610988683) (lf 11610988683)) (node (lf 12819341467) (lf 1062972118612672548) (lf 12819341467) (lf 12819341467)) (node (lf 6510321693) (lf 765703206855852070) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 101165137297544) (lf 9371873823335123632168) (lf 101165137297544) (lf 101165137297544)) (node (lf 117111747289221) (lf 738678308946083848) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 6789203550022498926628) (lf 15369543845) (lf 15369543845)) (lf 3506545)) (node (node (lf 57727112241189) (lf 1117002671636545608) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 10738565132) (lf 130305886871749) (lf 130305886871749)) (node (lf 1040495) (lf 8781496949281563050026) (lf 1040495) (lf 1040495)) (lf 123157517459552))) (node (node (node (lf 10134560903) (lf 112163071557660) (lf 10134560903) (lf 10134560903)) (node (lf 3825623061) (lf 950367282910494732) (lf 3825623061) (lf 3825623061)) (node (lf 729111) (lf 1098966279941685268) (lf 729111) (lf 729111)) (lf 2072827)) (node (node (lf 927828394254614662) (lf 9298059819944828796958) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1126004372394033306) (lf 950373882933149752) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1040479) (lf 11409817642) (lf 1040479) (lf 1040479)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 927847087897952300) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 6936723444023752441864) (lf 13893165191) (lf 13893165191)) (node (lf 7047028777) (lf 103365099356196) (lf 7047028777) (lf 7047028777)) (lf 3539325)) (node (node (lf 15637749925) (lf 1135023667215827028) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 7674611223571009454092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522370664) (lf 8560136024794692288562) (lf 202317522370664) (lf 202317522370664)) (lf 136352328081528))) (node (node (node (lf 13490004103) (lf 1008918473160097820) (lf 13490004103) (lf 13490004103)) (node (lf 7852236821) (lf 122606285127700) (lf 7852236821) (lf 7852236821)) (node (lf 6510288981) (lf 93468420816916) (lf 6510288981) (lf 6510288981)) (lf 139104664527069)) (node (node (lf 10403094675) (lf 9372080983420424912926) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117047) (lf 14966816828) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 1071960076145508412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 123708011454623) (lf 9298113870836938735660) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035271) (lf 103363220307976) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 134151425392676) (lf 16040960235) (lf 16040960235)) (lf 138551552344092)) (node (node (lf 59926403964965) (lf 9150593976835685220424) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 9002857861673805905932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131093) (lf 9002947957855609290808) (lf 8121131093) (lf 8121131093)) (lf 1135020368882270286)))) (node (node (node (node (lf 1597579) (lf 100066832744476) (lf 1597579) (lf 1597579)) (node (lf 15906349229) (lf 9298167936022699835476) (lf 15906349229) (lf 15906349229)) (node (lf 15101206735) (lf 1071944681774759950) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 8707746012778725933118) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 819747501761691678) (lf 11476885643) (lf 11476885643)) (node (lf 8120639529) (lf 1826976) (lf 8120639529) (lf 8120639529)) (node (lf 1826971) (lf 130851816718356) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 12282159239) (lf 954868685393788968) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 16376389748) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 6936723459416915230756) (lf 7315693637) (lf 7315693637)) (lf 3473761)) (node (node (lf 10847144904496058220550) (lf 1008922876978135124) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772246155) (lf 6789068428839538032652) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 130853024677926) (lf 139104127590605) (lf 139104127590605)) (lf 105564659540012))) (node (node (node (lf 10000375941) (lf 1116987273641295900) (lf 10000375941) (lf 10000375941)) (node (lf 7449600015) (lf 14966390792) (lf 7449600015) (lf 7449600015)) (node (lf 102762974726246480931749908) (lf 8707745986390446866446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775456441) (lf 130855843250256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13758472325) (lf 1116992773750194206) (lf 13758472325) (lf 13758472325)) (node (lf 16845873331) (lf 1004403883113906214) (lf 16845873331) (lf 16845873331)) (node (lf 8389369933) (lf 1044926383753330726) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 10671579283) (lf 9371954888128416448552) (lf 10671579283) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 936836692550746120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 9002812838871671652388) (lf 16577798375) (lf 16577798375)) (lf 3424633)) (node (node (lf 31338833158153) (lf 954875284074168396) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 6789140486433576091660) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452495) (lf 8560226092389193351210) (lf 140203773452495) (lf 140203773452495)) (lf 138551552819324))) (node (node (node (lf 11208417415) (lf 136352327729180) (lf 11208417415) (lf 11208417415)) (node (lf 7852236851) (lf 1062972117002059788) (lf 7852236851) (lf 7852236851)) (node (lf 974871) (lf 6936714443421567451156) (lf 974871) (lf 974871)) (lf 2056435)) (node (node (lf 10805698697) (lf 9150503881753393463326) (lf 10805698697) (lf 10805698697)) (node (lf 8389107741) (lf 14161477688) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 1098976176351641650) (lf 2089183) (lf 2089183)) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 1135012670757371948) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 40136939708425) (lf 6936741458422261956616) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 8560226089090658467876) (lf 136904835915945) (lf 136904835915945)) (lf 3441023)) (node (node (lf 12416524425) (lf 1144037463540351072) (lf 12416524425) (lf 12416524425)) (node (lf 61028331806735) (lf 6789203536828359393292) (lf 61028331806735) (lf 61028331806735)) (node (lf 202317388120144) (lf 104465550524466) (lf 202317388120144) (lf 202317388120144)) (lf 139650862964862))) (node (node (node (lf 13490004101) (lf 954876376337989660) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957911) (lf 950362885400789012) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 6936804515414115024916) (lf 8120967257) (lf 8120967257)) (lf 1139548161054703836)) (node (node (lf 1220629) (lf 7527046293573482151976) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1062965523690389572) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 936856485370658884) (lf 1876163) (lf 1876163)) (lf 3440975)) (node (node (lf 15101075617) (lf 9371954890327439704108) (lf 15101075617) (lf 15101075617)) (node (lf 114912455598217) (lf 8560226073697495678984) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 8560090982201348735014) (lf 16846282987) (lf 16846282987)) (lf 107214598815774)) (node (node (lf 33538124849165) (lf 9372081006510169096264) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 8707745985290935238668) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 129754720993336) (lf 139104664576213) (lf 139104664576213)) (lf 1135023667417153620))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144037463741677664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684992683) (lf 9298113888429124780108) (lf 12684992683) (lf 12684992683)) (node (lf 5436465225) (lf 114358605185036) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513108) (lf 8560172059089269456956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1138699) (lf 1008922871206674460) (lf 1138699) (lf 1138699)) (node (lf 105015642841255) (lf 14966489108) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 8707709960891962720276) (lf 1007691) (lf 1007691)) (lf 1139544861982818492)) (node (node (lf 14295408773) (lf 9297933724652820332584) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389089) (lf 1062977069569114216) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892515) (lf 13959954512) (lf 1892515) (lf 1892515)) (lf 3424597)) (node (node (lf 1368227) (lf 116561118937172) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 9003074032256896827400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 103365233573926) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 927848736225869854))) (node (node (node (lf 872488965) (lf 954855485616750620) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 9298276029010826690656) (lf 130304812884109) (lf 130304812884109)) (node (lf 1008921229322191048) (lf 8560036925811680657422) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 134153170223166) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 819749700784979998) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 950362886474530852) (lf 16711622839) (lf 16711622839)) (node (lf 1663131) (lf 828752502127525924) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 12416376969) (lf 7527172394363048755240) (lf 12416376969) (lf 12416376969)) (node (lf 117111747322053) (lf 7231754255613330292744) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 6567806592340562624548) (lf 15638241477) (lf 15638241477)) (lf 3309929)) (node (node (lf 1035927981128999074) (lf 1135030263614505056) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388872717) (lf 765699906978791436) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 97867943788586) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1144021519279570988))) (node (node (node (lf 13221798021) (lf 112162400469020) (lf 13221798021) (lf 13221798021)) (node (lf 12886311080) (lf 950350790235832332) (lf 12886311080) (lf 12886311080)) (node (lf 1098999269653364932) (lf 738678309751390228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708339384) (lf 134155988795496) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 43432789794827) (lf 954868684722700318) (lf 43432789794827) (lf 43432789794827)) (node (lf 16845889707) (lf 1062972119015325738) (lf 16845889707) (lf 16845889707)) (node (lf 16980386013) (lf 828755800662409258) (lf 16980386013) (lf 16980386013)) (lf 3359007)) (node (node (lf 33537051025421) (lf 954863188104085548) (lf 33537051025421) (lf 33537051025421)) (node (lf 5302198343) (lf 6936714436824497684488) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 12416524455) (lf 954876383585796174) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 8707601870102859120652) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017630414) (lf 129753781469226) (lf 139654017630414) (lf 139654017630414)) (lf 112163273834572))) (node (node (node (lf 1188989884648439812) (lf 954873077803057180) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4094107669) (lf 1004392886386851854) (lf 4094107669) (lf 4094107669)) (node (lf 1827015) (lf 90169885884436) (lf 1827015) (lf 1827015)) (lf 14020088513050675347516)) (node (node (lf 1155209) (lf 9150539910550412492830) (lf 1155209) (lf 1155209)) (node (lf 138551351550124) (lf 1062965523153518652) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457348696) (lf 1062950677867495480) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342661)) (node (node (lf 8191210140627843072142) (lf 9298059827641410191404) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 8707664918298619166728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425608) (lf 8781695104366632828964) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 92369915805724)) (node (node (lf 11611234443) (lf 7822338331533634011208) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 9002839847275296391180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 130853829984306) (lf 16846315699) (lf 16846315699)) (lf 954875284275494988)))) (node (node (node (node (lf 1335429) (lf 774706000279355420) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 9371954907919625748556) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 9003074034455920082956) (lf 6510223437) (lf 6510223437)) (node (lf 1135041812513980628) (lf 114361826410556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9597722763) (lf 1117015860944044060) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 116011094507580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 107762072190996) (lf 1827037) (lf 1827037)) (lf 14093884496544365527102)) (node (node (lf 1302679) (lf 954863187835650088) (lf 1302679) (lf 1302679)) (node (lf 12953526433) (lf 15838576723) (lf 12953526433) (lf 12953526433)) (node (lf 1990851) (lf 1071986464424575084) (lf 1990851) (lf 1990851)) (lf 3424599)) (node (node (lf 3020234789) (lf 139650863120510) (lf 3020234789) (lf 3020234789)) (node (lf 5302231115) (lf 720654015100207116) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 8560226090190170095654) (lf 8389500973) (lf 8389500973)) (lf 1116999920575774750))) (node (node (node (lf 2483134469) (lf 1144006672784883740) (lf 2483134469) (lf 2483134469)) (node (lf 7449436199) (lf 1004392885984198664) (lf 7449436199) (lf 7449436199)) (node (lf 1990867) (lf 7674674275065304383502) (lf 1990867) (lf 1990867)) (node (lf 13872496543863466164312) (lf 130855037943876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9887797121271134789642) (lf 7822194193255813709854) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1116998273120780456) (lf 1004417077119418404) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321749) (lf 1062939682751217700) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 12416458889) (lf 7822338313941447966760) (lf 12416458889) (lf 12416458889)) (node (lf 117111478853765) (lf 720654014831771656) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 8560054952304818077732) (lf 15906676901) (lf 15906676901)) (lf 3441009)) (node (node (lf 1384489) (lf 927851487286640712) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 1044923083876270092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 7231970447087142141994) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 112163273752652))) (node (node (node (lf 2617319431) (lf 138550679928860) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 1004406080392364044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 828750302298963988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114833147) (lf 134156391448686) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671480967) (lf 1144019869072605214) (lf 10671480967) (lf 10671480967)) (node (lf 1126004373065187482) (lf 1062965522482430002) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1135030266232471756) (lf 1044928582776586282) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522847)) (node (node (lf 10478164998020038606860) (lf 1144014372453990444) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503794375) (lf 90169080578056) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 8560136017098110894116) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 128104447402121) (lf 1144027567935701070) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 6567806579146423091212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 8707691962986127622194) (lf 7449944145) (lf 7449944145)) (lf 116561320345684))) (node (node (node (lf 1188989886728839172) (lf 1144024264971190300) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7852204053) (lf 1071979316391034894) (lf 7852204053) (lf 7852204053)) (node (lf 1630359) (lf 6789167512429386874900) (lf 1630359) (lf 1630359)) (lf 139105067245805)) (node (node (lf 1712265) (lf 9298167906335885885470) (lf 1712265) (lf 1712265)) (node (lf 12953575583) (lf 1071979319478042684) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714698912) (lf 936852087324147772) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490121)) (node (node (lf 15100813471) (lf 8265069181109560524844) (lf 15100813471) (lf 15100813471)) (node (lf 114912455614661) (lf 7674692286165279014920) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129196200) (lf 9003074047650059616292) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 13087801372)) (node (node (lf 1417261) (lf 8265069196502723313736) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 7674692288364302270476) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 9002857885863061717048) (lf 68727597867093) (lf 68727597867093)) (lf 954876383787122766)))) (node (node (node (node (lf 1597575) (lf 954849988058529820) (lf 1597575) (lf 1597575)) (node (lf 11611185293) (lf 9371954909019137376334) (lf 11611185293) (lf 11611185293)) (node (lf 14027448525) (lf 8707529813608332689422) (lf 14027448525) (lf 14027448525)) (node (lf 16712130803) (lf 129754989428796) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403045515) (lf 1144050653250650140) (lf 10403045515) (lf 10403045515)) (node (lf 9076653869361651826838) (lf 130856850292846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 8781713109969049321492) (lf 1810587) (lf 1810587)) (lf 1148555360443547838)) (node (node (lf 12282159251) (lf 900825489865244712) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 15973736558) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 15973220462) (lf 7315726437) (lf 7315726437)) (lf 3375457)) (node (node (lf 8412490009117514285188) (lf 954875283403079756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 8707502790911056789516) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 127554489745446) (lf 139104127639757) (lf 139104127639757)) (lf 927848736896958504))) (node (node (node (lf 10000343173) (lf 918828887084204060) (lf 10000343173) (lf 10000343173)) (node (lf 4228177935) (lf 1044957718224109576) (lf 4228177935) (lf 4228177935)) (node (lf 102762974726248130400632900) (lf 8781496933888400261134) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496542763149099064) (lf 8781713142954398154832) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 13758472331) (lf 105565331374110) (lf 13758472331) (lf 13758472331)) (node (lf 16845889725) (lf 1071979317867429924) (lf 16845889725) (lf 16845889725)) (node (lf 6241820749) (lf 801732003874881574) (lf 6241820749) (lf 6241820749)) (lf 3293453)) (node (node (lf 101165808402568) (lf 8265096200508301541416) (lf 101165808402568) (lf 101165808402568)) (node (lf 125907840311429) (lf 747685508200841224) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 6936777502612443775012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3252619)) (node (node (lf 31338833174537) (lf 1135017070146060360) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 6125057699778824273932) (lf 112713566560397) (lf 112713566560397)) (node (lf 909391) (lf 103365502009386) (lf 909391) (lf 909391)) (lf 123158390030432))) (node (node (node (lf 11208302727) (lf 113262583201820) (lf 11208302727) (lf 11208302727)) (node (lf 7852204083) (lf 950373879980359692) (lf 7852204083) (lf 7852204083)) (node (lf 974931) (lf 10738630676) (lf 974931) (lf 974931)) (lf 17114816755)) (node (node (lf 9597722761) (lf 9371846796239801221150) (lf 9597722761) (lf 9597722761)) (node (lf 1548349) (lf 1004417078461595704) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 828760198708920370) (lf 778271) (lf 778271)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 954868685662224428) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503777927) (lf 8707610875103090622472) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 104464611000356) (lf 66527500509225) (lf 66527500509225)) (lf 3359103)) (node (node (lf 101716168319113) (lf 1144030866470584404) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 8560054939110678544396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479568) (lf 8707709977384637136946) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 136352529645688))) (node (node (node (lf 13490004103) (lf 1117004865827602460) (lf 13490004103) (lf 13490004103)) (node (lf 7852040213) (lf 1004392886789505044) (lf 7852040213) (lf 7852040213)) (node (lf 5973385289) (lf 7674647256766074994708) (lf 5973385289) (lf 5973385289)) (lf 139104664527037)) (node (node (lf 12013707411) (lf 819749701456068648) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 1071979319612260414) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 1098981673909780540) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 1581217) (lf 9371900847131911159852) (lf 1581217) (lf 1581217)) (node (lf 114912455614601) (lf 104462731952136) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 6936741474914936373286) (lf 16846266603) (lf 16846266603)) (lf 139651063988252)) (node (node (lf 33538124898317) (lf 9298167929425630068808) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 103363488743436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566549) (lf 114361557975096) (lf 8389566549) (lf 8389566549)) (lf 1144027568137027662)))) (node (node (node (node (lf 1335443) (lf 105564390883356) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 9371954912317672259668) (lf 15906218125) (lf 15906218125)) (node (lf 123709085556937) (lf 6936714440123032567822) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 8707800055974254477374) (lf 17114783987) (lf 17114783987))) (node (node (lf 13624500363) (lf 864783498035396638) (lf 13624500363) (lf 13624500363)) (node (lf 12953526455) (lf 1004393987374891044) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 134150351650836) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 10805764245) (lf 1008911880922333224) (lf 10805764245) (lf 10805764245)) (node (lf 46734143692805) (lf 720652915320127496) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 7674593222366639472676) (lf 7315693605) (lf 7315693605)) (lf 3490145)) (node (node (lf 100616656707719) (lf 1117009268035223636) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634004080183119200394) (lf 9002677717688710758412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590573) (lf 134151559610406) (lf 139104127590573) (lf 139104127590573)) (lf 107215270019116))) (node (node (node (lf 11074117765) (lf 1135001672419213340) (lf 11074117765) (lf 11074117765)) (node (lf 12953428137) (lf 950340894631034892) (lf 12953428137) (lf 12953428137)) (node (lf 134705007206597) (lf 107761669537806) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 134154378182736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13758734477) (lf 1135007172259708958) (lf 13758734477) (lf 13758734477)) (node (lf 12684976283) (lf 950362886608748582) (lf 12684976283) (lf 12684976283)) (node (lf 6241755165) (lf 1062940782262845478) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 10671579275) (lf 9298275998224501112872) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 1044923083607834632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 97867541135396) (lf 15638257863) (lf 15638257863)) (lf 3449251)) (node (node (lf 57728185999397) (lf 1008918479602712652) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 6936714439023520940044) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983758) (lf 8707800044979138199594) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 139651064447102))) (node (node (node (lf 13356032135) (lf 138551351017500) (lf 13356032135) (lf 13356032135)) (node (lf 3422855189) (lf 1071979316256817164) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038938879508502) (lf 7674584206371291693076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056427)) (node (node (lf 1171593) (lf 9298077834343338311710) (lf 1171593) (lf 1171593)) (node (lf 68723570745373) (lf 14966784056) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826975) (lf 11946688562) (lf 1826975) (lf 1826975)) (lf 3178821)) (node (node (lf 87421577519247) (lf 1144019870012129324) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874309) (lf 7674611221371986198536) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 8707800041680603316260) (lf 128108608430249) (lf 128108608430249)) (lf 3473791)) (node (node (lf 15637881001) (lf 1135043458425127032) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465414) (lf 8707664920497642422284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 9002947954557074407474) (lf 16577896691) (lf 16577896691)) (lf 139651064529022))) (node (node (node (lf 1384585) (lf 1008919572671741980) (lf 1384585) (lf 1384585)) (node (lf 135802102669491) (lf 1004406080929234964) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 8707691946493453205524) (lf 8120901705) (lf 8120901705)) (lf 1139548161054703804)) (node (node (lf 46731190509587) (lf 7600833269868454576168) (lf 46731190509587) (lf 46731190509587)) (node (lf 1144019871287656606) (lf 14161576004) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876131) (lf 1062957274937262148) (lf 1876131) (lf 1876131)) (lf 3457359)) (node (node (lf 303139) (lf 9298276000423524368428) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 114358336749576) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 7674674288259443916838) (lf 16040943819) (lf 16040943819)) (lf 105564056305694)) (node (node (lf 59927477723173) (lf 7822347340931912024140) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523156041) (lf 107761535320076) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028069) (lf 134152767569976) (lf 139104933028069) (lf 139104933028069)) (lf 1144030866671910996))))) (node (node (node (node (node (lf 1106053) (lf 1135043458626453624) (lf 1106053) (lf 1106053)) (node (lf 11611234445) (lf 9371900864724097204300) (lf 11611234445) (lf 11611234445)) (node (lf 6510223439) (lf 8707908114877520871436) (lf 6510223439) (lf 6510223439)) (node (lf 1135043461982863588) (lf 107764756545596) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1006739467) (lf 1117009263874179100) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418983) (lf 122606553661476) (lf 135801968418983) (lf 135801968418983)) (node (lf 614427) (lf 9002857866071852417044) (lf 614427) (lf 614427)) (lf 2089087)) (node (node (lf 116558232961156) (lf 9371720700947792756776) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575585) (lf 15570985064) (lf 12953575585) (lf 12953575585)) (node (lf 1990891) (lf 1062977066146562152) (lf 1990891) (lf 1990891)) (lf 3473749)) (node (node (lf 1400995) (lf 123158188703840) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747592) (lf 129751499767816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 104464745218086) (lf 1941613) (lf 1941613)) (lf 954870333990141982))) (node (node (node (lf 1409359877) (lf 1008898681950502940) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 9372063005305799114848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 6936741461720796839950) (lf 696403) (lf 696403)) (node (lf 9372063017957968363702) (lf 114362363281476) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9887652997285959254020) (lf 864785697058684958) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953526441) (lf 1004406082002976804) (lf 12953526441) (lf 12953526441)) (node (lf 2056347) (lf 846766900637040676) (lf 2056347) (lf 2056347)) (lf 3211529)) (node (node (lf 10805747849) (lf 7822320299542938452008) (lf 10805747849) (lf 10805747849)) (node (lf 125907840344261) (lf 7674476113383164837896) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 6789167521225479897124) (lf 15638241445) (lf 15638241445)) (lf 3342701)) (node (node (lf 1035920284480454790) (lf 1144037462869262432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162573) (lf 846764700271607820) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 8707691958588081111082) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 12886392995))) (node (node (node (lf 7231862348606289805445) (lf 116560447045660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 1004396184787566604) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 747685509006147604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905574121656) (lf 9003083094431732973676) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 5301854223) (lf 1008911880251244574) (lf 5301854223) (lf 5301854223)) (node (lf 12013887643) (lf 14161362986) (lf 12013887643) (lf 12013887643)) (node (lf 14832804045) (lf 846770199171924010) (lf 14832804045) (lf 14832804045)) (lf 3408159)) (node (node (lf 33537050976269) (lf 1008906383632629804) (lf 33537050976269) (lf 33537050976269)) (node (lf 6912811079) (lf 7231862342004387381256) (lf 6912811079) (lf 6912811079)) (node (lf 16577781927) (lf 7010609514903689986084) (lf 16577781927) (lf 16577781927)) (lf 3375485)) (node (node (lf 11342766217) (lf 1008919579114340430) (lf 11342766217) (lf 11342766217)) (node (lf 121509793800333) (lf 90169349013516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983758) (lf 130853293113386) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 113262583898190))) (node (node (node (lf 9740205152082650513412) (lf 1008916274136809500) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852236857) (lf 1004403881503293454) (lf 7852236857) (lf 7852236857)) (node (lf 2023647) (lf 8560036929110215540756) (lf 2023647) (lf 2023647)) (lf 14020088513050675216444)) (node (node (lf 1319053) (lf 9298113863140357341214) (lf 1319053) (lf 1319053)) (node (lf 1564735) (lf 1062972120223285308) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1098979474886524984) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408201)) (node (node (lf 8191210140077751713934) (lf 9371846803936382615596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527523827993837576) (lf 8707691939896383438856) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1117020816129425576) (lf 9003056033251550101540) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 12215148572)) (node (node (lf 15772000427) (lf 8265060189303468556360) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967755) (lf 101164465455116) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 134152364916786) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008918479804039244)))) (node (node (node (node (lf 1597573) (lf 105563719712796) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 9298276018015710412876) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 129751768203276) (lf 6510223433) (lf 6510223433)) (node (lf 1135043461982748884) (lf 8781695117560772362300) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10403029131) (lf 1135030259721961500) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925158) (lf 122608164274236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 9002947938064399990804) (lf 1810643) (lf 1810643)) (lf 14093884494345342271550)) (node (node (lf 1237127) (lf 1008906383364194344) (lf 1237127) (lf 1237127)) (node (lf 869299194305118368) (lf 15839420524) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 1099008062188847212) (lf 1990819) (lf 1990819)) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 918844287360794696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167996939) (lf 6051171644292049518604) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 8781587019075087368230) (lf 7315497005) (lf 7315497005)) (lf 1135014319085289502))) (node (node (node (lf 4630618117) (lf 100067101212700) (lf 4630618117) (lf 4630618117)) (node (lf 4228210703) (lf 1004393985495842824) (lf 4228210703) (lf 4228210703)) (node (lf 1728659) (lf 7231970431693979353102) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164280) (lf 134153572876356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81000834017453136196747268) (lf 8264916051025648255006) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819341491) (lf 1044957720103157796) (lf 12819341491) (lf 12819341491)) (node (lf 6510321741) (lf 1098968479770247204) (lf 6510321741) (lf 6510321741)) (lf 3178765)) (node (node (lf 87970997764232) (lf 8265060171711282511912) (lf 87970997764232) (lf 87970997764232)) (node (lf 125907571875973) (lf 6124985639985762959368) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 8707628904894762926116) (lf 16443547845) (lf 16443547845)) (lf 3457393)) (node (node (lf 31338833174565) (lf 954873085050912840) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082885) (lf 1062937482385784844) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7674692304856976687146) (lf 1957999) (lf 1957999)) (lf 113262785380430))) (node (node (node (lf 2617368583) (lf 139650191573020) (lf 2617368583) (lf 2617368583)) (node (lf 4094107699) (lf 950363984375562252) (lf 4094107699) (lf 4094107699)) (node (lf 729159) (lf 846764700808478740) (lf 729159) (lf 729159)) (lf 16980599027)) (node (node (lf 13892706439) (lf 7822320294045380313118) (lf 13892706439) (lf 13892706439)) (node (lf 1126004373065121946) (lf 14161428530) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 794719) (lf 1062942981286101034) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 85837127663780156267462668) (lf 900825490133680172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512007) (lf 6272640657369000624136) (lf 13490512007) (lf 13490512007)) (node (lf 8121032777) (lf 8707709969688055742500) (lf 8121032777) (lf 8121032777)) (lf 3473789)) (node (node (lf 12416524453) (lf 1008922877649223764) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 6789167508031340363788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 9002839868166017318962) (lf 7315726417) (lf 7315726417)) (lf 123158188548192))) (node (node (node (lf 1122439) (lf 927853678659469340) (lf 1122439) (lf 1122439)) (node (lf 4093943829) (lf 14966439950) (lf 4093943829) (lf 4093943829)) (node (lf 2023575) (lf 6936741465019331723284) (lf 2023575) (lf 2023575)) (lf 139105067245757)) (node (node (lf 1712289) (lf 9371954882630858309662) (lf 1712289) (lf 1712289)) (node (lf 17114341567) (lf 1098994320172548156) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095008) (lf 1044938478381236284) (lf 123709958095008) (lf 123709958095008)) (lf 3375437)) (node (node (lf 12953329823) (lf 8265096202707324796972) (lf 12953329823) (lf 12953329823)) (node (lf 128106595147973) (lf 8560136001704948105224) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020815994978472) (lf 129753378816036) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 113262784528412)) (node (node (lf 33538124898341) (lf 8265096218100487585864) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717199) (lf 8707709956493916209164) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389599349) (lf 103366441533496) (lf 8389599349) (lf 8389599349)) (lf 1008919579315667022)))) (node (node (node (node (lf 1204363) (lf 1144001175226662940) (lf 1204363) (lf 1204363)) (node (lf 15906218149) (lf 9372081009808703979598) (lf 15906218149) (lf 15906218149)) (node (lf 123709085573321) (lf 747685508603494414) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114800375) (lf 130854501072956) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476787339) (lf 1144052852273938460) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 134151156957267) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 9003074038853966594068) (lf 1827019) (lf 1827019)) (lf 1148555359906676926)) (node (node (lf 10671546503) (lf 918839888374759464) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 16375513171) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 16375873652) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 1026913085091496068) (lf 1008918478931624012) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772278987) (lf 6051198665889813790732) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639725) (lf 8781713119864653971494) (lf 139104127639725) (lf 139104127639725)) (lf 105564659351587))) (node (node (node (lf 11074084997) (lf 927836086473162780) (lf 11074084997) (lf 11074084997)) (node (lf 7449600039) (lf 1062965519663857672) (lf 7449600039) (lf 7449600039)) (node (lf 102762089264516544363790356) (lf 9002857862773317533710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775554793) (lf 9003074071839315427408) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 112711552835723) (lf 954863187164561438) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685041835) (lf 14161313828) (lf 12685041835) (lf 12685041835)) (node (lf 8389369941) (lf 828753601639153702) (lf 8389369941) (lf 8389369941)) (lf 3326221)) (node (node (lf 101165808386184) (lf 9150593959243499175976) (lf 101165808386184) (lf 101165808386184)) (node (lf 125908377182341) (lf 765699906710355976) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 7674647265562168016932) (lf 7047274535) (lf 7047274535)) (lf 3375481)) (node (node (lf 57728185999399) (lf 1144024269400817736) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871693) (lf 6272631652368769122316) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735119) (lf 7674728333653995716650) (lf 8523735119) (lf 8523735119)) (lf 136352529563768))) (node (node (node (lf 13355786375) (lf 116561118134300) (lf 13355786375) (lf 13355786375)) (node (lf 4094058533) (lf 1004417075508805644) (lf 4094058533) (lf 4094058533)) (node (lf 974919) (lf 6272631656766815633428) (lf 974919) (lf 974919)) (lf 17114816747)) (node (node (lf 10805698701) (lf 7822338308443889827870) (lf 10805698701) (lf 10805698701)) (node (lf 4094009373) (lf 1044957721445335096) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 846774597218435122) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 10551960982613777399822) (lf 1008911881190768684) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 8781397851398063046664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 8560172045895129923620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3383707)) (node (node (lf 128105521160357) (lf 1117015865776078944) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898083468) (lf 8707628891700623392780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317522370640) (lf 9002857882564526833714) (lf 202317522370640) (lf 202317522370640)) (lf 138551351337084))) (node (node (node (lf 110512261111943) (lf 1135019264605519900) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015777091763) (lf 950360686377500692) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901717) (lf 8707664924895688933396) (lf 8120901717) (lf 8120901717)) (lf 139104664395965)) (node (node (lf 12013723795) (lf 864785697729773608) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 14161526846) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 12617777212) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 1843361) (lf 9150593961442522431532) (lf 1843361) (lf 1843361)) (node (lf 128106595147913) (lf 8707745983091911983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 8560054953404329705510) (lf 15906726091) (lf 15906726091)) (lf 878294296917508126)) (node (node (lf 59927477723179) (lf 9371954905720602493000) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 104463000387596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028083) (lf 127555697705016) (lf 139104933028083) (lf 139104933028083)) (lf 1008922877850550356)))) (node (node (node (node (lf 1597587) (lf 900812289282998300) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 9298276022413756923988) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 8560027918612425900046) (lf 14027432137) (lf 14027432137)) (node (lf 16577880247) (lf 8781587032269226901566) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 7822176178857304195102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136902151184567) (lf 1004396186398179364) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 747687708834709540) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 10134659209) (lf 1116998271979421736) (lf 10134659209) (lf 10134659209)) (node (lf 97926681079912863791333380) (lf 6051162634893771505672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 8707610890496253411364) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 127005875314855) (lf 1135023666544738388) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 81373255860236) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 6789203553321033809962) (lf 130307497500845) (lf 130307497500845)) (lf 918841537910636588))) (node (node (node (lf 13221601413) (lf 1144008871808172060) (lf 13221601413) (lf 13221601413)) (node (lf 1417385) (lf 116009215295500) (lf 1417385) (lf 1417385)) (node (lf 121510330671253) (lf 114358739402766) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437736) (lf 9003074085033454960744) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 112711552835717) (lf 900825489194156062) (lf 112711552835717) (lf 112711552835717)) (node (lf 16845873323) (lf 1044957720237375526) (lf 16845873323) (lf 16845873323)) (node (lf 8389369885) (lf 1098969579281874982) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 1302683) (lf 9372080988917983051816) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 1062937482117349384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 6936804524210208047140) (lf 15638257831) (lf 15638257831)) (lf 3473785)) (node (node (lf 57727112224777) (lf 1117004870659801164) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960662733) (lf 7231862344203410636812) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017663206) (lf 8781587021274110623786) (lf 139654017663206) (lf 139654017663206)) (lf 109964049014856))) (node (node (node (lf 7305658333200028598407) (lf 139650862661660) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852154917) (lf 1098994316951322636) (lf 7852154917) (lf 7852154917)) (node (lf 1728711) (lf 8560027921910960783380) (lf 1728711) (lf 1728711)) (lf 2072701)) (node (node (lf 1319055) (lf 9371864810638310735902) (lf 1319055) (lf 1319055)) (node (lf 12953559213) (lf 1004407183125233724) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 846777895753318456) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 8191075032088930599054) (lf 7527172396562072010796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 8560054936911655288840) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 8781587017975575740452) (lf 136904835899561) (lf 136904835899561)) (lf 3506559)) (node (node (lf 15637749897) (lf 1144050657679884408) (lf 15637749897) (lf 15637749897)) (node (lf 100948774286038799349235726) (lf 9002812825677532119052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 9003056040948131495986) (lf 16846332147) (lf 16846332147)) (lf 1008916280780783688))) (node (node (node (lf 1646729) (lf 1117005965339246620) (lf 1646729) (lf 1646729)) (node (lf 105015777091751) (lf 1062965520469164052) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 9002839851673342902292) (lf 761931) (lf 761931)) (lf 1139548161054572732)) (node (node (lf 5704425491) (lf 7822194198753371848744) (lf 5704425491) (lf 5704425491)) (node (lf 106115691421881) (lf 14966882372) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925351) (lf 13154648132) (lf 1925351) (lf 1925351)) (lf 3490127)) (node (node (lf 319523) (lf 109964049170504) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 8781695088973470040072) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 101166210285606) (lf 16040943787) (lf 16040943787)) (lf 107215269904414)) (node (node (lf 59926403915789) (lf 8265069198701746569292) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 8560226075896518934540) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028053) (lf 8560145037491505184828) (lf 139104933028053) (lf 139104933028053)) (lf 1117015865977405536))))))
set_option maxRecDepth 524288 in
private def p28834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190430d88f49eef09c469e4f758b16392a7b9c6190c2a14427b8c6530cfd3d367a686c49edf0fac2e046558cae19542884f6d885a19542f3444b8852112a7b5c4db0cb20bec34d4f6981a20fca7b3c429098e11227b2c42908913d8e19284449ec310541c883ce9ebf14842d24f5d87160f527adc58b0cd53d6621484449eaf1c7c38e4f558ae63ae27a9c4c50cfd3d4629c85210ad13cbe15288f491f323e479789069e53109c7944f3189a63cc27a6c7570e293cee26e82f102320582798c4e50e2a1d5c36287551e613cde26b8f4c91ff1d4447ec71f0d82052a47dc13d0192057a47cc8f7103223f444c88f911fe17a479d8f371202135c78b88fb05b6241279bc8f911fe040479b4f4f8e2a3cf63ab87549e6f23e479b88fe9e7723e447f85e902f23cf44804f378972109c2f48f3691fb23f479d88f911fe17a440c8f3d82023cf247ec8fd09ba396c08c88f491fb0bdc47a48f99ea217fc4828f4f120212c432588fd0bd2206416d86670e921d2c36387170eb22a3c47c4f5182ea23da7a7c8f71e4f135c0bc8f4c91fb23f479388ff0bfe05d417248fd95363c9c47f85ff120a0b542f4881905ca12fc79689070c963d3448086670e921d2c36387170eb223e626984e709ca0fec229845108f21a2c34488f905ce16bc78388990272054c06183db1cde23f27a6c4c109dd3d2e2d9868c9e93135c78b4f4786960e1a739ce730ccd3d063a587489e7f1d3438284389e4f0b542f488f71e7e3d0448088fb113205cc2778495021a0bb40b048fb903223ec25c842702723c9c21c847511f205e421184f091f712e421380fb055205e42778131026e13c4261846f00c20fec47d86450a9a0dfc47c8475063610d47a2c36b0dcf1c0c3a586e69e83206425c84270bd211cc7a08f43820210e27a0c4731e5e241c40c84b90e061d2c38b84d309c93cfe40c84b9084e0b542f484dd09ae2264480813908e63cfc79447058e7a1c1279fc10110313cf625c8f389e7705b44804f39884e3cde23984391cfa024a79ac4d30c963c2c3458f338e921d2c3ac4f3182aa116c3454f2f8cb2185c26d869505f223d2796c6590c2e3cae26d82ef0d293ca621c8f278e0a1cf435e814a9e4b14e43494f238cce1394739ce730e913c8608881309e3f10a4300857d0a213c762fb85fd0a211b2e38f86ca9e37186c3204f198e961aea78bc4c509dd3c5623786409e2718c4788c71d0e3e1d02787c1110c460a42786c4db0c2e1a52785c64b0ccd3c2636287570d713c1e0868e5a9e0b0e6c25445ad89ae16b2781c13d02c1063e018818e9e03131c19284469dff0e647364efd81223a5a77dc5490a8e11c277cc57f0b7d3b6632c86230d293b1e0c285491d8d3b160c28ec5050611c42a48ed89d8b06140d282ad0c323b1277bc50b09fe01540d34ef580760302779c46d07053bc629784430c1d3bbe29085669ddb148c2b34eeb8a4a3a142b54eb98a42169a112c2251d713ba62a285be87af15142bf83d703553b9e23781329dcb148429f81c90acd3b8e29786069dc315cc1134edf8a7e07243934edd8a7216fa76dc4c108913b6602e81a69daf025c0f54eb98076030475c82e4876b12a404783b501813b560c485e104991b8e38986e287970edc1e584a89da70d341c34ed18cea0b922c9c5710b253b3e1a780209d9b02240574ecb8a4615a2764c0430886041a763c05d03513b162a484709cff010c73f4ec38ae61692760c14302820082358c7450d613afe17985be9d7b141c2df469d8d3a001275dc52d0b493ae633c8671011d39460c18e509d6f0f141d984a88d0b128c1e9467d8cfa124c342434186260d0275ac05d08e13ace29c8566843f060c01e821f03211c9e02c81a68d431a8439346d58e861b52758c183008a14cc0cb4eaf8aea15dc2544ead8ae616fa755c5110042068428880210c4a046c14a4ea98bc2181a74ec1c303063a9c0ca84f509ee3a72753c0070012069c27f81ea9d4b15e40f54ea38dae1aba750c313008a14cc19e4e9f86260114299833e8daf1d0c36b4e9d834e0f5e00881ea87a30f5c24883d08d6b1c4c35a4e9b8d661b8639a86e09d33060c022853303291b3e39a86ce9d2f15fc0f545ad898213b22d4c5a909ee16b274ac67104361692749c7570d893a46295867a9d1f12941e74c838bc2182a62fcc8318be09cc6a64c8384e209d464149639206154c4b14e8d813a12a2375c7310dd515be26b842309d915b62b784f50ad93a2e26b8e89885211c2743c4d709dd39be26c8e6e9d0b0dbc2384a518afe1702527ca4f14a211c22c0c58103d53a0e32e865b0a213a0609e80209cff0c4c221852f068115f62be857b095139f638b8e7b8e961c0a73cc7050e7a1af273bc4b30292138c73ac6bb1ce71d2c38b46ff830606140f046a38d461bfa738c4d906960e4420883f29cdf0d2c1fb4e6d8696135c20b83f29cd7196434b4e6989ae107426184ea8b8b194c34145c38b8a13fc2e14e67854a04d2732c68b094f1b2c38f875e8597160c25442c98596129c1644e63822604ec0b34e618a46159272fc5950b36144272ec5970b3a144272dc13f02c1396623580830709395e09781311cab01f41564093899e11cc25684e4811f023c04984a89ca7142c27b8e5180820662727c0f504992efe0be818e968f2d1c016802916492d1e5df8025168d) (ReplayFast.packedGroup 6 0x13b2275c4d709d5069e0c281a6834b06140d241a3830a068a226c4290899111e2148446873b0c5c1ce433b86260cea19ec31306790fce26c83f289e3135c2784357862a0d5a0f5c18703d50fd626c83f487e313641f843f789b20fda1fcc4d907f11a6e26d869a8d27136c349469789b61a5a126c1890499393e0c48e4e9ccf0444733416589ba05920afc4dd02bd396e26e8e5a82c313740b0416389ba058a34ac4db0d291a6626d86989e470bdc79150198c9a3c327c3c2f31f0d3db630e8f6c9dbf061476f4e9d84063a72731c4dd1cc5405e085812e82cf13740b35015869a11c2809c40d0b1638e2806d01112a60e1c1c2841f063240344a85011869610641c3500f8b52162c688500d8b160e341d5500b87220f4a804c8fb00413ef621486031f793c963108f24a00f13641a58470a00b09b413a8d3e89df13bc1528940a00704c409a81031f4d23ee26e88fa9e7f17d479f500189ae130c20e84ec9ff7109c7fd84389fff109c2fa84388eab17d43aa46f58ea21c7c37a4f3f884e12fc16d8f3e9ffb1c243a84ffb8bea256a7fcc5270ad13fc608881329e7f199c0808f3e9fbb1b9c1b24faf9f5218d2064c0c9019a00824aec3890706148c29e85668eab12fc16d8fae8e9304347ca44e5899e1392277cfdd09dd1c0e236838689df3fc44ab84d70892256c4ac895d097e1aec2a8870312aa130427747038c26192c269842708ee17b431687370e721d5c3a587550e061d2434484350cc616c418c85870b16254c4a883911fef130c20983cc9feb05b47974f0789ae05b47834ff38c26192c25f82db0bde3e6c3334ff192ba25642248f2912b53e160c18f849fdf03ec09846e98ca2193c28846db8e7a1ba2361c6db0d853fb6086816900fe04ba7f4c75709a61d543454f4b9e2218ca798c4d31e953996798845308a239927e2c61b054a19127aec5d107ba161c7ae4f6989ba0d2c20c8f68888b02ec0104437884e10da195c4451ec60cac2d34f438ae63e8a56ac34506d111267e88448946705dc2b7471d8c8a14f423846c58c2e1902224c71d0ca63f1409c895709aa11243ab86c512820a94088861b0f321aec56a8f4308a611cc23c815312aa253c06184290bfe13247dd81051fd2190c222819106f23a141be8aad037628ca7a1c71d1f8a255c26a8941054a186c25984e50e2e1d2c3818f430c813dfe080814a889312cc35c87150126255421485ff08912b5638e89570c3604441528ad51efe24144ae4ad588e611e44aa894f085217fc26484451ec6190c742837912a2103456a4f7f9f8a0ba47bf4feb899613244a8831b12a93fa6206840f080e25444a78e7112a53d0e2ff8f43084e25527bfcfc512ae12cc26a84e50e2a1d5c3aa86c50272055422d8f7e9fcf098412d814a9f63136c7d889469d2f061c74b4f8188523e027f2c143072a12a2224c4c90cfe112416a80fb02951c764ab895908f612cc7e284d50d761544272871d0e3e1d047ef8fe38c263f744ae4fe183822d327efc29b0c653f7626d8fb112813f6e7eb81349fb318442388fd7822225027eac137025e04441564fd388da04ba7e1c6330b623f0c39f4fd1898a2d5a384c71f0e112d5e26b84ef82ee13ba5a5cb7f169606cc5ab46f78eae1bda7e5c4d30c263f2a752c1871d493f3e2628fcd89ae05b42774fcb8b6617643478f3d0e513f167e288a69f931224240814a9f7710a47dd4fc7884e11dc08085f3097210e27b1c4291ec53c062148f009f8b3edc4a04fc38bb21cbe398872e9f83132c33d4f438bd217fc7a189549f7b0cac2224fbb8bfe3e027dbc1691e5d3e6e318828f851e1d22732c4d31cc93d3e7d486309db30bcc26d8ed89e53192c7894f2389ba046409f81669e270b6c2f78f2291ef11b423582908d7723dc0ba86ba920f0e44254490589b63ec2481c103004123e623d80930be63c4a47ac4cf0962192c7a74819896e3e6a35dc6bb1031226608084b90be63ca235dc6bb11ee23d447c89031e5e226409c8fb7120a12fc7dd82d50bde3ef47df89070c96199c3a8871f0d82052c07d8f209f7f0bac26b8ed89f7b23dc14e88f4851f1d2c39c428d851a11bc1474fbb91ea3ed447b4fab8d821c7c3a84f9b8c96184c21384770bda3eaa7c4cf890c59399673281549f0f188c48046bb8d762062480c4db1f351aee48088f9120611ec26784b309ca1c5c3a586bb1f6e241447a8f2f113204e447b8111053a04c407d8f869f73109c2f684389f6f23dc17088f51f6b0bac7d9c29d061d3ec617c8ed89e5f044426e8f2e9f5f04047944fad80fe04d27d5c4390e061c243a5871f0e721d643a8862d0d1217243314fa99cf61ce27d3c07900de00827d2c5f30c613cd63098f349e47133c23d84b11e453e8e30e86210a213e862f486309f3f095c6524f9d8eba1bf639886fc9f37193434a4f9988f612cc2724f978b16153c7204f4f8d163d3c2724f9589ba0bec72d4f9388fa153c3194f9189a60ba47a544e188f2103c2704f8f885a12a27c6c53f0ad13e2e04780209f13115c1b44f7185c23dc27c3c2db02953e1629381929f0713747c14f0389ba0bc4781805102c93c0e26e82f11e763c0c09d80209f070bb472d4f81899211227bfc5b30d1d3df62d985d89db710a476d46cd8db61b327bdccdf19ea09ac6534f79898610842764f2f85ee396a47ccf2f11f2)) (q (ReplayFast.packedGroup 6 0x10e42f48feb1e3220c412282ab0639179e32685898c2e1a4a279c02712ae409c4a7840f12aa12b4239895b09c21c6437284f312b2153c2f6904d1f1218d407d8061053204da279c957204e253c013895b12aa12b427087171cf611cc1c780fb1ffd0e3e80e89408693229c1228347821a031615580a380fa04d2013c957204e253c4aa8831048a06b401380fb014625648668473081e12b427187171cf610dc7f5831b12a20c640b488a702720314389895301423d82051c955204e253c4ab8473081e12b427187171cf6009c07d84370636254421c85e9025220c41228f1901463fac18e8169114d0c763cc879d0272052c4a082d50c36194c34186430b2a166c2ad851101fb09242f340a392aa255c2569027129e103c23984e30e2e39ec01380fb1ff5009e122807d12ae2554813894f1062091486581ad081e11cc25684e30e321b6c38b8e7b0db21e6c3cb8fd712b243140138951063a018e2368132804f153c18d836b086e10d41b2802701fa17c42f58349068e018c352869d09e6028c1c7858907590c762a78169114e103c23984ad09c61c6c397839f099603144a9841507220fc41f985af01ae3d742e840c58a9e04e42078473095a138c38c86db0e2a1bdc3cd8797068a0d941b4860f063a012c06280630d4a1a9c34e86b101fa02ac38950cb848a01f486590cd92ae256c813894f081e255423984ad09c61c6437289590a9e17b47f1cfe30c59432e1228fd79fae43227c4c6db0dca3e22864c2ab0265183e1a2860ea18f14cc1a050c585422502861c46f0269430637e871aa0eb0ffc8144faf9f5e10e2813c95712aa12b42398831048a409c4ac903f09c9409e04184ad08e60aac2b184e50e2e39ec83a80fb087210dc2f48319204d42fe234846d1fb20e142a6862ca17b0b9c34a50bb9e7a1bdc32585b10d12115c1f15075a0ea04ca85cc5730b4d42de2fa8e4aa16b0c642f48f58a16714e42e04f45863612d47a284369e9f3d3c21c50b1807e0cf2857c5e51c9d42b61ee8f9d0d1142ae1c583aaa15311bc0b0507588da11bc1c290750c85429e25183d4a14b158c2af833ca147194c33d50938c96184c84950a185f6427284fc64b1e7d427632c8694a1371bf436450998dd212a284bc5af0bb142563258688a12716c43445091898a13aa847cfc70be63d3a846ce5f07260f32845c3dd211312143445087865a0e0a842c64b2107184c34450818dce10d283fc0971d2d1a2e309868aa0fb16dc34743ef8afa0fbc1ce507b86960fca83ac5e920e941e61ca83ce91eb184c47a507780720cea7c4c5ed0a9e3e2283ac319086941ce1c984a8822b046c08a50718d96056247cc61311f141be173906d827e059a73ece7d086919c633884a8a0d712cc272813920d31c547498152a0cf02042b19010a0cb0c6c21b83ab0de21c1a825c4ad0be6412a831c3e31f3a1a32830c4371cf61c5c2714fdd896a0c6c7ee8436a0bf0f742e886a38d461cca82ec1130041416e30990598c961a2a82bc13f02bd41567e486668e6316d439850278ac6409c1c250538a5e0cf2828cfa90869413e1c883f08c1f16d41f146098c1e13e4304504d895a17b4825c4e31cfa10e2824c11301f14036225836d2019411e365875f208b16cc34750438c461a52820c525067940fe38b8e7b1f8d40f62a6854f0712253a819d0330c5940ee26084eaa073162c2e850378dca40b481883190bd2113281ac0450a660662819c45706c940c62a78634a05f1c640f1502d8db61b942a7836508ae18ca815c64d0d2540a61c683dca04f11ac32150258dee0f72811c5630c8d3d6e25985e90bfe256c16d8f5aa0431214334500580860cf27ccc5b30d113e461c883f29ebb161c1e94f39898613aa78fc5b107b93c0e79e8f909d4f192c7c84e958c36190a02bc05100ae0fca73bc0fb1ecd1d5e01a8039088d1d2e02b84708e8b032c010474386623d6239ec34b07051cee07d844a822b045401047358802162c1d583dd0dee1bba398c4d11eb91c862fc8f1e865710a4195471f82323c0a389c4cf1ced1c462568f388e1f09cc802418f8a3e063a386c4cf1f310f5e0c383d68de715d474a44e9830e3a9a0abc4d502ad078e26784e8830306040f1431f86220c7a190c31106410c8e188832287bf13441ef4439884e10e221ac427086910ee213843a89cf133c273468b89a61a2a0adc4d502b5054e26a815282b313540ac468d89a61a32344c4d30d111a46269869087cb13441f243e389a20f8a1eec4d107b90f8626883e08d831c7c36046ed8e3e1bb2002c73500091aa639a86a88dbf1d1436f46f18e621bca0cdc73d03351b9639e873a88bb1d2c22e46d98e961bc2245c75709151aae36c86e48d3f1c4c35544f38e8613ca34ec7430d3913ce39084f289171c3c245445d8e22122a0cdc70d08b9001634f800482ff05fc0cd44e1899e13820aac4d502a9138e26784e284f7178407b827b04993d8e2638f62a03f04340b0468f89a61a3a7dec4c91f793c9626d8f249ef3135c7bc501d854a3c8278bc4db1e2d3b5e0c38ed68e4f06143934efd830e3bf2641c5311905406e2a28a508b03061c2c04e6b89b639aa0ccc1830331065e0c1819686730c4c19c433f86260cfa2f3c42d0bcd03e621780f88327060c0c94195830606520c8c183032106a60c281a8835706140d544ed89ae) (ReplayFast.packedGroup 6 0x4ec8245111849a005c0f5510f899644362d08680a21704ec2545109871a0f82883c00b1da9423e23b908ea20b04046434fdb9202193430e867f1fb61a0282ec11720b93c7e205838d068a3c7a881c41b09d9284e2da8a1285eb0bd474350a988460e1a17ac49509260bd485482f50d29440621184f0a1ff153c68550fd8a0e169a81ec0c7207a056a87dc6091a2d43e636786b2a1ef164433450f5808243ce2988198a1e3153c7e550ef80860d02876c48109c90dce1b98470a1ab14f429d8470a1a712b421c4f4588163d12867cfa908714136291904c9eef433c8698f771bb1434e12d825f1aa5433e6b990cf1c31434686890d49e9f17cc7a74fe99fd2138a868d0d104b6434a875c52d04460662874c0d102bd3d3e2568f4ea1ab33d486a8cdaa1cf17cc25a8f4ea1cb2c443308b1aa1c70c6c21b50e19ffa3c2a70dc5910636386a86fc6131341437678884e2a1b7178c72750d98bc2393a86bc00903d5435612b8caea1a709c465150d199ae097c653421184223a92867c2571bcd43360f38510a1970d8467f50c5896611ec1ad4e7589661c3473a8fd6a17f020c1508952a05b40b41c04fe99fd21c52855d0c107c54196124860ca0c30a7c78d505588ea419281fd03f01254136290867c9d7715e475d503da1360f8a818c49109d540be04881eaa05b00e41a05027862e12a2811cf570125403625684e29fff14e432a4ffb88de059a7f8c583013a07aa7f1c03d03313f7630986308ac315742b085109fb714a43054f998cb20b327c4cf3d1d4d39862b18644961b192c7cc495b8b1620d24acc6ab0da525562dd85b90a212506295833c89df04047ee4027804e250479b84ee8907153c23e861309a60e341a285b107ba1bec37e819b0eba120c34449518b62192c79e90bb0d1a030c1738164929f04e40aa483186ae11c2277c941004e25547438f490986256c4188951048a256417285f505b638643048e7f09de381c18d894f0ac639643224959804e25044188f4912b6255417282db020232224abcfa90c59229e37d875b2115066e37286db033618cc1b481090532229a4a0c177004d13be15584ee8f33148c73085df8a02181a267c52f0671112623a875487170e541ea436b9fae0d6e73a84e48663177c303402792ae009c267883109660d6c224833112b211ec27287190dca1b6c1b585e908860e2c8628799129e103c2a7862d08ae25041b48111114f018409a4799a18a10a404190bf02690e2e2678127004e0dac22185e91062255c259833112b211ec27287190dca3f8c077903c86d7009c267883112ae12cc198895908f6139438c86db0e2e0d6c224810501f613247ac83190f322544206838b114e253c2a790c506d601847ed4953822204d2453c95706b6009c26484cf01f6041441884b30662256423d84e50e2e3d643cc838b0892020c7ed835b10624314224438b92a2103418c86d91e3212cc0b488a71fae0b5432986830b0e14ac1d5833d0b4e0e2c1c6857312a610643cec34b07e11e66013835b09923d6418c84cf1062255c259833112b211ec27287190db61c5c78c844901f63d8c4a7840f0a9e43148168fd906d6099c03089411fae0444453816902690cc64ab8027099e20c4259835b0892041407d84c90f321e7415585ff1eb22c344a784e10e2e3c64198833d214a14ac321846f0ca61a0c16a8fd7114e05a447d90028663009c418835b099217fc7ac844905561e643ce83310c82185430c8e5f1eb71ba433d4b0d804e0d6c2ff883108920aac81144cf804e0d6c26489571f76111c7b28959063217a423d84cf129e103c2a78fd9205d133e4ab835b004e3eec4ac847b09923d942f48f0112a2103425784e30e321b9426786bb010625042e8c2a11fe1133e2a8829b0c690d6e013895712b612c41ad80fb020a20c4172824505b617444ac82ab099e253c27087171e323d0458685e920a92c366f786471c32157c13581991aa5174616d84b108f617bc272871709e73c647a09054899f0aac2b190230c8a110c72c435b92ae256c2588027099e09147ad895908f6139438b87190e361b6437286db0e5e3e244a7840f0a9e43147fd89510b52162c5868e391622174421285af00fa04dc0318b8709e603841ad90ab07f13fee2638f67088e17a418c90329f1320c44ab895b09623d6c4ac847b09ca1c5c7a086d9048a009c780808312a216a4206858b193238e47c485e90cd6198c0a38feb890a0eb27c4c44b06f240327adc831048a255c4ad84b1004e3e24155894f09c21c5c7a08feb12a216a42c58f5b1c9632641368dfa9fd720c44ad84c71ece111c300833305ca066416d8c891bde09a46a94fd98dca1b6c8194fd78272052a7c4c2450556255c4ad84b1004e3c048118951081a3d6c3a88f5709cd3d76237812e99cb11bc098479b894a0f4a3cbc34520511c4e256847308120c6c830469d819e00822f8c33f0a560f4a2f5c62b19c913ce03181330212118c7ec819a863b11cc3aa4027a04e253c4ab895508e6103c18e89590bd6255c4aa9027129e0c744ac84f3095a138438c86db0dca153c013840f08e604dc030836b06d2115c316843318a917ae07d904a89e712b427087190dca11cc14c85f320610e3e7a684e2869301f409b431d89e6009c4ab9027129e0e3c07d834912aa11cc25684e10e2e39ec21b831b12a2))) (q (q (ReplayFast.packedGroup 6 0x103c38d872f0bb53e0e0b58f8287df100c1a283dc813312a404c83ee9f37184c7cd8f0a8e6b0e3425d87349e7f1d542448f3ea3b704fc26e8653099612a28ecc169021a04d447d8fa6a3af12b4239836a9a4310ac18a861708e11fa618983150a0613ec69047a38f3e1e8c2c787e8a3ab140c27d85668ff717cc2f787faa3a701f42b451d188ce12a28e7cffd08711e7e2c5858d0f3d3fde18983171fed47362608f58a3870c5c28483150a06106c8e14d9386260c5428184fb084634861c083830102159a5a5cd93169606e40df8d20a3970aa430b8644a36b107c8da51c98626143427d86071eb1471e15486c4a38b047c23850dd810643728e1c5bf07e147062df83f8a37f07440ca4d9396fe364c0d88d64a1bb0c4c18a83849b5f43746d751bd88b605528ddc18b17a207f45eb42c3858612a28dcc6530d0146de26d842b062a29f63118a7ca36b0c4c18a91b380fe0e0a559c1d3156546c621583150c3629f6088847094f308242d34a7594ea29f41318a78a327066411e81968fc31fac3f0831b0ff9455e065839907e541f68b585a30aea1a4a7a6c4c1088d19ae221833e8ccb1994240866a95af16342eb496d89b2135c26e88af018e25b255fc1391cc92aee09c9192956b139c7a6815694db1b343b0907c94bb29740fd8ab494b7277c2db89c89487031c2db8a6c946328c45268a4303fa296a108c09104212abe24d849909b613748d782cc954700340604a9d95462a7455781af157d2a760db81bd15392a8e55d8ad703662a8a562c03d22ad2ace293803d032928be0dd81af145d291e5598a4703e6296a559c1f103fe2b1254fca43153e07e45594ac9959207c453151af84fe0bf28d6c53f034946ae00881eaa35314fc13f81a4a34f07fc5884a6b8a4e29aa573c6b1015529ae0ec8037032928c653581ff03f62b9a516ca2d154628c40df8ad6a34b019c8d1c69f0da1457e27f85a694d72a9c1008ab294cf0e34325915e94cb01540d44a358a8a0692515c1ad14ce29940de81bb14d64674515405980b2068a516ca2d038206ec5574a2d946a06f451651a180aa069a8cfc0550345467602a919b8a7e069a872d0e515e524ce26c84db0b6a24ca8ccc359084924ce2d98932a32f43e40535195834e005428851938c9639928c8c1a10525463e0e38055231b15140d3518b809a05fa537cac9046629ba8c4c5990a21052609c84b302914036239900ca30f136426d85c2a30b1514393518389b2137404b805901a5460613282691aa145fe017831f1d3602a28bec029177d45ee02e805907e545e62bc82091dad3dbe2b985451edd45de0168bbea2eb1aac356517382ee3de28b8c5b70d190f7e1a2840307bd45be0bc8130851311bc34986950a8a0a240d54d39a2de09a41298d38a2df350412e8dcc93c710344f1516d880210144f349e3880e103c4f1516b8ae6168a8b4c4c90bfe3d6284cc4cb2131459e23c840309c5025607980950041459623c9132a2c711e40f1516188fa153c7ec515f880e16c489a868908a2115c2719153a1820f7289ac75d0ebe1bf47ab83dd089e138a494c079020a04ba2afc55f0c8524062bc852d041e169a34bc5510a9e24a2106c20d007a0302164c9010c3a406417082c90cfa44d434b84fb0c9a1a04264860a8593454c89a86971202142400f84fb05c218747c3824d0b4e08241645153a26a1a5c284801b0b4207ac8a951558e5e1c6a8a9d1350d2e240400f861d1f0e09348aa5135830e0b840c482c89e8714ac297867c9b6315444934d7b8aa2207a34bc2410d2d2d8e59e8cbb036232aa4b1c6bb0aa2258a5a8cb63037e06cc5a84b639af606c45b146978d2e0b848938f428d2f1a5c326890105c213dc6d85111a22234c45ec81fb1b69444688881f503de2f1a888d1531aa5437686e8d4b03e22fb286ec1f503de2f026d7cdaf17a607ec6954db18c3a3e1c88891349a5f2ecc0fd8cb08d2f0b84480864d0d2e457c7d14bd19a5e36c45e881f3177936c60fc90dc9a5f2fbc6a781f11b612f5e5eb81f503f634ba5ebcbd703de2f128afc5730afe449c340515d820e04ca8adcdc303de35a28acc01b001e03023efc7ff0a9e1f7a8abc52d0329455617082c8a2a72fd40f88db4a2a305e47a4514f8a62064a8a6cba503de2e8286ec1ff1a513f6e01e81909e870b84480864d0d2e40647ed86811e863a4626486031d223d627a5c25f193936861288cb09a4b43743194bdd88f615447a584e4979b07440c84bb9979a2ee40f981f117b92ee669c81f917712f366d08d2503fe2f328a5c017020d226623b8898a29314b40c951478076041a8a2c4bd014a053a8a1c47b09c945061f0847f09c5188634b86990c42195289fc4af081a138a89ec041089944ee0208045088d44e628185090b8144de27b85c0a26b0b24166814303d544ce25884e2a26306240c382c8a11716c41a2908aa25f12141ee512d8a52181a895ce5d0d0144a6303852f088d449e2498495059d0fae1a583eb070d045e236811707e644961cc8020a24713fc2b24fa19f42112a890c03b007e111a88ac54f1c85032688a80c8a15f0b3c85782c881930324740d11502ca058c08b8e80a1d700f48754f2b8cb23caa88fc13f02c544762368384a237107c1c4511986a6033c1f951178a0e182a88ac13b02260582889c5f50e2125664ac831ea093) (ReplayFast.packedGroup 6 0x406e14792d913090a3e14792ad23c64b6442b891b23ea0b6c8fc9282851f18d48f192d925ba406c88084f110a226dc48a83fb0b16184c2a8828ea03711dc2f691e3022212ec31192e10ade108c03f8fad091e124c24a812f0532401c07d8fb91cf61ce4317854d0712010c08380f50c460be434c829720360b4a971c55110394b862f68851122a4b7e7e38fa925054b768f1811125b2215c48d89af0aa23eb414c91f50c5e0b6c8fcc7391e8247e296dc29b1fe50a3e23b85ed097618b414787390db239ec7a08feb1f72051c33252d99e6e18d2967c90510814b3680b80208c6b18a49678635259a26f231ac47b25421c5c38c8f410dca18d4968d2d7130118d608891e3120a18d414c8fad257e4a5231ac6350aa24b4296bc2db23f14b5629585291eb14b4e16d8fd6a5a33fcc49146358bde18d2967c62910a64b362c58d1124464a72351c405068a031c351527b9f2649ea965c6f724cd4b2629585a4a58f24144c34f91882a3e42961c0a1017a4b0a962c2e9136d4b0e0a682dd004d4b0611f8026a57f18a42b690fea57b0a6c48752bb89fe169295cd2b90e811bae14d86eaa5733d5c88d52b78a16169295ac2d90cc54ace20f8325079d4ac63a88f5709c14abe0288020a55b17b481945f18be20f3a955c4210b5949de25e80a5029948ce1c8841507a5414618c90508d4716d435146638b1a19921d5c3ab24ee198a8fdc32d0eae448489d80468de31afc36186f10ea647ea3cbc3fd0f2d446e23d92a095ab12dc91946eb8aaa18ba373c32500fe446a1b4c5ed096e0d1423e86eb0c5e0a64098813501f6018491986e706d11bae25b847d0e721cfc73d86eb24662b5407d8061025d4aa67b1832500fe107c4ae49258aa2153c49252a78986104c27652a5884616b2951c1d5043d0cc625184931ec60c94198852907994a8625884e4a2a70d1420191528d47176435183e2a16b17cc4cf4ee3888e3b8c7b2474f8e5e1d3a7c9c54f08fa1b9485a84571f2540ce2059032a53f182494ec5ef1a2d4a6e3098bdca5070a6c9415299890627126d8c54f1b614a5e14d8922a52b0a6c48a529386364a4a819c4b50636153c819529388ee12d421a5237821e48da80ac62520294a463ab8132a51f188c17c8698a06711f4819528d869610648f4528b85420d22944c111130d376e6ed8c8b04ba3552943c5ef0be6286a942c41709d540ce21a87071cf61bac39c9032a507154431752818b060e7293fc34b082e0e0a767c3151d9d49963749264a05b105c1a5902d1e8d49f635886a6a4f71bec93350b58dca1b6c31a90b506c949e62c783aca4ef0c642f491cca4eb106c2d6407180e20912939c5ed0ccd01c60388020a4e30ba482d526f8c063d92936ce4f05a149ae20c8e6ea4d3153c20585d8a4cf1004063910880e304540ce8071019e0d4c02f509b9cfe1a0a0adc401018e056c84d9108a4cb1a0433f85fb1cb9498e0408386a4c313f492fc50f0c0d177e27a85dea4bb37b41378d42a4b713ec2868606a4b33bec0d4522989ea48a2313c5030a1a189c05c525789fa14142b2525589f6140c2b251c18a060c5428483172381494e27e85050acd49468d08134a49f044414a524d841216a2925cab9150a097456852498aa2342a863c045218d491e27b84ff0acd49160208196a48714a453c52418082485a91fc6250c3e397291ec4fd0a16169a91dc1a3034a016c77d52399db6414c7a65237869e3a2287ec4f921f948d64998b14a0830de4820523388ee3ee2918c52b0aee168a917c52d032d48b62d48d10a45700c428f83210dc61b4416c818ea45313fc2d152278cc23902912c4f70a0e181a911d21b2259410e1799042a443094463b521f843a16a290ec5290a56113290dc4f90a0e168a90cc38d07fe16dc89a868ea42f14b40cc469d81961a7290ac1e5059d484e2988196860b0c1467b52118c9a1a02907c4d906963a22906c2ef1cd539f623d84af0be639f2905c18d1aa548267068dc103ee38e2903c34b22ad39f6204831b1cfa138a902c4db0cb23a34167511789ee445a901c5f3087148062a68386a3ff1d5c09751fd8a9e066a884c5b522113d1e20b8f46a3f719a47f5c4811fd53a2e31283511d1547e62f7858b0cc90a3e316828f0cc547de309898ca3eb17bc2f989d281730c542158470816702cc05c8020a02f040c80b505188ee41428f9ceef0a42457a72bc46f0c46395a8f8c463025d03e608580f8a3df043c02f4e21a292064c298867a96eb2dd471081bf1aa947b60c48185052547ae1a7805ea3d30e1c1c190818a4a0d02812c12f0262020c1564fa588ee3e927e1c427096a11723b3c7690ece00826bdc54f1af501b62d8806d0bb2113c812872880db184c7e1406ba1020d92000c06b000201b2317c62f08a218d28f3c61323cb16c43478f9d221141468288634a3c7044403e82a102691de63bc877b004141ee20c907aa3c3188c30e824ca3bf105c27650e3896a438a8cac18523293d1623a8f44a09711ec8254a798af229e28b6c40722d9460613691809faf12cc7eb4d2189b63482335c52f0cd52f3629c8eee8513016c144420d812208322f2c0371799063e0be818e8bc7178c28385010b82179434d481989a620627c1c10d1f050bd60b982f4a2df0a74088916ea3af11dc79f51258202475a1fbc3f707ea0d4c89251dd89c2)) (q (ReplayFast.packedGroup 6 0x16b420d83fb08fa3ef43098e57090624627dec06d051e1324088835907da1bfc8f1892920a603ec73e85ad07f6106c94b927b139939f61ac86290ada044426484290fa21f3c48e885913b60a6c2aa81390816120c7c98b09138e1af473e8f4f0ca619fc34080270bf648fc72e8fa586a211c27a7c2d7228939f616a82e3228a009a1f6c28f0992044403683591252478c37f842909b63c5c311891d08e20a6c2058f930df6499c4e3835307d901b68f1828f09921a6c78b856f0b5a26dc4d583fb083626b41c68915252a154403646ff8dfe39f44dd903f10a539f626f869b0dfe11ec20484af1cfa138c38b87191e321b9442b81391f4a27543098f4e9f4b39f487f4e578aaa3f7a37fce571302395c26f869b08f6102425784e30e2e1c6478c86e50dfe47dc42081391e9f153c97546ff88f612bc26f869b0812138c14784c91cae3d3c03e90170e321b9438b8f190e2a3a4c21483590c52210409c854f1f264bac14c845b069204d437f87a902aa03ec082810f05ce3f5c0108ec105aa48127a7c7190dca1c5c78c83591e9e17a47ac8f651d62010c07d833d09f2393c4208fd705aa43427a7c6eb1211395e26f869b23c64afa34dc69b1cae26f44d889db10b201fc3098f4f139e11dc08090e705324a2409a4f4f9cae261c72b89b1051e13247de84290d36276c309807f137a18a408890bf123a3e942278f4f0aa2271c20085b1071a417c85685870b1e192434082e3004d3e9672b89b102223eb414c90bf123a0a3c7de84290d36276c309807f137a18a42a886330e6e1bdc9778f4f89b2404486a85669caf1a6c84d8f4f13023d3c85e847b095e395c27287171cf63f1c4c24e57895e42f47a791f700fe11ec20684e30e321b9472b8299026e03ec7d250fb80860e0a7a7d0bd00fe11ec0888fad025e0a6407d90fb138626ec3098f4ea1f704447d68299217e42f403f847b095e4bd427287171cf63f1c4ea929b123542f687d898121f647dc03f901708f60a3c257884109ca194c38b87191e321b9485e85e91daa18c466e8253049e3f5a85ec4c91eca19fc07d90bca1f7044485f8fad053243ec4e1891710a6184c2598bdca1f701fc088812f01f63eb414c828f1f7a13248fc90bf032e11ec25790fb09ca2d0465887170e323c643728fd704e218c43178613037e248a87dc4af08f6217c9718613081a3492867c4af2431426e4db909b12fd42f616a8fd6a137184c4d584af23c6245494a8bdc8d371a6c963504b8202439a34dc6290d3601f403f929521f51a6e34d89051301409623d84ad0be6433c9414fa5a096261272bcfa510ad1a6e34d91e3095e11ec4bf8e5701f6210427287171e32052405292c09caf0a3c257847b0c9a18a48128e570212210409c84e50e2a3a4c85e81548d3712bc23d828f0c9a18a448282ad026e430c84d92f31f5a042408588410272041c27280430e2a1c6c88e840d1d261cbc2a6815505ce425c34d509b8c522414156813701f6430c257847b051e19342648135021225fc420813909ca1c5438b871b1d263c64397815502a63f5c0a482e701860b54050869b01e216bc1fd85d90bae15342c3909b22394bd620686291faa03ec8258856a5e711ec48a89af24ae17cc27192f19e224a0a965d2cb0e294bbe93389c6a5db16c442a52eb8c6618b4133826d02954ba6482897ea5cf0b5c01352e5811e030295fc359257d4236265841f01023d8c19285fb071215748468560a5c30e4488c5257881e10344d546ffa4ae1bfa96fc52b06814b760f98cc6a5b303d4969c041020d4b4654d84a8a587010c33552b3833a017a81bc40f08fa132481b525f881e497a0f1c40f03c5497e38a9162a0a7111c8298f64a0eb1bdc83a5249899602f42d09232a40301040c851fb968232c40d88cc0a1f7241487d51f9820a47ea87dc2ad19d10fb6088862305f243ec34c84db0ca610a426491b708e23b042a1835707da12a287dc189030a0a5a7f3d1550bb13ebe2fd80fc9dd706748f5428f851e262c1478eeb13a63f9c8b989c1096a3ebc4da91f520653f9e1478eeb13a6276481f885c9f5f04444e9847700fe42fc7d6812f12420a648fa80fb0aa23eba775c28f13160a3c7759173138216b420d89cb084626d41fd84c123c6248414d927a9dd70a3c4ec885d0272262c54d885d096611ec27287190dca1c5c78c84290c5204448f189210aa20a6c9418bdd1a1633a42f48fe70c22184c86a8eeb19ba27847ac827709261a52828c5c31a290cc685f92df12390a3e314828f0bda10c487d428f851e45cc19889cf10ae11ec258813925421c5438b87191d263cf478c86e5258641444d7840f1a0a10544e2909313aa43fe4828984a0a345cc4e7847b083e01fc68280f1080e030c4e281532022042422d854d1f5a0a643194331851e18a4198905112fe18a42f78d170f3243fa828c629051e0cc48f192bf0dcf18a42b6924912290cc620f8f01020a3d8c37383310a46497a80dd1191d810cc626384291e020c9403f833102060e0c2328ecf011e0e549594fb985d2055a31ad2a106d31c5c78c92d2851f18d496c828f137644044d589810a9e044427883fb08360da44dc428f8c6a0a3c80d85ed1f7240cc8fc4fb98bda12ec211807f10823ee47e9920120a13ee623b80fb1f721c143a692d0a0a33f4c09b8383053241428fcc28f12fd) (ReplayFast.packedGroup 6 0x7b42d34bd785022f5a762c2811d894c1e27f85689d8f084c0c94571811206062b8818097af3b1c0d4805b08e12f461be9306976f2f445eb820103ee2eda985ccf7060233e2984c17122014c1e292856a80eb3b3c010807507053e767ce9170a15b04ec0af44558b160e3425f85b10c96134c1a28f1f215a1be422a86d91e8211741d681450cd14c160bc8e86a207106c88140cd821e05a4066815ea0f301fc26383251e02107c8fc838302063b3c05a9078a3cb10048f2459383e6164a981d30304d209746e853039902094463c530198aa097466e52ffa5fe4c0463282591a794c06137825718f14bfe6a98c8904ba376297ecb7306c2381a31bc5230c6e181a97dc39707f1479e20091e6a5f348a477744ad895a12bc2598870a20b17d48825069827241a42734d2588f63492835c47b20d52ad609c8ab4a3ff05c42b751758a2e0d840008ffba2ea0c7a788c47b0a9e1384788862c812b0aa4028c1350262014401a80949bdb00dc0cbc527032d375e2178429020d19c633c86709b9f04148ff4d518096350e0128066813302647fd4d3b9a8634ec6eb82631b9d350e6a18d5104a237b26a1c24f04ae350a88ec183223a464a894d09b159d0f8e37b8f3d07c53d9e26391291ecd4bde77d8830a5eb1324326867aa5e732746fe82691ae54bbe214842d0c1942260b6810d20ad0f8e1f183e108ae4222881c0d1220605c4248849507e611b40af52e7853a3eb2348c68f1f3a0f920acc15902ae116422d848709120f947ce8690a5c704340b68164a593196434952bf804a14541d48c7f86c20c7a63dc20f242d316663d8c7f04e2316294dc2a90c893dc626485ff1ee14a662bc8ed6a52f05d48f15295826a01540e381a6a51712cc27252898f4e49ee088861b054a47b21b5c6c906d61bf422783e2a47f12c427347438c021d0a884c4012211440e0b89102a1a711cc8694ef382823bca07ec61f01f948c61d99230a1c711d4871419b88fa066a241c4010905045e08981169fb311f47ec44ef88ea13ba90cd2c9079d481e2ff8f62a40b178430651fd85d216cc8fe52039d2e0b4a8fec71523ef3a4c79e868d0d1e12248de51b58aa647728a0c5f525692bb638a84e694bb2974576510d8ca6443288ec00f0a21439e87a92410d054346294860ca17f091c14850bd862e0c4c1ea50b58c9619a2838c2e920e1426e217842d049941c6325917120e21d7c2298f57254141c68b8875f018e41c2845c35107e5412e0638918914f103c45350378b1a19a2819c2e922e12f7623d8bdca04f10649035025a23a04ca7efc395013d3ef621590269f53150c2e04f8f9a6235bc0fc8bc69f1712c47854f17885a182a779c24701f1377e20a8d8d87220fd26b3c5a10d052f76256920296f717bc85a49ab8b1a3852483c4d9120d2576199844692af0ba482247459c1a198471c47319ce21592383c6df0e451bfe1c884110f3919ae2888e831f1d0dae3648e930dfa1c548a043318be63f1c7d4862e851f12cc1b5406d80da01f437f406d80da45cc4ab898712ba01b48b989570e8a273c2f983310a9e11f41ac828f09964a2c07d8859027212e47e384270e021c1c3858e7b08ae1bdc39786c30e7218bc4d5873100860cfc083866b0a4a14cc07a8d6704a2377a398c7311ec2271a398c4050e6126ae05080bd25ce053a4aec06d22e6255c3a289cf0be624744ae92828e8b01b48b989570e8a478c4c347458c523f54082895700da45cc3e787d1202e26ac5bd89c7082a0e4407891190e892dee19886a38a9e1a8a4d5c0bd0489257639c8e7b1f8e21624abc95d12ae210481f898492bb255c420833108fa0a3c4ab86ff12ba03ec20784b30292138c38b8f191fae153c11f91dd0402009a4aec3490532103c4ae84b31081257623e84e3206e1c624abd1e30dff4afc19846e796f6356c0d88d8c86b71a8c4e3414989660d6c0a4442792ae10e2198c06d22e60cc44c3833100da1b9c20f84270c5211ec42086ff096608fc27280270e2e3c644ae80fb05ae3f5a4aec07f06923f4c0ee838686631b9c213806d22e625744e785f3066221624aec6e700fe044409780fb1f5a0a6485f806d083e109c23d895d027212cc27287150e2e3a4c78c8149014203c4061815308b62f7481f891a92bb215c812881c914f101c4d646ff80fe0ab47ea8fad08da042c1c18329020d1b9e03691731362109c4d7903f10a1109e036828f0c52109c373807f236a107c7b1832512ba1e9c84646e792fe109e036862923c64aa48f186e687db3bcc7d6406d851e135437f806d07da11f44d589bd1376131478b84ed084e270c1fd841b0c2626e41a285b123fa229a4d5c3ed00da0a3c4d584c51e2e13b41fd841b0d364a644ea49ab87da01b437f89cf0d3717cc81943ed80da0a3c34d84c51e2e15bc4db89ab135e21441f6897e9cfb118c0878f8a87db11dc30991e3252a412a036c06d13020fb4036828f1cfa16b420d85ad07f63c5c4c68483130539f637f806d130d0fb6036828f09921a6c2b7897e80db0a3c37f84c923c601b41f689bd122e3c5c2d6829b13860fec20d86131f2626e437d875b21150fb614784c9022224a4036835920a603ec8f186ff07da39f42d683fb08363ef439b86f71fbe417e2a782e91f953f7e93389cc9f7b0a3c37f91e300da132408883591252414c07d83ed1cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x8c0fc81ed0e462eb4671803d21e634243928e5109f2087c0e18b1d04aa336258ece4f055e430c927472583da00f48798d0919c609b4628472383da4cfa2abc5130642008c0fc81ed0e4a4ce458e8ab31679144e190802303f21a94289836106ba1c8c2ab8ba08e474ce42ab8b1c8dab3394322455781ca03a459d45138a260c84011872503f207b410f855717520c041224557845208c41178ba3176246145c64513804607e435285130056155c5d080e51665155e59681f903a208ac36a45138a2614dc01181f90d4a07b43918557039e070c65b8ba3007a43cc65f826d04aa3f8c6238cb509f2254c72745578d4a008c0fc85130aae14dc596804b035a146c5d0938f262203a46544557996214dc59b45138aae144c01181f90e4a2cde0e18ba301b2305a392c6a51961155e0d6802303f21a9411585570e4a1a7c596804b00cd155e0d6851b03da155c65881cf038632dc5d1862b007a43cc65f4b2d8e462cd40e18b328e47071c0e88c9e8a2706b401181f90d4a08ac28986d503a232c236acb1d01b22cb2289c58f18fe462c36e4321804607dc67b417f83da40d2011c6a5194207b401190351991008e2c386a5194232f40bf81ad039e074c6668515038632cc29b8b3706c20c6466281ed004633447c6862b0082144c2ab8ba50e461b7c190417f8d4a32840f6817f267e33320bfc6a5194207b49008cbd166e1a9465081ed1d3233246248fdb174a4afc36e86d50322002c8a7819319a213e47c682611986093413c8cb3009a14dc0dc817e9f1b31241368cc4864300ac1b0832118fe10c41cf8107002e3bd2687c1ed1a0f00dc0c84cbd8d4a32845d5c1ed0bc92cfe0e48f8c8d4b07cc669402383da453c29890f31fc606b40118045006e2eac59f933f03864e446878d07197a01a629b804d00d21a948c5c6d523154e460fc8cc9199a32cc1b092bf009a4e3e35586ad00d12eae0d681ed175e2eac58e933f0386146c5d68ba306c2013403486a70dbe163c18f538d994232b40fb8ca6a5bb10cc67f4ccf999e07f496e4ccf999e07bc6784b3f967e07e459b51bf806e46fa9c5ccd303e232c29c4c46b0c7d4e1e31f861b0c2a0932383c707194207ec663470783ea07c465345eb8a0e1832289c1ed21ea3944289852d03da4cfc01280410bd606440d681c30e0e07e46838d0f197a14dc02685570e4a1a7c0334707999e33346648cb3257e0d8429b8706a70b19d491285aaa707073c3234d0f9a0e0d8467e45eb83da343c0208e510a4e14b40c881cf0bd5343e02081ed03f233447288527032233340e7862b198917ae68785eb1a0d4e060bb806ca6ff3a64225537982da3cda818c41720621e72990d37921c544f6022913ca0c7186c7e28ecb0c813fa62db90628d1716dc990900c87bf11ec2018fe907be1bdc37e87150eba138c240868a9fd311ec309848508fe3fa29bec5e90b8943de25f82dd21ed4dee26484291f7617fc8b4867b00863adc4a053798e021bdc3cb53778c2e427237ac6f50cd14dd62618413079d4dce2b18386a6a705cc2785041899212a27adc4c509d617fc8b48fbb020a4d4c32086470c32410429283bb1eb54dc6749894ea6df16dc68a536d827e04340b48160a6d704340b49056a6d3132c2d09316a6cf05dc278536585323fca9b1c52321aa15a29b0c4f50a72183431f535f821604c2028c10d00a14d762989244a6b706240c2828c98ff145c63f4db7827e196417d82ce86ef1194236845f21aa077c1bb85689b1f07742b44d1d9b7e08ac6c746e79b6e34740dc86e69b6f062c0df86e696bb36dc1b08b5c987f364411c8c3e968f00ac5a353598a42168a9abc4c7064a0f329aace171b6a08b46c253539e6e04a476d53518c360a947e286410a4648128e7c475096e473c95a534f8312061c16949938a9e264a3fdc1df026d1fe63fd87f891e34d3c47885f511c94d3e2f785f311cd4d3674d80aea5770d848bf4a7d89b629f23a5c10f0e9547d627a92ba900f47d44ee85f513a11fe63fc85f5100d3ea6238857d1f5139f60858e7ca69705dc8f153498ace4d1e30d8470a68b14ac1dd84251e6e0ce29a1c0e701b2057a9a0c4c9263949766f78d53035e3612913c13d02bd372e9138e4498b338643158e108e1f3164387925c9a6709c46994d3f84b634ea69acd3f04aa09ac69a4d3f9a7e097c6e5533f83a63e1294dc2eb1c9d0b2617782c8a42b00847609214a38f4a6c29191c69eff12e47bf533d82d21d22730c2ab1cc11c1e3838556a677048c2384ec7839e3b1a99cc2130bc93b16762923aa66f14740ff9176a66b1bdc79e90292667115c34453318c263c42997c29f0c360a42996c2d724ed40de25f82dd206d4cae20684e6a65340747339065806a041a81ec61b05d60aa4088829120c23f1429190649b0f0bac1874165868a40f204ac09502c92bde57b923b1b0d3cc63258f3091eb11ec47a532782da1d22839d0730a214b8e2098d8c80a305b402892e2a64b01740d353238c2e4282028c05102c14c861f18714a63f16cc8fb531d8cfe191c320853b0dd14c6e6ec8d5304a20aa46f753199c2a354c0f98db4a62f194c1718680a47313043ab9238817f148432340b7816e02fc01053158c2e1a62989d313189e33d41368cdea6274c4c626826718a54c4e132827319cd4c461d1835f063d4c3e1bc8338a61b) (ReplayFast.packedGroup 6 0x13ec26084c30fd6168c2c5817b22021f8467e47b5818e306a3c1c2f50f061a1c3b785090a0605ec2de936e8f5705ec880478385ea1e0c261876f0f8a100417a878309821f343b681390ede134426287d90c96130c3e2838d1f861d6437c85b12052115c84a47838f061e3417a84d70f4346c43d44783a60a0bd22e3d12f0f190f8e09c815685eb0f8c17a88050b8e0be43da45c787c61e3417a937710090bd61f180b90f161a1c3c6876f0a12006c28180150f6a46c406985c7148502e61f1878d01721f4409f816f1e761ed205cc1711ef202e43c18fb902e23d2427d85091ef2168c3b783130a060bd42de8809220229f42da858b1c511e0e3f582f50f8902e605c81711ef21dbc28485030d0e16f43d684010b6e05c47a484fb0a123de42d180b90f06108c9a98e350b161f623c1c7bb0ed211543d543e38f1a1e0c26e83e323621ef21f1c7a10f0644d43b783ff095e16dc86090cf05ce472406183e315d94726791911f02de1ea2860c3ff095e114422b84e3218240a289ad1350f89471e06183e2a26b05bc79787ac8f071e843c68783226a1dbc2038a6722721fac94787aca26b1e343d09134a27b01fc09951358ede0ffc25787832596139a3c1c01f001e005400d87790f061dfc28485030ede0ffc14f82eb1e5a16f43c887c90b621e3c170913d061d432e257838d226a4cd4344871508a2138a7dcd3230fb9299e06385b705d20dac0ac47c9895e299a3d0c7a10f191ef63e487bc8f431e8489791b10a0614242e3876f0b6a2c523d2c0c71f711e86007801f003600543b390cb225e1dbc284850323921e842de91c68f4320243d093690f4a0b5c89251c78626003c00f87bb0b6245a43d88107238d4726865912f0ede41c43de50cba196003c00f801b002a1de28e3c101193546ee2638446a25f196428485030b821622865c76f0a12140c0b493230b8e3cbc9b787bc8f1b432c3c68169225d44f60778e3aa25f44bc865d0cb02ea1f52865c76f227a142400d8503002a054406985c1219544f606180c726d61e32897c78d1e5e1eda88ec5ed02f2345a885c5ed0fed432e2da8c1a9a670e343f34d2182d204347d64bb783be475253ec1711ef23cdc3f04a759ade303c0f88dc48feb05c47bc47f3898e47223f8c5ed0f991fbe8dd8bb68fdb34ec3f68d331a691fb669d82671a690e3e1c7894e868f05a41a347c9821a34823d7d0cb1a151e8618987fd22d220223cac4c50f0b194c3c2476f8ede1f223c2c4dd027e3ef23b7ca750fe21ebc3f98785098a13243f7876f207e1fb23c2ca750fe21ebc3f982c90fea184c1898f8322a21e143f7847b0ede12cc81f813925161fb438b87191e321b947ac84470bd203ec318814b05360b5c3ca823d0f411ebe88e87171e821dbc88587ef096229d43f8842b062a17bc16d8f0b0f5e29f43fa511d8ede29d43f8910b0e1a1fba885c65f14ea2f8c3d78d09801e007c083916e97c713048e44a759a121ebc885829f17c61fb4284850d0a0613ec170911d0ede040453a91b09a132f8c0078d089bdb07646f6510b8f5e2f8c27d850d0c1a4182667cccf271902e630d80b897c71ebc30d80b90f0a0c4c8b487f31e4e2f8a05cc4dd023202e25f1c7ef09623cb43fa876f15770ba455d4bcf893e12642384bbb97762f3c0f98be2a1a716d44e650858426453a83bc4c91eb1408e17082df0b51403e29485109fff148c9a44fef840a0912381c70302693e7e1a2831b0e693e3629892049e13080c8df4eb583aa484a743c041032939667ab923e9b0f17d48694d09803e041a67fc47d1fe5338669c8c7c99b3132c483483389c220ca5eec5b126691a2e203868a963b408c3af497d8eba1bf43cb49798ca64dea4b9c56d12c6342a4b2c345080a16c4897908292973f44289483d8b86340a124c61f04920a42289c51312f220f44b98093004e252c4b58111053a1c5c73d8fef107a25cc013894b12d60bac088851312f22f744be88b1a652091c997483d804e252c4b58111053a144c4bc8cd912ca11e458e88b11e4224a494b8cd1107a03ec0c8928b0e2e3c647eb80ed081e33841318ca899b3009c4b5807f1296334614e895292d705d40134513804e05e48b9896b0a2625f44af869b1e6e25ca58ec16919a1144e01381791ef225ac4af83591e6e25cc18d8cff163a41dc65f901d0a2604ba668cf2f1295257e880895e999b10042c5864b216a33262d893350e8d331637783ac92bf3d244b28e870986403c4af4c7f855231fc3624cc38b66421265fcb1d20ee04da65ec4c3260932ee20d9366996744ec8794ca19d6a4bda035c47506360ff41a2806a98ff05e427891cb260a124c2c48f250c2e471c7939151083617ac2e04c5182723f5c7848154989310bc88542cb85960b4a0e6c1cd23392e3625b8b8c988f32ec0de8c9e982f04449284bb188de39640418e7f02652eb666a8f9f19bd2ea61708d86974b00ac63f40a382ea028a5d1c2f305292e3623a8438967b107c1e94b3b8c2e4c547ff8694966f136c51a923b093e1622596c27f14692c76021833a86573abc1954725824211c2352d149229e19f22abd14f227a0642289c1231e92252a1daceaf0cf50c8601f83b4843f149485840238d4a32c4011817f19fd008e01181f90d4a07b419085130aae32c40e7933f043e2eb22abc6a51962155c03085130642)) (q (ReplayFast.packedGroup 6 0x31c68c08c7104a6368a8c0c26d04aa31aa883ccb31eb13b762b98edc99c348846704fafa6063ebc632506184a2378a7bdc5e920c115ae86a856a99c74bcc640cc8104d609b46324c81990209d46a24cdf8a623f8a66bc38d0f21311e1858d10966b14fc60b41b7836e311c65b41b7836e338c0d78caa836f06cc0db8ca496672ccc0d98b349947130c2764c4f827e0b3a622c5c317fa40b261fcc3f1c752eb65d68c4f188a441c9894c4f975a4a6c86c84f9248a32ba5d6cbad189e335c7bd826304ce328c9ae8cda989f094412a824f04a633d4653935d189d2eb666f8cd5175a096412d8c4d26ba339a7bdccd519ae09946254c45a626484c6224ebd8a023af2622cc4519be329c1348c4e988b3114652826f189931161318265188932be7bd8caf04e2099c6524caf99ce098c6574d678ca6132c6b348a391460ba449f517d91420ba449d517582ea01e409b416b898e3d6204ac16b021a025480f438b898e0e2a8afc175252940e6206903899433284149514b84a209546b95139a2da271a89ac1eb1fe2050c254477583fe1dd2897c0f3020d447623780ef01da04d2693cbbb03f207fc693409988c2026288ac4c924dd44362f98710a21711842be8f7289e712fc2794ab585f62ad2878c51b005e0c7a86ec519037e2efa867c04d0362019a860c007068141c627a915ea0d32ff485c4a9988e2037c54c506589960f4a82cd2ef0c7d41562638906a01313148ef4ff7898e402a6dec52703a615a237ac4cb079d121e6de8c0103e23572110c52d044239421d6c48709121bd41d64fc38d72114c9b84fb9817a0f4a7d7cd4504a634f2713c56d1c212d4e7138b529f33067c14a4f6b819a40227a5c22919813cee29285231eb13bae0ba811125cd3b8611c8d849d77185c36285230c893ad61298c889c4f389c6c04eab9f4e04ba1abc54306ad3a0632181331bda1c3a72bc10d02da05822afc6010abd065e02081969b0708ac1198d829c6b48642d44e27837e346a6f9d1bd20b137760bb83489b27099c13287109a7f14949874d3b94fe2c2c2198afa9a6b09e451a4d339d4602aa36bc6d70301075e0eb81969a2709dc1674d0980724b7a67ec5f50bde25c2647c5730b81321e01d8dd698b710a4217906488571274214848f0be20cea046c033085610bc04692ae9837102c8784bfd89ea13dc2df4be39b3a39140dc8b8a97af08b46ce4b9d85561912576caed17fa389c1d38e2a973737d470682671c792bb65768e39074a303a576c3a307523012387c70f15da460462d826b190d2e664da831b13a51fb63f68d351a751fb669f87ec968f16fc77c8ee095db1c3c8c0826304ce318a162c00922950b0e16282c2958b0d743c04ab5827e3e62559c5ed25252a5e18d8bfa94fb11bc5eb4a67805645d2521c4b320d11e06018878080d712d4035495d8a364c422c9c51d0b251ec626587b08647147c1914959841e3aea404c6170c7d1e3e2b98f5e8c6f01845a341cb839646a22eec5dd0c6d196e32d878e80ef046c03b47fda38200523fbd1c300291fae01b8eb48fc30854559422384462b123dec09d25011d0e26387428f773fdc00a47b5a6b63aaa213c477084d1ec6170910c8f5311f472b4791896a41520f1c47903c51e3e30f8fae80ef01dc775432380620c8a3c6c6190a7e19122adc6190ab619121c7c4b3071d1e1e0868929019103f632d80fc8f07453c9bf47818a3e25640c747799c8235bc0df8b868eeb1dd487c93368eeb00b41d380aa8ee709741308d728edf131c4ae476796d206c46a2476389ba12a423181608bd713dc2f5475b9e96319204bc1870012006c04b8e808e77377464782531be51bee5cd8b9d04aa2e62314c51d22f9171e6028e3903fe3582268cd151a0a172c68842f589662ad20a8cf9508de3daa069c07d219102e60838021021e400a00ac0d3002a1f6400a87a90ede0bd400a80b9120a41c43ee40b98df6005617a801501a602e43b781510b8e05d409c84d10e1a1c5474986290f4a2022314c13902ea1344314925b0e1a1c5c78c8313207e3c4c16d864b1f921cec3fe44d18c52496c2688801100a12fc16d864b23ae17bc3fb8f0b152e1fcc3a38d330915171e89c920c8b7b442c40041518a1a034c27d80b90c5205445f1860482a30c4c8e68d090f620c4c8e680d31a121eec88e80b8802b1db405c80d3002a1dc43148be31a121da200ac0d30ede0bd43b9800f003e006c00a8767236e41c43ba40d381a60b242e382f500da02e2069c5c70a12140c2de82f502a21dbc00d801501a616d43da45c78b8e05d437dc0b90ede142428187d10c4e1f742de85b10c52364c3e092552229171e2e381750fba189e48287a88b8f0bd43b7840714cd10c637d875b12c90bd617a933d01721374314810d1f6e189a17ac76f05ea1e2c20380b90b8e10c43c885b108f61d8c25987779fce138a2e3c54f0b8e1e02051c2a70145171e2a6855121ba1dda17ac2f50efd10c6007801f00360054482877885eb0bd42188787017218a432f8be288631dbc8a8878f0862171c2d88790886310c428680b90c5213ec32f86050bda142428185c70b7a05e468945c7801e007c00d80151f7e1de217ad1510f1d02e605c85c70f1a0bd4007801b09ae007c00a91b10ef1171e3c187bd0b8e1f723dec2f522a21e34796878305ea4c1440483130a12) (ReplayFast.packedGroup 6 0x45cc0bb8a33095a13b44d7841b090627120aac7e3104a275430989cf0f6211ec89f87151e7a0554462904505ce4db204cc7e301321334462810d02da211c4ea8fcd092a130c72b815f095a0b9c06191e722062712423c0990fc6133499388c4899b02643f1938081331f8c4e989cf0f6211ec89f839f0e2a133479e88470132330c4ea48478fc6231446b88258fc643fa395c7e313090f862eb87290e561bdc7a0902107c11f8e3f188251f062052412c7e316f61f8c42387e3110e454444287e31049221e3f188470fc6222481e8887253e1f8c81e8887120a222c44482e90fc605e447a8884913f05e418747e39f061f8c45b8175126a3e0c46782c90fc623a44b784ad097a0bac45888e50c26227a3f1c93512de233c16482e1095a1f8c0ba890d05520c3c17389e4921b12f420684e70e2a3cf44d0899513391f8e0ba8935027225bc46782c9095a12f41758eeb11621034121824109ce1c5c78c932d0fc625d2473c07f2519233e7c188e7116e239c49a890d119d239e0ba82eb1162239c49a817505d622c43438962921b3cb44864935926a45444cd829d02220bac4ab861b265e3f1414a82470a7e07244b849579f0624d48a888e3059225bc2568a19143a3bac1218db113de46dc7e5493592ae267c49a895713e2266c4b784ad0b1625bc2788f2d0836284c2e18e49048216a24abc957126b24d44f8899b133e44044b784ad048609042b685a90b163ed44ce4a1f8b1e144a4f8c179133524d649a817511cf0bac14e8f8312de12b4187902314423bac51188e7143e27c41748c1a944718242c58e231c960ba44784a218c12288c51085ef1ee924d67df8a1902ea24d204ad1b101293e267c487469f6b36c472049ef881a102c4f74a138b66284a22ac40108a93c6e07780e718093c3e24884a30cfd3a0605292789437191c30a860c92df25bc7bc817912df0e7c3d8817512de266c14e8ba892df0e7c3d888851f06238c50d8e8114323cb450e864b1d4e1d647a09037048225ba740c39f0f6205d44cd8935a50e286c49a896f05be3ed249ad2b50e9a1b9494182431269399614981cd1f89396615286430266073414a4da7854a3c6a6b3c5e91e212eb624984a3079d2e8e2858020973701fc8e947b18f622e6a458c11111612e6e42b884716f620964438f83102a0a740888eeb10ca103c5cd88890962459438c85ef0dca3c4494193310c2220944458ba3033e457a5cdcf8720be222a5bdc957108d280e063860e85e70bcc9bb47b18f62280c4c28fb711892aee1718d6694071ec45014a078a4e14c4321414b9e323d040a54a03930a24140aa4971834e4684003915c82ab04e44ea82e90b6647dc38a928b08a61144823815491af275443889d2919f280c4d047b1895a281c3d88971119e3e0c47388e51e26192c46b48cf9f0623947c388e90c2612cc44fceeb119e090c2a7840f113e0a6c6924971940e1ec455d897112c73bac0ba829d05d612cc4b182df16f62414304929d14412dee5118a1f13e2144c787854f056e008c8ee4abb85d60ba40ba8cf892e30b844b1c29d05d625123f1c7190dca1c5c78c8139096625c44b1847b0fc5281e3d8895785d60444997824702ea4ca20a5c14b1e1603ec2f48e808f631ec44ab87b1134224364ce870d0e321b9438b82c9121925160ba830e921b3d044cf899d16f64ad49418945047a24324abcf83116e1a1c4ce90df0e1a1c5479e89568f633cb44d08f830f6222da502ce590ea11ec63d88a03896604e41748e650c96267a3d8cf2d1f061ec445b89a105c20ba44a282d7140333dc4fec3071c012796154817519f2090c5d649bb8e2e4a2a46bc90511d121c62598aba8fc7184c97546efa08e253a222c0b5088912b62568a030dde280423d88711b4e1c5479e88d70fc6281c2568a03132b184c4ab44ad937621c425688d7a4a2235a256c6ef140212b4438899509c2139c4f283fb080e01fc15489fd026e4a341a590fa932b1f8c8fe8a06925b0ba498f487182ea26ea38fcb9b1c1a37d413182651ac24d7464840998cb20262377c6ef11ae1c7c4ca46ef93761bbc50393050926410c4ca46ef90e21bbc50189bb02f24284502899523c63bac49689e518ff11f496d46ef937605e48508a0509e231fc88083fb0836281c4f286ef13f942868a889ba813304fc26e82fb2142026473547e580fe40423f1c90513291c7e3f287e3137605b4668871f006a45ba85fd0bf2651494679789948ddf0d1432586eea2eb04148ba4fe9868a1bbe17480c71fd10eae2d8864b0976162c1c693350dde1d1c1d552218b6616d450b51cb96e6354c0df8e10a0af2fd470a81f91b69369e25684e49a8344641c891ca9a4f05a482b4bbb9a4e369c5dd81f11a81415e08680d120ad3ef600a84d91f7948668d49146a29710a489092e49ba3452c6e88d3d04d6379a75ad219049e3ad290ccdd904ca31e28eacd1704ea31528a5d14b1a8a097c6fe51cb800e004406051c98ca60b428e2c491092a027a8e1c49505a10fc618a831707e20052019c0910065470686b8194a37b1444327c4c90c9e17ec33f51b785d22872551c019154546a600b800b018100ce01980c0a08310a48204e7982023f1c73c8f4ea303375c8e24da98026001c0834da3832248048ba4cb3899240d46599076889b13242264c7198e231b46d482611b3d))) (q (q (ReplayFast.packedGroup 6 0xa7451382df0b3a08f449d459d853637ba2cbc3a10336009c2cb859d13b6273c09c89c59efe22be49686b88b3b22bc2e289868b2f0e840cd813913ae16740cd83a1004e261c08888af099210a43e887cf0ca60b8c32d93690d022bcc2cb8e5d2196405489c84251c19264e4e289ce915f276445789d713b6261c3258da70bd2227c7818746927b0f4c07883951f4d22be45789da87433f441d049359daa3ad247ec17919a201848b780fb22e61eac9a58a0f13f224d449e44ef820212e430985f3084e1eac4c944d585be11261748e008743066c22483a089170aa4088861b19a24d4473244499e4e1f8c0bc8139219a144c224895e8743330c27783a102220a942458f5b13a604048b9817726963eb44e08e67124226d40308934891704e47ad91730c9612fc4e284ad0b1605dc33488fd20390e8666184ef07424e044ee43a18c9612fc09c84d51eb6201c3048099113e2c5c080909f0e8e1d44245897108ea1b0438489b3029e10ec73483a09eb713045ab43a1874226fa745d38113a1187e30f847d26c90a4615982b90521187e25f8f070bde0b9c44f861f11fb1d4407d88fc89df13bc9c089de89df0a9430d811109ae45cc0bb934b138640747338fad124601e48c089b70686102c2a984ef1e6e2752661c98d131645cc0bb9101197626044bf845513052ba69c08988938b17d47bf8fab113d267673e8134915f0ba4783471d87224d5a1d5ce8320bd05be0b78f2e861b0c3467b42f188020eaa0cdc2f103361c747c18241115d22b62b6829b1bd11c76178819b0862231a2cec899139d10c67db89868337197c26b894b098a066c7a491511f9e1dfc3be8f5b118a040432982e3262e19fc5788c890b3a165c094811d1ee61c7478e419b8cbe252c7e79151119a232430985b3033623140808fc70e021c2c79e86c31389066e8a882e3119a2324309877d0efe13140bb84ed07f6066c4619009117e11f42a78f7d0e5a22d437281110cb63a2c3168e5d26f9066e46685b307b2170c574819b254a22fa0cdc61309a6153c218834503351a462db869085e30bc401388ad1f0622ba456c2f10a26009c0bc8f2712be3e0c459899d115927be79380268c3f04447718f650c3e178414849578c26423a471c5f5113f12fc78542f192ae227c4714095853a0bc49ad84dd0129238e7ce8f8311da23bc66188eb0b66422447181010bea427c27989eea1130bac14e81110c360a5421482df047a2bcc4f24f9d9f6e231a44fcf9d05d60a7416f889e9f3b3fd408888cb119a3e7446482a502ee3eb479b88bf133a23127cecff51196330e25f85ef1e161d1c79e8cc29e6b170c70b49579e6a255c7c188b89e6b255c4c34f078bde12fc79a4957a19a22d44c5816d1ef2440c84480c31e0e0b9c4ab864b130626047ce910892af05b47bc91032112030c9bc89cd1386275488489570df1433616f817919ed3e663128f989d47045490741819d460602865c1110c9e3a447c885109f27102c7c950bf81ce039409750a1802a03443fe4e559caa24a49665073801241ca81bc64b206d425625c84bd09592596202854f12c925c623b85ed12e141ce1ca85f092cb16c42ec87290dee3cf44b2505fa19a0b3a3c3c1690f0d411e1ff90ca999b12ec66643f787e20fda3bac0870ee91e0e900878294fb118c53e50218052437260bc3a921e12576015895c90af1f8c42b4af9853a305a57bcaf915ed3f362ff93408de312ec3784e7d88d239f2112cc8704493f2e29493848dcf01843734fbf82860e543354fb582063bca7d2d0491d553e4626c86251f490fa61f484708c2318449074eab821a05a447d8eaa9eeb430c321419d823606741494f619d060b2c2884e739d8239ca7a2c17724e9171626485ff0c360a943218f3b24f645a41898fbb0cb60b8c55d85c5200a156472e4e7781d604ca2f3d1691f7617fc21484db0c2e179c97a86c50c7e0aac0908e851ea1199e78c8f410cce3f5c2f48e769d973ac4225476f820a1dba628c429098e10541c8816b120e44641898ec093773f5c6288f1908a626ea739c4290e86131c741907292fb16dc4be917092f317fc264842909ba04fc32989790cfe19ec171832a974704340b488fb09ba04fc3298d27019a12a45d1839c9cc749ec8d882a52005396602283889caf08ac6da4e23845636126d8c3f3002913362c584cc92f3137409f897899433abc2d24c1b83ce079428880210c4a46425d8c0fb14452dee15882b70521288e03e85d09443279414a4a1d83fe2e9a4cec475213d04ee152810d09ba05a48ec899d027643a250cc61b02223962509c5631cc20aac5d84a03821e01bc09a49f189963d824f7c4510eb242524f2c4711df64c924e2cfc90d11268679e909492af04044ab499f82ee135c881899d821a186c152901d2652348421780f51941266e3208ecb0c8925d615281110c3642fa4b8d0e1087125be2908b3e92c7186c08882a526a20a424abc5f509e524d62a98f448b3f167c8c448db814a236a486c4051405104e2618413201523d6731824c91d3375c8f848e59ce64a8246bc5011111233e32a8588917b3bec39348b78bd2369a458c4831179222e89b85689113141c2e0488781a2377a442c0d11f21211e2a985d8904b16d41f744cd881a175a241c4731e7d026604c81558fc6274204cc7e3013220944ea8155098a) (ReplayFast.packedGroup 6 0x1d4c1ad87a88863282c4f38c7f125d07a606282b5033607a4304829d02ea338c6e88247020e01e466841e985d60a749ad811102ea07b47da87f309aa400c2638cd102860e540ba80dd01da027c49e81e91c690c1677588ed11d6234423e92db252e228215ac0c502da0d240cd81ed1f0610c42cb87e30aae0ad42778305128a0a9c1748be91fb61672182c1ed060a052c249849517ea40d47f18cdf041a13e4936844a860b0c140f68def1aa62fd413582512352386476a8dd889df0ad41a4816d018a1ecc2cb87e30aae1fcc83c84ef0c3e25122cecd47031a24e4783893689df0c0c0ba84d517e90ad61a4816d018a165c3f1819b03da0ad41218782856b066c062816d056a265c0f684ef054e26944d1890f0bde16440c68d731f9635ba277c0c5069205b47c184ef08610ad61a4816d018a3e0c21887b30b2e1f8c2ab819b03da131c83c814b056a167430fc299134a268c67f89908b3b165c3f187f30f6605d426a82e917ed0ad63f9876f098e10a40ba82ff055e0acc15a8faf1ba2040c93080b909aa0e5453184a88b2f12e408089a512e2268a2abc34902da03147c18431033602944cb85570b2e112618184488b2f05d418782e72615155e1a4816d018a3e0c218819b03da131c0a584ef053226944d187b31fe641e423e899089df0c0412182e915ee35546f8859d035e24da218c16d11710d6e2f7889e829740d488340c582da0d240cd80c50862231c4de8139115e49da062c16d033603140f6898723c60912062c16d0296231c09c8349018a27144e740c582da13bc0a588c7018a1f3c3b790791f7617fc4d88129130e186c321854d0f9e17fc3298c5106b513be0a5816d118e04e4062834913ae22644e787cf0ede10a44eb86130272132c3e8865309de155620a83912036241a277c9c709170ba453687a487430ba40638690829705b421840c582da0d244ec80c5118e04e44c9816d0f9e41e44d884c7018a231c09c89d9097e066c0f682e50692261c08883a1054a186c0a586c70eb20ba46f943a193b2187c4eb40c5869205b44ec864b018a273c84f88e308a211d43a389b11e7a1a242d786ff0b6e271a062c16d021a066c0f682e513b21f443e78349098e05a43c382e71e0e275c062891d0aae482a0b6c349033605b48a883a102f213bc79b848b02f23cdc3f18f7903da1eac65d85a90aaa170c9108e490b1e26622aac1010272427c47184750ea21b048a2898e89df04e48b98f270fc642543d5855509de23f44d444ef8f56040430984ef0be639e4213934b124915560809141213e25c43a884750d8245144f443a1a2a232f479387e303da04042d483a11f062374052858f181e486464c43a183da16a43f18101097205e42fa858d12e20e84154848b1932392c6fd90f521b241846b743a183da182464b92191f06236c606416d8692066c0b68fd1074110ee2d385770f390e860f683a122e616a41d68f5b03da0b942aa843b13a6270408080a5190a48645f7443ba12a04e432586690ea21b0421d455582ee0a949a58e67203a4ca46f58d0701ea353c1288dd4887726144c081011e9d0fb607a9146874307b4172938122e605dc4ee89bf1e6e029440386091d162fcc90c910482db0d240cd816d1fa23d6c1d088cb118a12fc325909f0bea238c080845108ea1d1c3a888bf1e7a1c24344843b063216c4461807f24fd0e860f682e5133e45cc3fb85a9075a260405283a117dd0eb62c6858f138105b60cd8fd11eb607b417288070c1205b467a43a1954646a490c8eaa82db05b446488cb23ae23121a4c19b03da0e841d689db06920b84121893b0d4a482a1f0c7431f990d264ed8349055204e40cd8a29097e15541f087e3020217d48a087510d821c247a7843b171a283418c89f700fe107c1f643e18aaa28a425f834913b6066c0f683e1141a164491643e18552201440184d514521634401907913ee1dbc3a1880503da165c50a8405018e16d41f04597898e10a426c8415072244647fb8ec11941135605a90030216043c222434993b6289c2aa83490fc617cc7e38e7b0e724a0c4d391e312750d260cd834913b607b465982e109aa3bac4d344d58486289c4fb854f127615b40c68d4c8693289c4ed8139033628a42aa834909aa1f8a1a4ca27145217bc40189db03364ad43a8874d0d821b949418597127627dc153834920f203ec8a28a0c8b2f1bac49d9297134d15560ba89da875b04e41d6817909e20fec79b87e31ef2454408087ab1976155450889fb142e163c66b45558202155405291450b221bc22aac5f5239e27aa26acfc71ffa45021d6cfd1075a04e44f084bf1eb62754080814f0d861d4c8a043ad814a45cc4e143a183360e844778f8313b50e861d0915109aa12fc79387e3020205e47c18cbd09e2237c1fd80a50b221bc41d6914489ab3e0c47943a1919a3fd44c6419b83360e842cb84d50aaa25ec4b082eb02ea40744ba80fb1ee2144c47f8f7b113d23fe25f813911fd25861d08555128d22b626392328aab09042cb44d58b2e0e8426a897b12ee251c14e8eeb12c24a5c23e86bb25b6155428982e1115927d61708448915b22b435d47a993ea1ea449c459d9e0e37c414d893889ab165c0cd83a113f20bac26a859c941f15b434b8de893f3167416f82e9141e37bc4fc89a2941f0c1470049f9853608f4487459d934e)) (q (ReplayFast.packedGroup 6 0x72461c86bb235a06ec6f7827f0daf08ec70046af958a381a22ec2391871035606a8c3886ff0dfc43e443b804a021c6a8927d01510e8e73885c0841b0b0c70040a78b2e0e8c5b980a70a5a085c85c8e17041a2fd446f8e0d07e21b5c4768e07218e3a640e981c3070e36141a6822d0d5e15e46da420d8a5a085c85c820d044636d406c81c31b0630e2053c3a31aa6237c706843b17ea201447f8e1108ba0d640538e070a3e238247fcb7311be383421d8bf5074620146a988731252381c29588fe88bb148459f8a791b0a36d41168e171eaa08fc7a8443b91be0e8c10e80d91872117421d8389007e14ac06090b90122249221dcc391c1a0e8c21d8f551c2e39bc1ed840d10dd117646f845c925300a48cb90208daf3a8470383a506be2182357c52d030646f42d5445d9c1a2dcc22e843b081a218228eceb11c0d0e8e2cb8e1511be38344948b73127a14741ac88df1c1a0e8c5fa8e15004a0e9c0e989451c0e3a640f68203016236d435780890dad251628d88e1010e23aa49ece1507462fd446f8e0d074e10ec20788608d6f385c70885c91c2914761d18bf51c2a0d6428e86b71c0d0e8e70a80e901b203947068c3916e624f410682150fc236d47088363045636140e18e991c0e0e241d18860927b354c10f81ed03e636d40488e970b96385a49bc5c91c2124be8aa913e924b1bc470b478184fe38021b7c28308e1087e6a98b7315e22bcc1fd87811c0e00fc49281ad239606c40dd821f06de36146f791e90a7e29f47448283247524965b980290c521b4434f89250a4a24a62e78e10924b2dcc858835900ce012c487c0d918711e066a98b7315e22bcc1af83a30f0206b48e581b1037636146f7853f14fa46b40d3827900ba3ffc7bb40a797ea2dcc295831306b2029c47fcd5303e229e46da40a797ea20146a98025014e1acc36786a92042384447f8c391dbe433c6c248ff94f236d46a98bf51aa208cc0d681b10376385c6c28def1d6614e485c8185165a2cec5a3451d9aa607fc5b980250a3a38341bc8e1120421b4435a88af01c630e228ecd5303fe14745b9802515e22bcc1d385cb0162385c35986cf177e06b48e581b109a6149475985391b0a29f431d8e8491fb14b410b91be91df00bc9a6831e91db085c18c933f071123ae4018c3891c30e948bf46b79aa62dcc01783a9182e07fc3c086ab239606c435b8d85115e3b7c61c487d8a7207647fc487386ba0e94433c51722fd145628a83a9257520160448087100a36d2424c8df1c191e1e29590b088bb0d8c1af8e11043e381a21dc43b01d2383407280d911c221cc5788af308161004433887d20f6124425184a5072e117410e8eb906420e2222ec8e11c2a1a0422e443b8876165e0758cf68877237c470887317ea38341d38e15074a381c2958597080221f43c390b908751e1e5b98af115e6090411f8217104e354c0d881bb1b0a3b146f745978b2e23844338873081603b4706459791c2219c439840b1c1a212441c85970b1e38543c390b91c2e038c61c8a790de11e1e7a185210f0d212643380ef047e209c2a98e110ada399c42448e38466385a470d36711bf03bc67b48dd96e6354c8e581b10a422cfc6c248db8366384246cce1111a3173c70648b9845630e2457c087014d228613c8f76913f4b1445f487f9e6649ca40ac1b91c2120168bc8c389007037c67b47b3937a273c18d89b08f534bb442f478b9b0a1e2611c8e168f0f4bf47084783898a484234bc5b30d2d1d0e8b689ed081627fa385c5b30b6a2852378c2331b691b1e40988110636205235ec23318711a5e2da88828d2307c45fa4689a31e361230fc85b0bda215a2cecccd10fd165e2d484311c29155e25d90b489df07246c244d589aa252c2c7887689ab16344ad44d39bde354c92e81bb231e2dca218c431143e282a22ec88f0b1621ca224c58b137910c62c6858b12d1109e27c85070b490f7625e84bf1381053e25c8ad50e161c14361874d029e12249394349871a16c4200834886b7100499a434989a6117437c875926660f72182c02319e10ad66788a1d194d066e1e883cf094a32820b6d2d5194103166838191008204da051c0c5033607b40518175055205b415a861b05d60444733929712ea0a5468380e508523dc494a89e51dee13d42d28a30856b05d412182a903da0ad48a78d071f0a3dd215ac2a9263637bc6a9826b04d238640f4d0d9191105b605180c5055205b41a4819b03d2186c17581111dd64a5c14a82a78f1a418a0f4c24305523e0c0f68da311720c041748af71aaa37c40d7890e814703140b683490336028c17081e905d605bc77582430ada0a9c3f182b511d627cc49b82e90aa637fa15ac1010972184c2f98697084d0a9e17082eb02ea090c088913102de194c0f68cb31252334403780dd0ffa3b041678ff120822b7c553818d22f907a60f681e919660a9a0f4c1e9054f1f8c4d18613211e090c95e41e9934613247c1865305c207a415a82a7089207b445088d9031a0294553914b17790ad61708243257a37ba0f4c2e103d20c0c3298f83099227d43b784290f121e2c83c855511a2259447041e984864af49548a0e8147031415a816f02da0d240cd81ed053a0c1409c80a303d24a5c6d140a39dd6044414e81751e42028c07d835b144a282432591451f5643da1adc6130862451435e86c30dca) (q (ReplayFast.packedGroup 6 0x333a188c3111c0a0d8c5b5431186ba0d7c5b7420d841a2d4a11bcc33172607fc60e420d841a06cc0dc8b44841b35345b781b11b0106ae2bf90b2831f0ea447740d58836222a058cea11fee3a7a056c5010a824d82054c5271d65029e48283d6811704541494003815a000c058408588c2127c349402b95de2b842198a7a80230d6419e40058022001404288fd042e14b45b9933f1c2200ac0d681b9032a3614003918c805700440028085042e4cfc70888fd16e6029c1cf808b17ea2014012802b1b0a013406a83bb1c1a0d8c054927d00cd0356053839f000a021410b88fd267e3844188808b91fa2dcc1cf83c90fc2088c7038e1103862e946c286dd0a6e462a042c011000a029c5788af31aa602140d684d301162dcc8c78d85036638442908377179a18ec09284708117354c2b980610362472c46e8d850a723b7c1d140859aa6001400880a7073e022c5b981ab1c1a02146da80d517ea00b40f8887d0d661b3c5df818f0a32381c70881df06fa3d42042c0050022029c5788af30412084475280ff17ea021426583c50f1e381c4398e108357001400880a7073e2bc457983bb07860efc7038bf501fe36d40f8887d21f2063a07fc573041244d4329865917fa1692045c061011636141e080050022029c5788af3030e08248bc82111d4a3fc461c8bf50036026c07f85210a7242643c7408b80c200440028573014e151464785bf0722022c8bd89050355022e00280110a8a323c05383c31ede10445fa8c3912de03fa027cdb5006308bc70040059c2a0014708803116e603b446840319c2a001470888d1000a38440188d85014e004470a804f17ea2bc457980e31872021c28a8e07075e0ee41158235041a36d2018c0a7002238540028e11009e2fd401881c3230a3a7461c8db50116145428e4031800a38440088d530062472c0d986888063029c0088e15000a3844027803117e9013e0278d53007a085447083231b6a08dc5b980d5a31e361411580d4846f013c6a98215073e08dc015c0610a8a070c0d38e990092381c97e8ba500564e3a027c3231b6a07cc0278b73231e08de1ed8d84815f36d4115890e809f0e7c81086d10dc62e9470385cf077a3832002ce150022029c29c82371b0a0f6c5fa845d000a36f41bf8011035a149c2a38db503f20224053839f004a0604277400588ba08dc6c28d5303622dcc0028db50456037461c4005846e361422e8d5303622dcc053801107b62fd40168e1503fe134c0d68539073e294406e8c391ce2013c0438569015e149435980051c0d11760538011046e36141ed8bf50a72385422e8d530a4e074c6de85471b6a13a41bfcb7306fe0df41e844e9814e0e7c026802509d21acc2774547840615fc8e044ef811207e405744e986b21aa46a1445d814e004411b8d8507b62fd470a8031873e07fc01693370da21ad40584005806200121edc323078336d440188b8864715fc35e4237802214e45788af3039228d40d3805d00b64d245fe862313c9004670b8237002236140e3c239187245e49aa4011838e384411b801111fa085c053839f0386088c74c831197ea381c97e880510cd071e1e0801080b3085c99f4011846e385c0538d530022016470881c7187245e418841c78f16385c02c8e111aa6004411b80a7038e0c466da81f117ea0f0c0e6c5cd1c19071e02c80111aa613a411b8e1722f230e41088ff117ea03fc0e391a10a920fe40768e0d07b6063441140ff9c22029c1cf8b73239610ec1b192fd0776383202ccd5309d208dc053805926aa029c11b8d5309d201646c28e1722f2117202cc5211c2e3b7c59f8c390dfe00543788ee50a7e07240c285210af23d7c8ca91ad1e3a03f2008cd53046e029c1cf80ff1c2214640088db500b236140d981cd17ea21f487c9176839b0e7c1e183c90d5e383202cc237039a2dcc70b84e9038e1aec0de8def046630e4118878100b10736053839f20421b4435a86e310fa2e940e640119aa603fc27482371c2e45e461c80111dc1073670383c917e900466a98e110a32029c1cf8af115e608447528bf50022021401680af0d661b3c5df81ad037a069c0d18def02fb151c14089e481ff03fc6da93550586385a07fc2371c2e45e461c84ef039a3b82002c6e102fa0c44191800501fe04ac64444ef814e08dc6a984e90af23d7c26591791872061c2908e1715e62dcc27781b111ba361437f853f002a3efc75244ef8d7608e427744e9846e385c053839f03da08741048bf51b6a21f435986cf04664d5461c8edf1c22408406e8b72846f08dc0f68e171c2a13a44578db503f22fd43f0893691c306b40c848af9c2a24dc74e8d85014e1f840e98e9907a2038c22e44e99aa613a46c28e171c2a08dc0ff8bf51143036422e44e99c2a354c70b8937046e07b470a81f31b6a07fc5fa809103d6142427f84f7030e2bc457981c9235a13a40d3811500ba4d2211bce171c2a08dc49b487d805a3b3235ec207205d08de11b83c19c2e0f040e982031f0908de70b8e15046e2dcc0e68d8501ba117211bcd531c2e08dc5fa887d0d7a361243ec23911d51af66a9802915e22bcc76f81c90a7e30e40d391ad115e017402d86b30d9e4cdc0dd93491bde148c45042379c2e08dc1e0cdb526aa0b0e76f86bc846f029c5788af3040e21f46c285cb046e38347008ff107820b0a43ec2071dbe) (ReplayFast.packedGroup 6 0x1834792888880d73c9c3f187ab0cb2410c65d88451086212c2f992ad0a9e01ac44040afa59e00c633482350cd2167423b8031044645cc16a84b509e23cdc7a487e30bda187c0578f49077e213230fc3fb10d6106c32581cd1992218a2f6c4f107f63d24430881310ee192c20d8fe910dd16763d58222896b05e411144779f06088a23acf2311e910d62119366844719a47e88223046b213c1df803084470b5442e822322e608d21dfcb57091e05dc88084d71f8a369c088934b26c505ce57e8b0f07522982057c4bb015d029e0d98b58806319a416a917300623f440538874815f0c6c23a85f521c210d2053c89308ee2252018c0a705c2029c7938031014e45cc16a87e30f560efc3d587e3015e1a6c43b4031814e45cc0b98f370fc61eac01883bf90f2225c956886c8063029c0b98f370fc6182488187ab22e60b54018869b0969029e1df917305aa3fd4427930902e23cdc7e7885d09be187c053447799761672057c8570bda11dc0578f0b0e8e1d4479e8709086a49c436346a798aa4b7468b4031a60a12ac0bc82d5006225c414c80fb026e0b7c2f28ce2896b12b443b886f0c9602bc43f9092814f028c429885d10ae12d487080a68d371a6c43546a5920a22d2342c905131119a626f859785aa028a25bd05b131102be25b80ae83370cfc0cd45578b16155a111c80f0fea088a29bc53711810dc626b8f4d24720dc474445578976438c3c88705090a1d343344537917e232495688c48a2b247c036889c89a713dc89144098b66434a0b6c42902d908d611a8852877f4e04407437fa04e3a8a1adcf89216908d67c481cc8447203c429885f2206162c2ab864b10aa1ea41ad8746839b162c2ab41c58e5a176a07fcff5131102be25d84ac814f214c5598850809f2c7c59481f3164100c625b85ed08ee3e6a014c029037e0d8c8d29020800b200c002804f048a2dcc46f8e0d014e38441b18c390096001401881ed042e354c8e590212346088a053c005009e0914018852118722bcc57882091b6a1a247114005900600146c281c91c22029c70b88df0399029e0028d850386354c0e28def187200c428a80a71b6a09ac117826904a238647008c891bb20a1486c40a78412029a002cc39035a02bc70887891872013c5b9800515e62bc4018822b1b6a082419180ff004e2fd40528a671c0e14ac1e28a78815f30e43c48c3903ba2bcc5788031045636d410480ff0f1e19cc2698edc809f02bc5798af10062090c0e38db5009e3b7c29b8d53239603641208bf503e21aea027c03115e22bcc0578243038e013c6da41c78af208242cb8a790b4a132c11e404f9872238c12180af006215cc1bf8409009d02be6c28031015e071c70b40af806208d48bc80af1b6908d60188c39077e08ac11a8db513fa084407843bf95e62bc40188235045638046da824101fe0bbc1df9068844700c46a1806717ea00a41118d528ce7148485c85390e62323a29bc1c307fb085c8a4431186220ff228ac5731dd10dbe140836e8813151475f8a3487ff309c0f88c1c862b0c54591421f843e10241ff89ac89a719cc36243fd9c122db41b08e028747278c3a1431596b607c45a24113822642b2161c315062e36c211ec5790ca644d210fc9b107fa271a0bec463026502fe29480be81531c1c5d34031815200c474e8d53006202a40be821f0a8a0b0c11e80a71df10b0e70a8031043e0c8c28a421f8152072435b417d815200c41bf8e151c2e05f449b80a900622bcc57891ad074609042cb41cb83fe2fd20bece17015238540be85c90b6638444918905235905f60548d530d0a37bc70b8af315e2072c8e591a102fa467a0e5cedf03961b5c61c4031806238545798af10152070c35285371c2100c60188243043d00c66da8e151aa607cc10f803104821aea10fcdb51c2a354c0f980a9004e089c1618e17231e02f4074821f1c1900c66da80a90d4e385c8c284d3006230e2353cdb51c2a02a4161c5c905863842352c5270d130e8c8d64685837606f4708919d16e500c65968030874714fc8cd805d07450dfe2a2837f1df1165e27a84f72356069a2a0c1ed03d502be1148a00815302bc12180a8815f02bc7088e150a6f173c42440af9c2a02a40e98d53015e14565fa81ff258113be01b921289d303e47d340a9815e001470a8d8517ea13bc05485151aa613a412086bb1d321a940528f2d0b1a24c449f83d10b66105479a44e99c2a14546a9891d0a6e07b41018db5011208ac61c80dd01c62dcc706802509d20e9c57386a68a6f009c352858d124114560ff802d266e1aec36882410d3e24742748b7301ba03b461c87751c1913a60268067081e2122054c4ef015e2fd46c28e1509d214dc28a8b73015203b446c453797ea385412086bb03f20f5c6da4515804a247448f85150a3a1a9c35886df182e381c74c81ed040636d4044822b015630e420680e31c1913a627780af17ea361470a8d5303fe4cdc35d86d10d3e090448f851509d214760268d428a2b0d642a78e2689df361427481b10372354c708852719ee037c61c82391c2e151c72b44e98b2e2dca054c52701523c249aa445da37e29ac298864687b70ef434043d78326064427b90d68783124c34243bd8926429a1d7c4950f35059e0868166815f02bc1918d851142385a057c0af1b090e8e02d934886ff241451a4377860e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252179d1f50a422e6a04aceeb02ea0a7404a87e30cbe1b8417589750c1217d40ba84b10482090c06282f28b0b192c82343bf88f617bc1df43698b861612124c4c725a902a6383914d0151025604a8241049205d4775929712e50d966b48e1103f63022179c56d05e635cc6fe81bd1c890d6e1358d1685e720b44149331103d092694b829d0222197c1758249048202540ba8953039b039406281cd053e44b468b429f996234440ff8bb2839b33a4062826b1961025604a82f306b6073417584b10cc60a7c2f48a1901f621c41b4880c853f198c14f84b110e2203416d871706ca13ca34dc4511341198e09c82eb0c360a7c16e869b0cc617a43218a190a9a03ec4dd8fd70d721afc78c8e930e5e1c5c945845302a608ec11a469b85ba0a7c3a886c11fae0d9607d81751e410736179835b05e6186c14f84b104821a6c459881705b61c5438b87191e7a3d0436d8b0d039a3e2c2288457115617a40b58f630c860c64454854d081e0d9234dc2f30c360a7c258858d0e8e17a4321854d23ba1a6c81b85b30e9d1d1e25886630e8e1d4479e8f5709c21a6c58684512541205e12084e11dd622a2408c1052521203612084e11dd6259a1adc4b104820d6c40688170b1a0b6485a87511eae1384775881086b712c4419858d111217a416c92b506b61d447ab84e111012226419858d0c360a7c25886430a9a0b641ad91dd11033bac43648338962090441f8ea70ebe3d5c7758832877f192c1df474f8e9e08d21adc4b106b521fe2fc80fc90fb24b492f4701925a1c0243cc4b3157d1fa620c87e8831f146c0c7487789924992439c6e922551e36758913b24263d6238ec78d03491046208871c90df0a1c4f2486b8b661332433cd7f16b206ec69143ab94361912125ce831d820084166824b075521860d78b4c909f36a4099484d9ad237dc0dd8b809097165c187484980620c3a422c46d0269210e14e881a8eab1d547e18f7e90470fcc1fa83511df1204e26f878a900b06948d6923b09ea186482c480397162de42198b308f8f3e8c84e47c389f209323cdc1a5034614043c8c01304991e2e16d80a28f13154472242ff8c360bfa331c2dd0cc51e1e89892148f0b21c44a647818ffa03841f84743879a08441e74709a2361c5c7a092d68de3103481c9155247d1b3e36781cc8dc31bc43f187090dc240fc89282d704822522370c7e302020a740ba82eb0fc61bc404987171e321b847eb47098de21f8c08091250e22364c138825b02ea0aa466a8ca525b23132378c7e30e121bc425b81010e2217cc45d46f182ea0a745d48eeb04821c243f18473096e12cc4788101087239ec38287170e9a1d0c84f89050de11d0e27088d28e1312dc38482e10e8605d415482411406090c0d180c5114a226c16b925c8e871c2439ec29f0e6305d45d447098fc640f425b88b08de323cc8a088b28d373bac46a44b7a67a0f7e7c1873107be1bc47c184b70e120e7c26491f9085205a403f90170d351c2634390a1021a1cf438487c301991c2609f84dd0ca641043438f011ec61b7c1c9839526d243d42e185b3004e07ac6b88dc703e24d0c60844b787be1bc43438f83096e1f5c282850b0b7e349c38484091c761f1c20f87c90f851cf626491f908523eec90387808e27040438943f18a0614242df83f08de3349c3438f830966229c37887c70f7e459c9b58409238e1c52378c3df0e7a13242148f830e8645a47dd86f100861e06081869a8e87005406646f187be1dbc39e8015027e3eec08186f08e7b3e0c4538687021a12cc25b87c70f7e1f5c8b3816912a21c52396c54d054a3a521efc73d1a4e0f7c7c18fb71a421cb414c895713110f7e7c1936b26da3edc06182e71312260c1ef897e8e7b349c7c1813b26d6030c396868b13051bc608681691ed512de7c190a1096e1bc4066c13f021a05a447d8fb72006033472a44b79f061bc425b87319f6e263225bcf830e5a12dc7db898a896f3e0c58e84b68e5b3e0c7db8984896f4db47db82e7096d1bc61a3813b26d6349c0618f830966262c4c6898308121f2434586f1130241e43d84709881a101c3e3907913711bc6484897f0cbb138420785531fcd04ee086816911f6137432e91b102750c36184830c8dc7368466e46e185aa0c3a05cc007002602e236fc42920a90bfe17f82948dbb132c442845f120d1b5e20c873c8d9f103450246c798b237ba161c40117b9045e16181168237046c959459d8c06167235bc7e311891ad62348a7c8d630f243c346af830e306a34dc785174519760888e62827749ec09d42cb8cba0b2a334cb352359187e233910a8bdb3ccc81b459d866e11322c8c391082a48cc88c8444878f0f1c190455797b207fc6984537a3fa1c3225ac10b21a911de45a89bb10810efe25888e485ff10a44f242dfa01a455456b42358b1a174a111c591014a12fc27187170db23d047f590f680d7008c688403180620b7c0354031806201ac795861d241a0bbc0bc8ed9260a12542498f27061233941628e4f240501ae7e8806b006219648b982d5120a08d42c485af16ae32ec21a84c1130226140808222846b4c9c5ab843526ce13041fd8099046a4e044df89dd136604042ab42358a6e232a111c983264225fa057c905131501ae057817b1e9202bc793817b006219648b9806b0c2e4ddc2c484f105fe106c75d86c50c8a) (ReplayFast.packedGroup 6 0x25ac7d9428b82f6009c25b816f114a0a2c0bd802702de0a542898f29129a3cac0bd802702de0a2c14a85131e52253423d928b0e2e3c6416d8f131f9203ec370861d1ece1c244a14295804e11ec94587151e7a0b244ca894c8517009c0b7894882f7009c24c829502f6009c793895f1e923de4278828b0f5620d42d484d508360c6c7158837099e34fc1788809107d0a560bd883b06aa20e44a5895f052a4ab47bc883486ab0d54013417b804e05ec24c42f192960bc42d88f9f0515129e03c908689330d5441c4159a066129c0ac435582de20ba14ac9ef051505e60bc802685171f8c0134285a6320a146b781f71a610a160f781fd1b8906866158c310c5630da0cfc29b1239067625b876a80e304442648429033a405424c849b06aa01c4150824505c6067c1049316833f0b3c13b91c880e30d540ce8071196609140cf80830aba0782038c071033a10a4088901509323ed41aa81a109360d3431285030a0213d4264828b050a461c56e854b0aba461c58a878d157201fc51789328343189428181111f320a540d0824505c61e1a1aac4290222067480a849b0932136c26b84dd069a189427f84f500e2090414e919302de0bac1708f99059e0a5435e91830a8a0d5452e856b22fa08ec515456b8936126424b86bf15bd15265c081b11b290a2e17186af2391067631281110852067411f82a1033e3e6403e91e319660a4c06f81e10582435429c8a6f1629067608884291f22189428084c90f1a067414582411f0e0a748a8817502de334479080dd01ca1524149929b052915262e18efb06aa1c2c52e43558d7625b4515428b85163eec2a480710992414c0ce862502220d543408bcf0dce0f022a4c0e701ca3f52145c19d099246e414583558b42091219ecd951ad206c45c0428b89922d5c081819d085204447c886250a0a140c27a8071067a41c453c842507463d64581866d08e20d543c38ec1239209dc38f419d85c21b042b684c9022218940388429033a15142a184710a920a2c7c086750db515260889053051717ec2b5419d833a3ed43a8419d833a3e0433a80710992414c282850306aa1b9c145838b816a0e54832419d8ce213243c681110a0a140c214807102061d4423283550a9200842b5812b0c8619bc33a8443011e0e2c171819d004e1de419581f90aad190e08181110c4a13d403884c91eb2190c80247518ce21894264878d022214142818071085211c42a581a10042126c24b870701ca03747f7809e8e0f2ae458481bf147519c6312811100e2132421486710cde19d438390530ea248d42384751822201c426484650a9206742b5812905c601ac35d47078c4a19c433a81110a0a140c03884290db611c41aa87070206110c010844507151c1e08884290c4a141428186710cea1b6c238835500e21b9c26880e720ca0e5414546e781da03bc7e946db892e2a6c07780e720c919c6264878d0222189427a80711f023d6408190050c86196e54d81290b39190e2828503099210a4238835500420e548518ec10ce1180e0968a9a8bf704a454d459d95ba2c6c1358ab88ad7189429ac295055e0a4a145cfb50041067621481111f221ef431285050a06405423884a920a60d5404d890280e304442648429020a1dbc8fc8757227601c4145819d1f22424400283a31ac209bc648419d801a04142ce8f810bf6003c0ce84c900e221ca145c19d00e204147c085fb0b3a1324007800d10e610a408884c91b9e47e43b78f9102ee109210fc6e716f9067626481111b9e05dc264811110220a7401381051f7613240888811053a01c432986810b3a47e421482a1051615ac89d91210eae373c3b7800d217214d497f8277033a129416380df01de36bc1fa821f10a514d616b91cb17ea029448b407189920444408829d05c6241401891210ede01c42cb8858873b12dc051432b96562f1c0df8c08851713248fc876f09b2135c21283a31605067626491f90ede002400384470626445432d8653022210a4820819d0a223d841cb827d1061067627f8f91073901c636d870700e205bc157865309920acc7de86431f6a32cc21481110c06410474880eb01de091451182a1020a06742358625051607842b283831cfe0cac33d419d885206748f6829300423bec1cd85348c8710a4088861b0bfe45a47dd82a50c86010c14990a50c0627923a7ca47153d01c636d80710e0d1d1e86292768237217c174880e80e305bc4828fb50f02180c0388143057203ac06f824514460a8408288f726b6046c01046039966044423386031f0204a45bd873195922ae2301c675076b2ae48d38a6280e305bc329934f09be24143c08fb50cb632cc088904100e20ed433a80ef048a171c51182a11f320e8c08284430a6a0e6c03a43b58ca6132421481111f023d6408283b50a6a13d480a833c876b132421483b48a6b196c3298e910a2101c62648429072e3e441cc85110c063cec96a8535222a010c038470782de009a36dc16f004e194c6598e9119622ecc14f81f114f2334a360c5ff1b4d1afe8208a4f03f62aa235cc6b9171e080461046b983fa07ec5ca46638cc607f40fd8bae8cc72e841008cac82df3b6414e873102dd0bfe16b818d194d05be94b8663053a09040ba80c51dd605bc17582ff0ada33a467c8d0b196206f445142ff853a05d408882eb12ea2a6c17f46639db2)) (q (ReplayFast.packedGroup 6 0x9a0f5c175061209040d680c503d618960d681b50cd218164268605037a06fc5b446059fc235120f5c30903d600ee170803a83d703941208175061206b406281ea8bf7003c07280bb133916f61ea80e907990ef61de8e208b570b5c2d542ff80fe0bfc2d5c1ad1af6154c43443c39dde47cc2b6834d07920f0c8d943558482009c16e835489d3003c09584e88ad7393c67145658536262216cc2d910b9157674b817a8a97262c2c58980823b0474387437784820ddc013451386b215a208ec11d195d143e45389b1080a271a284cb9b0266042c0888ed48a0700c4281891d12361c4c48a450380620b5448e87b1224a2272213c9bb11390d6e674835b19610886958903680770904213830b00764344281903504421422286cf4b19f1142635387e28a070904213803b21a20c0401882d51ba2338c07d8e4f02de3b643f180a31122258c4478819111913ee6b981f1182500ee120831b098e00ec281921d2376169481a857909f5140e01d831b098e090401382210a064b540b685a50af21cc2281c22100760af427dc30b04820bc401344d5981235a40f88dc2899f10a48fa84270a5244b42678ca08173393c6e8403b86360f241208427007644b40b5403b86360f242638429061609048fa8427017e111c3798a9b001e00ec26381891ce6023c05c44cf88ce266a0aed11f0ec6057472d41b590ce1d9c0da886080370c04120801b004d126624c81ef0d2112666a981f5178d072e0e58d53178e08046b741cb8932072c70a449983fa07ec60742b58cc60ad2218c26119cd0d4e1a984311b9a09846fc443186a609b41298de087e332641298de28637408c62382e1048200c4218831b004d0d4e64b8c7704aa31f218dc16f0b1e16344cc431783921a22189cc5718c207e45cb4307860e09741348d3903e6367a183cce103e631b41288c6a84c72aac55684a8849f0c246e8422780623d4a0f0cdab1bf607e45f3419d83e235120c4c00d03124a243e94189801a093c0ce800d0efa0c1c3eb824f030606243b5903f0e1a1f2c38b8f19044e17a413181e0844f3e0407d8fd705aa3dda0f0c00d0efa093c3ed87a70c261dac38687190dca1c54749847b030606140c48fdd0c5a0a6414d854d26b61e4c1738a2303c20f8c8fb81270472089a183c00d049e1dac1318f290fb50bc66698cb103e22eca14bc111052d0bb66588cdd04be345a164c1b91685093e127800d04c724143d3424f801a0064018818703121dac127877d073a0b6c3eb813f2391093e006824f0fa64e0400c424f801a4a2200fc00d0fb500763b9875a80331f3c006c01f05c2003c00f8241004e143c2858183003a003400c84fd03120c0418487b50f7216942c68de31bf609446b7401fa262061c0c1818906060b2400f8263049e34f2164c1830312354c6ec8251060637ba10ecabb004d052627a9136819f0d4c06791ee803f09040138d451bde07bc6d5401b860e02a200ac00f0cfa02fc262931c801f005410e800f22a212643b840158036003c2648313088e03ec00a82c9096e08740b7877a802b0874164816f003e11ec1208027001e00541898149014202944f887ac8593003c10e82c90482009c145c2d701450876313876d003e1f74309801b001e1324189828b0fee1f043e88f590966359a007c21d001e007c18d85090a0613ec2d1828b0aca1f043ec8f970f890a2e18d87e90029087618d87f30035003e120801b0636003c3f99158801f090400d850909f6003c2638316801f0904007850909f616ac0cc824105e207ae120802706160a7a00fc31b03d6007c3ff41eb85da3c9c00d401f86360bb40b787b68037087400d87d90482007c28484fb0b4a1eec3d181ea843b087412080270b1a142427d801b0b4a07aa10ec21d06361fc43ea421d843a0fc4286831b09f6006c30285090f8a168c267421d803e13ec00d85090f760a2c10e85a487e313ec1cf801f0636005418984d507e249fc5db902c89ab13ec00d85090b46143418d8605099f09043cf8e4a87e30c6c3ea87cd255a1f020a7c92f0999007e0a7801f05da1db481f87cc85db0c6c3ea414f8fa2007e00f814f0ee107ae286831b09f6006c30287f91c95053e24c801f8482009c00d86e110020b7418d87ff0b7a1f8c28684fb0c0a003c00f810703323f1c080870518c6053c3a681ff0cc9006e18d81eb099e006c3ff86e10fa9006e26781eb00360bb41f887d10efe14dc3ee43f1899e07ac1768241004e1b841f8831b002a142428184fb082a10643f385a722b215943ef858f014a301a267c1eb0ee21db424cc16f0ed107ae17687f680371264120801b0a120b8432981ea893312643ca87d0893312dc3b642ed8592189a0f5c1eb05da313a18dc4991e5a0c6a24cc3f101c61ff21aac6e101450c6e00a84d90f410c5e2d290bc85e3142400d81eb02f50a56773864485170054189831726e9089e65b8cb504a2327a0bdc2270fde009a0bcd3011961009e0bd829502f2009c1788f71051505ee0bd8027096e0c6c0b788a4863705ec01381790dc23dc42898f2d02de1e12145c73d051605ec01386e1128d0bc6289878b02f50a560138f2d02f10a2e0bc80271e5a05ec409894a82f305ec14582950a261e2c14a82f113de144c0bc860919fa345a178c28b1f610a5601382c90516197c4a5894702f6009c14582eb0b2e) (ReplayFast.packedGroup 6 0x98460941ed83da0c4a2aec1ed0ab91afe0f68ec2817f07b405f40279f72009a007c00f004d092e1258026816f02dc01342418482009a35dc1ed23e919ce0f6867287af07b41eb403383da00ca11ec1ed04791abe0f68e50829707b40a546a783da3f6a2e2c5c5004d0bbe17780268d3b07b47524691a21e009a33ec1ed25c919c60f692188cd707b48d4466983da2a8a331c1ed1a81197e0f690708cab07b466f464f83da44d2321d249004d189e0f68cb28c4b07b47af4621968e009a30fc1ed240118760f68f848bdb07b494c45e583da3ae22d5c1ed0f1d16a60f68ed08b4f07b485c432183da0c822d2d317004d16860f68ff08b3f07b4873459983da43ca2c8c1ed242d163e0f692408b0307b487e456183da48f2059c0b3004d155e0f68e208aab07b483f451183da3a5a282c1ed229113f60f690f4899f07b476b44b583da3bf222ec1ed1d3111160f68580886b1664013442b83da394a10bc217004d06660f681988437086c01342138426009a171c2e3004d085610a802684330864013420f841e009a105c20b004d080e1018026841308240134207840e009a0f3c1e7004d08161028026832707b40c9419583da06520c8c1ed032109160f6824487c307b42d440c183da03021e3c1ed0b490b960f682e4847f08fc01341e583ca009a1e1c5a1004d0ef614583aba6d2009a1b2c365004d02f605e802686ff489c01043139d3245247ed83bc8047008c6564307860e094c18943778afe0252007c00f10ed0d9600788728497003c1254355801e3e9205bc00f016d0cae00787c6819b003c066430f801e1642186c00f06fd0c0e00786208603003c2aa408b801e022a17fc00f119d0bce0078f6085df003c2cf42eb801e111215ac00f0c3d0a76007869c8493003c82e4243801e39f203ac00f00e90886007866a83d7003c84640b3801e02ca08ac00f022907360078ec08193003c06441c7801e15820dbc00f12a9066e00786e882eb003c78e416f801e1c820b6c00f1f4504d60078654818b003c7414095801e1442010c00f0041014653a8f8f03e6155a00dcb6d0b9a2dba006c24300360034421800d0482009c16b830c801b05d40288241004e0b5c67b82e10019014600d800d22a2066a006c01b038e0144793800d02da20aa006c175026a071c425801b038e0144793800d22ea05d4501816f018a02540db40c584820c6c2d480c4836f006c0068241004e41e4489890b097e0882028c135038e05d402888490dc2006c1aa893880a3071c00d882b00a205b641380951035014600781c7003620b441587650fc604d40ba8241004e1eac8b98051103e16a465f882110160ba470d413580360bac0b68f270fc6206c3d58f2702ea45cc65f82410b5200c49b380e9026905b617582e7038e006c1208027103605b40db86e1127217b4798416d801e09040ba801b0852280c00691751d8207342d48249098e05b44998ca0839b45d40068175140607320b6c00f098e1dbc0ba8a0304823b040e6816d230e2a520e6c3010189071e79681750482009c79590c30c3a07320dbc82d0dc224ea0b7c93902de24420cdc82702de206a09ad1730f56090c00d8241004e04d4498892b0b1e029454b41358482009c16e89aa818b003c1218175048203140cd80e5026e04d40818cd100423b040488377215d04d60ba80e5026e041c0858134833705d412080270486031415a40bf89fa4ada00dc241003602fc1548175026e06b48618625140e3a1a0c5c463026902fe00d81eb035a02fc0c5829d000a2dcc5788af3086a48ec2b688151b09062e00d81ad02ea09040628624817f066c074818b003607ac0ba8241017e3bac1c48703070e0c0c22f84651fa60d3c007803f03123b0485780910b020f1c77a40bf831602fc12085ab004d066e0c580bf003607ac0ba8241004e066c0d68241004e3a649008fd3070a16aa0cdc1ad0e0e0cac24c81cb03f62d3455b8d310372071c691418b803607ac0d681750482009c99f856d031612640e591f3083e03c40c691791a61062e0d6924704824cfc0f5802707861af414240bf835a090401380bf03163f6c6b4418b831607f48ad82111c8102fe0d68241004e302410081fb1c8245246b4401b83d606b40ba8241004e039403f801b0552341c17f856d06c9006e07281eb02ea0904013801b0bca0ad200dc1ad00fe02fc2b68175048223f400d91f5234206da00dc00f05de066c47e81ad00fe02fc2b680ed02ea07ac187807900de039412084cb0dea17c4215864f0312397c03881a3153a08f400d42ef91fa05d40f580e50482009c7f880a88337003c0f58241247a43f42d49071033615dc8078f0e833723f4076936702ea07ac18780dd00fe03940cd852905de0b043f642ef83d603b49b38175061e037403f80e50482009c6d783a307ea0bbc5fe419b8482009c85c8a7905e502fe076936701ba01fc07281eb0482009c22e8627017e066c2d390b914f215dc179c3f5074636ba0cdc00f03d601fc03c80ed0c4e02fc072824103360bcc5cd84cb0a0a0f842f89073093a125c25a8fa6833707ac03f80ed0c4e05d407281ad0482191c3228ce52586066c8b484c71d1e133a0cdc6471f8a191467290d908ce118405f807900fe0eac24884a51fe247240cd43ab8c8e01fc3228ce5258602fc37a83aa8c4f090422e80e50396))) (q (q (ReplayFast.packedGroup 6 0xf540158146804f063c013807782fe084a013c429031e14cc21680270d0618340c78429218e127c3484027804e063c0e78eb0804f1c7c2198027091e1a0c214818f218e060c24e842f06f60f4c04680b700ee3ac238fc429031e431c56d9173000a099c58c402788be009c0c78429218e0eec1c380831d62063a013c18f06f210a48638183093a10b4247817f1d62071c21a80268867426c219470f88be107c931468382fe063a219c18f02fe127c250814784060b42015c1470d0600ac69d84330402297a341c42910ad051e24f848f0d0610a40a384330fc61c3c2564433805634ec1008a3d0866294a387c429014a274c16e8a4a84cb099401541479502297c0a38aee84cb1c3c540826515b11c3e133827314ed1c2e51e8a5f04c22922384ca7f16160984566418f885210bc969870908be1c2c1c283830e46084c1018217158e03bc1ac8a3f15262a445468a710112051c0c7470b88be37b407683808e13117c3f0821517560e12382c68125dd1c0e0e986448de7298411e46e9956e2ae4254462b8c5635a2371c4b507e9178613c8a64879b16441e64249885e03cc75b413d8b42178409e40979cb6025c1244667999633b40f78ca880bf118c22f842f00bd0ffe1ff8666893312646d546cf9816384c0fd8d6a8d732b9452c81fb1561199e5c88b8f03de2e4a32bc3e10aee3c3c294930c8c1f00c426291b883ef07dc60742378d7208da0c9c1910326002c3e145e18d3a002463d44af895e4caa2bec6570af903367c180cc85b30b5c16c44f3880a183a1bbc00d270109f60c38376819f01bc067415984fa436a062c0c70b6e056204ac0c51e0a0252277c493238513864f0878b10bd017e02f802089632dcc5c58661170d120e25b881c8823216c25b89d6877f2f841298b9e86ef14e41bb41d583aa343a1cdc111054a186c51042bb930e12dc420410d857a0432153c21b0312090415d8659120a21044c482a70e12120c04c898108521dbc2638300857712c416a82bb096e120c04c839b13be232432586cf137e0efc38b84e709c2101c4d9841113910efe258866687370b54794911b0bde263438b871909e61b9407d92831446248a15dc2d510b60efc42f42a7848221044c18241096e22d416a82a7131211ec3868f130bde41ac38a87170e32121422c845b0dee3d0437283e50c5a172433242a7848212dc06388b480ab08fc15281110522186c29a82a712a6407402a80351bae1b8c4f242a78c3604441528535047e03ac09980ef1f8a0a9c8cd834f00263b241c14291a6ba13bc0994247831202cc01080df013d015615d82470bc2186c1528111052214d45bd818912a640749948055006a110462d860100420e6c24b821901ba027a1cdc4a91df60e6c04a46e79daa43649af46e3950e2a2c1288a888dc31b8c674457d89b615f42c446dd8c362e7217bc81d05ee248444e887112451b6e0b692c88b0b217c42e885310b2161442a46c18cea0072345cd69192609d4722457ba32e2efa281cd3118e609d46e4416184f60ae41578160892b140c40e443b887644a2240cd711bca097c726443b956e097c58c43ef95a22ae412f8b1a868f041402342ed82520bb200ec01d1a7a0d1c6f343df9c4a355413a8c8a877b4754658439f9ac238f413a8c90868f09d463c42f780622472177c2d5224a1ec2167c40d080e26e2165c0310a1d07ae5438a7304ba2a220afc15f1a5a07fc5ea415f83e607e45e141038206008209ec17f07a9046622790750e510436165864e816b02d4086841501a20e4444291191ed211b41a888230b7e04f42b9857b0d821254263815f1d3e039c1e8410d8b8602d600687f5016a0f7c4ed810d0b2e07ac16d8e16821b16bc2d88887138d02d605a85af110e1a5a070c52d0d7d02d60f587f5016a224425880e1082a03446c68391110a3da42a1886d0b7e103c32e85731c7220b42c6823e81c3170c44184071c7603bc68a40b583d61fd400680b50306043442c811901c2170c42a8407059e38ec23c841f10a103863fa8859082a03446c6839110463da45fe80e110a202f420782e50d7e4822167c4b10c96101c27187151e7a42ec34680c320dd046608c8840821b04343fa8858821b131c25584950c9605a4086901f02be0b9c06180d10d1a170c3ac875f1cf63d5c27082cf10ca21ec20f84071c750b3e34588631fda03ec6c341eb8fea003405a815d8db62172070c5c317fa3af4442923306a21afc17740b58fea003405a83bd10b102d607084cb001a0e7c25b885f016a12042428649027e0eac36e817f03da21540d6840702ba07ac2c78591001600dc167844d0dc21ba4345880306b2107c21d8c04859f04fc33a91c9059e0bdc76a41eb896e04fc36e8855080e217c26583d10cf6107c2f488510dd24cc44bc885a82bb19548758fc0816b132c0068183075605fc0f6815d016a02ec12486e682bb12dc4f8815d068e216a0aec47b10be1ea442a9083080e1d743af86fd1eae4034271885708fe07ac1f7885081c30eac26585a10ca604fc8ed86dd08c6170c070867f0d022bc427e821116262a0c53081470d2d03862d082b102fe41b40ae80e10e851ba6370885910aa21443d4915320191b9e09f93428dc3215c1ef89ce827b02d409e8fde8db712dc4ec43cd82fe0f32360c4dd1892060c01082eb008a0f3a189cbe1173e) (ReplayFast.packedGroup 6 0x3e427482e50166079406e809f238a127424b84a307320b4c7d4869305f9077e05c815905520a940838095121204ac094935d0c7a1c1c40291fa83b3040448d40b982b20aa404a80b882eb0cb41a34159812a056438e8107210a003448481b501d61b820acc00d020e025430d8fc502220a4c02a853f05ca46848cd85ff109d041e0838241012a0aa4323861d0c8218546d3856b0482191c30e8dd0820f05d40ac810702fb0bb46e8417582b2041c00e4159820e369c04a81750c8e18fc9c3861902b2004c0d4890902fa062e07583bc82fb1a2c1898be304ea06fc598417581e6369c84d82e5043602540ba8e4f09f2140428386150ad219040948121200e17042688a9b06e505d608382af07be0adc2818da7012a1e6c1148c691a4609d46ce410d8062261c259889f04621972083c0f305ca084a07ac02f011215c41d48d3281e7025417080b9848a0b8a04ac2ab012a02e43238f150266076467140b981e602541b282ab017201f4864829502fa11a40e9823f05ca039c33b86750cde043407a40b9855602e2079c09505560c2c05cc7fb0da9025600680b9012a0b9411f40b98556369c32086470c2a074c05c40958cee19d40ba82ab0bfe19bc10c80f3020e010424d84a1012a08fa0bac677055617fc33782190cea0d940c4817503160e4c1ea92c3008639846eb91d0831719dc15585ff0cde08642fe867506ca06240ba80311426119c0e981df031610941d1836903e6098c786857d055e2b2c1288ad2831713641cb84a9031603bc22f80df07e50da65098031084a0e8c0f985c7040a0da20f9c58303e608fa233ca130cee0aac2ff866f043217f433a8365031205d4018864508c2119c2548583072e10941d182e303e71abc0f944418cf23aba17bd0c720023a7a0b5c16b0589094e17b844118a6094c66d444184aa09b462543e989b20fa2218c48d091e3b12027c18d009d0fb616a9125097e0b9410d87e5121225fc8da854b130a02f445643e785de21021a9c2ef07cd09861308c7103f20d4a1f3c70310b50bbe16a828b0ab60bbc3624307839e187a17bccd508623132143c1430a81091e7ac912e84433d641f641438c4e0b1208fc11f0b9e17346b5411f9aba17246af41058b8638ea07acbbb0a4614241838bb8813b039c0354095821a0142047c143011e12a404e805080bb10a478b403585c6169408f82211ba203d4157805d1b52041c01a936d047e02548cd81b480bb08846e885a500ba03f47274103873a210207ec50109f208fc2b3405d823e08846e885a500ba0a1c7db835b024e06d404ac241047e0bda02ec0fd1ba20abc15c82b70b4a03d42ce835b085206240888105249e4354238805d0206091c2488f3b0129040e08281028443177c11f8eec823f16940c484db0cb23c9438f8dd10a463bc430492250bba1e64303844106561b6c46b82b3241e0d2c110811f07ce0e0a38fc0f5055e478434a45a599c6148c10d8faf1d5219dc2d2470b8cee01c4223813314462f42177c2ef02721d1a381c03110ae1c0c42f455b90b6156c4e847098bf62102382c8c7081a2302381c8f910b11bee0188859054e2172338c03113ae0a9c4ee426184c21bea2fdc7030d89156e01882d50822156c4644131826603ac09842198312086433880e70bf511de01882d508ee261a243c2990e7609b412a8c7485a335f41158c2c84c309845ef825317c90986136826117b50b2625486e904ea2a0a14bc2c9052d07ce24381f303fe0b42381c03105aa026409c91251132275a362c031118e2324407903f0d6d07ce5e08c0103e62f4a2fbc02101363a322add12513ad043615882b702190d96155855a802b1314018855b002a17dc1b2405b80ba016c9a3923a89f713ec6e446a790a6100442a40c585d2031201bc0371cb11a466b081fb18091a0e3418d7703622d7a341c1bf03662d3a32ac1bf03662d522c4c1b9193d15960fd8a60893f1594484448389062472189cd691a4606e45a642c9862607e47258de304c2326214bcda518e609846e4415f852e0ab2027c3e5009e057c0fc82c91a3110ce6b88dc703e230421f2cd1f1ac606e45a4404f97862ed40dc804e85a334ac0fc8bc084cb0c2c172421583ea334a0c8c1cf0e0505ce018878281ab3d6c65d86591fa203542c488d70292183206ac8090d8a07745ab84930b123c940bb84f1220203520a3c6fd07c9023638a84ae8057051c01384291d3e00ac046849d091e0f54256802708523a7c0b9402b842e163c01588fd02f90236015808d11fa05f40c8808c816f128424e80b68323163c10b408d885210bc969808c816f027c02f408d8852009c74f802b016e123c132849f011a1a047c6418f8caa0852046c429085e4b4c0a384a1093e063c99c808d0a623c24168418f805605f20a3c02b190e05f45d58214816f00ac99c817c805700ac0e786a7042900ae0e783fd0056084c84293390c3e18740a380b7085a10bc22f846108c61c2c15b82af049a09e45638a4f045229120a3c429004e3a7c216842f15f61c2451b8d3b160a093413c8361158206e449340b78056073c109819100123b1c27b81f90a822b1a015c1cf07fa10a421780b725a600aa05bc49f091e14c4382402b893a123c21480271d3e073c1fe83d50942127c216842f011a00ac12682031a25023624784a10852009c74f849f093a)) (q (ReplayFast.packedGroup 6 0xec02886750e62062403a89050db605b421d8c8f0a861c9203ac00d0076170c2048432808f02d400682e50076014433a80890e62132c329802d031200c464086c105720b241c883b107660e541cf80470a1e0e240ee80951de601d205ac00d05ca00ec0bf89f1016a19d41e880ef00d502d600682e5099607b40e7872302fe194c02a867b0b3616542c7844d01ea0abc05a40f5805a094c0779025059603062438df4816b003417284cb03da00b40c4832b016a17441f3407780ee00ec10981f91b721c8c6e192bf0d561ab41b081ad038614746bc40b7805a00ec5b081f9170d02ae0168b4d166209d45c5402d81ca4ce401680ab17ce2f1c1348b9f024e2eca055c3090046076c15680ab025a4a8c095803b19a605e413c82770a1902ae016812d1765022601d84fa805b022499c802d03e203ac658409580460ab2016c089005a086c06e8c43046639248c7822b1b3102260169339014200ec6e2821b01d60bc2016d339007603740768095005a34c46148dc10eea172c6e3918f1af206cc0d78dc31b5614941be85391b1d00b607680eb005a0e9c682402d81124ce401d80a10b0e01440c09339007602842c3805101d602ac0168cb0812b4ce406e80eb012a00ec050858700a203d46694095807636e461e8233045638b48c78d8a812339141368c92811f38bc1368c8c807700ec1024063805a15ea02ecb1b0dd209d4542403b80ba00ec2d480b680770174184803a80bb0adc02e80b7020e093a02ec05d0b3214c400485410a0e008c303860b0cee052a02ec5a1057a0ac415b8189012a19dc011806301221af427b84ff0a0e445c02e82f3224203042de80e7088607aa031c095004619dc2d082bf057a0adc1da9041222e1504162924b00c6023a04ac2e506360b841858309056e1b840c7813d0b32131c0048094820f02dc18480b7056e0c2c12980b7048205fc215831b02d6150205bc023016e0adc0928253020e048c1054125820e082c18381070416075405b82b705623a740e78f5d02bd02de083820b016e048e215828705c904362568031137a443443a40b7820e082c0bf82bd056e0ac405b8e9d051a037c132844d02ce1c22083c2b7003b05f400e40f388ca150c0b74063959e2adc12e8a8280170a6400580230532002c24f810d020e04441488faf00c6111c33b82e501e5018e0888f210a5e3aa43858062820f002c08681071d96338a086c55b021a0a6c0ec4107893e0444005803101f6041c6e8859d021a10a4087891f06b6049c43781b4821f0a6c0cf847b09060a3c44e410d8062156c14d819f221a246a083c00b0c3e0b8c079c49f120a165c33882a705362482005cdef0016127c08880f31d620a4470c825504da3764644819725b2010470886c720ee48bc48f89dd038212c40938cf681e7002c6f78d5304d2041c644400b9bde03cc0058e190c82095413686151bb2393c644400b821a354c909935d001624d2086c25104d207a46ec40f39bde369c08882911aa609a407941079aa637bc08380a3120a127a083c4b719ee049c5b981bb123e39d444e40f38c3624141ce80a315e22bcc0888a2113ca0b9c92e8426819f01040eb40b99932326c2e48c92802b00c415186dd209a005205bc1cf07ad02ce3298226813f005c2d08445028212a204ac5eb0a8101e62bc83c680df40ec077842308364d12031c0eb0266044408580ef01be039c0b4800d004601bc03c8f8100460444031838719c6084c1f3865308de0624144869520560abc15882611eda31c429681b70596121c168407985ca084c671406f9daa01bc17282131f5d01be33b8faf0426166489d870880ab074c9c1404fa00e127483d4023812a041c011861b1f8a0a9408880f300aa14d4172853f06162be2011c06f020e025486c8ed521360adc009800b0216484c03c867505c20b8c098863d217e1d3c92c8909031a013c075802280f3041c04a806f1daa002c90982af26ee042c00982b72136436403c800d1212027c31e80b3025e01fc4208cf9113e04342a98dc281670b9410d80eb0ef22dd438392590626037c0778683043e08a411785cf1849027e76a810b21b239dc373407980de041c09d816902c21b9a037c107012a42140ac82a9054a06240ef8355013e0bf4083809501722424172806f0c7a492c6ed880506260814341822900f1027e05c815905520b94037818903be0d54083863d0c720a9404a803105aa136c9bb92c905ce0acc2d780f9016e02cc04f80470a5e4bbc067891d1242227440e81390eaa05e41f6891b26760cb41ab40cf820e05640ef806f05524ddc0c48355012a0a9431e8b3705ce049205bc2a5012a2cdc15481070c7a043c067812f016e037c07791eb0596087a05bd37705ce136c08386390552025401882d5123a248444e881d02721d548258157123624641b592370595027e0ef9377056603e41738159054a025459b82a900de06241aa81070c7a00c404f80c301be0a74071812f1fa604941c38109123a227440e82cb1485027e05c815905520b949bb82b103be0acc07c81890166008417382a5012a2cdc08386392592136c03783550c7a00c405b809f238a0e647d4812301e20fec092891d113a207482582f4824b11dc189825d16a101e65a8825d18ce06fc597406f8312077c1aa80b9020e056431c82a5055201e40378125039a) (ReplayFast.packedGroup 6 0x41ff420d8002083212ec0010931095600086ce846f000411b425380020c52128c0010cad093e00084ee849700042cf42478002157208ec0010239006e000801a834300040d0400f8002003a121c00104950906000830484630004310422f80022ad2114c00125fd089e0008a5c844b00043a242218002439210dc001155d08660008dae84270004893420b8002317a102c001179107f60008d1a83f3000455341f7800229320f9c001149507be0008d8083db00046a641eb800219fa0f4c00117d507960008c2e83c300045b541df800236b20ecc00119d5075e000868083ab000470541cb80022dc20e0c0011c1d06ee0008bf0836b000470b41af800230d20cfc00119e506760008aa4832f00046944193800235220bdc00102f506360008c6e830300046e9417d80022b0a0bac00115c505be0008af282d70004644416780022bc20b0c001151d057e00082cc82b30004704415780022fb20a6c001174d052e0008d4a828700046114141800232e209dc001167104ce0008c308263000460e412f80022e4a096c0011b6504a60008c26824f00046634125800235d2091c0011831043e0008e0c821b00047084107800237ba081c0011c3103f60008c3881eb000467b40238002008c82b40cd9b8207d460240c1936212dc42840b78722422a05ac00119d90276000800d07560a1488880e901b2039c1db80511ef2027416b8859081e101c428907b10a902ae0008666800b0004002409d8002027400240a980024442052c0011b6d027607280eb0151026629f86b50c76279204ac00122221a7404d85a10996194c37481fb14c61bca048c00116e5023e00088db1aa5022e0008d84811300046a940778b421e7203ac359258501ae1af83a51ff6354202ec0011c2901560008a6915d608e455e40518002358470681ef1b81011e0008285096a072a020c001135500ee0008cee806b000435c81fd04022902018c001050900b600081ca8047008c6e2820117b1008e0fa81f6801744841214001804600b4005800100820b8c0c480cd26da349c30482af0d2e010410985c3090100b600082d5073a002e99e800180460104120800105c61bea000c041048200c400082d5258e028a000c04104820a9c00082e311950006016870d0e2e39ec7e387190dca0104153847b0002090416a828f01f60b8c4e980af1316278451186131d62002c7d0402d80820904016400180820904000802d85c619c2000c047000215341988041006a0904016803b0312026402e80fd047e0254028856d20f205d4035806d0252037c02a8ee31f6a10c48e280211d9e47ba02ec041048200c416a80a1017a01ac036813900ba04a47c085e90c5e1ce43a08f191eae053438684bd137901ae02082410062231c25987051a4a22d4309890511990006020823f00010176020824107ba00c416a8139029a3c6436187170ea61c344ec84490bde1992000c001008e0104120802d00a201740358609100e2e2c6b981bf1c8901ae0208241005a1c1c2148ec50aa20cf202ec04105c5015616a89051f02028c2f4847b25e24a2a028c04104820254018891d0a2a1c3481f82a708f604a438c891b12423e0437289050bd23f744914001808e010410d8241005a00ec0188dfb16d236ac6a28605047e18a448e86d10da61c3481f82a70d3e1a8438c891b124200042c984c91f25011e0208241005a00c416a8299006a181411f800b123e03ec087404180760034172804700ea017403b806b008219d42c787310112374413582b9156e2f1c22080230bca18ac42d80a5137d010603b808f00ba03ec03a8047001a0b94329803b031201440bf81430c3e13f402081c300aa19ec26492d901222414045911d15da0bbc0864091801a0b94329805d00ea00ec02884fd0cf6132430f8055011e1c2203bc05d00ea00ec03b805d025201d401d858f05e1023e0b4800d05aa1d24797810280ef0c1c028406b807607845f38dab0b1e067202ec08f00d6023c03a8047007601742bb930d0a5a0bc202ec08f001a01dc17282b90cea19e4329805d00564b42047c00d05ca023c33a802d008e01dc04880ab01de0e7c01d80750ca619e415c805d0aee179426a836301be0abc011930d0b0214ac90e8475071217ec428409185ca19e415c85050a5a00ac0e7930d1d5e11a4099408f801a01dc0118075008e0b94016803b00a205fc39180df01de2bb41c4809d089a12b4401808f032624147918353092a0704048408f80760144391817f035a073c0f0808f14ce024204ec5990cee44ec641407780ea011c00682e50ca600ec04e80b500a2030484281cf03c20efc05b807707e1030601d8296816b00c433c86750d82155c2c8852d039e1c8c06f80ef0b4e4c3401b857707ea0e8c060409d801a0b94329806b0cf219d43608557039e094a035c03b00d501d603a8047001a0b948758675013a196c112409d81ce003417290eb0cea0ef202ec05d01ea12a2023c00d05ca194c2658047013a43ac1db8675016a1b0415c805d079603d61648b18816b011c04e83c9001a0b9433a90eb0176132c3298c870442091c1f783ca813b011c03ac03b0139011e00682e50ca600ec05a80510cea011c08380f51ba21c7c03a40f5801a0b940238107007602d402885950b3603d2083c4cb0ca606244f880431bae0c0207ac00d05ca)))) (q (q (q (ReplayFast.packedGroup 6 0x4a40718132825314b406080e3083e050c53c85a7025208b40d7403b804614b409d801b02ea05f400080ef0076030420f85a7028208e4115812c82fb01640114175804614b44ac8a7903b204f2011c023000903f60d682448047006c011800101fa049e21180c081fb008c01dc01b000203bc01d4023804604ec29381d30a8e022c0da8239024e03f209dc1c3048901be077806e8167076411e406f800a3de41f092430165006e00d805d00de0dcc8b98004824b03bc14f406f9fa2001200dc17f0a5601bc986801b02ea06341e4812500860cb47dd80c109a603fc2a784d4824b01bc00d81d90276250205fc297043101be00d8175031a14ac19981990139006e0ba818d079214ac1f086bb246202fc35f83c707760c94199857501820494961801b04d206546de817d043209240d0806f0519068614e83f4832b006c12e81c3039e00140ca81d506c607020cad2ab01be4b8c0ca80ff01aa0e620cac54f03de0682092c18d07c20ccc1dd852b0d7e05d41e481250037094c0e5819503a6006a092c18d07c20c940608333077614ac35d817507920a146de8124850b066412e426981821174142825d84320d8c26a4175831a14ac53c832507660eec03c81d922f210a411e84d709b608f4411828d02e906361e4852b070e3a7c19f83390012010c1dd869d024b030410c809d04a60d8c35d86bf09aa363c219896f04ba0f9c0c6812503e208120c6c22d04d206321f3c197045a07f21c3c38707760f9a0bec1f702fa07c40fc438787de0f141f641ef847207ba0e3c45f085a071c1c343ef87c207641f6c4eb00090f261e486b107cf0f840ec813a870b0e1406042cf859e0cf4200831486ff28cc06040778aaa01da0ecc4c5000904ee5198004807704ec01d836103b1079681d90c6826704cc1b081e4824f037c07a4123824608cc093400187120004060411382260dfa1efc331080a0f2c20380c120020c1217bc5ad05ed0f761b080c087b70e1c06043d7869603021eac0c5073d00360068704815f003405743cb801a1a9a1dfc00d0fad0ede00686a4876b00344f043b1801a16121d6c00d09c10ea600688c0859f003416743a7801a152a08dc00d02350e8e00688cc874300344e5439f801a232a1cec00d17310e660068408872700348d7437d801a1eca1b9c00d07590dae0068ae886d300347624365801a3f5210dc00d04350d6e006877c86af00344c64355801a1e9a1a9c00d13850d1e0068980867b00344de4331801a2152197c00d13990cae00688c2863700344c14315801a271a188c00d13a90c3600689ce861700344ec4309801a274a183c00d13810c16006885885fb003442942f3801a2172178c00d10bd0bbe006880e85db003446342e5801a22d2171c00d05f90b8600689da802f15e42a085ed0012005c1fb42d996c606fc2c44225844a38f210ac21517650b5601683c51d6e1ba42b2816685a7110c30642d1830a48ec08a89e48577003415d41198b6a053c08c84cc859b01fc06042cb881e0302164c3890181055624884a303ad020e04180c0828f1a3c346845121d903160628489028d03fe0068155119203fc2084287827212cc1b5815308a6116485584e282ab00340aa82d514b6277c168885b0272051e06380c50f4a122c24286c908ae051a0aaccbb001a0b64464828702aa0b2c8068715125a0b4a0aac00d050e0b64464885b0fa6055416680c105c60b2c25984e713121c5417082c885c70b34060841920760552170c4190696129c311830c859b00340aa8989120a00347a282cb08f20a1c42d84b309c61c5416c88c9059324b44ef4287850e0fec9b34287850e030420782ca850f00341fd885b0fa60d2c14382cb0966103416486ff059a01fc3f290790e2e0e0c29c81551cf60c642928473086e159c5d88988850f0fec81d8287250a130c473428787f628cc1a5807b0706011401f8329065e40448138491098a1e74759916b050d0b66006910308210b56006868485a71a144ef42d1801a2722166c00d0fa612bc04981e30592055483c80c0859700344eb42c9801a26fa162cf1b1a0a03a45d942bf87220af63ce80c08573194c0eb406d801a01b215bc00d259d0ace0068840856308fc13a42a78b6a100c423865d0e5211fc37b88248183003406082a71fa226d2153c00d054e214440980c0854f003497440c1801a25fc0068905136e030445f82a710a2227c158864910f10ac600682a7018222fc42884b30f7e24b438a84e701260fec2878291135e0e4436f876f22320732153c00d136109d61538905001a207413a8483113a247449182b1121200341748879090a12cc088861b125a1c5404984e51236113c22884790742245490789188563003413a8483113a247440e89230a6e247a13acfd122e60034490891726ce003415882750846106c48a845512310ac60068923120a0a9a13ac00d10390576006815c81830034060416b84ea05aa156c2ad011109d613a8102855f09e43c881a8855b09c41378c9c811335cc044827318c90aa6006898a848b003412242a7801a242214bc0ef05e10a5600682d8852702dc7568d8c8523003492b428d801a143a144c00d130d0a1e123823e84db29440bd416f89960256136809502dd0a1627b930684db027411e809502cd09ae02e810d0b9206d2000c0010621099600083da84c3) (ReplayFast.packedGroup 6 0x1ddc2a687e50182211c158406780be0c6c033806b8a9a153c3f280c080cf12cc09c92ea80bf101c2da80c7050d002e21484690016042c2fb817a80a30744758403d8712019c060403b9c8200de5c383611c5500ae036802b0076027447e805f0e4643ac0bf8037018201440334037805600ec04e87230b22107c01b403b80761644391803d006e0146077803b11fa006c875802b042900f601d83fd039e02842b0865f0a5a066c125817f11fa1c8c875802b007a017c06080671bba109201dc02b00be02a40748050805700ac05086530422075a015c0a100da00ac09e890080570284329806d006a006c34e80090af200ac01e805f007603bc03588e90c9d01ae26d8399044d00ee34e809b0ca616840508263007607ec52b823c806b01f4122402b80be0284191857f230e194c327802b00d6171c01a80ed003501ae8c380a10ca615fc327802b007a0524191809514f100f605084d9007a194c0358077082a03b400d80810afe193c0158035248607aa040c07701c600f432985a109b202841fc845f047a075a03bc03d00d6194c122805f0142020406f80dd22f201dc00d85c70162074c05982011a0102062d084d910460fcc1fa85b908be193a035c5a101b203a4371403d814201ac074803d072202ec1e6809c807b01ac074866301b21364050866b0cd20204015803d00420fdc33e91570ca219341a885be810301ac07480e700be02aa035c24500be01ac0e980be80d702a404080ed0832030407784151d4201aa040c24500be08640e880cd0035019e00d8067016607d45ae406782b22ffc0fa8dba80bf019c02f83fb212202d2033c06700db028415c40678ca6017c1fd80a100da128424d84a501023de481d80e70be21bd40228066810303f402f80a1010202ec180828c81030fec37a817f02dd01b603680fd07f6020426c8cd925c20e44217802b05d6034437a408180be0fec848828c80db02840f54067847a027202fc06700be0274122808107f6074c0bf838880bf019c12280810036036c07e83fb014216843a1832900da118c230845f0e1e071c54c81c90af20e2c02f406d80ce0fec05085a10e860ca412280810036036c07e809f047a0c3c1c58b3d23b63b3c07393730ade03fc036832b080e0bb206dc4d709b2036a07ec183030e027206dc2d701af0cc4203830481a319b416a4067814228cc05082cf00ce037c83d825102a9019e0338245059e41ec25284a3093a0d2c26c83fb010203c4190838280cf0b3c068824500ce419c07f40a18922132c26280a107f60b3c05a907b1ed20d2c06f80dd00ce09149b980fe816b0304148840b0679028605a80ef058a02d4076801b0402344405a80ed058a006c05a80a101ae03bc69740d78a5a0b1400d80b50142132c53c80ef042902d616280a1099602d40878691019a14b474e91790b4e30fa05ac2c50142171c5d582c50036080471c40b397f22c9c5ff838907b902be02984df081e0bc416d800501da043a048c0fb144609d2029c0af076a014c185815d073e024443e80c081230bcc029830b02ba0e7c05783b5012247f4945409185e6014c185815d073e02bc1da82a9022202cc30d813908a211cc24580910611014e05780530742170c05a830708020ed42d880fd0846340c0628171073d014e07e903101fa105c05a80b3015e0efc5fe80d71dfe39b4248849d094612941cb82b50b7e401c2ac8ed300a631143ab8117022a008417180f702bd035e0578bfd01fa105c05a80d7188a3d1c06d85ac81af03f41a584d70166158c2ac82a901be477c2478111269102d607e841d015e328c05a83a10dfe39c406b80db07d63b7420940fda2e603f41d0841b1e8a02bc1da8307073a05dc060840b0b66340c0bb8bfd067233ea07ec0c1080a02bc1da85b1016a0c1c78f86f70e52211c13a934b055102d605783b50b621fd41ea40b3815e02cc18580ff076a16cc1bb839f02e2440c82840b3815e0ed407f82f3096e12cc1cf91fd2285024690783a081130224156816a80df14bc977406b8f5e2d02033c06d00190156592820116ed012e69780f4807729540fd826280470a5400dc01b004600ec3f0804a8077008c01d832300aa019c073824080cf148403340558046006c025c0e9000100ee01d80230422012c02e80e701d2172c05a404b8096008a01dc0230076012e073819e8077008c06c80e70245008e011812500aa04c40358197007608ac0fe403b8046006c02a804b00760004290819d03f20c5a025c02300d604a4025406b807601bc01d8579004601540ce81f900360004059862480ab0914035803b00360154037800080ab01ac01d869d0b4215e4092801b0c4a17940e481d90ca627c437a81ab01de01540b08fe480d703f40258091024a008c13081f10036077c28f863700d60864094c0ef2715049601d91790096008c06f938a8097012c09780df0299019e2d3809d0d7d012e0948091003607a401d800102ae0d7c0608521018607cc0fb8245062e158c1028673047206ea01dc0910036008c31b805d0076049400085c712ba0d7c35586ad025a04cc11b804b01fa019a099cedf048a08140d6804d00cd04b602e895d0d561ab41af81ff025a08dc76f824503fa06b428e412d8a3603f4035412580460492094c0ef029900ee0f481ff0325008e048813b004600ec02c801b0002)) (q (ReplayFast.packedGroup 6 0x1e2058c02b01c102be01586be8157028483240238056008a054c02b0529029e01583e0814b00ac35d40a3805616aa050c02b0785027e1ac8338813b0d6419f409b86b20cea04ac3810181024e1c180c081230de4060408186f6030203fc325018101f620f80c080f71064060407780f60302039c375018101c61b680c080d70c9c060404f8ab20302013c0730181007e1a780c0802b0d34060400f862615240df80a6801b013c006801f013601ac43f861b001e014c16d8429002a0cac26c835b01020bb408882a5200e030423c807105f2009c2af839a80e3014c95087171e820e8c45b8f8a80d7007c04d800f00a60204176804f01fe241479483a2801f003400f809b06b6003c027400d803e026c35b806b00560032035c01f01361adc080808105da444c029400d801a007c04d810101020bb438885e90439003600f809b0202020417684730966013c38885e90be603fc482800d074616cc3968776804f06dc947401f8102013c00f8077004e114422982e90ddd009e027806b054a186c343801f0222027404080a305160b6c02985c50e020c3408084b901460b6c029828b087210dc2f4807104e208741be9007004e2a82035c2e90d0e007c04e80ff0c2624b482287370ebe1b2c035894f08a618b4319807184ce028a00fc01f00e214dc07f4071803e013c088809d0c3621f449680c10e2a483c04984af0f61007e03e804f00e2186c00f80530222027409c8081063a0254907807e80e3007c029804f0222027404080ff08f61c3438c86e500e20a6415082750bde3cfc3758631012a18440604071803e03fc038805280ff007c05780c080e311ec02782db020e0a3c14d8090803f013c03e801f00e20a9407f903f013d01c603f807101fd027e188800f8056194c00740718e1a1c5c73d807d003e00ac02786531f8e0c44007c0711d22003a03fc07d0056027402786430b8a0d4c0278111013a0c4438980c1227a01fc47380430dad027600a8081062a12cc03e832f05d202744a7845323fa139204ece930d9a1c543b08399028d02067e8808080bf00ac1d54015813a005402f84b7076d027600a84b700be101c2da83d90b860e8c08280ef26dd00560278905002901de48282e0802b0054170807701373edc027407780ee0bb204ac30d062212dc43886b6802b0054040c07d1026014a00ac01501fe0204262809504ea02740b985870b6a10042a8809b0ba9027604a8275098a005407f808107b20e6420085510bb2026e39486f70f2e0dfa04ad34b009d0056040838d097a013c2da8401012a108c06087970df21bdc36c87291d02211c13a809b08aa014c0c480148137013c0408401012a108c06080d50b6a1e5c37b8729108e09d425e838d0df21b6474084df003e00541d6409581aa0f642e18081080216d426f909103aa2c0402983ad0b1610041c684bd0c960d24161814519890206040807d07b20e642e184210129016e02d81a6812b39a471d8405018102362028e308103013c4828353010201dc1d440819fea013a03ec905009d01de2db80c480cf323c136404f80ce0d5c0278289057601f4172834700db24b4046404f80ce01b402784c500ee47fc172406780da013c03384c51465019e036828905760b9402f831b00fa0d1c257840d0e361cbc3f2854d00ce030c84b926a80cf013c15d82e5051201f41a384af0e321b9438b8f19081a0bd452182e708a6116c80c806701fd01f614482bb05ca017c18d804f0056190a036c04f1fa201f403682e502720304027802b0512017c23c81e306361c5438b87190e36190c7498f190dca1cbc1a3808101fe019c22d894f02a608ec93440818bce1c4c395407d80da0b94060835700ee21f4144407786ae0ba409c80770842106c1a3831b02b6031c22d91e480ef4244027406d809e3f3c15d404f80a6013c15d817122060c6c03b806d1ef20d1a03bc04f0576440c18d85b502e20d548008423068e100441e910302e20bec11780a51f2a054406485e308da052413e807b215101b6060933d08aa0d5a027c07700fa01b41728053010205dc144805f10e20c6c1ab8617012a1c5474983e3129e030c084804e812b0d5404984af0e5641e41a3408180a60b6c07a407785ca01dc1b5828880ef01f407f82e500a6017c23d831b00ee0d2c20c807f01860e0c1f98e712462404c1a3407d80da0b9402984bf018201f41448479081e0e3c22d808101fe17bc788408185ca01f414480c108f201dc061805f063602042d78ddf0182103c23c8053097e0d1c1d38223236a0ac2040c2e500a601f4144806d0182078c38d872f081e11e41c78109108e09d406980fb0c6901f6060806d05ca04e4029807d063616d4486840502ca1a8c37e845b01fe1d7458680d506ad01f6060806d05ca106c8b98347081601f41d382e306ae38742d992291d5a387a036c06d05ca0ba41ab807d81aa0daa036c2e505d20d5c17382891cd6017c2d7831b00fa153402f831b00a61f940608479081e01b203ec5af00a60d5414486f1068e01f423c8473018241e4395407d8512014c3788347097e01dc0618e7105961dda03bc4b309ca1c6c39787151d26014c438835700be0c6c1aa83e305ce39ac2d785bb00ee0fec207840d01820d1c03f834b204e1f9497083830a9a0ca42928235048501de2d7806d8966139438d872f15ae) (ReplayFast.packedGroup 6 0x5a01ac09f003203741e8800d0525006679c804b013e017c06e8d8d0b5e00d411f82750032402c255865d01f90066025805f006a08fc13a8553072200e404f805101ba02dc6c6823107e6117c1a185af00c20c6479c85870a560f142e987330dda0d9c23c8019026a015a02fc08b011e14ac035839122320244057823f04ea463402f4091813e03c426c904f08da117c0488023047d024613a88bd00bd023e04f808b01e2032c0258ff7011e0274021804501223f4c8274091813e0e4488c8247047e09d48c6800e811f027c07884f509ee14cc0bd84cf047e09d4393805e8117037c6c6808b001a2ff2045c09f011e3fdc06f80b71b1a0e4488c804b013a002402282470115023e06f80b71b1a0e4488c852b015e0454045c23f0135021607584ec80d705fc08a4067811e022a025c06701d6012a00fc3db01c22d2c00f81a680cf019c15f80b1047e09d404882c9022a01ac383800f0c0a02141cc8d71171206fc7214085830a0214181827f2475024603382bf016208fc04f8091022a01ac064817b047e09d4059839903ce024a064c2bf04ea10d4049839901672c5458986890165024e964816d0c2e494a048c3d1175a024410b82bf04ea024c236846b08ca27943498399016735c46cd81b11711019e058823f04ea027c0598081059204540338545001d02060a488d70a7209f4647808107a102ce08880c8816309140418022813f02f40728022812f0b340494091891e12741e7408981fa103c15f80d6810304540bd40759ac236440d98e3280e316d407b405b854602a201fc05b007e020404880ef022a08fc13a805f96c602cc599405b847e09d4077803f0122020408a805f0852016c51689532475016e01f805f085208fc03d807100b6137426d91870732034c1c98af480bf017c11f80ef00ea00fc03e8081022a338c87784f512a6069203ac23f007e01f403880d10346041c0d2405f847e00fc03e809100e2020408a852f00ea0d04003805f01a2068a03ac03f047e02440388081022a10a413a805f0e0e016a02fc60504e9016e1b7923a807f03bc02d803f00ea046c08a80fd01fe153c1fd808908fa0c642f481251fb2014c38c913280b700fc03a823f00720d9201fc11500b600fc05880e902f500fe03a805b022a001c01f803902f614ac1dd809f047e3eec13a92290aa6069c2898b6280b701d408a809700b60cd4199808900be4814114405b812e00e40038115047e09d42a9805b1a7e027c27a81a716c5016e08d811500ea025c104919901c600e40c38fbb066e042c02d80d3000a322c1378d5480b710a411f84d91cd606dc2dd85f90a26016a071c0e3027e01d408a816302170b041144097822a01d404b8229203a3b541de4097812e05e416093770239025e04b82c12091026e085827480eb026c03a410b834e003a04dc043077210fc04d405b847e03b413a810b0aa6016c5b1407580ea010c05890a300a6046c08a823f01da09d42a98075000a372c29285130a7e47ea08ec0d319f102c629580b08237046c1fd83190242161c29580a10022027c0218fbb1db603fc2f4811c824b14bc02f8010824716cc02741218c1e046a08ec54f22c2071208dc0530632108420d80fb01ee0d142da8734822f3ce40f24115847e3ac2085c10b0009044606f804a80af1054483839100ae0732085c27500a603fc2a88dca801b003415b40d7801a035a031c00d00c5042600683ca820700341d840f9801a24a2001c00d000503de006833081530034159407f801a215a027c00d05e1008600682ee8017002c02f8015808208fa005c0a907a23ac413a804f01ee002c3458553002a062c1ed400b81ee013c081861904ea017c05483d11d6205ec1e083af0a0213d40c492ef0c1a131c199807f0dbe0f4c2a98497072a0b44084874b0042002c07c8fa902160e647214109801a087c79c80d681ef02a41e8850109ea017c1698103009e186431f404f820602a41e88eb109ea013c07b804300ea02746eb84c707a6125c08490d481ef14f4081861901520f44758850109ea017c08883d3092e0e54044860d0c7a0ccc74480f71f5d044628084f500be131c088410380be02a41e88eb1020502a602f80bd0083014c0548040820709d402985df01fe08842f7829b0aa239140818b191bfa14f429d87250559044630680888217129424b849d05823ea434c40f7831203dc08a8ed48213048408e410789ea430207acb830b9e2dfa070c01507b503662968079041d02c61dd801080cb11b404a404b89e203d4032802b00a60b7408080e11a0a0f7c2c6840d07ae344417e80c9209e0364058804a80cb03842788d05047e03f420680fb017a2ecc00683df000603241eb904f0d6603748c286a916823304026802500c9038627880f51a0a103c202840b062a0cf41c880ab00a6040411f82750aa6342c07081058a2614f429c904e82030b7418240fd801a0c12070c0f50a42148c07040fb801a0bf2070cd110cc2345a06dc4f909ea0aba069c00d02350346141827904fe0a045e7821b06de12840af40cd87ae01ec04940c9872202d2063c07308e1031609385ac8183161c2c680c081870d841c240ab805602f405540c1817a0f4205fc3d707b502ee1ed9081012502d61eb83f280ab01540f040b380c20b6200bc187002d01a60dc8068812f061c04b40798056))) (q (q (ReplayFast.packedGroup 6 0xe42c58009216d000604782170016001c0358053001e000400881ec80030064295803d0af20004007800b000e09c46968233183e037c65540118bde082c12f80ff0022060200cc08f0412001c03580530bea004a007c00700d6014c2fa800f0a5601f4009c0090025003e02980070bea00042e6806b001200f42bc800f002701fc2258f590426093c13b8e4e802304ac72782a304f2083413a400f800e00042d7806b011e00fc007814b04e6096c0918c5d1a6e4a3c727400f84e2043a000c00b000e023c000803f0a56015c007801100260752008c08f0a56015c01f823f04ea154c008801f01ae022c2608084801f07041388d648003017c047800b000e161c029800900020fec2eb87290e661bdc7ab85f50031000601c8189047e09d400785d70e521bdc000855305920194013807701ba03ac089809500420f5c93380f6801f003c01c401987f600e403f91cd01fa4594899807b089e40a407b4001800209c401c8bc31ab60e946ab4001841604ac000401384e2357a007c40b013a024a005c0890aee15cc2858521000e01e404781dd0102144c17f821700160e640da82711ae1002e03d82bc800f001c00c8274800f06b40048007011202042bc857316362c647268dc901322f5a003c08f0012001c7228d9d042e06cc6b94007835a01ac03c800900160a940d48007002648bc126801c80171e2407f40098016002403080148017002414c805304ea03fc2a8802b001209d414c85e90c1203fc2a8862f0e7e1cbc0bb85ad07f6106c03885d8801318f4007800900de00d2004c00b00a600240c7805f005e009402e400980a6002c31e80230bd60024014826b017209bc12c80390076162c7c68de28053014c2d780ad0b7e035401c807f01fa11cc0a74023801e014c00586390c02011402b80230c7a011c7a68029059201ec01c80fd023203da023d187031218e421e8115045205ec13d82c701e611c2022c023008a00fc81d92c9007203f4091840d1c7501162238f4d092612ac349823f01fa048c04882750cba033201dcd691ae217246b7400f80761804005800f03b61fac31c863d00a609d4114827b011a01142c3805900f2015c01e85e1007203f402784bb081a46d43e4807501ee01cc1f492fa808b076c13a8053007203f425d858b202646d458880c68077002c0ed87eb0c7a17ac004805304ea08a490280db00ce00be01c858b1ade09bc64c400f8fd62adc0b3826f1505002e31e804b001e002c0958034801f180c5848aff08ca030c51d400b855618f431c800b04ea0da4095800e805300ec012c58b0071002e0c8935c801314a401e4003805e000c00482070406002c2e7802517f6356428c802901ba463c61d8d89010e06cc03140298b9e0fec2a6809f16ed0096004823f0006081c101800b0b9e00945e28045165200a4024804d231a2f2a022c0090406081c2e78025178a08fc001800b231e2f2c0d98274804b002411f80030406002c2e7805d004a021c022851901f2018c2a98257059a06f432a8b671a6a2d92022c0090406173c6b74025801208fc00182030016173c2a68025184203748c283e504e90096004823f0006080c00585cf00ba09bc138802501ba461432a8274804b30540258c40801717342e783fb1c52047c02e826f04e232540258e468013173c2e680090646039c68640098b9e1734001800907f6153400580dd0aaa037c07a85a104aa38a417b8363057a035a004c0090a2209540228e288017000c2e685cf0a9a011c12a8e2918160144299845d038603d40058d97004a01a2023c5cf00ba000c1fd854d048a16840238bfb03f635640e88055013f0d8c164404787f6011c08b809f016a035a04fc40b0071000e2a6831907f60d74164800301060912001c02f0a9a0c641fd835d0592145c2e685cf0006081c1018c0b178a463c5e581b3056100be047820880070e94017831f1d36000a04ec3d701290046295923100ae0af2005c00b0021026e00580ba8127002c08440918016040a047c00b014d023600583708067002c019408b80163422044c00b26b1020600592f880fb002c9264079801648a2035c00b24350186005922280bf002c90f4059801641f202bc00b22d5012e0058e7e807b002c2d14039801603ea01ac45f14722bf40618b06805717bc31792b901f9006e0548ff501a5006615080a8802f372c086400b8016005c01580a1099602f401f8264802f014c005841500fa108400c83fb01da08fc00d858d002e040200cc00b084201f420a827501ee0a9c07e4017a2c61c6c39780710bad002e02580170016103c2028f390629002e00580a100a6006429080590a9a161c00b804b013e176c39487330dee3d5c8b28035047e020410485130a7e3ce418a85b51a3a13ca01ac0790431006600580170096027c03880f7006a101411f80a5191e300c0ea81f503f636fc06c8d5e8017012c00b800b003200d613a8553001a01c407b85c30119006611f802b0081002e00b804b013e002c11f81d30b8e101407b400b813e0f44292804b0016144a00bc0170096027c00c83d11fee149404e8105008a00b411f4019802e012c04f80590a42041411f80a300f2363410c80df254e022200bc3910156014c025809f1e7200641e880c1079e12ac2638035002e08fc13a91b501f9005e000810100fe103c01e82df0b5e) (ReplayFast.packedGroup 3 0x240298001000a002c13a8007002e4e242a9800f007e08941ed800301ca05ea007c58d006200b401987788017000400a40058002014c00480ff002e15442a78275010600140e7823f020200b407490130071001e0008053001200e42c5800704ea016c07f85ef1c95001e0048053000201040d68007001601fc225924509f2080c009400b8072162c85b40078002014c01c858b00ba00240038275001617d46b68e3f037e09bc5c2812b192d002e03f800900a600e42c58007239a03f413a84bb236a00e408c80f707ae01ec04a40078012001c0d6800100a600e42c5805d03b6005c6b78e2b006e48aa003c00100a6)) (q (ReplayFast.packedGroup 2 0x1a6c39440059e5e0aea001c00d009d000600480530002000c01c858b00ba392c13882731ade033c64c400380160914003803f00023ac413a8005001e00442a885530006173407f817b01aa039405f85c3003d004600080530012005a007c053001200040038eb1004a01746ae82711c6d0016003800b1d62) (q (ReplayFast.packedGroup 1 0x67e8868700a600043258007003605dc00482cd024e031409b8845012e010c04d4009807205dc4be80f7083613c2003c05301fa00e42d9886b029e) (ReplayFast.packedGroup 0 0x30072000407e800500da0082002c169000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28834 : (runProg 6 (evenMask 217) (s28834,get4 s28834 0) p28834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h32 h56 h64 h72 h76 h78 h87 h88 h90 h93 h108 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,Z5823,Z1115,Z1115⟩,⟨(R u56 Z2052 56),Z7023,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2986,(R (R Z7775 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z186 72),(R Z5176 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1394,Z6226,Z1394,Z1394⟩,⟨(R u45 Z2300 45),(R (R Z7256 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u26 Z478 26),Z5322,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u88 Z1653 88),Z6661,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2512 113),(R Z7384 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5664 u27 27) u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1884 u108 108),(R (R Z6877 u64 64) u128 128),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2725 113),Z7534,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5080 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,Z5861,Z1139,Z1139⟩,⟨(R u72 Z2090 72),Z7078,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u107 Z3042 107),(R (R Z7811 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z247,Z5203,Z247,Z247⟩,⟨(R u76 Z1447 76),Z6310,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2324 109),(R Z7294 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u76 Z594 76),(R Z5380 u32 32),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1755,Z6718,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z7408,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3765⟩,⟨⟨Z982,(R Z5697 u27 27),Z982,Z982⟩,⟨Z1950,(R Z6917 u16 16),Z1950,Z1950⟩,⟨Z2780,Z7584,Z2780,Z2780⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5128 u27 27) u32 32) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z6042,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2200,Z7168,Z2200,Z2200⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7845 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),(R Z5269 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1503 93),Z6386,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5444 u27 27) u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1782,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2612 113),Z7449,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3863⟩,⟨⟨Z1009,(R Z5766 u32 32),Z1009,Z1009⟩,⟨Z1984,Z6940,Z1984,Z1984⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7622 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(R Z4556 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z5157 u78 78),Z141,Z141⟩,⟨(R u26 Z1317 26),(R (R Z6098 u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2233 107),Z7198,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3176⟩,⟨⟨(R u72 Z388 72),Z5293,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u93 Z1549 93),Z6574,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2456 u64 64),(R Z7356 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3635⟩,⟨⟨Z773,Z5476,Z773,Z773⟩,⟨Z1853,(R (R Z6817 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2670,(R (R Z7478 u64 64) u128 128),Z2670,Z2670⟩,Z3886⟩,⟨⟨Z1039,(R Z5788 u32 32),Z1039,Z1039⟩,⟨Z2020,(R (R Z6991 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7728,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1125 88),Z5829,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2060,(R (R Z7030 u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z2995 u90 90),Z7782,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u1 Z200 1),(R Z5181 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1403,(R Z6252 u16 16),Z1403,Z1403⟩,⟨(R u45 Z2311 45),(R (R Z7264 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z512,(R (R Z5353 u27 27) u32 32),Z512,Z512⟩,⟨(R u88 Z1662 88),(R (R Z6688 u64 64) u128 128),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2516 113),(R Z7390 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3713⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5669 u27 27) u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1889 u108 108),(R (R Z6882 u64 64) u128 128),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u56 Z2737 56),Z7548,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5085 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1159 23),Z5868,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3052,Z7827,Z3052,Z3052⟩⟩,⟨⟨(R Z269 u8 8),Z5213,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u76 Z1458 76),Z6320,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2328 109),(R Z7301 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩,⟨⟨(R u76 Z603 76),Z5385,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1770,Z6727,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z7414,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3826⟩,⟨⟨Z986,(R Z5705 u27 27),Z986,Z986⟩,⟨Z1962,(R Z6924 u16 16),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z7595,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z4476 u27 27) u32 32)⟩⟩,⟨⟨⟨Z88,(R (R Z5133 u27 27) u78 78),Z88,Z88⟩,⟨(R u93 Z1293 93),Z6058,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2204 u108 108),(R Z7175 u16 16),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z3105,(R (R Z7850 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z328 72),(R Z5274 u32 32),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1513 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2361 109),(R Z7325 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3464⟩,⟨⟨(R Z693 u16 16),(R Z5451 u27 27),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1793 43),Z6789,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2617 113),Z7454,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3874⟩,⟨⟨(R u88 Z1022 88),(R Z5771 u32 32),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1988,Z6950,Z1988,Z1988⟩,⟨(R u56 Z2841 56),(R (R Z7632 u64 64) u128 128),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4564 u32 32)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5162 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1321 26),Z6134,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2237 107),(R (R Z7214 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5302,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u23 Z1592 23),Z6589,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3654⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z5483,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1862,(R (R Z6847 u64 64) u128 128),Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R (R Z7482 u64 64) u128 128),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R (R Z4144 u27 27) u78 78)⟩,⟨⟨(R u93 Z1088 93),Z5793,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2029,Z7001,Z2029,Z2029⟩,⟨Z2946,Z7736,Z2946,Z2946⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5064 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,Z5837,Z1131,Z1131⟩,⟨Z2076,(R (R Z7035 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2999,(R (R Z7790 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z226 65),(R Z5186 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,(R Z6266 u16 16),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5361 u27 27),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6700 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩,⟨⟨(R Z930 u90 90),(R Z5675 u27 27),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1918 109),Z6888,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,(R (R Z7556 u64 64) u128 128),Z2754,Z2754⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5092 u32 32) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1163 23),Z5992,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2155,Z7140,Z2155,Z2155⟩,⟨(R Z3075 u64 64),Z7834,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z273 u8 8),Z5220,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1494 93),Z6334,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3373⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5395,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1774,(R (R Z6763 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨Z992,(R Z5756 u32 32),Z992,Z992⟩,⟨Z1972,(R Z6929 u16 16),Z1972,Z1972⟩,⟨(R u56 Z2795 56),Z7601,(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R Z4492 u27 27)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5148 u32 32) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1309 26),Z6072,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2213 43),(R Z7183 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u72 Z335 72),Z5280,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u93 Z1517 93),(R (R Z6532 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7330 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩,⟨⟨Z724,(R Z5465 u32 32),Z724,Z724⟩,⟨(R u107 Z1827 107),Z6795,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2646 56),Z7459,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3878⟩,⟨⟨(R u88 Z1027 88),(R Z5776 u32 32),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1992,Z6962,Z1992,Z1992⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7696 u64 64) u128 128),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z4572 u32 32)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5166 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u26 Z1325 26),(R Z6170 u16 16),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u107 Z2241 107) u108 108),Z7225,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,Z3193⟩,⟨⟨(R u72 Z401 72),Z5310,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1604,(R (R Z6598 u64 64) u128 128),Z1604,Z1604⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z7366 u16 16),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3672⟩,⟨⟨(R u72 Z812 72),Z5496,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1867,Z6853,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4172 u78 78)⟩,⟨⟨Z1101,Z5805,Z1101,Z1101⟩,⟨Z2043,Z7006,Z2043,Z2043⟩,⟨Z2960,(R (R Z7747 u64 64) u128 128),Z2960,Z2960⟩,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5073 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1135 88),Z5854,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u72 Z2082 72),(R Z7059 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u107 Z3033 107),(R (R Z7796 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z233 65),Z5193,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u107 Z557 107),(R Z5375 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1731,(R (R Z6710 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z7398,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3760⟩,⟨⟨(R Z934 u90 90),(R Z5685 u27 27),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1931 109),Z6906,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,(R (R Z7563 u64 64) u128 128),Z2770,Z2770⟩,(R Z4330 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5097 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1167 23),(R (R Z6026 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2178,(R (R Z7144 u64 64) u128 128),Z2178,Z2178⟩,⟨Z3082,(R (R Z7839 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u72 Z285 72),(R Z5253 u27 27),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1498 93),(R (R Z6348 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R Z7311 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨(R u45 Z622 45),Z5410,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1778,(R Z6770 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2602 113),Z7440,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3859⟩,⟨⟨Z999,(R Z5761 u32 32),Z999,Z999⟩,⟨Z1980,Z6935,Z1980,Z1980⟩,⟨Z2827,(R (R Z7617 u64 64) u128 128),Z2827,Z2827⟩,(R Z4506 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5152 u32 32) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1313 26),Z6086,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2223 43),Z7192,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5287,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u26 Z1537 26),Z6562,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7348 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3613⟩,⟨⟨(R Z749 u16 16),(R Z5470 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,(R (R Z6805 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2662,Z7470,Z2662,Z2662⟩,Z3882⟩,⟨⟨Z1031,(R Z5781 u32 32),Z1031,Z1031⟩,⟨Z1996,(R (R Z6970 u64 64) u128 128),Z1996,Z1996⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7704 u64 64) u128 128),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,(R Z4584 u32 32)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z5171 u78 78),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1388,Z6196,Z1388,Z1388⟩,⟨(R u43 Z2247 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3204⟩,⟨⟨Z455,Z5318,Z455,Z455⟩,⟨(R u93 Z1611 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨(R u76 Z822 76),Z5501,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1875,(R (R Z6868 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4206 u27 27)⟩,⟨⟨Z1105,Z5814,Z1105,Z1105⟩,⟨Z2048,Z7016,Z2048,Z2048⟩,⟨Z2975,Z7764,Z2975,Z2975⟩,Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1122 88),Z5825,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2054,Z7024,Z2054,Z2054⟩,⟨Z2989,Z7776,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z187 76),(R Z5177 u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1395,(R (R Z6230 u64 64) u128 128),Z1395,Z1395⟩,⟨(R u45 Z2307 45),Z7260,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3209⟩,⟨⟨(R u76 Z489 76),Z5324,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u88 Z1656 88),(R (R Z6672 u64 64) u128 128),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2513 113),(R Z7385 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5665 u27 27) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1885 u108 108),Z6878,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2726 113),Z7536,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4224⟩⟩,⟨⟨⟨Z35,(R Z5081 u78 78),Z35,Z35⟩,⟨Z1140,Z5862,Z1140,Z1140⟩,⟨(R u72 Z2093 72),Z7086,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u107 Z3044 107),(R (R Z7814 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z256,Z5206,Z256,Z256⟩,⟨Z1448,Z6312,Z1448,Z1448⟩,⟨(R u109 Z2325 109),(R Z7296 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨(R u76 Z597 76),(R Z5381 u32 32),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1756,Z6722,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩,⟨⟨(R Z983 u87 87),(R Z5699 u27 27),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1955,(R Z6918 u16 16),Z1955,Z1955⟩,⟨(R Z2781 u120 120),Z7586,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5129 u27 27) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z6044,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2201,(R (R Z7169 u64 64) u128 128),Z2201,Z2201⟩,⟨(R Z3102 u108 108),(R (R Z7847 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z300,(R Z5270 u32 32),Z300,Z300⟩,⟨(R u93 Z1506 93),Z6416,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2357 109),(R Z7321 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5446 u27 27),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1784,Z6780,Z1784,Z1784⟩,⟨(R u113 Z2613 113),Z7451,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3866⟩,⟨⟨(R u88 Z1016 88),(R Z5767 u32 32),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1985,Z6941,Z1985,Z1985⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7626 u64 64) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(R Z4558 u32 32)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5158 u78 78),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u26 Z1318 26),(R (R Z6100 u64 64) u128 128),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2234 107),Z7200,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5298,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1554 93),Z6580,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R Z2457 u16 16),(R Z7357 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3639⟩,⟨⟨Z774,Z5478,Z774,Z774⟩,⟨Z1856,Z6834,Z1856,Z1856⟩,⟨Z2674,Z7479,Z2674,Z2674⟩,(R Z4124 u78 78)⟩,⟨⟨(R Z1067 u29 29),Z5789,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2021,Z6997,Z2021,Z2021⟩,⟨(R u113 Z2934 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5057 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z5830,Z1126,Z1126⟩,⟨(R u56 Z2061 56),Z7031,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2996 u90 90),Z7784,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u1 Z206 1),(R Z5182 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1404,(R Z6256 u16 16),Z1404,Z1404⟩,⟨(R u45 Z2312 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5354 u27 27),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u88 Z1665 88),Z6694,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2517 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩,⟨⟨Z883,(R (R Z5670 u27 27) u32 32),Z883,Z883⟩,⟨Z1890,(R (R Z6883 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u56 Z2748 56),(R (R Z7551 u64 64) u128 128),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5086 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1160 23),Z5960,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7128,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3067,(R (R Z7829 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z270 u8 8),Z5214,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u76 Z1459 76),Z6326,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨Z2329,(R Z7302 u16 16),Z2329,Z2329⟩,Z3357⟩,⟨⟨(R u76 Z605 76),Z5388,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1771,(R (R Z6730 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z7417,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3827⟩,⟨⟨(R Z988 u87 87),(R Z5753 u32 32),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1964,(R Z6925 u16 16),Z1964,Z1964⟩,⟨Z2785,(R (R Z7596 u64 64) u128 128),Z2785,Z2785⟩,(R Z4480 u27 27)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5135 u27 27) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z6066,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2205 u108 108),(R Z7177 u16 16),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u45 Z3108 45),(R (R Z7851 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u72 Z330 72),(R Z5275 u32 32),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u93 Z1514 93),Z6510,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2363 109),(R Z7326 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3465⟩,⟨⟨(R Z694 u16 16),(R Z5452 u27 27),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1815 107),Z6790,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z7455,Z2626,Z2626⟩,Z3875⟩,⟨⟨Z1024,(R Z5772 u32 32),Z1024,Z1024⟩,⟨Z1989,Z6955,Z1989,Z1989⟩,⟨(R u56 Z2843 56),Z7688,(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4566 u32 32)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5163 u78 78),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u26 Z1322 26),Z6152,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2238 107),Z7216,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z5304,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u93 Z1599 93),Z6590,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7363 u16 16),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3656⟩,⟨⟨(R u76 Z809 76),Z5486,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1863,Z6849,Z1863,Z1863⟩,⟨Z2678,Z7483,Z2678,Z2678⟩,(R (R Z4150 u32 32) u78 78)⟩,⟨⟨(R Z1091 u87 87),Z5795,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2032,Z7002,Z2032,Z2032⟩,⟨Z2949,Z7737,Z2949,Z2949⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5065 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),Z5842,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2077,(R (R Z7036 u64 64) u128 128),Z2077,Z2077⟩,⟨(R u43 Z3005 43),Z7791,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5190 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1410,(R Z6278 u16 16),Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R Z7286 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z5362 u27 27),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6706 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z7395 u16 16),Z2522,Z2522⟩,Z3756⟩,⟨⟨(R Z931 u90 90),(R Z5678 u27 27),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1924 109),Z6892,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2759,Z7558,Z2759,Z2759⟩,(R Z4274 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5093 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1164 23),Z6008,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2175,Z7141,Z2175,Z2175⟩,⟨(R Z3077 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z5221,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1495 93),Z6336,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z7307 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3375⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5402,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1775,(R Z6764 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2558 113),Z7434,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3831⟩,⟨⟨Z993,(R Z5758 u32 32),Z993,Z993⟩,⟨Z1975,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1975,Z1975⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7602,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩,(R Z4494 u27 27)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5149 u32 32) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1310 26),Z6074,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2214 43),(R Z7186 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z352 u87 87),Z5283,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1518 93),Z6546,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R Z5466 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),Z6797,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2647 56),(R (R Z7460 u64 64) u128 128),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3879⟩,⟨⟨(R u88 Z1028 88),(R Z5777 u32 32),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1993,Z6965,Z1993,Z1993⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7700,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,(R Z4578 u32 32)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5167 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u26 Z1326 26),(R Z6172 u16 16),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2243 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3201⟩,⟨⟨(R u65 Z437 65),Z5312,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1605,(R (R Z6600 u64 64) u128 128),Z1605,Z1605⟩,⟨(R u49 Z2505 49),(R Z7367 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨Z813,Z5497,Z813,Z813⟩,⟨Z1869,(R (R Z6855 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4184 u78 78)⟩,⟨⟨Z1102,Z5808,Z1102,Z1102⟩,⟨Z2044,Z7007,Z2044,Z2044⟩,⟨(R u26 Z2962 26),Z7757,(R u26 Z2962 26),(R u26 Z2962 26)⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5076 u27 27) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1136 88),Z5855,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u72 Z2084 72),(R Z7065 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u107 Z3035 107),Z7799,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5196 u27 27),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1428 26),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2321 109),(R (R Z7291 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨(R u107 Z558 107),(R Z5376 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1742,(R (R Z6712 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u49 Z2528 49),Z7402,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3761⟩,⟨⟨(R Z960 u27 27),(R Z5693 u27 27),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1936 109),Z6907,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2777,(R (R Z7565 u64 64) u128 128),Z2777,Z2777⟩,(R Z4331 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5099 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1168 23),(R (R Z6028 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2180,Z7154,Z2180,Z2180⟩,⟨Z3087,(R (R Z7841 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u72 Z286 72),(R Z5255 u27 27),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1499 93),Z6364,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z7315 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨(R u109 Z657 109),Z5411,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1779,(R Z6773 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2603 113),Z7442,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3860⟩,⟨⟨Z1003,(R Z5762 u32 32),Z1003,Z1003⟩,⟨Z1981,Z6936,Z1981,Z1981⟩,⟨Z2830,Z7618,Z2830,Z2830⟩,(R Z4508 u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5154 u32 32) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1314 26),Z6088,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2224 43),Z7193,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z384 72),Z5289,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u26 Z1538 26),(R (R Z6566 u64 64) u128 128),(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7351 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3620⟩,⟨⟨Z750,(R Z5471 u32 32),Z750,Z750⟩,⟨Z1841,Z6809,Z1841,Z1841⟩,⟨Z2663,Z7474,Z2663,Z2663⟩,Z3883⟩,⟨⟨(R u88 Z1032 88),(R Z5782 u32 32),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2006,Z6982,Z2006,Z2006⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7711 u64 64) u128 128),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,(R Z4586 u32 32)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5172 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1389,Z6198,Z1389,Z1389⟩,⟨(R u43 Z2248 43),Z7248,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3205 u128 128)⟩,⟨⟨Z459,Z5319,Z459,Z459⟩,⟨(R u93 Z1614 93),Z6638,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2509 113),(R Z7377 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩,⟨⟨(R u72 Z823 72),Z5502,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1876,Z6869,Z1876,Z1876⟩,⟨(R u113 Z2718 113),Z7517,(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4208 u27 27)⟩,⟨⟨Z1112,Z5816,Z1112,Z1112⟩,⟨Z2049,Z7018,Z2049,Z2049⟩,⟨Z2978,(R (R Z7765 u64 64) u128 128),Z2978,Z2978⟩,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1123 88),Z5826,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u56 Z2055 56),(R (R Z7026 u64 64) u128 128),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2993,Z7777,Z2993,Z2993⟩⟩,⟨⟨Z194,(R Z5178 u78 78),Z194,Z194⟩,⟨Z1397,(R (R Z6232 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u45 Z2309 45),Z7261,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u76 Z500 76),Z5325,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1657,Z6674,Z1657,Z1657⟩,⟨(R u113 Z2514 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5666 u27 27) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1887 u108 108),Z6879,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2731,(R (R Z7538 u64 64) u128 128),Z2731,Z2731⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5082 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,Z5866,Z1141,Z1141⟩,⟨(R Z2096 u120 120),Z7090,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3045 107),(R (R Z7817 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z267,(R Z5210 u27 27),Z267,Z267⟩,⟨(R u76 Z1449 76),Z6314,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2326 109),(R Z7297 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u76 Z599 76),Z5382,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1768,Z6724,Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z7412,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩,⟨⟨(R Z984 u87 87),(R Z5700 u27 27),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1956,(R Z6919 u16 16),Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R (R Z7587 u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5130 u27 27) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u120 120),Z6046,(R (R u88 (R Z1249 u87 87) 88) u120 120),(R (R u88 (R Z1249 u87 87) 88) u120 120)⟩,⟨(R Z2202 u108 108),(R Z7173 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7848 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z315,(R Z5271 u32 32),Z315,Z315⟩,⟨(R u93 Z1507 93),Z6436,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2358 109),(R Z7322 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3460⟩,⟨⟨Z679,(R Z5448 u27 27),Z679,Z679⟩,⟨(R u43 Z1789 43),Z6784,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3868⟩,⟨⟨(R u88 Z1020 88),(R Z5768 u32 32),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1986,Z6942,Z1986,Z1986⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7629 u64 64) u128 128),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R Z4560 u32 32)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5159 u78 78),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u26 Z1319 26),Z6112,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2235 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5300,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R (R Z1571 u78 78) u90 90),Z6586,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7358 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3641⟩,⟨⟨Z775,Z5479,Z775,Z775⟩,⟨Z1858,Z6835,Z1858,Z1858⟩,⟨(R Z2675 u120 120),Z7480,(R Z2675 u120 120),(R Z2675 u120 120)⟩,(R Z4126 u78 78)⟩,⟨⟨(R u93 Z1076 93),Z5790,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2022,Z6999,Z2022,Z2022⟩,⟨(R u113 Z2937 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5058 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z5831,Z1127,Z1127⟩,⟨(R u56 Z2063 56),Z7032,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2997 u90 90),(R (R Z7786 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z5184 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,(R Z6258 u16 16),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5357 u27 27),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u88 Z1668 88),(R (R Z6697 u64 64) u128 128),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2518 113),(R Z7392 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩,⟨⟨(R u26 Z894 26),(R (R Z5671 u27 27) u32 32),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u45 Z1892 45),(R Z6885 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2749 56),Z7552,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5087 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1161 23),Z5972,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7131,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3073 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z271 u8 8),Z5216,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1461 u90 90),Z6328,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2330 45),(R Z7303 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨(R u76 Z608 76),Z5391,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1772,(R Z6732 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z7418,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3828⟩,⟨⟨Z989,(R Z5754 u32 32),Z989,Z989⟩,⟨Z1967,(R Z6927 u16 16),Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z7598,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4484 u27 27)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5136 u27 27) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u90 90),Z6068,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2206,(R Z7178 u16 16),Z2206,Z2206⟩,⟨(R u109 Z3134 109),(R (R Z7852 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u72 Z331 72),(R Z5276 u32 32),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1515 93),Z6518,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2381 u78 78),(R Z7327 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3467⟩,⟨⟨(R Z695 u16 16),(R Z5453 u27 27),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z6792 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z7456,Z2628,Z2628⟩,Z3876⟩,⟨⟨Z1025,(R Z5773 u32 32),Z1025,Z1025⟩,⟨Z1990,Z6960,Z1990,Z1990⟩,⟨(R u56 Z2846 56),Z7693,(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z4568 u32 32)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z5164 u78 78),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u26 Z1323 26),Z6160,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2239 107),Z7217,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3189⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5305,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1601 93),Z6592,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2483 u108 108),(R Z7364 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3658⟩,⟨⟨(R u76 Z810 76),Z5489,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1864,Z6850,Z1864,Z1864⟩,⟨(R Z2679 u120 120),Z7484,(R Z2679 u120 120),(R Z2679 u120 120)⟩,(R (R Z4152 u32 32) u78 78)⟩,⟨⟨Z1095,Z5797,Z1095,Z1095⟩,⟨Z2034,Z7003,Z2034,Z2034⟩,⟨Z2958,Z7739,Z2958,Z2958⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5067 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1133 88),Z5846,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u72 Z2079 72),Z7049,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u107 Z3028 107),(R (R Z7793 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z231 65),(R Z5191 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1411,(R Z6284 u16 16),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z7287,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u107 Z554 107),(R Z5373 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6708 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3758⟩,⟨⟨Z932,(R Z5681 u27 27),Z932,Z932⟩,⟨(R u109 Z1925 109),Z6897,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2768,(R (R Z7560 u64 64) u128 128),Z2768,Z2768⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5094 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1165 23),Z6012,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2176,Z7142,Z2176,Z2176⟩,⟨(R Z3078 u64 64),Z7837,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5248 u27 27) u32 32),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1496 93),Z6340,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z7309 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3378⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z5403,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1776,(R Z6765 u16 16),Z1776,Z1776⟩,⟨Z2574,Z7435,Z2574,Z2574⟩,Z3854⟩,⟨⟨Z997,(R Z5759 u32 32),Z997,Z997⟩,⟨Z1976,Z6932,Z1976,Z1976⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7604 u64 64) u128 128),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩,(R Z4496 u27 27)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5150 u32 32) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1311 26),Z6078,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2217 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u72 Z380 72),Z5284,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1519,Z6548,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7343 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R Z5467 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1830 107),Z6802,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2648,(R (R Z7467 u64 64) u128 128),Z2648,Z2648⟩,Z3880⟩,⟨⟨Z1029,(R Z5778 u32 32),Z1029,Z1029⟩,⟨Z1994,Z6966,Z1994,Z1994⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7701,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩,(R Z4580 u32 32)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5169 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u26 Z1327 26),Z6176,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2244 43),Z7242,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3202⟩,⟨⟨(R u65 Z440 65),(R Z5315 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1608,Z6620,Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R Z7368 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z5498,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1870,(R (R Z6862 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2712 113),Z7492,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4188 u78 78)⟩,⟨⟨Z1103,Z5809,Z1103,Z1103⟩,⟨Z2046,(R (R Z7008 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u26 Z2965 26),(R (R Z7758 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5078 u32 32) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1137 88),Z5856,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2086,Z7073,Z2086,Z2086⟩,⟨(R u107 Z3037 107),Z7804,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z239 65),(R Z5198 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1445 76),Z6296,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨(R u76 Z592 76),(R Z5377 u32 32),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1746,(R Z6715 u16 16),Z1746,Z1746⟩,⟨(R u49 Z2529 49),Z7405,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3762⟩,⟨⟨Z970,(R Z5695 u27 27),Z970,Z970⟩,⟨Z1939,Z6915,Z1939,Z1939⟩,⟨Z2778,(R (R Z7566 u64 64) u128 128),Z2778,Z2778⟩,(R Z4332 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5100 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1238 88),Z6034,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2198,(R (R Z7157 u64 64) u128 128),Z2198,Z2198⟩,⟨Z3093,(R (R Z7842 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u72 Z289 72),(R Z5256 u27 27),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1500 93),Z6366,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2338 45),(R Z7316 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨(R u109 Z659 109),Z5415,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1780,(R Z6774 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩,⟨⟨Z1004,(R Z5763 u32 32),Z1004,Z1004⟩,⟨Z1982,Z6937,Z1982,Z1982⟩,⟨(R Z2834 u120 120),Z7619,(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4512 u27 27)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5155 u32 32) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1315 26),Z6092,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2225 43),Z7196,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5290,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1539,(R (R Z6568 u64 64) u128 128),Z1539,Z1539⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3632⟩,⟨⟨Z761,(R Z5472 u32 32),Z761,Z761⟩,⟨Z1849,Z6812,Z1849,Z1849⟩,⟨Z2664,Z7475,Z2664,Z2664⟩,Z3884⟩,⟨⟨(R u88 Z1033 88),(R Z5786 u32 32),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2017,Z6988,Z2017,Z2017⟩,⟨(R u113 Z2921 113),Z7721,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4588 u32 32)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5173 u78 78),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1390,Z6200,Z1390,Z1390⟩,⟨(R u43 Z2250 43),Z7253,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3206 u128 128)⟩,⟨⟨Z466,Z5320,Z466,Z466⟩,⟨(R Z1623 u87 87),(R (R Z6650 u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2510 113),(R Z7379 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5506,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R (R Z6873 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z7525,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4214 u32 32)⟩,⟨⟨Z1113,Z5817,Z1113,Z1113⟩,⟨Z2050,(R (R Z7021 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2983,(R (R Z7768 u64 64) u128 128),Z2983,Z2983⟩,Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1124 88),Z5827,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u56 Z2057 56),Z7027,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2994 u90 90),(R (R Z7781 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u1 Z195 1),(R Z5180 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1401,(R Z6236 u16 16),Z1401,Z1401⟩,⟨(R u45 Z2310 45),Z7263,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3211⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5326,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u88 Z1659 88),(R (R Z6686 u64 64) u128 128),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2515 113),(R Z7388 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3712⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5667 u27 27) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1888 u108 108),(R (R Z6880 u64 64) u128 128),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2734,(R (R Z7545 u64 64) u128 128),Z2734,Z2734⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5083 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,Z5867,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7098,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3047,(R (R Z7822 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z268 u8 8),(R Z5212 u32 32),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u76 Z1456 76),Z6316,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2327 109),(R Z7298 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3352⟩,⟨⟨(R u76 Z602 76),Z5384,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1769,Z6725,Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z7413,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3817⟩,⟨⟨(R Z985 u87 87),(R Z5701 u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1959,(R Z6923 u16 16),Z1959,Z1959⟩,⟨(R Z2783 u120 120),Z7593,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4474 u27 27) u32 32)⟩⟩,⟨⟨⟨Z87,(R (R Z5132 u27 27) u78 78),Z87,Z87⟩,⟨(R u93 Z1292 93),Z6052,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2203 u108 108),(R Z7174 u16 16),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7849,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u23 Z320 23),(R Z5272 u32 32),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u93 Z1509 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2360 109),(R Z7323 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3462⟩,⟨⟨Z688,(R Z5449 u27 27),Z688,Z688⟩,⟨(R u43 Z1792 43),Z6786,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2616 113),Z7453,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3873⟩,⟨⟨(R u88 Z1021 88),(R Z5769 u32 32),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1987,(R (R Z6945 u64 64) u128 128),Z1987,Z1987⟩,⟨(R Z2839 u87 87),(R (R Z7631 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4562 u32 32)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5160 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1320 26),Z6132,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2236 107),Z7210,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z5301,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1572,Z6588,Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7360 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3653⟩,⟨⟨Z776,Z5480,Z776,Z776⟩,⟨Z1861,Z6844,Z1861,Z1861⟩,⟨(R Z2676 u120 120),Z7481,(R Z2676 u120 120),(R Z2676 u120 120)⟩,(R (R Z4142 u27 27) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z5791,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2025,(R (R Z7000 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2942,(R (R Z7732 u64 64) u128 128),Z2942,Z2942⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5063 u32 32) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z5835,Z1128,Z1128⟩,⟨(R u56 Z2066 56),(R (R Z7033 u64 64) u128 128),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2998 u90 90),Z7788,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z5185 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1408,(R Z6260 u16 16),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z7281,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5358 u27 27),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1674 u128 128),(R (R Z6698 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2519 113),(R Z7393 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩,⟨⟨Z906,(R Z5672 u27 27),Z906,Z906⟩,⟨(R u45 Z1899 45),Z6886,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2750 56),Z7554,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5090 u27 27) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1162 23),Z5976,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7138,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3074 u64 64),(R (R Z7832 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z272,Z5217,Z272,Z272⟩,⟨(R u93 Z1493 93),Z6332,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z7305 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3372⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5392,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1773,Z6750,Z1773,Z1773⟩,⟨(R u113 Z2556 113),Z7419,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3829⟩,⟨⟨Z991,(R Z5755 u32 32),Z991,Z991⟩,⟨Z1970,(R Z6928 u16 16),Z1970,Z1970⟩,⟨Z2787,Z7599,Z2787,Z2787⟩,(R Z4488 u27 27)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5137 u27 27) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1308 26),Z6070,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2212 43),(R Z7179 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u72 Z333 72),Z5279,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u93 Z1516 93),(R (R Z6530 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7328 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3491⟩,⟨⟨Z696,(R Z5464 u32 32),Z696,Z696⟩,⟨(R u107 Z1819 107),Z6793,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2645 56),Z7457,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3877⟩,⟨⟨(R u88 Z1026 88),(R Z5774 u32 32),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1991,Z6961,Z1991,Z1991⟩,⟨(R u56 Z2852 56),Z7695,(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4570 u32 32)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5165 u78 78),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u26 Z1324 26),(R (R Z6168 u64 64) u128 128),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2240 107),Z7218,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3191⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z5306,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u93 Z1602 93),Z6594,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z7365 u16 16),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3671⟩,⟨⟨(R u72 Z811 72),Z5494,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1866,Z6851,Z1866,Z1866⟩,⟨(R Z2680 u120 120),(R (R Z7485 u64 64) u128 128),(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R Z4164 u78 78)⟩,⟨⟨Z1100,Z5802,Z1100,Z1100⟩,⟨Z2038,Z7005,Z2038,Z2038⟩,⟨(R u26 Z2959 26),(R (R Z7740 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5072 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1134 88),Z5852,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2080,(R Z7054 u16 16),Z2080,Z2080⟩,⟨(R u107 Z3031 107),(R (R Z7795 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z232 65),(R Z5192 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1412,(R Z6285 u16 16),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7288,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u107 Z556 107),(R Z5374 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6709 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3759⟩,⟨⟨(R Z933 u90 90),(R Z5682 u27 27),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1930 109),Z6902,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2769,Z7561,Z2769,Z2769⟩,(R Z4329 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5095 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1166 23),Z6014,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2177,Z7143,Z2177,Z2177⟩,⟨Z3080,Z7838,Z3080,Z3080⟩⟩,⟨⟨Z283,(R Z5252 u27 27),Z283,Z283⟩,⟨(R u93 Z1497 93),(R (R Z6346 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z7310 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3380⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z5409,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1777,(R Z6766 u16 16),Z1777,Z1777⟩,⟨(R u49 Z2579 49),Z7438,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3858⟩,⟨⟨Z998,(R Z5760 u32 32),Z998,Z998⟩,⟨Z1979,Z6933,Z1979,Z1979⟩,⟨(R u23 Z2807 23),Z7612,(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R Z4504 u27 27)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5151 u32 32) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1312 26),Z6080,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2222 43),Z7189,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u72 Z381 72),Z5286,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u26 Z1536 26),Z6552,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7344 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3517⟩,⟨⟨(R Z748 u16 16),(R Z5468 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,Z6803,Z1833,Z1833⟩,⟨Z2652,Z7469,Z2652,Z2652⟩,Z3881⟩,⟨⟨Z1030,(R Z5780 u32 32),Z1030,Z1030⟩,⟨Z1995,Z6967,Z1995,Z1995⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7703,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,(R Z4582 u32 32)⟩⟩,⟨⟨⟨Z177,(R Z5170 u78 78),Z177,Z177⟩,⟨Z1387,Z6194,Z1387,Z1387⟩,⟨(R u43 Z2245 43),Z7244,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3203⟩,⟨⟨(R u65 Z446 65),(R Z5317 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1610 93),(R (R Z6626 u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z5500,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1873,Z6865,Z1873,Z1873⟩,⟨(R u113 Z2713 113),Z7496,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4192⟩,⟨⟨Z1104,Z5810,Z1104,Z1104⟩,⟨Z2047,(R (R Z7015 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2973,(R (R Z7762 u64 64) u128 128),Z2973,Z2973⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5079 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,Z5860,Z1138,Z1138⟩,⟨(R u72 Z2088 72),Z7077,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u107 Z3041 107),Z7805,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z244,Z5202,Z244,Z244⟩,⟨Z1446,Z6300,Z1446,Z1446⟩,⟨(R u109 Z2323 109),(R Z7293 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R u76 Z593 76),(R Z5379 u32 32),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z7407,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3763⟩,⟨⟨Z971,(R Z5696 u27 27),Z971,Z971⟩,⟨Z1943,(R (R Z6916 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2779,Z7578,Z2779,Z2779⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5101 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z6038 u16 16),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2199,(R (R Z7162 u64 64) u128 128),Z2199,Z2199⟩,⟨(R (R Z3099 u108 108) u128 128),Z7844,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z292,(R Z5268 u32 32),Z292,Z292⟩,⟨(R u93 Z1501 93),Z6384,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2339 45),(R Z7318 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5417,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1781,(R Z6775 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2605 113),Z7444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3862⟩,⟨⟨Z1005,(R Z5765 u32 32),Z1005,Z1005⟩,⟨Z1983,Z6939,Z1983,Z1983⟩,⟨(R (R Z2835 u87 87) u120 120),Z7620,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(R Z4554 u32 32)⟩⟩,⟨⟨⟨Z139,(R (R Z5156 u32 32) u78 78),Z139,Z139⟩,⟨(R u26 Z1316 26),Z6094,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2232 107),Z7197,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3158⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z5291,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u93 Z1547 93),Z6572,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2435,(R Z7353 u16 16),Z2435,Z2435⟩,Z3633⟩,⟨⟨Z772,Z5473,Z772,Z772⟩,⟨Z1850,Z6813,Z1850,Z1850⟩,⟨Z2669,Z7476,Z2669,Z2669⟩,Z3885⟩,⟨⟨(R u88 Z1034 88),(R Z5787 u32 32),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2018,Z6990,Z2018,Z2018⟩,⟨(R u113 Z2924 113),Z7725,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4604⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),(R Z5175 u78 78),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1391,Z6218,Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z7255,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u26 Z469 26),Z5321,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1652,(R (R Z6652 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2511 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5663 u27 27) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1882,Z6875,Z1882,Z1882⟩,⟨(R u113 Z2720 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4216 u32 32)⟩,⟨⟨Z1114,Z5818,Z1114,Z1114⟩,⟨Z2051,Z7022,Z2051,Z2051⟩,⟨Z2984,Z7771,Z2984,Z2984⟩,Z4700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28834 ok28834)
