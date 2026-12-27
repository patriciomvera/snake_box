import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s22855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827140743299136) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 9371810779537410097204) (lf 101716168335525) (lf 101716168335525)) (lf 8781650092016033906830) (lf 17249059008)) (node (node (lf 92918464454789) (lf 837748701971038224) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288670225) (lf 8560226073697495678984) (lf 3288670225) (lf 3288670225)) (lf 9076798002143725928598) (lf 3506497)) (node (node (lf 936845489248239752) (lf 774706000279355420) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105565532782744) (lf 114361155321906) (lf 105565532782744) (lf 105565532782744)) (lf 7852564517) (lf 3473791)) (node (node (lf 10671579283) (lf 810734800788160542) (lf 10671579283) (lf 10671579283)) (node (lf 1153027620096901296) (lf 103366442483760) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1657385142991847472) (lf 900827138461597726))) (node (node (node (lf 872488965) (lf 116561319559252) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 9371846811632964010042) (lf 15772000427) (lf 15772000427)) (lf 6510223377) (lf 3522833)) (node (node (lf 10403029131) (lf 756688302966538264) (lf 10403029131) (lf 10403029131)) (node (lf 7718002739) (lf 129754721255436) (lf 7718002739) (lf 7718002739)) (lf 680011) (lf 3391829)) (node (node (lf 83418980840616371454885892) (lf 1144006672784883740) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557187757) (lf 114361960628286) (lf 106115557187757) (lf 106115557187757)) (lf 16577798375) (lf 954852740864573456)) (node (node (lf 86441664369572064459407374) (lf 7084324435803647606824) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 6912860231) (lf 140749837844530) (lf 6912860231) (lf 6912860231)) (lf 134706483601589) (lf 92369916264488))) (node (node (node (lf 13221798021) (lf 810727101253779472) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 9371900862525073948744) (lf 103915460010125) (lf 103915460010125)) (lf 1990867) (lf 3490079)) (node (node (lf 94567664820362) (lf 7822176175558769311768) (lf 94567664820362) (lf 94567664820362)) (node (lf 103916265447603) (lf 9002812830075578630164) (lf 103916265447603) (lf 103916265447603)) (lf 9224371956932425629850) (lf 3539297)) (node (node (lf 204823) (lf 900822184887795740) (lf 204823) (lf 204823)) (node (lf 69823216705567) (lf 8560036937906308562980) (lf 69823216705567) (lf 69823216705567)) (lf 128108541542600) (lf 954870333587488792)) (node (node (lf 88255274378863047984037892) (lf 7822284270745919422504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 140750240579646) (lf 128106595147913) (lf 128106595147913)) (lf 1040507) (lf 878307492533633076))) (node (node (node (lf 1122313) (lf 7379454313390888255504) (lf 1122313) (lf 1122313)) (node (lf 12819161231) (lf 17181802579) (lf 12819161231) (lf 12819161231)) (lf 581655) (lf 3391797)) (node (node (lf 10671480967) (lf 7600896311467144855576) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 114360350015526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1990885) (lf 3473785)) (node (node (lf 101715094462601) (lf 6641584558137745408030) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 140753327390756) (lf 175926223028272) (lf 175926223028272)) (lf 130307833233580) (lf 102259078152220)) (node (node (lf 8412526040113556504708) (lf 837764095133827116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1495239061718728716) (lf 25502367860) (lf 864793393975787578)))) (node (node (node (node (lf 1138821) (lf 954870336271843392) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 9371873829932193398836) (lf 101716168319113) (lf 101716168319113)) (lf 663631) (lf 3227907)) (node (node (lf 110512261111941) (lf 7822284257551779889168) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686289) (lf 140753327161352) (lf 11879686289) (lf 11879686289)) (lf 729173) (lf 3293509)) (node (node (lf 12013723795) (lf 900806791724777500) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 13960151120) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15638241477) (lf 878285499884830736)) (node (node (lf 12550627467) (lf 7822257243650597011486) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 855787295105073200) (lf 1614019) (lf 1614019)) (lf 16443662515) (lf 89620801650718))) (node (node (node (lf 2483200005) (lf 684626310076760080) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 9371900854828492554298) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5436416017) (lf 3424537)) (node (node (lf 1155085) (lf 864774695634042904) (lf 1155085) (lf 1155085)) (node (lf 837768498751226002) (lf 140750105968652) (lf 837768498751226002) (lf 837768498751226002)) (lf 614427) (lf 3359063)) (node (node (lf 99516071190661) (lf 927836086473162780) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565801365684) (lf 17181425726) (lf 105565801365684) (lf 105565801365684)) (lf 16040911015) (lf 107212584484888)) (node (node (lf 999903581552427150) (lf 9371720700947792756776) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893181639) (lf 140753327505458) (lf 13893181639) (lf 13893181639)) (lf 134706416484532) (lf 810742495423397932))) (node (node (node (lf 2617319431) (lf 927820693310242832) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 11811840048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12544308436063486623812) (lf 3326245)) (node (node (lf 43432789811215) (lf 7822194189957278826520) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996995749) (lf 9002866873271107174420) (lf 103915996995749) (lf 103915996995749)) (lf 1040479) (lf 3342691)) (node (node (lf 10268893331) (lf 1144016568389681180) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117051) (lf 828760198977306660) (lf 140200686117051) (lf 140200686117051)) (lf 128108407095464) (lf 107212585041944)) (node (node (lf 95119098552453) (lf 900812290893873192) (lf 95119098552453) (lf 95119098552453)) (node (lf 7969930299079227113608) (lf 17181802684) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523833459) (lf 927840490224205876))) (node (node (node (lf 40133852274697) (lf 6862963493724590800912) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071953479747289230) (lf 127552476479496) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1777863) (lf 3408183)) (node (node (lf 9346855575561) (lf 7379562404179991855128) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228276247) (lf 15839084586) (lf 4228276247) (lf 4228276247)) (lf 1990887) (lf 3219847)) (node (node (lf 972861642219094152) (lf 7822176178857304195102) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197744829) (lf 936849888703545382) (lf 141300197744829) (lf 141300197744829)) (lf 1957999) (lf 116559171977244)) (node (node (lf 1035920284480454790) (lf 954857685445673004) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 61028197523471) (lf 1720444884831944766) (lf 954865381221548067)))) (node (node (node (node (lf 1138823) (lf 107215269396544) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 7379562422871689527354) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535523123217) (lf 3293443)) (node (node (lf 110512261243017) (lf 7822320286348798918672) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 15838838796) (lf 106114751766697) (lf 106114751766697)) (lf 6510288921) (lf 3424585)) (node (node (lf 15944596496403) (lf 774711497837576220) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104749883086422042) (lf 2097336) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15906676901) (lf 878300893047848976)) (node (node (lf 156132597514252) (lf 864777996316704798) (lf 156132597514252) (lf 156132597514252)) (node (lf 5704851525) (lf 1153025970023153712) (lf 5704851525) (lf 5704851525)) (lf 958579) (lf 810740302842593320))) (node (node (node (lf 10000343173) (lf 6862873421732043227152) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 900825485033406528) (lf 24741897609229) (lf 24741897609229)) (lf 114912791167120) (lf 3440925)) (node (node (lf 24740957921293) (lf 6346391613663047041048) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376418857106) (lf 17181032462) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2056413) (lf 3490139)) (node (node (lf 810731505810817156) (lf 837768490630152220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 17181573200) (lf 1564735) (lf 1564735)) (lf 860263) (lf 878300893584719896)) (node (node (lf 352291) (lf 810740298346299432) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 17181409464) (lf 1646665) (lf 1646665)) (lf 139654554599654) (lf 878304193461829676))) (node (node (node (lf 10134560903) (lf 6641539514444890226704) (lf 10134560903) (lf 10134560903)) (node (lf 11879669903) (lf 1933395) (lf 11879669903) (lf 11879669903)) (lf 9003002018649834406036) (lf 3326247)) (node (node (lf 87420906365063) (lf 7084360455804573614104) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447573) (lf 96768029491236) (lf 103916265447573) (lf 103916265447573)) (lf 1826975) (lf 3506545)) (node (node (lf 10671546503) (lf 105559559241756) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 140749837729828) (lf 12819325087) (lf 12819325087)) (lf 16846266603) (lf 92361661374492)) (node (node (lf 99517413499013) (lf 6862999537914772619308) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443753096) (lf 1153049061915164752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114816747) (lf 954862082686738484))) (node (node (node (lf 79791760605869320014209030) (lf 7084360451406527102992) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416605737) (lf 6493992579054663139336) (lf 35737416605737) (lf 35737416605737)) (lf 2023635) (lf 3359035)) (node (node (lf 10035389073414974177288) (lf 9371810764144247308312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 170428463366166) (lf 104465416306736) (lf 170428463366166) (lf 170428463366166)) (lf 1925315) (lf 3441021)) (node (node (lf 972878684850651272) (lf 7822194193255813709854) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197728441) (lf 1153025969352065062) (lf 141300197728441) (lf 141300197728441)) (lf 17114718415) (lf 139648916504604)) (node (node (lf 57727112241189) (lf 7600896326860307644468) (lf 57727112241189) (lf 57727112241189)) (lf 100949364644900102929432590) (lf 141304358985967) (lf 102265520914490)))) (node (node (node (node (lf 1597579) (lf 954876383787122766) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9371810782835944980538) (lf 1400875) (lf 1400875)) (lf 6510223433) (lf 3211529)) (node (node (lf 1006739467) (lf 954842292282884112) (lf 1006739467) (lf 1006739467)) (node (lf 864788446778294416) (lf 828755799320117260) (lf 864788446778294416) (lf 864788446778294416)) (lf 14564368585) (lf 3490125)) (node (node (lf 46731190542357) (lf 900812289282998300) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 1933500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7047274567) (lf 864770297789153296)) (node (node (lf 10551960965571011592206) (lf 9371900839435329765406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 140753327489072) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 958517) (lf 927833893154439208))) (node (node (node (lf 11074117765) (lf 684626314640162832) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 9371900858127027437632) (lf 103915460059277) (lf 103915460059277)) (lf 696403) (lf 3359007)) (node (node (lf 95117487743115) (lf 7822131139562495524888) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412501) (lf 17181081620) (lf 64324987412501) (lf 64324987412501)) (lf 1728667) (lf 3440993)) (node (node (lf 954862087049461892) (lf 954862082686615580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 2097388) (lf 8523358271) (lf 8523358271)) (lf 7047028777) (lf 878307490654584856)) (node (node (lf 1400995) (lf 837761896110571560) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 134156257788020) (lf 57729796874249) (lf 57729796874249)) (lf 206715971502168) (lf 107213927219244))) (node (node (node (lf 13355835527) (lf 711647912404434960) (lf 13355835527) (lf 13355835527)) (node (lf 11476983951) (lf 17181409363) (lf 11476983951) (lf 11476983951)) (lf 778329) (lf 3162419)) (node (node (lf 113810124972175) (lf 810731502253277208) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460773) (lf 134151425392676) (lf 134702859460773) (lf 134702859460773)) (lf 193520556818512) (lf 3375481)) (node (node (lf 1261056275853262868) (lf 116554675683356) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581121) (lf 140750106165284) (lf 1581121) (lf 1581121)) (lf 16040943819) (lf 98966985670684)) (node (node (lf 6641602578041397330052) (lf 9371756731943835041836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614411) (lf 1153055660595642472) (lf 614411) (lf 614411)) (lf 1144052310303654074) (lf 1144013269854748707))) (node (node (node (lf 92919001325703) (lf 9371756716550672252944) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477613) (lf 8560081958509419560968) (lf 4362477613) (lf 4362477613)) (lf 1826967) (lf 3375425)) (node (node (lf 114910844559497) (lf 927825092565123096) (lf 114910844559497) (lf 114910844559497)) (node (lf 106115288604825) (lf 134152230699056) (lf 106115288604825) (lf 106115288604825)) (lf 8929278100447367282850) (lf 3359103)) (node (node (lf 3959660571) (lf 7084360459103108497438) (lf 3959660571) (lf 3959660571)) (node (lf 9445602264933595545776) (lf 140753327407142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7047094321) (lf 878300893987373086)) (node (node (lf 26940786647049) (lf 7379562419573154644020) (lf 26940786647049) (lf 26940786647049)) (lf 8781650092566125297862) (lf 9445881521099197104318) (lf 1144021520219095098))))) (node (node (node (node (node (lf 90119) (lf 927848738507571264) (lf 90119) (lf 90119)) (node (lf 101716705222823) (lf 900818887963639860) (lf 101716705222823) (lf 101716705222823)) (lf 1712209) (lf 17249059008)) (node (node (lf 110510650499205) (lf 9371783738148436525072) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362477585) (lf 9003056017858387312648) (lf 4362477585) (lf 4362477585)) (lf 1777753) (lf 3522881)) (node (node (lf 3422724115) (lf 810734797835190300) (lf 3422724115) (lf 3422724115)) (node (lf 864792845361676440) (lf 17181327410) (lf 864792845361676440) (lf 864792845361676440)) (lf 6778560549) (lf 3506559)) (node (node (lf 10671579275) (lf 9371756724247253647390) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 855785096081817648) (lf 565315) (lf 565315)) (lf 202317119488048) (lf 927848736225869854))) (node (node (node (lf 1409359877) (lf 1144030866671910996) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 7822347331036307374138) (lf 102815948431499) (lf 102815948431499)) (lf 663569) (lf 3178773)) (node (node (lf 10403045515) (lf 774702701744455704) (lf 10403045515) (lf 10403045515)) (node (lf 92487031319405306755432466) (lf 1098979473544347660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1007699) (lf 3424597)) (node (node (lf 99516071190675) (lf 810742494416699420) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399665325) (lf 127556100358206) (lf 103916399665325) (lf 103916399665325)) (lf 15638257863) (lf 954870333050617872)) (node (node (lf 999886538786652302) (lf 7379472340983537303592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5302181895) (lf 855787295239290930) (lf 5302181895) (lf 5302181895)) (lf 134705544077493) (lf 92365419733032))) (node (node (node (lf 7231862348606289805445) (lf 837748699420655632) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 1144024264971386952) (lf 130304812884133) (lf 130304812884133)) (lf 1728659) (lf 3522847)) (node (node (lf 94567463469188) (lf 756688306724732952) (lf 94567463469188) (lf 94567463469188)) (node (lf 101716973740197) (lf 1098979474081218580) (lf 101716973740197) (lf 101716973740197)) (lf 1810644) (lf 3162467)) (node (node (lf 188435) (lf 927843783054671900) (lf 188435) (lf 188435)) (node (lf 8523341855) (lf 828755800930730020) (lf 8523341855) (lf 8523341855)) (lf 128108541542568) (lf 83569326448664)) (node (node (lf 88255274414891845003001860) (lf 864783493874843688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 140751448539216) (lf 128107132035269) (lf 128107132035269)) (lf 1007731) (lf 900818886352863267))) (node (node (node (lf 13745036271623) (lf 7822176171160722800656) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040386703) (lf 17181802719) (lf 16040386703) (lf 16040386703)) (lf 12617996333166321254422) (lf 3506485)) (node (node (lf 13892837519) (lf 7822257240352062128152) (lf 13892837519) (lf 13892837519)) (node (lf 9002839869819446395028) (lf 134151559610406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876163) (lf 3506553)) (node (node (lf 119309428007061) (lf 6862945487022662680606) (lf 119309428007061) (lf 119309428007061)) (node (lf 21475369008) (lf 1153055656032239652) (lf 21475369008) (lf 21475369008)) (lf 15906717868) (lf 107214866432028)) (node (node (lf 1368103) (lf 9371783753541599313964) (lf 1368103) (lf 1368103)) (lf 182524299526156) (lf 3113076) (lf 878307492936286266)))) (node (node (node (node (lf 1204357) (lf 105559559241763) (lf 1204357) (lf 1204357)) (node (lf 101716705222793) (lf 954862083492184116) (lf 101716705222793) (lf 101716705222793)) (lf 5436465169) (lf 3252619)) (node (node (lf 92919001391241) (lf 864770299735310352) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953460905) (lf 1153055654153191432) (lf 12953460905) (lf 12953460905)) (lf 5973385241) (lf 3342661)) (node (node (lf 12013756563) (lf 954849988058529820) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 15570763880) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15638241445) (lf 878294295977984016)) (node (node (lf 837756402512576650) (lf 837756398552432670) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630403) (lf 129754989985840) (lf 1630403) (lf 1630403)) (lf 16577880243) (lf 107212987695134))) (node (node (node (lf 4630683653) (lf 6198790635077291409424) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1144016568389992506) (lf 1417261) (lf 1417261)) (lf 6510223377) (lf 3490073)) (node (node (lf 15944059559947) (lf 954846689523630104) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376486105250) (lf 1062953975059824652) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1007643) (lf 3424599)) (node (node (lf 117108257235077) (lf 954857684640038940) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565801365676) (lf 114362363281476) (lf 105565801365676) (lf 105565801365676)) (lf 16577781927) (lf 878288798956634136)) (node (node (lf 8191210140077751713934) (lf 6862999535715749363752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 104466222612542) (lf 15503794375) (lf 15503794375)) (lf 134705476960436) (lf 837764092583575587))) (node (node (node (lf 4764803079) (lf 954842291477118992) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 12751364158) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12544308436063486623764) (lf 3162407)) (node (node (lf 43432789794827) (lf 774702705234247704) (lf 43432789794827) (lf 43432789794827)) (node (lf 99517816152213) (lf 1153035863748902932) (lf 99517816152213) (lf 99517816152213)) (lf 778271) (lf 3441009)) (node (node (lf 10671562903) (lf 900825483422728220) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 103366442385444) (lf 12953575583) (lf 12953575583)) (lf 8255266859) (lf 1144021517937393688)) (node (node (lf 125905692598437) (lf 954855486422417448) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560226109437932765320) (lf 140753864458356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8523833403) (lf 927848737702264884))) (node (node (node (lf 40134926016521) (lf 7822194185559232315408) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176731369614) (lf 134149546344456) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2023641) (lf 3424567)) (node (node (lf 26939175854089) (lf 7600923333064909127704) (lf 26939175854089) (lf 26939175854089)) (node (lf 170428463464486) (lf 17181261866) (lf 170428463464486) (lf 170428463464486)) (lf 1892547) (lf 3375485)) (node (node (lf 972878684850667668) (lf 756691605259616286) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197744825) (lf 1044936279760633894) (lf 141300197744825) (lf 141300197744825)) (lf 8523735119) (lf 116561319460892)) (node (node (lf 1384489) (lf 1144008871808598060) (lf 1384489) (lf 1384489)) (lf 100949364644900102929465414) (lf 1720444884026638398) (lf 954865386523361338)))) (node (node (node (node (lf 1204359) (lf 1144021520621748288) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 7600923351756606799930) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6510223439) (lf 3350935)) (node (node (lf 6198790635083801870468) (lf 900799096754339856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390276241) (lf 17181016076) (lf 97318390276241) (lf 97318390276241)) (lf 729161) (lf 3457353)) (node (node (lf 46731190509587) (lf 810740295393411100) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399648939) (lf 12752224318) (lf 103916399648939) (lf 103916399648939)) (lf 16443547845) (lf 837759150552727568)) (node (node (lf 1279038238836817932) (lf 900806793335734302) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 1062977067220271152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852679221) (lf 837761893560287267))) (node (node (node (lf 11074084997) (lf 7084234350616960499728) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 7822347334334842257472) (lf 26941055082509) (lf 26941055082509)) (lf 14027440272) (lf 3473693)) (node (node (lf 1946296333) (lf 6641539518842936737816) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 1153011674090078222) (lf 1482805) (lf 1482805)) (lf 1810587) (lf 3318163)) (node (node (lf 954846693886673028) (lf 864790088797028380) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592315) (lf 134155988795496) (lf 4362592315) (lf 4362592315)) (lf 860261) (lf 837759151089598488)) (node (node (lf 417827) (lf 7084387486198430908456) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 1044939579503476798) (lf 57729259986953) (lf 57729259986953)) (lf 206715971502168) (lf 927848737165393964))) (node (node (node (lf 11208302727) (lf 6862900443329807499280) (lf 11208302727) (lf 11208302727)) (node (lf 16040468651) (lf 16375513171) (lf 16040468651) (lf 16040468651)) (lf 9002984002601856041108) (lf 3244331)) (node (node (lf 9731956871) (lf 7379508360984463310872) (lf 9731956871) (lf 9731956871)) (node (lf 134702859493557) (lf 12349374500) (lf 134702859493557) (lf 134702859493557)) (lf 1585320401457315920) (lf 3359091)) (node (node (lf 711652314142883974) (lf 954873077803057180) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325179) (lf 855787294299766820) (lf 17114325179) (lf 17114325179)) (lf 15906726091) (lf 92369915805724)) (node (node (lf 125906229502117) (lf 7600869300864496861228) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 140753327751248) (lf 1663051) (lf 1663051)) (lf 17114816699) (lf 954870335466537012))) (node (node (node (lf 79791760605869320014209028) (lf 7379508356586416799760) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055115281) (lf 8560027915313891016712) (lf 26941055115281) (lf 26941055115281)) (lf 1728663) (lf 3391803)) (node (node (lf 10035389090457605750796) (lf 7822320290746845429784) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106115288703145) (lf 114361021104176) (lf 106115288703145) (lf 106115288703145)) (lf 1925283) (lf 3473789)) (node (node (lf 1269787) (lf 774706003769131038) (lf 1269787) (lf 1269787)) (node (lf 141300197728433) (lf 8560226090190170095654) (lf 141300197728433) (lf 141300197728433)) (lf 1144045712696983758) (lf 139651063988252)) (node (node (lf 26940786663433) (lf 7822257255745224917044) (lf 26940786663433) (lf 26940786663433)) (lf 131405666967695) (lf 141304358985919) (lf 107214866743354)))) (node (node (node (node (lf 1335443) (lf 113262784675918) (lf 1335443) (lf 1335443)) (node (lf 10994736873683535806474) (lf 7600959380553625829434) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 663625) (lf 3293449)) (node (node (lf 2885787659) (lf 9371900831738748370960) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 828759097855049740) (lf 1466419) (lf 1466419)) (lf 14564368537) (lf 3359055)) (node (node (lf 46732801155093) (lf 927833887449874460) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 15973449838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7047274535) (lf 878307490117713936)) (node (node (lf 10551960982613777399830) (lf 1144001175227203614) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 1153055656837546032) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7852564533) (lf 927848736896958504))) (node (node (node (lf 13221601413) (lf 711647907975233552) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884139) (lf 1144019866924875840) (lf 130304812884139) (lf 130304812884139)) (lf 942163) (lf 3408159)) (node (node (lf 95117487743109) (lf 711652310450946072) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 828752501322055700) (lf 64324987297813) (lf 64324987297813)) (lf 2056395) (lf 3473761)) (node (node (lf 954862087250813060) (lf 98962489376796) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956063) (lf 17181868148) (lf 69823350956063) (lf 69823350956063)) (lf 7047028777) (lf 900827138058944536)) (node (node (lf 1466531) (lf 9371783751342576058408) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 17181802680) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 25233784920) (lf 837768497676632116))) (node (node (node (lf 11208417415) (lf 6346436645261274316816) (lf 11208417415) (lf 11208417415)) (node (lf 16040419495) (lf 1098994320306765886) (lf 16040419495) (lf 16040419495)) (lf 729159) (lf 3195187)) (node (node (lf 13892722831) (lf 9371756720948718764056) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 17181212708) (lf 134702322458773) (lf 134702322458773)) (lf 106994141370981130044981282) (lf 3408249)) (node (node (lf 1261056275853262856) (lf 1144030862041055260) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028272) (lf 1153025969217847332) (lf 175926223028272) (lf 175926223028272)) (lf 16040943787) (lf 98960543219740)) (node (node (lf 8412526040113757855906) (lf 7379535393577343860780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7181295691) (lf 140753864851572) (lf 7181295691) (lf 7181295691)) (lf 25502367860) (lf 1144013272338382900))) (node (node (node (lf 110511187370119) (lf 7084387473004291375120) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288702993) (lf 103366442156040) (lf 3288702993) (lf 3288702993)) (lf 2023623) (lf 3408193)) (node (node (lf 792713258540826760) (lf 954846690329395224) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105565532881064) (lf 17181311024) (lf 105565532881064) (lf 105565532881064)) (lf 7852597349) (lf 3383707)) (node (node (lf 2080595987) (lf 7379508364282998194206) (lf 2080595987) (lf 2080595987)) (node (lf 1153027620231151800) (lf 828759099868315690) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 202317522337872) (lf 878304192522305566)) (node (node (lf 57727649128485) (lf 7600923348458071916596) (lf 57727649128485) (lf 57727649128485)) (lf 8191291231262545068174) (lf 9445881518900173848766) (lf 900825483422728227))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 9371846808334429126708) (lf 128105521160359) (lf 128105521160359)) (lf 5436465225) (lf 2105536)) (node (node (lf 92919001325701) (lf 7379562399781945344016) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686313) (lf 1153049057083326472) (lf 11879686313) (lf 11879686313)) (lf 6510288981) (lf 3547567)) (node (node (lf 10403094675) (lf 837756396002066460) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1540280) (lf 1531963) (lf 1531963)) (lf 15906709733) (lf 3539327)) (node (node (lf 12550660251) (lf 7084387480700872769566) (lf 12550660251) (lf 12550660251)) (node (lf 581699) (lf 936849889374634032) (lf 581699) (lf 581699)) (lf 7852679219) (lf 954852741804097566))) (node (node (node (lf 1409392645) (lf 139648916504672) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 927843784262795322) (lf 12550758539) (lf 12550758539)) (lf 6510223433) (lf 3375385)) (node (node (lf 11476787339) (lf 810731499300290584) (lf 11476787339) (lf 11476787339)) (node (lf 102816485367955) (lf 129754989690892) (lf 102816485367955) (lf 102816485367955)) (lf 679963) (lf 3490133)) (node (node (lf 117108257235091) (lf 837764092583575580) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115557138605) (lf 15839248446) (lf 106115557138605) (lf 106115557138605)) (lf 15638257831) (lf 89619862126608)) (node (node (lf 999903581552459926) (lf 7822194198753371848744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6912794631) (lf 1098981675117740082) (lf 6912794631) (lf 6912794631)) (lf 134706416615636) (lf 107213658783784))) (node (node (node (lf 1105927) (lf 864770297587531792) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 954876377143345230) (lf 130304812884109) (lf 130304812884109)) (lf 1744981) (lf 3178789)) (node (node (lf 94567664820356) (lf 6641602569237720039448) (lf 94567664820356) (lf 94567664820356)) (node (lf 101716973740181) (lf 140749837598740) (lf 101716973740181) (lf 101716973740181)) (lf 794719) (lf 3228003)) (node (node (lf 253975) (lf 954865381221548060) (lf 253975) (lf 253975)) (node (lf 12953575611) (lf 828759099465662500) (lf 12953575611) (lf 12953575611)) (lf 1049465172316979368) (lf 89620398997528)) (node (node (lf 88255274414894044026257412) (lf 9371810772940340330536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455598217) (lf 1099005865044639848) (lf 114912455598217) (lf 114912455598217)) (lf 1007723) (lf 900818892459933748))) (node (node (node (lf 13745036271621) (lf 756683908678221840) (lf 13745036271621) (lf 13745036271621)) (node (lf 855780697633505422) (lf 96766150443016) (lf 855780697633505422) (lf 855780697633505422)) (lf 1777875) (lf 3522869)) (node (node (lf 7600770206283894702214) (lf 837753100017549336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857885867424645268) (lf 17181229094) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1876131) (lf 3539321)) (node (node (lf 119309428007049) (lf 7379454321087469649950) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691421881) (lf 828759099599880230) (lf 106115691421881) (lf 106115691421881)) (lf 130307833233580) (lf 109964249595932)) (node (node (lf 10847144904496058220550) (lf 900814489917128748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 182523896823820) (lf 2089087) (lf 900827140340645946)))) (node (node (node (node (lf 1335429) (lf 105564055797824) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 9371900851529957670964) (lf 128104984289417) (lf 128104984289417)) (lf 53331750412361) (lf 3260675)) (node (node (lf 110511187435657) (lf 9371810759746200797200) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 12349177868) (lf 11879653521) (lf 11879653521)) (lf 6510288969) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 86867861291036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1933496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16443613413) (lf 810727101253836816)) (node (node (lf 1279038238836817932) (lf 9371783745845017919518) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 1098981674983522352) (lf 1663171) (lf 1663171)) (lf 16846315699) (lf 774711505823563816))) (node (node (node (lf 4630814725) (lf 6346364587667236257808) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 7600959383852160712768) (lf 26941055131685) (lf 26941055131685)) (lf 114912858284177) (lf 3375389)) (node (node (lf 24740957888523) (lf 83569326391320) (lf 24740957888523) (lf 24740957888523)) (node (lf 1089970077883973778) (lf 140753327194124) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 12765696389844098957338) (lf 3490135)) (node (node (lf 117110136316053) (lf 94564442800156) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916332548268) (lf 127557308317776) (lf 103916332548268) (lf 103916332548268)) (lf 15503777959) (lf 878294296514854936)) (node (node (lf 303139) (lf 7379508369780556333096) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 15839232184) (lf 13490512007) (lf 13490512007)) (lf 17114783987) (lf 837764099630121004))) (node (node (node (lf 4764852231) (lf 79171279880208) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 13154017348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9003002018649834406084) (lf 3211559)) (node (node (lf 87420906365067) (lf 9371720692151699734552) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 140753327259668) (lf 134702322573461) (lf 134702322573461)) (lf 1827023) (lf 3457393)) (node (node (lf 10268893319) (lf 927847081589604380) (lf 10268893319) (lf 10268893319)) (node (lf 17114341567) (lf 1044936279626416164) (lf 17114341567) (lf 17114341567)) (lf 7181262891) (lf 89620801110044)) (node (node (lf 99517145063557) (lf 9371900844932887904296) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262138234951729288) (lf 1153049060707205182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8255266875) (lf 954862082686615587))) (node (node (node (lf 40134926082057) (lf 774698307187736592) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731336846) (lf 17180983304) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1777815) (lf 3506487)) (node (node (lf 26939175837705) (lf 7822284261949826400280) (lf 26939175837705) (lf 26939175837705)) (node (lf 170428463464470) (lf 12349472816) (lf 170428463464470) (lf 170428463464470)) (lf 1892515) (lf 3391869)) (node (node (lf 7969822186296669536392) (lf 6641602572536254922782) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744817) (lf 1098981674312433702) (lf 141300197744817) (lf 141300197744817)) (lf 17114718443) (lf 10939531292)) (node (node (lf 26940786663461) (lf 7084387492795500675124) (lf 26940786663461) (lf 26940786663461)) (lf 100948774286038799349235726) (lf 14093884496544365527102) (lf 954865381221621818)))) (node (node (node (node (lf 1597575) (lf 927851487487967304) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 7822284280641524072506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 53331750412305) (lf 3514795)) (node (node (lf 7379382255801213173892) (lf 7822347307946563190800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 828752500785184780) (lf 106114751766673) (lf 106114751766673)) (lf 5973286937) (lf 3391821)) (node (node (lf 15944596496389) (lf 837761893560287260) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 13960183888) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16443547813) (lf 878304191582781456)) (node (node (lf 156132597465100) (lf 927828391100006430) (lf 156132597465100) (lf 156132597465100)) (node (lf 125908377215173) (lf 9003056039848619868208) (lf 125908377215173) (lf 125908377215173)) (lf 958565) (lf 837761894164414504))) (node (node (node (lf 13221568645) (lf 7379382255796850196496) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510409228) (lf 927847082797678656) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 114912791167120) (lf 3490077)) (node (node (lf 3020038157) (lf 6862900447727854010392) (lf 3020038157) (lf 3020038157)) (node (lf 29140480991253) (lf 90169885884436) (lf 29140480991253) (lf 29140480991253)) (lf 2056415) (lf 3375457)) (node (node (lf 954862087250813074) (lf 900818886352863260) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356244511) (lf 17181769832) (lf 35738356244511) (lf 35738356244511)) (lf 860233) (lf 878304192119652376)) (node (node (lf 1351843) (lf 7379535391378320605224) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1044949475108126800) (lf 57729796874309) (lf 57729796874309)) (lf 25233883240) (lf 954870334929666092))) (node (node (node (lf 10134610055) (lf 7084261372214724771856) (lf 10134610055) (lf 10134610055)) (node (lf 11879637135) (lf 2097235) (lf 11879637135) (lf 11879637135)) (lf 9003002017000365523092) (lf 3326251)) (node (node (lf 113809185431687) (lf 7600869289869380583448) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025301) (lf 12617809956) (lf 134702591025301) (lf 134702591025301)) (lf 1585320401457315920) (lf 3424627)) (node (node (lf 1253401) (lf 109957605818396) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 129754989887524) (lf 140200551866527) (lf 140200551866527)) (lf 15906726059) (lf 94568939094044)) (node (node (lf 125905692565637) (lf 7822230229749414133804) (lf 125905692565637) (lf 125905692565637)) (node (lf 647243) (lf 1153055658985029712) (lf 647243) (lf 647243)) (lf 16846315707) (lf 98966986031156))) (node (node (node (lf 84122371432583) (lf 7822230214356251344912) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288703017) (lf 6494001586253917896712) (lf 3288703017) (lf 3288703017)) (lf 1827015) (lf 3522875)) (node (node (lf 114908697059469) (lf 900803494800850968) (lf 114908697059469) (lf 114908697059469)) (node (lf 106115288703129) (lf 127555160834096) (lf 106115288703129) (lf 106115288703129)) (lf 1990851) (lf 3506557)) (node (node (lf 2080612379) (lf 9371720695450234617886) (lf 2080612379) (lf 2080612379)) (node (lf 141300197695665) (lf 9003056034351061729318) (lf 141300197695665) (lf 141300197695665)) (lf 7449944113) (lf 756694358199435294)) (node (node (lf 57727649128487) (lf 837768493180338228) (lf 57727649128487) (lf 57727649128487)) (lf 131405532717199) (lf 141304358953199) (lf 1144016570873266234)))) (node (node (node (node (lf 1597587) (lf 1144027568137027662) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 7822320309438543102010) (lf 12550774955) (lf 12550774955)) (lf 5436416017) (lf 3375377)) (node (node (lf 5033287691) (lf 1143993478645809168) (lf 5033287691) (lf 5033287691)) (node (lf 3959857203) (lf 1062946278478315532) (lf 3959857203) (lf 3959857203)) (lf 14564270233) (lf 3457359)) (node (node (lf 46731190509573) (lf 954855485616750620) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227823600260169882) (lf 16376103028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449927719) (lf 900827137522073616)) (node (node (lf 10551960982613777399822) (lf 6641602578033813061672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 103366442500146) (lf 1630279) (lf 1630279)) (lf 7852433461) (lf 954870334661230632))) (node (node (node (lf 11074183301) (lf 756683904920027152) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 927851480844189768) (lf 103915728511141) (lf 103915728511141)) (lf 1745107) (lf 3440927)) (node (node (lf 774698310208405636) (lf 6346436649659320827928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387137825643986964) (lf 9002776801278559600660) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1663131) (lf 3490145)) (node (node (lf 1237015) (lf 1144013269854748700) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 6494001601647080685604) (lf 4228341791) (lf 4228341791)) (lf 128108608430249) (lf 927848735823216664)) (node (node (lf 29140078370853) (lf 7379562412976084877352) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 140753864425588) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 206715971502168) (lf 878304193998700596))) (node (node (node (lf 13356032135) (lf 6641584550441164013584) (lf 13356032135) (lf 13356032135)) (node (lf 12819193999) (lf 1099000917376532542) (lf 12819193999) (lf 12819193999)) (lf 729111) (lf 3277107)) (node (node (lf 10671480971) (lf 7084387477402337886232) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 12349390886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1892581) (lf 3424633)) (node (node (lf 1261056275853246472) (lf 139646433230876) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369022) (lf 8560226089090658467876) (lf 21475369022) (lf 21475369022)) (lf 15906717924) (lf 107214463729692)) (node (node (lf 8412490009117514285188) (lf 7600896322462261133356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053955576127045770) (lf 1153055660998295662) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 25502367860) (lf 1144013269854871604))) (node (node (node (lf 110512261111943) (lf 7379535378184181071888) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416572945) (lf 1098981672299167752) (lf 35737416572945) (lf 35737416572945)) (lf 1630359) (lf 3440961)) (node (node (lf 936845489248256140) (lf 9371900836136794882072) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105565532881048) (lf 12349489202) (lf 105565532881048) (lf 105565532881048)) (lf 7047258181) (lf 3408255)) (node (node (lf 2080595979) (lf 7600869293167915466782) (lf 2080595979) (lf 2080595979)) (node (lf 1153027620231151792) (lf 140750106214442) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 202317522337840) (lf 864777994168983582)) (node (node (lf 57727112224777) (lf 7822284277342989189172) (lf 57727112224777) (lf 57727112224777)) (lf 8781650092566125297806) (lf 9408965512754617893054) (lf 900825489529700416))))) (node (node (node (node (node (lf 1106053) (lf 954868685058244672) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 927840485727911988) (lf 97318121808009) (lf 97318121808009)) (lf 6510223439) (lf 3162371)) (node (node (lf 110511187370117) (lf 7600923328666862616592) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953460909) (lf 1099008060578234376) (lf 12953460909) (lf 12953460909)) (lf 5973385289) (lf 3178821)) (node (node (lf 12013707411) (lf 864777994168942620) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 12752191550) (lf 34638576115755) (lf 34638576115755)) (lf 16443580645) (lf 734170311808974864)) (node (node (lf 12550627475) (lf 7379535385880762466334) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 1044936280431722544) (lf 614467) (lf 614467)) (lf 13651140117478999998514) (lf 954870333990141982))) (node (node (node (lf 2483134469) (lf 139651063988320) (lf 2483134469) (lf 2483134469)) (node (lf 15772115115) (lf 954865382027067450) (lf 15772115115) (lf 15772115115)) (lf 53331750363153) (lf 3408153)) (node (node (lf 13624270987) (lf 837753097467166744) (lf 13624270987) (lf 13624270987)) (node (lf 133603213615283) (lf 1098981672567603212) (lf 133603213615283) (lf 133603213615283)) (lf 1007691) (lf 3539285)) (node (node (lf 117110136283283) (lf 900814488306286620) (lf 117110136283283) (lf 117110136283283)) (node (lf 864795044787683500) (lf 130854635290686) (lf 864795044787683500) (lf 864795044787683500)) (lf 16040911047) (lf 107212048171024)) (node (node (lf 999903581552459918) (lf 774711501327269928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217785703672605851654) (lf 140750106279986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 134706416615604) (lf 810742494416699427))) (node (node (node (lf 1006706695) (lf 900799095143366672) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 1144030862041153620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 64327135043605) (lf 3195173)) (node (node (lf 1171471) (lf 6862963498122637312024) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 1098981673104474132) (lf 134702591025331) (lf 134702591025331)) (lf 778319) (lf 3309923)) (node (node (lf 188423) (lf 102261024309276) (lf 188423) (lf 188423)) (node (lf 106115691405471) (lf 8560081973902582349860) (lf 106115691405471) (lf 106115691405471)) (lf 128108541313192) (lf 83569326710808)) (node (node (lf 99517413531813) (lf 7822320299542938452008) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 134156257820788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1007675) (lf 900818886352986164))) (node (node (node (lf 22541666230281) (lf 6641602564839673528336) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176731369638) (lf 114358336749576) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1827033) (lf 3359031)) (node (node (lf 1187857) (lf 9371783742546483036184) (lf 1187857) (lf 1187857)) (node (lf 4228276263) (lf 12617859114) (lf 4228276263) (lf 4228276263)) (lf 1925351) (lf 3187075)) (node (node (lf 828746454143238280) (lf 7600815249972386922526) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691421873) (lf 8560081975002093977638) (lf 106115691421873) (lf 106115691421873)) (lf 15906668716) (lf 113262784528412)) (node (node (lf 11342766215) (lf 927836087681400876) (lf 11342766215) (lf 11342766215)) (lf 182524299477004) (lf 1720444884832075870) (lf 927848738104918074)))) (node (node (node (node (lf 1597573) (lf 105559559266368) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 1144013269855109172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436465225) (lf 3285391)) (node (node (lf 110512261177481) (lf 7600959357463881646096) (lf 110512261177481) (lf 110512261177481)) (node (lf 12953460881) (lf 12617613324) (lf 12953460881) (lf 12953460881)) (lf 794713) (lf 3293511)) (node (node (lf 1220629) (lf 1144001175226662940) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 16376070260) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15906676933) (lf 810737552788455440)) (node (node (lf 156132597514260) (lf 7822284265248361283614) (lf 156132597514260) (lf 156132597514260)) (node (lf 1613893) (lf 140750106263600) (lf 1613893) (lf 1613893)) (lf 2007157) (lf 878296496611885096))) (node (node (node (lf 9463472261) (lf 6641512492847125954576) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 7822320312737077985344) (lf 26941055131661) (lf 26941055131661)) (lf 14027440328) (lf 3391773)) (node (node (lf 1946263563) (lf 1143997876691763224) (lf 1946263563) (lf 1946263563)) (node (lf 8929061900174174208146) (lf 114358739402766) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1810635) (lf 3359067)) (node (node (lf 117110136283269) (lf 1144008871808172060) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565801316524) (lf 15839395920) (lf 105565801316524) (lf 105565801316524)) (lf 1908841) (lf 810737553325326360)) (node (node (lf 319523) (lf 7822230227550390878248) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 134153036562548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114783975) (lf 837764093187670060))) (node (node (node (lf 9597689991) (lf 1143993478645252112) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 15570108499) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8117540287063797563540) (lf 3309863)) (node (node (lf 9731956875) (lf 6862999526919656341528) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447589) (lf 1153055654958497812) (lf 103916265447589) (lf 103916265447589)) (lf 2089183) (lf 3482023)) (node (node (lf 10671546515) (lf 954868679756480540) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 1098979475154960420) (lf 140200686117023) (lf 140200686117023)) (lf 16040960235) (lf 107212987154460)) (node (node (lf 125906229469349) (lf 1144006672785342504) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769480) (lf 140753327652932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114816755) (lf 954862087988478004))) (node (node (node (lf 79791760605864921497911300) (lf 6862999522521609830416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 6125057697579801018376) (lf 1450033) (lf 1450033)) (lf 1728711) (lf 3522871)) (node (node (lf 44533509398537) (lf 864774697781821464) (lf 44533509398537) (lf 44533509398537)) (node (lf 170427658059798) (lf 12617908272) (lf 170427658059798) (lf 170427658059798)) (lf 1990891) (lf 3416479)) (node (node (lf 972878684850667656) (lf 6862963501421172195358) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115557171377) (lf 140750106181670) (lf 106115557171377) (lf 106115557171377)) (lf 17114718439) (lf 13087014940)) (node (node (lf 22542605918217) (lf 7379535397975390371892) (lf 22542605918217) (lf 22542605918217)) (lf 100949364644900102929465358) (lf 141304358985975) (lf 954870335869190202)))) (node (node (node (node (lf 1204363) (lf 109964249792584) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034107016) (lf 864793389479493690) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5436465169) (lf 3178761)) (node (node (lf 1138699) (lf 927820694518611984) (lf 1138699) (lf 1138699)) (node (lf 106114751733905) (lf 1153011673955860492) (lf 106114751733905) (lf 106114751733905)) (lf 729113) (lf 3457357)) (node (node (lf 29139004497941) (lf 864783491727163420) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 15570796648) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15369543845) (lf 864770297587589136)) (node (node (lf 1302559) (lf 954849988864278558) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 1153049059767681072) (lf 117111478853765) (lf 117111478853765)) (lf 958549) (lf 900827139132686376))) (node (node (node (lf 10000375941) (lf 7822104113566684741648) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 954868680561950784) (lf 103915460059301) (lf 103915460059301)) (lf 14027391120) (lf 3522845)) (node (node (lf 3020136461) (lf 7084261376612771282968) (lf 3020136461) (lf 3020136461)) (node (lf 64324987412517) (lf 134150351650836) (lf 64324987412517) (lf 64324987412517)) (lf 1826971) (lf 3408225)) (node (node (lf 7822230218758660702340) (lf 927840484519739420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592287) (lf 16376496244) (lf 4362592287) (lf 4362592287)) (lf 860201) (lf 864780748853870616)) (node (node (lf 1368227) (lf 7822257249148155150376) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 140753059119208) (lf 57729259970569) (lf 57729259970569)) (lf 25233883224) (lf 94568939520044))) (node (node (node (lf 11208351879) (lf 7822131135164449013776) (lf 11208351879) (lf 11208351879)) (node (lf 16040468623) (lf 114361826435152) (lf 16040468623) (lf 16040468623)) (lf 729171) (lf 3457325)) (node (node (lf 10671497359) (lf 7822230218754297856024) (lf 10671497359) (lf 10671497359)) (node (lf 103915996881045) (lf 107763145932836) (lf 103915996881045) (lf 103915996881045)) (lf 193520556818520) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 113256140750876) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114325151) (lf 1098981674178215972) (lf 17114325151) (lf 17114325151)) (lf 16846282987) (lf 98959536447516)) (node (node (lf 125906229436549) (lf 810742497369554988) (lf 125906229436549) (lf 125906229436549)) (node (lf 876619) (lf 140753327947880) (lf 876619) (lf 876619)) (lf 16846250171) (lf 107214464090164))) (node (node (node (lf 92918464454791) (lf 810727104206766096) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416605713) (lf 8560036922513145774088) (lf 35737416605713) (lf 35737416605713)) (lf 2023647) (lf 3350935)) (node (node (lf 114908697059465) (lf 7822347312344609701912) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973658265) (lf 15839133744) (lf 101716973658265) (lf 101716973658265)) (lf 1990819) (lf 3539325)) (node (node (lf 1946378251) (lf 6862999530218191224862) (lf 1946378251) (lf 1946378251)) (node (lf 869299194305118384) (lf 1153049059096592422) (lf 869299194305118384) (lf 869299194305118384)) (lf 7449747505) (lf 878294296917508126)) (node (node (lf 57727112241161) (lf 9371783757939645825076) (lf 57727112241161) (lf 57727112241161)) (lf 131405532684431) (lf 9445881521099733975230) (lf 1144016568389754938)))) (node (node (node (node (lf 7158066364012550996100) (lf 116559172075604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 900822186498523194) (lf 11611234443) (lf 11611234443)) (lf 794705) (lf 3457297)) (node (node (lf 9597722763) (lf 711652306021744664) (lf 9597722763) (lf 9597722763)) (node (lf 7717953587) (lf 103366442188812) (lf 7717953587) (lf 7717953587)) (lf 778315) (lf 3490127)) (node (node (lf 46732801187861) (lf 92365419511836) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557187765) (lf 2097340) (lf 106115557187765) (lf 106115557187765)) (lf 16040927463) (lf 927848735286345744)) (node (node (lf 10551960982613777367054) (lf 6862963506918730334248) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 1098979476094484530) (lf 5302198343) (lf 5302198343)) (lf 7852433461) (lf 92365419511843))) (node (node (node (lf 13221666949) (lf 774698303697944592) (lf 13221666949) (lf 13221666949)) (node (lf 130304812916909) (lf 954873078608461896) (lf 130304812916909) (lf 130304812916909)) (lf 1728707) (lf 3473695)) (node (node (lf 79174300680324) (lf 6862945483724127797272) (lf 79174300680324) (lf 79174300680324)) (node (lf 1387172460461703188) (lf 828760197903564820) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 2056347) (lf 3514795)) (node (node (lf 2080579607) (lf 864793387331960860) (lf 2080579607) (lf 2080579607)) (node (lf 8523341883) (lf 828753601907441700) (lf 8523341883) (lf 8523341883)) (lf 128108474212521) (lf 954852741401444376)) (node (node (lf 88253503491431971867082756) (lf 7600923341861002149928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035271) (lf 1044939579771912254) (lf 128107132035271) (lf 128107132035271)) (lf 2056315) (lf 864790095440904244))) (node (node (node (lf 7305658333200028598407) (lf 6862945479326081286160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419471) (lf 129756331401296) (lf 16040419471) (lf 16040419471)) (lf 680007) (lf 3309875)) (node (node (lf 113810124955787) (lf 7379535382582227583000) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424759972) (lf 12617826342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1925349) (lf 3449251)) (node (node (lf 101715094462613) (lf 6346436652957855711262) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028272) (lf 1153035864822644772) (lf 175926223028272) (lf 175926223028272)) (lf 130307833233580) (lf 102258473984028)) (node (node (lf 8412526037914533249156) (lf 7822257251347178405932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 182524299526212) (lf 3113082) (lf 1144021519816441908))) (node (node (node (lf 84122371432581) (lf 7822257235954015617040) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477609) (lf 1153025967338799112) (lf 4362477609) (lf 4362477609)) (lf 2023575) (lf 3473729)) (node (node (lf 936845489248256136) (lf 1143997876692320280) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101716906541208) (lf 12617924658) (lf 101716906541208) (lf 101716906541208)) (lf 7852564549) (lf 3441023)) (node (node (lf 3959676955) (lf 7822230222052832739358) (lf 3959676955) (lf 3959676955)) (node (lf 1153027620231119024) (lf 140753327439914) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 202317522141232) (lf 864777994370547742)) (node (node (lf 57727649128457) (lf 864790090944610356) (lf 57727649128457) (lf 57727649128457)) (lf 8781650092566125265038) (lf 2105598) (lf 900825483422752832))))))
set_option maxRecDepth 524288 in
private def p22855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16bc27c4be3866e311c65549a7895631c24d2c53516151a0e34286828d3b1b3c34e49a397c612a40c849a18b1e0b824afc4c518f9216e14183628f1b1e344af885b134e120c26584d70d7a1afc37185bb0b6e14d42cb89a3093226924cec11902b1216e42d89a6922302cc54948bd89960d0c661485b922231244d0814502ea132c24784d70d6a1bec31c8199018e22f462f885a917b123c26b86b90dbe18a435e86bf0dc61adc3778695051e16dc4ce858f0b2e22f44d28ccb02b610f4087806108a603fc07d838f080602a41f3499d8b7616dc29a85970b32268c4d2899d011a04b4676c2f502cd33ae2cc85b6933f123c26b478d8f1a267c4d34cd38282317608c859718b52ffe2648cd2933f120c23684c5133e333c67a49a9898a172c19f8c86933f13144d08ce1135233ac26b899f0d7a0ccc62e478d922233b44d3878d135213142478bff19eb267c26b8cf38d6e33c637786ed19df171c2ef4bff898a0d3c26885d3030a333c6688c3d034e04f465888bd1996045c4ce831f17fd33b6488878d13522684675899f06560ccc1ab8b1299d726842688355030a2fdc61e81a708fe0c0465880d704ae216c674c28315d9339e199835c99c713442e9835517ee11fc30285f68f1b338c3c689a68f1f02cc0c8478d899213443c6878f091e135c35a86bd0d721bec35f86df0df21b8c3148ce506620cfc4cf8185199e30f40d3813d08e605440a788bd01ae03746658bed02b6216c00f810f0232163c03489a513460e5c2294ce5899217042f44ce389a2268419c8cbf133e061467183510349338e0a5830106a22c1a670c339099231f62478c7c99bf1be437d8cdd8dd6177a5fbc4d106aa2fda228c12d08a1336e2498cd98a6a16ea269c48d084a134a66bc117031d33561a5837a99a70cfc2f44ccf89a2333a661c5c119862f92668c47708fe333e1a38bf6999b1bec37c8c728c8731bc09f86c103361a14321466b8dbe19aa665c49118de0564664c6b9198f1b7c3144cc58cf2321637d8c8499870c5c6384c5d98ba0d72660c6ef0dda177a65fc5cb18d932f634086bf0d7a135a65dcc47033531b619c8c6d18e5310e62186f8997313441a88bf6996f13441a88c3c996b133c1a781a5097e17da644cc890c7132ce37d863917d532c626785d306aa17f2657c0d907f532b621e8450995705146324ca981520642653c0a901f5113621e844c994b1afc35e4ca3820e0aa263ecc7d09ad32860a08158993f05e40c74c9d831e326e6288626987f05d409f8c3f0335326631c86fb192f19e41af4c958ada13e2649c29d174d32462b6856f09f1323e08c8c5588723152645c33d191532362e385dc99170acc1558ba3853a2e8a644c6fb0d6932162648c84990f135c35a86fb190b1be42f44c838d7e18d40c74c81830603340d14c7f853a05c262dc48b0872316a337c6850cdd31f61ae8c7b8d7a317635f86808d4331743504c798d6a31de37d86f898eb1704639c4c9067217a2638c4c9068617a2637c49109ad31b637c86fb0cf20d72635c17f0b8e31a62658145053a0cf418686730dde18ec0cd4c678dde1bb2632c4cb066a05fc0cd46a38de21a8c2254c638d6e2f9a630c6a50d7e1bd42ee4c5f8182158c0598a908d471b7c3514c5d8dde1bf262dc44b02b21a84377862698b313242e08c410dda1bbc37e85e898af0d4c2fb4c5588961a8c36f8631031d1a7e2ee84d70d3e1bb2629c4ab0bb9190635f864095fb0a7457e4c518dde18ba627c5c50bbd31362db8c4b8d7a1afc3714c49866e2fac623c35d188b18e4621c6fb0cf131062e085dc987f063c31c86fb0c5930f60a58bf69877060c0d241c1805a070261cc49702b5192e037864b0dce185a296c52d0a56120202ec1b70a5a017261bc6e3186b1afc3154c33843a0cba062c50d0ac9030606080090189144e28985a6986306ec163858905591a263598688985f0eb400f4c2d8706111c1c94bdf83762f7a615c107027130a624c8480984f14142a14c258a0e150a02ec05d03d11b260c48187003d181e30380048cbb061c18c46598c46184e373865887370e241cd4241836a00e412081d88aa706d4020851703bd149e28f8542875f136c30986c880b30e2c02c83f70a4e0eba2a8c55d0aa2154c260460f8c1e1972611c3890082145c1cc4c218c9a196e374865a8d8b06d4020851703b9182e30586c509b5159e12285638ac6137c2b34c1f8df618e2447c41b084610244474c1d8092146c0f24c1b842a083c28585409833162428385a4982f1b7436f867c92cb14d429b89648d271b8436786928a9314d44bd45478a9213742a34a7383ea07b45394c15899a300a2accbfb03560f460c1801e87970f4423483ca8aaf15642ab84c0982712740b64c11893a05ba607c6b7181b1bbc3504c0b831a1354604c62f0d3f1bbc35b43e187aa0f8230ac6150d3d301e17b812d02d9301610e828504d5300e1d483fe9803174c2fc4bff84be0c6a5fec5e9062f190435f870282e305e4186416782e211b40b34315862e12fc18a4bfb829e06040d541cb839614fc1084bf98a0e15025f5c4cb02ea2faa5fbc18503492fd61998bf3853a0bb25f8c47b08d602441e64bef853a0afa5f6c4970b6d2fae19b8be497d305a40b5808b05f52f9e262848509ad2f960a2819a97c710841f04be18922134a5efc1070559) (ReplayFast.packedGroup 6 0x56a6d6c39f07d936ae2cb8da98a6a16ca6d3c2630bf9369606d80fe9b4704fc0ba81989b43165c5f38c0f0891367e26b81750d6a307c0cc4d9d8cce2fca368c6b709a918561f5857b0c2a1b42653c3ed194e0f8a6cdc14f003d36662b18d978c0a2ce26cac4bd080116ae69c85dc8b5316ac27085a89b27165c68ecd1d089536461cf83d507d9363e25483ec9a2b165c26a8c0f089534460a7810c999718443554cbd87661aa2645c6ad1abd30fe30386228ab7156c1144c1d8b2e2fb2605c0410a2e0782603cc4b09a929ce35a84d4933f1ab466c46fb87aa0faa377c3df094e177a01ac031006a113a374c58f0dcf043c22946df807a114a36ec58f0bb51b5e24d8d148dab0c1464546d3898a332a367c4c519791b1e2658c3e8ab313442ac46c3898a302a35fc17f1a211ace24789a88383140c0e046b1898a267a357c1f314e51a160fb8c1c8547126c603419d8996067210dc1b3054507960d781e4836306c410d439387060e4a0e2c1ad03890fb626383ec889710e422544498872112226cc4c509b117a626485e88343132c0d04199899606620cfc4cb033d179e26485e68bdb13242f643f1898e0fc21f5c4c707d50fbe26383ee838706b40e141bf835a06fa33ac6850ce919963428664895b1afc256468d8d7e1a3231ac6bf0c69182636b86088c8f1ba432346978d9e1a5a32bc6cf0cad187e367861e8b0f1b7c2c344638dbe118a356c6df0db91a5637786948cc31bbc330468f8df61ab2345c6fb0d1d19c637d86708cef19dc345460d8d66183230dc6b30c35136e37384da874f1b9c1d346078dce181a2c3c6d50b0d1ab6369858689b71b0c26d46ab8d8e136a256c6b109591a3e35784ac88c71aac231468d8d5a118a1d3c68d074d183634783a6800b183400246098c12001268fc5cb02fe347a269c4c509a536360a2819b8996066a6c5c49109ab131426a4d89829606922f5c4c90bd5355e24e8d569877134461d4ca38376328a600c4cf180107860da81e083bf06d40ef410d888604320edc1b503b507760da81dc83b306d40ec41e9836e07a222ac43d08a9113e21e844e88a710f422943dd871a0f721ccc38907310fee26683fa845306e411443fd899a0ff21fcc4cd07f10ffe26683fe8803133420045fd899e17f22fcc4cf0bf10abe0dd82ae856306ec15842ad83760ab2154c1bb05510aae0dd82aa835313440d441a389a2068a0d2c4d10349069e26881a68bef133c2fb45fb899e17ea5fdc4d117f5361e0a48168835713440d54d85883e2f4a6c1c3a9085a0f3a6c0c563167135fe1ea83de9afb05045f0c491098a056c6648be09af7317c2db4d7989d2150a6bbc14105e12eb62b18bac9a2b05ac0b7812519e932062688c808d47167c35146398c721bec68a4581850216026bac175117935ce37a86998d7e1a62351c4390d4535c634d86f49adf05d40c746a38bba047c3514c57899e174c62b4c6f898a31ba6b6ccf70b71033606680d1003d340624b8d009a7f125c69f4d6b891e14dc35ec6bd09af131426b4d69898a313426b4d678b8e1a7a688c13f1a21359624b806d0a76358e315815a8ddb1bb42d94d618b8216642db86ed8db61bbc37685dc9abf125c2dd4d5d899604fc0cd4d3b8a6e09fc69d4d5b821e32b2348c6df0d21055e66481569ab31b0464f86378d0a18da6abc14b011a05a26aac17517c9354e2dd8c850db1354626285cb09ae333435a4d2d898a31bc35a86f98df61be45ffc5cb17fd31fe2e5833f18fd32be26883a9085a32ba35ecd2d0d7932ce05483e2980713440718c028d4b052c268833101ae06a2314c6a50c51316e08c8c5a992f0cdc6598c969933132c64c4d4f8dbe1b742dd4d4d98a219ea315cd2d0c550ef61cf83bc8d971b7436f86ca9a97047c62a4d498cd60bc2308c0050d6618426a3c1750c87132c3214d45827e05626a1c4cb133e32cc35a4d4180ce056a5f2c4cb06862f92317c6b70dde18bc0c84d3f8a7616ea061c49d011a040407f809f018600ec01b83c91a7b11f40b44d3b8b7634be36e86a58dbe34ba34dc6bf0d491886342862082bb1bec34d415782ba11740ab4d398956063a30ec415098a0f5469a861d0c3e1bec367869b0d760fb422d84d49a6f10e4244811f0b3a112a69ac0b3081603ca699c03b017934c619c835c8d9b1b3c3664d2f8cfa0d8a61ec355099e30f2696c6bf0dc616ea4cec48b133934ae35e86bf0d020d8a694c48f1a4f14dc2dd4d118b8e347a65dc4cb1975114621e845098cb16dc622cd110dd90cd619a813f06ba31146324d2585322e3a691cc670cf5348608b8cd71936056268fc34117fb13245fe4c37892e30da68eccf70b6d346e2e08d189a0310e408c8d00824f04bc093801e9a33166434f4d1781660632643c4c50b82321a61bc159186e16da68ac62d0321344e08f859d18a9344637786da9a1f18d435f86f49a1b170467cc4390912165c67c4d0b8b8e34262cc85dc97fb2ff40cd4d07893605aa682c4b109660c62681c4391a03165c2254cff892e165c6474c999932066a621cc4306bd33f6087818e994f031c6534cfb811a304267ccc61089533de60686da99eb01fc03a801e9987171c630469f898a123c34f466985da0c3433486738dde19ca333c6fb0ccd32ae2b68c4698fb0cf41a68b2898bf31dc36c46a98df61aa42314c478b5a)) (q (ReplayFast.packedGroup 6 0x42e085821d0ac5042e18a831b02160ab476cc4e109de157276bc34316253b56179887705e63b4414587d70faa19941be8b291da6260419e89f50642360262fc5c10b6e317c2f34ed39d920332768c2f306960d341a28981141e347c4fa43fd87fe0ff423e84bd03553b3e29785ba9d9b11ac6564ec9852e0d2c06b8ead034e3b2423684b31d9700dc01d844e819b053c0664dd18636374418a40cd819a0f460a781a9034e05441e84ec9829e3ab406b8151034e03ec0c18081003d3ace62385fa989f033c069801e8ccb19941798c4f1d66282c669893a995717dc65585f8989f313c7128eb2989f3acc24884d71d660bcc33281410fa21f3424886b50d6e1ae43568cc719b21a1e5f685bb0b221654298815b02b218360118c670d2a131420f83d707be0e4c3438c4f09b50f5e25083d507ae1aa4355804b0c1939161f183e707ae39141c94ec3883212442628be107660edc35484a107bd3ace179866505f2236446b8e87189b165c6264ea5830a069a751c46d08fa0f32625cbed189631ba746c40712f939f61b28e7c9cdb0514337cbff0cde39b2717c25f0355199617c8e87156e19926becaff06e22c0a0a7c181029e0692688c1811a21190619e814517e605fc33686410341344e0a78cce97df16dc58ecc450bc5199633282f9115a19946be89588ccb2c7417c8e870cca05d40a28d211a2623ea58ec2f91d0e2ade2cc8d688ccb0bcc33283710b521a9e2cc8b1c8ccb0be455b8ea51d0e3a8c33283471d6622e2332c6651c5e23f2332ce870b3a34dc08f86a71d1a19945f74ea3869e0d2445c88b51d2f1674737cd37023e39ba55bc2f305f23a5c7588ab699a3174c66885f6956f2adc7518ec29d8f05047264ec39d0e3b0a717cc7f11c52ade74385a9156e174c2fb8cd1132e38bc45c4ab79d8e045c2cc8ab69d8f3a1c63288e29d8b0f541f74ec39ac223f2760c21d06293afe0a28ddd0332233c0648c010ae2235275ec4bb0bf13aee0c382ac9d7316341564d9b82a2366a75bc0d7034d31fe63f86730dfa2ffa75ac4891a393ace08f8d929d63047c70c4eaf868a0df2756c34b1d57035c0d44ea988d611b465a468d8d1a16ea753c4b309620d3c6e7834f0bed3a9674b8ea3822e2ae272dc4971cb53a861a581a89d3f03ac57d4e9d8a6a281274dc3211ced375e24b8dd699bf337c5ff4e9981c6069a5f9c14517e53a5e17c82f302693a562cc8d6697e70cf45f944ad895a1bd2749c59718c331842254e918452097c6e6c5d10bf9330e245859f19863732737ce6f17dd31962cc8c649d1f16642cb8a0a9d0f123c7434e8d9a3a238a745c03f07353a2662f85ba9d0f122424b88fa9d0b148c29084809d07123c24b849311e93a0667b844a9cff1a541f14c6398c61352506c343141939f61b58b1e98e317042cc8c709af716642e08d7b0bd139ee65284d49cf3301c2db4e77868a39d610e831a9ce7087412347058522093a337c66f0e0939c62448d929cdf1a6c3314e6d867e2fca735c46d034939a662f8bfe8df31be43754c6598ca342a732ce650db6399e2cb84890b6d399663385971919398e21584d89cc3123c7064e5f866e3976367835c9c5f166471784d69cb7331c6d746398c72355272cc1790321321608b815898c7321435a4c0f981e34da09dcc5118c504d609d800b0269395e08c86d29cab165c2db4e5382821b4a728c5970bb905de0bb86109c9f3234633863a9c9b045c3694e4b814a007a724c28b1c45391e2e086a29c8b136c3434e43884219da720c58f1c6138fe5f286b49c7b0e342604e3b8b2e1a7a71cc59f191938de23f81aa9c6b0cf40bf86b5183e363229ec53d0a7e13e2719c1e7041d38c63568bec9c5f312c5f64c4d989a2f9a716c5d30631376e0648ddb07dd38ae113831a9c5303240cc4e238d72331c35a8667028205640ad810f00c2388a713c28b06f138965f386b90d5a3072711c2e1042a388614d8e1f83c60bba6dcc59917d935f60a08db88cef019c6be46498cee192270ec5631631386e0ba819a979716a45e54d1f828a347a70cc4890b3e347270bc5c70d1535b66b6844a958f167c08f8ac68d1b1a343714da9892636a270ac62d183e05746f0cde10331384e27485a69c2305140cc4675861a19d437b4e0f9ade383660484d69c17174c2fe4e0987520fe2703c6b70b57314463385aa9c0b129c1f14e0387aa1a2a700c46b08fe05a26ffc47f02d51bee1cf86fa9bfb06ac6fdc0dd01c2007a6fcc26301fd37de35c86ad0b6537d60f3805e9be7322426a4df18116059a6f7c08b02dd37b6234847d02d937ae3568daa9bd3145c1cd4c1985ba30641724de788fe05ba6f2c69d0d75378e0a5816e9bc311841f64ddf84b6089410781cd003d377619e817f1b19376e25481989bb30ea42194dd780d236ba6eac47b0801374e0a0899c873300ec1cc4dd18b1a2f7a6e7c47f0349373608d859f0895372e06381aa9b930f8c6e3c6970c6537162e08dbe9b870d5c6e0c5d30bed36fe2b585e69b4301a46d04dbd894e179a6ddc22506350226044839707912f9660f8c77134f269c5f24db98b3a046c61b4db78dfa319c6464db5892e35826d9c5c10bcd31c66388c5f17d936c603484951b4314d4315c62b1b5d356e0c281aa97f3141c5fc84e90b49155e2c78d5a87eb155c1fa83dc87230e446d04daf8282) (q (ReplayFast.packedGroup 6 0x1ace04f810b0922199417986b30fba050463789350d7212643568cc717da1ba40ac46b3813e1f621cec34f0199027e08584910cca0bcc637817b0d6a1adc35c86950d5a027c0a08c4b0b761b4c2c7810f073a114c24c8ec310e50e760858c6f0d7205ec179809f092219941ce8499133e21ca1cec10b02f60bcc04f81410da631bc35c86ad092216ec6638daf0196214435b86950d6a19940f58b1709663b0c43983970d663a9c43c828b07391ace63786b9198e12446d780610d5a16ec29787110e1e0dac0a783d1034a11f40a883cf003e037c21940eb81822a4a04fc10b092231bc35c8cc70282056c03486d3021e1adc62880cb0cca0bcc625858f01d6027c229846d0d6503ae625849118de1ae4663814102b601a4369810f0d6e1a54628897b0932269a04fc0b30216312c2c7866502821b4c0878a0908da32b4259849118de1ae4663815b02f6027c1b581a701d60dc454740eb8076281204fca93018200ec14880bf15f6027c0758ab094130bcc332810b092231bc35c8cc70282056c0348c4b0b1e1b4c08786b718a21acc65684b31cfa0692502c09f017d1ace667846b093227bc0bc86b3032228140768cb506e20dd457749a38d6e1a5462889a2934f02cc2c78453071e268a306c4fb0a3618323eec491084e01a426a8cc91b5d1f66179817b10811f1e0db81b5042505ee0a0817a8af300f422a456d8a5e3a8a0bdc10b0922032c33282f302f6312c63786d30d6a1adc35c810f0d2a1ab466385bb1b5e0184297858f0ada114c1c78ec312f6360c4be8e8d1afd15b624c854882f705ec085866505f20bcc1a7814f1d5a11b43ec85790f8e15b23edc03d0082113a3ecc17b069e12cc75b47c7801e3b222bcc4e5001a13dc09885a7195915b60a780cd02620e2422a858f18950e9e209893682f70a5c085849103d605ec72983a71b5e0ece66386b918dd0e9e073839d8046050424884c518de1ad435c8c770d5a16ec1ce8463070a146402583b300de185c6e283a6873b128c2f38575149105ee0a0810b0922032c262866505e607ac4c187df0fb624f462586d318de04442c7810f022a1adc35c86950d5a331c2dd815b02f6118c52a836b1da505ee030852f0fb21f74073839d00960ecc502806f0932360c30b8453079e2824303838f080602bc1f040cb8216199417981eb091e15e40a2817b0ada129426b86b50d72307c3568cc70b76344c0ad852f00460a2c49e8175022206643e38e9d01ce011c03087d90fba0ec424c8d8300de282406586168f8f3a7c43c456d82f6042c17c82f3094a236a0bdc2f305f205ec0858579091e199426b8ed10d6a1ae44698c1f0d5a37742dd88cf0a5e0d242b68175114915b66ee88cf0ba617dc23d8c0109321cc439785e51cee20bc2b6808f188e1a1e1ca83cc82f7042c0a28579091e1314332844505e6135c35a86b9183e199c6638ddd0366344c0ad817b06621f1c58b84b10bf215e4332844502161314247814509ae1ae4663815b0d6a307c33381b31a2605ec19882f31bba1f1c58b828b0d0d1f1e23584990bee174c3e1ced113dd1a1e332844502161314247814509ae1ae4663815b0d6a307c33381b31a2605ec198810f0d5a16ec29785b70b2216542c78579096217dc23585ad0b5e114c1c48687036a145c64a468780c2008c6ee814503d6084c0f182ef0206086c309864503862b6a252c48f02fb38fc26b417b804635740cf84a502ea05f40bd804708c604841c28c3e8197032c303457986ea0dc4085848f098a19941798145134e3b4457786870932135c35a86b70d72199c34a86ad198e06cc5f685bb1a26056c2c785330a6215e40878453071e0f7c1c3859107ad1a1e7688145091e11143e387c309ae1ad435b86b90d5a331c3434b178d5a331c58b4ed1891e109475fcc0719b106ce0d781b305dd269e1ba837106d6042c247866505f20bcc4d3833d119e135c35c86ad0b6e336c2c788d309323afc10e83151daa3b7a75fc3711c39269e0a2848f15e23afc6ee819b119e05cc26b86b50cce31dc17689a7053638b446d4ebf891e18f460f86ad0d6a16ec2bc84d49cff39fc35b44a189420faa73bcebf11b5368625083ec9a6715c46004d13892e056258bc497162e2fb2668c1a9097a11f42004b1b8d5a336a58bc55702b124462c482398a1a169a102c44d1dba32b2085c66505f20bcc1458ed10216039c1028371047224ec0598d1313023a9c5078b2915260cfc58d80c084730dc446c8141092e344c4c0893b1b42043c6998a0f19a22c5c4fa832d16522c0c1838aeb04722442699c93b01ce2ca419f89f50642333c0c289d708da069c058844f01ba34cc5494da182b2189c6288c9f032a27d4058832113ad344e57d8b2904f60cf44eb8b1b864227d258bc2ab0b1a162c2fb420582163b44179828b15de081458b8d13030e260476b8a0f0ba639dc13d89d6962f0bcc33282f911b20a2c768810b040a3684577827b13ae087418a8ed518623b7a102ced116260bcc1458aef13ea0cf44c0814f05522bfc173830715be2b9c102825b162e15d458d4edf995a11340838edd807e04c26d0c497093236845014ed5896212cc18d410b9da20bcc3eb87d50cca21dc76989811daa0dc408589f5067a2c4a085c2f31da219943ea87d710ee3b4c4c08ed506e23b5c50785d302162c6276dc21d0491) (ReplayFast.packedGroup 6 0x13ac2a04b379d8a2cda7aac4e509da150a7a9c4dd1d1537a627284ed036e06d42a0821080d7230403588369aa731dc2f543c5878a0f0c10b80411bd10d062e583411aa53d4601e81de8bc3019c2f04da5885a36927a7c1c705c93d361a685fe9e97041c1574e898bd214dc74443ad875a0fd27a4c33d068628aa315c0670a6e18aa7a3c2810a6e160a4d6c5371359340e2448d029e8b141479d8c269e870a2c1bb4f418a22077a79fc5550ab9384e2838e130a853cf628285411e77139c2ae4f3989be13bc2d34f379db208e279ac4df09de1692799c877050226c278eced91e39119e23384c09e63143428784549e5f0a1c1bb45bd899616f2796cc6b13713cae20384d49e5305143694f278a22078206ac0d501fd3c9606d8c149e47036c07e4f218b1e0b7a111c22306353c7e28a81de9c6338c43784f1d8a1a169278dc21d04d5133626683a907e93c6610e8266906b106421088349e2f0d246004f15816a0f8a789c0d9034d37661e68dd907953c4606384009e1f319c7284dcd8a2a169a53aca751b9a1572786c28706f139262978e489e17108426a42dd836a0b72784c0550429073e0e782e49e0f0ecc6a24f05806a05a2622cc450b693c0e1ae8cbb0cf612ac6338d089a4733bc691835e9e0309fc13b878c9dff09fc13c878c9dfb09dc1b14efb9c0a177a77cc5990bc5178624b85e09def16642cb89fc9deb0e2c21f84809de702e405d801e9b0f126c0928d86821b0a94086447388ca11cc0b4410d829204326ffc46b1bfd3bc60a6805e9ddf034c6fac3ad1be934f62348d3c9ddb023475b8e7c9dd70f3c1e485090735315e3028c569dd312740b4816b01220bea773c423083e102444b4e178dfa19cc18649198ed21dac00f40738a6a2462038c12d1dc90006038800100e531662cc8c588b7b05fc70b456d8912165c22485bd071e15b2772c2f71be10ac617282dd0b120ac2771c14d00f605a2770c09105ee059a748c3511d490d6e13c835a933f16b415646158a6a106c1ea839f0c290ffe06d857107fd13262648c770d52128c2f444f389da06dc0dc84f30ae6099a359c6b3133d31a60bf8c68814b02947484c858282321273bc4971a810e46246839099b3123466c462b892e18aa6d7c2f31ced234e19288d281131264044468f892e36ba21dc43b0d1d161e21d85868383147c6134159806605620d6c1ad03813b760a58cce9853134c21286bb0d9a160a1fac43d1851029e26080a707e93b5e0c281a2957f0f5455f4ed3820203ec06d842e9d3b0e241c584eb09c6126474e4ec9868a0dda762c5990b2e1f4a75bc4eb09c6150a630c59f18c139ee73d86f49d2712147494ea785ea0dda74fc33106ed3a761e383c9011e150a5a0c29514f30c941c04a77871213d4271849b089e113409685a68e77024473e46af8a6a1cea0bdc17b14f21abc5a081f914ed39f61c4838b093a0f325b3cea318212d1e1c4838b011a12741e44a7982f629e45a381ef16cd39de0e38291042d0c2e191821d03a6091a184c30b09560c22647c48b191d15fe13d857e9a2b123c68a4e69917a278a708c0c91c2138fe35a8c1f1c21389e71f84d89ad3125c73485ba9ac700ec287839a80ef01dc71946858ad626520d7c1af0d0935762c2821a999305fc6ae45618066077225bc4e70ac112d625b84b51ce932d61628cac992b251419f895a990714a40f4470187aa17043804c4782f233fa2f6c05303d1178609f8d62862f0c5c2f6454b8a96153425685e0987f0bcc1bb4a098376079c50484f5003d301e2468a2e8a3b012428e81e4980b05d40c64b7d890a13525a4c62f09b12cf61a58eb6957f0e7c20683ec95630a3c1bb4a8f8b120ab253ac54f0ab929c61fc840101ee10da051c1050146007a381c48d09a91c06209856b07d7179c38087030d3a32941f5845b09a929be24d807f025605a24e4c5370a6a272248cc537123126b629a89ac82f705ec0fd81f503fe29ba0bdc17b03fa07c453a417b82f629c2524c5370f19282608382b0940b123c6b449a785e6389a4cfc869016624924bdc535102d234e179829106f11f6620f8817081e206a3adc30716f91d5e31086c08b73123c60385b88da30a3c1be41db8a2a076a359c0b7016a210a331c66505fd188e02a82fe8c1b37cc0cc460782f2352a290cc510da10fce60385ba840f021403c801e82f707dc59e4159840e0762085c2bf1906198a06fc44d0271032e5cf8abf05762d2204fc0b70325025e29085b080ab025c2ff809706d6032c17c82f300aa22cc0a7810b091e1cc43978665013e135c25884b30d6a1ae40d381a502ba1ab4063846d08fa11fc0a8841f19b617f446985691d8a235406f83f30112007a04bc2f305f2015406588b3012e236c75380cb05f20bcc02a88b30216199404fc48f09ae1adc35c86950d5a16dc66d858f11a61264226838f083e0f7c1f383d307aa2354657882f0166229204bc2f305f20154085848f019622cc2e080970d6a1ae463b86ad17fe179c2f485bb119e15a4198828b1b8a15d446a8b9901c630142b140978d62042a02ac6b30712027c08584910196199422282f302f6240c3ac875b0eae21043ee814118de24d435a86b70d7212641cb86670d5a331c58b8bed0b7636bc0ac84b300ca018c2c8860d05de0bc408183310242053c0d381a50c4601543038097003d)))) (q (q (ReplayFast.packedGroup 6 0xe0e1f383831c89376e6ed846107e13eee13d85829f73357c67bc52f1c452dce1a98caa96bb167469b8cf70b690ec61d884d495032a045ae81ef16e53e9629a8c289c1b38346024f8b85ee3e9276dc2891db5303e6078be69d0b3a142a14e81891e16747408f6c9bcf11ac6f34dbb8d9236ec00f4f81801a006c0984f6f99161ae21d1c3a319953cc677980fa9e3b28ac6358a0e9ce729b456d81ef15c90436091810c984f0a2410e8264937b0a24739494b99fa32b21ffc2fd16090ea61d483fe922f06ec0dc83148d27101c4a1456d8d26336a1d8c6b718a235ba180cf6d0db6319c77c4001997600041808a370b2e181478e43018602000448b8605091e32ec2b6817509ae33cc1d88f1d1976165c77b89bf142a35ac4e082f718ae11fc67d43b19f160ec4517456d891e253c4a5808d093a107c26a8d150d6e1ae40878c0d0d5a15b40b449178c0a32ec7c588ec80af09ac02b81e88c97361c00f43858b8e086e66086da800332ec3258605043600044ff859916723cdc59d400182ea0c0465d84cb091e135c35b8c67122e051452a848f09ae1ae423183850d5a1ad433380e716220bec0f5808b14da06cc76885b70b7600042ca85910a62185c1eb84db0b8a1a2a48bcef911a1086e30283011976086c477807113862ce429b8f3b184d1866287850d0899086e24784d70d721ab43028cbb1622086c17b812d1e62245c66d8d6b0c3226f248bc6051622086c24784d70d721ab465d8d6b19b6245c4de4f31891e135c35a8c1f1ad637744d94917811a3dba10dc3011976086c477464b860232ec32588a90c0a2ce448b89331e6e371e2cc8b3a922f01c46b589169b8b0a2407d4d7f8b1e2fba62ec1c70526093a4e2c4970d190c06180864b197604fc6ba8a3b138a317451b49c599760c0432586051672158c4e28175101a204424b813f0ba634844ff8b1106a632ac7b88f89058a3cc24e2cb3914aa05d409f8a170d7e33bc58f8a3b0dd608fc11d8c1f0b7a06640cd83d5018e0cc451a857104d526fe45e8a38929b23a47d18dc71c0923a67d187379a1e177a325ccbb12a10c060aa83008c8f3bcc1234619891e135c35a8c77138a107c6e28b31085a26fa1d8c3b11e762ce21d8c5351672192c59a430184361814588421b9f72123c65d894d09ae1ae4356821b06023954476430189ae04fc72b89fd0c0a33cc59c8f811429086e247894d09ae1adc34a86b518ee05d44748cbb099635fc10d87370e7223443028a55083e2ce45988563085a23ac1ea8dc507c61a2c47880a90b7e0d4c65582890615086e6bf894d11d2123c26b86b9198e04fc0ad81750d6a307c0cc80470da6045408883b101ce181417e8305091e135c35c86ad060207ac03786170c32184c32385b70b22165410d81c316060b0c56d4d7f891e135c35b8c67197635fc67788dc9aff04fc369810f11d2126424784d70d6e1a5465d860519e6107c598842d1afe3eec1c78f078b1e114a613cc27166935fe6bf8a12929b23a465d88a9129a38944a7494d891e32ec454813f18de1ae4663815b00c21ab435b86951e0e043c24c8bed1abe163c29784531b060e3c4a68d7f880e35fa4a5c94f0722252a7dcc2b305f93e3e06380fc91d30bf465d86051f1e23a424784d70d6a307c6ee8fb891d323a45088fbd99e631ba7ddcc4b11b9190e19e86429f73237409f8c6f1f5b1ad435b86b90d2a1ab47d64a1b884a104c50d4fa989ca06d427b8fa88d4333943508d029f6f1bd47dacca50d613ece2cb8d669f63020407d4faf8dea32942694fad9d86357a7d5c6cd0af909a60bf8145183e199c33881a105e20c3c06381e3043209a27d4c5a505c535361af8d4d03213e9e0598a8c821b061c0864fa5810a04a40b34fa3816e06427d0cbe3128d3e7e1a98f709f3b138c00f4f7186463dc27cdccc10d6d32ee19b814519753e067c08b1e9f330d4c7c44f978dfa3e566338f938b82177a7c8c0b103213e3e58f8f8d864636027c5c5971e3b2ce478e8b3a8cb309e41b141218cb204827c4c3231d813e1e1cb80351d961f6c0214f858912165c5f74f838166108c0c88efb8c6618dc34b86f71df51bee20286fa9f030c8c2b14f7f821e340a120c20904813df62df869e9cf3123c73c4d2f9eda09fc6974225844a0c727bdc45d0b6d3de637b8c8c9eef0d641948b1e8a27113c2898cac9eeb19ec1b14f739a1e064270ac0c907aa38540c84dc982ea04fc24b8d209a9712242ce8d4a9a2702cc6e4878e993b32746894f71843a3b526a5c1751a953d3e2478e5e9e2314dc29a89bc9bbf0bdc7a749b58a6e26d2129c5d306a6382c18d82531bbd1b96372868306b90f4e60f814502fe0cf42de81a107a63c427b7ce0118ad3c0e19b81451e053bae1d4842d1dd532ce65982469edb14dc2da4f6b88160f827b4c219061d3d9e6b983e49ecb14d46af4f6381ca0992617c38b185d3d8617e8b109ebf14d44fc4f5d88463c527adc38f07bd308608d8c608cd717042e38a188c9714142a045858d5a331c3358d5f17da344c61c82ed05e216140818c20809306bc024864a9843086c61081ae99770d7465d865b8cf612ac660464d8c9a196c10d4c15885a3052365c5b50d9615ea78fc4e509ee169a01cc0391e3d19d633a8c8c9eb3138c27a85a68a5b14b40f44f3b89ba3cea2d8c4eb09ea16c477a4f5789c6) (q (ReplayFast.packedGroup 6 0x130c26085bf0bb20e741cd834d03de0dc46c241ef83de1a4c1d386d5138e242a0f7c48f1c1a3a342cc86a316ae29f45b681ef12d116e61908eda87370e741cd44ed893a13b21d5c4cf0bfe298a00dc08d093a05a406a8e8b00360eac1e684ed879214bc1d6401b99f60bd40ef808d093a05a406a81390026006c1908365029e13b22cfc59f0c0d13b6046829501aa33ec0f4849d02d23a2c08782f50a8605ec1e584031bee123c1d88e2e81eb29d42ff401b99f60bd4046849d02d2035409c810500363bac054808d093a05a406a8e8b021e33ec17a85430796100c07a81a3073737dc60285b88037077c14a824f1e7e3182006c0d5011a0a5424e84e509da003400d879107361b0c17a8775027205a23bac08d0a863a8a361c08d0a862d9a06ac08d052a03543c886c30ee91e460da81b705f2083a3bac1b5036e13b427287a10a8605ea361cb5501aa06d40db84ed09ca023414a849d0d860bd417c85431b0605ec3cc87910ea7102467646c3836a06dc27684e5093a30440b3820f08fa043c2a183cf02f6100c3ba83b10ea50356046829501aa2d1c73e8eed0a5e01c417c862316e20eb41f0c7f30fae31ac3c543ad88060fca06ac08d1b0e3704779814d19f60be424f812d021e02a44b3897d0d86035449d8c6b075a251a06ac08d052a37040548d871de6127c087812d029a33ec06a897d05f2259c361817507c2115c0c9862d0c62199c3568bf3140e0f541d685bd13e92fce4b38bf30b3202346c38dc101523bcc24f810f025a053467d82f912ce25f436183ad1eda26e21d6c321011a361c6e08ef3029a02ec14a8c4f043a0d1425a826b06fa0eb42fa85fe87c302346e080a91b0e3bcc24f810f025a053467d8967017602e461782f912fa1b0c0ba808d052a035424f810f0152063431686310c66307c33386ad0d2e05146ee8d8d03320cc40638ef103c60bbc14d83e1144a0c8476043e18152023424e83e1071e3b3c1e646c3891e37dc0ba86c29beb14bc1f9497d811a0a546c38dc10176100c62780fe92cf023414a8d871b823bcc24f812d01760534054896687e7123c1f940d5885a03524b3ccfb05f202347568da5189e03fc20185b90eaf2604180896a8b731d5c1ea897d12ce166429b85b8980b301462886b709b137060468d87052a03ec6e082f505f237d46274e2f92c231944b14e138aa6077c28583cc860316641804df7891e39e426a85990d72244c3568d269beb023424e839714de04ac2298e131d4518360ba848f0c193706046829501f6361c0b3812b189d33b62cc8e788763123c1d84b91891e367a5b8c3211d9129fe2478145094a367c49049af811a33b23e4c3d5080e1d5e73f84d881e71d5c079475986aa06146e08c0108fe38ba051ca7f06de2f0202cc34f01461d6402c87c9135e01546b58790935f123c6ff810f126f356426b47c980b211ac0a5834f034a12cc0a787c9006237fc0078a7702711f262e3814b069e0694259869f0b2e1f2453b87d28f931d6402c8055069e052c0d281731876053c24784d70d6e1ae462886ad031e16ec08789ad1c02127c043801e8eb30164235814b069e06943ac875d127600c402a8913091e349c3718ca509aa10ac209884101b224da387c4131cf10fde24785351bee134a02cc34f00b2028a1d1c6f5194a2df21d0c3a10745016602c834f1ace165c6b58b71135d01660a5834f034a12fc2fe84b9096630ec0a784d109362e2c24083f700b230bc3ea87590f923ab424784130a421c3a5b8c055029630ec0a781a517222dc47628d6697233ecc3e74b71897e00c423585fd04c62dc400f8139009e059a5b8c08502ce00f412b820e8147052c0d284b3029e1f5c3ea8dfb17163a3c5058c8d0de21ab4733403182de05ac027803101452d6e0da8f9d03bd29fe5c88b7103ea07cc0f68bcd14fe2d6c019850b03bd33160a58ea09717126c0958f0496ab052c75641a182fe051419e81a08a4302cc2908e5885b70b6c7a840e9808e0084074806e956b2ad45aa4b4d814e38da228c49b08a12b6624c8f868677170419d8cc506bd0fbe0ae8c7707dd2b5e5a28b4d03ea2cfa55dcabb05722d3a55acb8b04662a92223cad9156a111c56b4dbd850e0c841bb462382963042277c62305f90fbe6de83ee8627052c0d442af801600241898237045213bc1574c7596222bb41b98b0498870ce46218c749bb71a0c6734c89850634ac731469d9bba3224358445b82ba307c6ed43f18c7e37cc34e845b07e1198e33182fc80fb01f46fa4eef811e3bba771c4850891127e24e8ee287af127c1eb4deb890e37aa504c107141134860a08d209bab37542fd4bfd828a2ff244ac4d917ce2252713c42b1c4d067620a84d9033a1ad27a0c3531c15363e2e08c6c98c309347a08246938f12146304137803a003c09b406990c601a44e34461843a0a241264441888611041564077851a01da0e7c2f3039d067e6528c6e82fb12440be419d82ba307c064819f033a11846c74e3d812238f21d4c42d0751304e17b8c129c7b1274751816c9833306410b48958826225221fc43f1c7931ee63d8efc9aa7165c5144a2d9aa61ad2443c885082a28b2212c42508562212213c427081a221a16ec1bb05b93efe0f38ef0982702446094de1882a03240ae8c1f0956129c6f04e49851619947114ddb8192376a1f3c6651c91) (ReplayFast.packedGroup 6 0x1ec043801f0d92088a0acc23d02b10efe0a58ed687570c7c1a289a684c7021409481cd1831029e44c80a71112098c24783ab09ae1ae435685b70a6e1664431828b10ea19941d8c31f1d910eae24786bc862709441bb4263913221fc130cfb719dd093e2e5833f053a385c5ff41718b8e05c2080c10106e20da41b98b828397123c64340a784c2093c44c80a7106e124426b86b50d721b0460f8cc70d06072c32c886a8397226441b849106a6174c42581cb190a21d20e5c21d06460c6c5f5818510ad029e1a985d311320d6439187210626215c053814b0d721b046ad86ad0d0618142478d6b0bf22dcc131865919d63b44431825710d621d444882f70395093e127887e874f3234087829b0b1e0b8a189cc49109509866c7889a84b30964189425d99de376c37b425980620692127c89903df07bc673423b89221b3c67341ef9f6a1a02053c4d9112a100c05341e58b8e19d20e1c48f1aa1062e71b85fc80d712641cc406980d601a40368067112101ae03588f280bb2c4c1838ae680b701740f4805b0901057e1a28f88820f0dc457d410595aa2bbc0f68ade8053140415d80290385000e328865503ca000c0d8410196520d9c57d40d5897e06aa053c3570ae2038c1fe404386963a6200dc14d01a2068a006cac5056a2e82004c29500120c84757800d00120c84053836b1d8100360048321014e0be477682f5001a0354046849d0036010c0b48149055a138427487750aa626f2021c0d5001a029c17a82f91dda006c0048321020e04e401e89bc803702ec61581048013029c17a804300360354006800905f23bb4082810f1ce2282a021c00d014e0be47768009020a043c06a801b0176057c00480a705ea035400682f91dda0414087808d003612740808042820b023424e849f02d2052477940438176041402180cd06ca062a082c0bb073a04120c5cc931c32289a0afc2f91dda0dac06681059c3204144cb4043808638645138e6d148d04166358a2682030aa4651810902d1010e70c89968013023414a8101085a03ec06380a705f23bb417a801b001a035424e85a9020a355c24f8d3d02d211cc70084c308f205240af80430aa6384c0ea839b1d4600243ba818b1e8a139c274851f07ba13042ec834d0bf60dc47478b8d150e07cc5b64043808605ec0f482591e76092a021c3c31e8a010c725824a82bf09744b54105814e057c7568105014e0be417a801b0eae035404682950202029c17a801b1d1e03ec17c85a9018e127412e80d303de093c11d83bf0a6e2a0c5ca81f316e9093e0bd8f45049d08ee01e8e1283df07a47a9839a820b006c05382f505f20a5404680fb018e0404087875704ba0354747837106ca057c2d4842d093a034c0678105047607bc01e8e13077e14dc36a423b80ba07a42958529047507be063825d03de05ea082c105031509764d88641137107be74784c30b5214bc1df8f450496088412f83dd047611c423b84c10b7e07ba11dc5fb1e92296c52e8480814f006c00680d5011a0a5460881670c46379c0a4814d021e029c7768ef301f6313c094803d007e3a8c11d825d1e8a092a11dc0f50a5e0a541bf8f450bfe092c12f85fd0b7e1d5c0f7ce8f0172289c6348a0a81eb0d146de40b9891235b2053c08d052a0354608814d0292379c311801b001a029c07d8101019e0f145b88ea30a7e03d40e381c907c2007a053c08d02ce0a5406a810f182205340a4801b001a02ec05c8ef3027239f419281c7104214bc1bb820f09120d145048f211ad9006e06a808d052a006c3328c1102ce052405380bb02720c945a08f4d06ed029e00d808d052a03543328167182205246f380fb02020f14751853f014e03d6107826104b20dfc07a824a814f071c0e481388037023406a800d1dda006c0a681491de6052c09e848f052a040420184d5014e0404201848f09aa1ae43568d27091e135435b8c6712d2165c2f140a7891e0a5407d80c717221ae43568d271cce247200dc08d052a12740b4801b017600f40808403014e16e4046849d02d2043c67d82f51d5a123c6fb83b109aa1ae43568d271c5d029e046801b052a02ec08084031bea023424e8169003600fc1e6847508de33ec003839b007a0a540bd80d5021e02ec07d8101080607bc005800907560c841b2823b0986031c756826703160e9c05343ab811a12740b4801b007e0f3423a846f19f6001c1cd803d052a05ec06a810f017603ec0638101080610b40f7800b0012091c2aa83dd1d5a26f40c584c309820e9e2df83a70d250e6e02e81e90a4a0f320f7c2f503de3d140bd41ef9226386448e401b8c0e07bc00d84df09ba023424e80d51dd605a40878cfb05ea04e400980170886041475681e907ba0a541cd841f07560d0c0a2848f0bca13541f986b50a6e31dc264891b14fe0fa42f5439b89860e6c26784c10b7e174c7498939121631ac4a246d596ee2e5c0f98a84874f05d41d346079d5a181a361c37116711a4e67c89688c0f006c26e8cfb05ea023424e816901aa04e400981e903de0a54087848f1c1e0eae1d5817b0aa60f2c20184ed8a6e0fca1d5c9691c3225821d3ce3f09b107be67d82f5011a12740b4801b09c2137c26e829501aa3bac0878eed001a142c28285070a1204e40098017088604140f483ab09da0efc2dc81ee873724844ad8e81127907be08080a907ba))) (q (ReplayFast.packedGroup 6 0x1cd424784d70d72331c6e9876282af1d8c24783890d62055c35c810f02321ab466387ef187212647838f7a8c5f1f9439a87390e6a18bc20687030d6e0edc39dcc670d2a1bba39cc40d1ede1c0a317c40d0c5e1c0a395c68f1abe29741db8a4c8ab7156c0a9457382963aaa2adc6b10d721ab424785b703961ecc2c7855b0b321ef22adc6b10d721ab41c48a2d1cce1fba0e5c4d119c6156c39588130ae61ce40c2848f071231bc0e586b906621ab466381a508da1ba2395cce30ab6061467086b10d821a0c395835d066239ac358874b0d72331c356848f07121ba2395c4d10ae7052c24d85b08ab7156c2368cb88ab7156c67184d1076a16c40a5856b10461dcc669874a8ab7338c27884eb0ae613d427185a50c022f745a7855b1b651ba65f686e919410fd6658847f17ed054e0a984f109c6157459c41538e9e0ed43c58413091e1ecc3bd84d50d6e1ae460686ad198e17fc30284cf06921cec3958d010f0e2e0c2fa872b003a0e2c00a815307ea3d943c04b8387120e2c705846b1abe1a3c7b2852f00c20f343c0473b876a1e2c20983f30a6a1cec3c0477785f237ba39dc52f0a6e1cec3bb431786860c5c6aa46298c5232821f5c3d507d52ad608c87628a73157c55a43bd8a720ef243fc2f5063e2ac222dce2106290fc60ba841501920fc422d887e96fb043c52d4a518696234a3d9c3b50f6629425bbccf10c752dd62cb882094a30ed43b7817909e2138c2ae8a5109592db617a85b88fbf1f7c5b5c34f1b111e5e29a85370f2d2d9e06483b70e392d962cb8740969f165c4114b4984fa147a40ac14b10292aee0a58cfa938b14bc39d47218e420d8a40ec3331a99206e33d8ce6903318dc7bc46fb89ae379437d481586ae3aaa401cc4519191f9e0a089c4895b171c26383d509591f7e0a585b08f972d84556823116fd1ece209879b891e1e0e67984d48c5f396c35c42b5816218ba065c2b501960adc55d4779869a3c323b3c28706fd1cf63ef88bd0ef11c7e6f98e1a89170d2c6c4443f891630821dac71f0e7a0ed4401881b092210fc3cd881c887f1c7c39e881b0922135c35b8c6718a21e0c3b38ec70f9620543f385d3087e19043d948158e3e2d3c39e471f8e3e206a3c1c3b510061d9c62487828f673e7c3d9479b8672321a38fc6b10d721ab4247838919d61f2c2db8e67169110fe2688185087d0ed65b586b9198e1ab440d848f076a0e245b2881916ce163c2cc87cb063e28b439e8b6d093220543ee8d3f1abe1c7c3cd852f00aa0a5c7114b6d871228b439e8453021e15625b5c6b110352d9e40d848f0b6d2d9640d8b57891e31325a3c48f1b250ed63f383b50f061a7440d43b5968e1f2c3f38b570e7a0bd40a58ae7103212242cb8223191a043c37a86f102d6329434d86ad103612745be8ee30b660ed440a4b578fce2d3e3b385c702822d3c369881a969f334c40c84970712043c40d869f18de163c35a86b70d72114c34a86ad093216ec7618814969320642c78a2d893628b25a3c7e71d2a206a15ac0cb15860ad45a74b1782e6372a54dc3210ac50b5e01e82d703b12a6663781171c0d0e8e1d18e38872710ac1c94487890e36aa54aca9b152a08b454c4af185ea2b9a574cce50b2e36da573c12d1a0d156e63c86b08a53121463144e78696016e26880d709922cf4756828f0ab612e40c1846d08fe016c2738529045209aa2adc0d709922cf4147826504da060c2ad4adf8a6e2a1a56ac28f037206dc06b834b04c92a1e20983f2950b0a5c61f4a83834612f46574a7f8cca1e3253ec6631621298e58b86b894bb05046af8cbd0d1d15561c785549137226c7314a5b8166398c6048194945b04b42294a099ad61e32503c28b1d91271e61e832a895b12b4677499d8296035c0d146f98df233ba4bec0e31d21259e02a878c923712cc59e48f382ea323a44dcc090f1d21ae435863a85b30b640ed48998cce2fd244acc9b1339224600a801d02a63bd2444cb6b03f62d9243fc1990d6a117426a4875821e26ba435cc510f1d218e24881411a81215e24d84d1029633145c585b11bf5212e1998ba2906f038c6ad452d82ca14b23ccc49b089900ae0158c2c8f23040c6ae45659e7215923bac22b01811d5e574822f15ed1c8e6638559892e328221dcdfb0ab10a7e2c9829f08751b1636284528e43305c2db46499a16343c64f450382822c5a1c9c17901622d220d6c503072619240d64579808215e236acaf106e62c4a364c297011603ea349c3d51e2919d65168c6e806b035c0668ecb006a03ea32acd730bbd194614a83768c833e8c311c4ab0bbd13060c284c08c0f15c42f5cebd1ba917861798f428bb3181458f45b9864a3cba008c011017d063608c818c8b0310446d6455581663daa1d5c5ff075514ae147837e8a4b02140b6451f9a561ac2079c0f309b114560ba80b308163852274c08b02d9137e2c785e28993035c74844818a163a1216dc51505b50f0624083c102dd12de0c285d306aa0c6a24fc5050ab910061ab80e30bfa12ec25f840108fa06aa23cc44117be16342604477812230420abc15709ad085610b8215039a079c6dd44758a6e1602050c0a1017d11ce0dd81b9063911be2e38d0918ca1bac22e8d9c8887137425b43fd9e6a03121f4c5f504d90f762cb80a6878b165c2cc897e878714dc2f042238b2e32346b88d0280f7) (q (ReplayFast.packedGroup 6 0x2a541da8b45045e2d0a1dac23304622dea1c4c1851c590e1e2e98b72862f108429041ad80f23efa016c02d03590b2615c8790805713fc01542af85920aba189c38707ad09a619e826885b3108c7dd42d59c9e3772166c2cd0952129c39b878e859b02cc1f18d130d2e12ac37985de845305d47c8420d85060d843408ca51cc507b60a58a6f0199077616c86c4839707740e58ad683bb222459f41cb83da07c45c3418b906a20e420e88f482a7102c34941378b2e265a099c4e11af104c62b8840081cb0d5c2b880e30bd610042f7818a817f15c40a5835701c610040d5847b1b29006624286a2802b02fc0a28153003202fc1da801501c90466138851e81f30bdc27440e582ea1ac435a8c1f1c52000465d871a803302fc0a980151892204200ac0bf02a60ed400a801901f205d408c8f59032e1cf435886b718a20e246078d190b8234e4072882282333d6426388270fae17042cc8c4114a6380c37540f9826e005417a831f00320d1407bc5ff06f503262b48f1a8033005409b8349019221fc00a815300321ac435c86ad0d6e314424780bf02ea0e247ac85b71d8a126c67e845281cb126c37340c982a6006435886b90d5a1ad460f848f002a02fc0ba83b5019233ac708871081931ac435c86ad0d6a307c0ba8e11091e0e246b5870b012a0fdc2d989c50e3902562c78597145a029a00cc1370692005400c80950a560bd47ac8dc70fad025605f81370032051478b8569002a054c0ba83b50e4e38a431f86cd082e15fc23a87b90f4a0c8417c87788033005405f8153026e0ed400c85150e4d006604a8f590fae166400c8b0e812b0d2443f401989d6138c17c83711dda150c4bd8bc4802b02fc0a98137076a13d427180150b4a3a1c072831f012a2d9409f8b7508261ac430680f70d7203243328cc71ba6029c14b80191c4503de35886b9198e374c6b5879c812b03dc04a87491ad61cb207bc4f101ca0c7c007801d026613d427185a50cca0b940e3855f178d0256479809481cb3a1c76280e50232208454c87d281cb1d243a08c0f0e61025662588208033005475b866509ea138c2d2813709e20064764855d063e2cda00cc28b1d6d005609b8389071603dc00a849902620acc18f80191d6e0154764820d08660f2200cc49907120e2c21983c6802b02fc0cb8015003203941da8389001e02547ab84350fb2299c5968aaf16ce2caa07bc13703960d240ee831f0da204dc0ee831f03960d2407b8a851d6d03de09b81cb0692133c05f819707120e2c27580150452126474e80f7079a03e404781e907d22242114c3b5017e04dc0ee8229098e2a1c3a48817092e04fc1cf8a4f0d1908a618f82b312f61e5c357848f09ae015414b8c4b0b1e388a0eec13703960d24271813108d6126453a842f0fb22cba0e5c4f109c617fc0e58131093210bc3ec855d17a5072e09b831f0bfe04dc0abc3450da1054e3b783b5080e054c3948e790712163c2cc85970eba28b43b54153876a02fc0a98765091e3cac35c8cc70d5a1adc63385e30712165c3b584990dd1054e09f848f1f5a3caa09bc7b3026e02fc1da87f90b8215ac18b8762826f1ecc1da80bf026e054c39a87630fe6104c24784d50d72331c35686b7181a1ad42638d010fde0e24374872b09321f920a9c7630fe6104c24784d50d721ab435b8c5102ea054c38a834d02ae33ac3de4157851e13c400c84e316da1ec4114855f0eae06420a9c413091e135435b8c670d6a37842ef41378f6602fc3f18c490ec502fe3d980bf026e1fca05fc1370ede055c3a480bf19a6208205fc13702a6072c09b81570ede054c0c28389001e00641a38ccf0992069c236872702620c7c1668453089a341405f82c51f4d072e4088d8f19c6209a0abc153196e04dc3d987f2826f054c0ab87b3026e3b7426881cb0fca12743ef84b3076a29dc3f785970e1d072e09b848f076a331406384d70d6a057455f41378f660ed40e581370e6a1f9420681dd02821f7438a8b3d1d5a12cc2368a631b1507763d981370c5e1cd20bdc1410d5104de1a38389199e3a94236813702620c7c1668453089a341476a82c5062504de1a38ea50992072c00a800f012a0ed427584e3026e0a2c12a82870a8a0b543cb8435082607745404137801e005404a84eb09c604dc18f83770cca07a42a282d502f60b0c7c481dc85ab1e74712872c826f13d427185a5091e003c00e82ad0cc63b1409b80f503c2032c3e9873102321d720e5c1cb030a2cf416a40f787120e2c1e380f707990b5638182d51d8a126409842d585aa1c0c2c7848f076a0e2433b849908a6043c20384d50d72331c2ad4677876a104c381800f003a006400a86770b2e246233bc1cb05aa31bc35c8cc70cee374c053467798de1ae466386ad063e003c00c8dd30cee357c347879d0a5e01843328daf0f6a02f40588a9e85ab1c0c3848b650b1e0e2424c845316fa1ca2166c31f0712007439c844f059a0b5418983148e733b54682825118620dda098c389001e00740988f5908a51c0e62581cb030a1c0c59e87088e070ed420a8e788233046468e41cb8f661cd40e5862f8fde2ad43d987ef17ce1ae466387350ab7123c65041cb8e6a123c1c4849918de1ae43568cc70dd1055e0a9848f0f660ed41c4838b0396156c39a862f02ae018426b86b90e061fbc24c83cd0a5e322a381c1cb0f66) (ReplayFast.packedGroup 6 0x77212bc26904ae26c2134c50912c21a744d542579e5a25aa103c2f9040e059a128c5d3063908de21180b3014a1e3a0a8cd5917cd046e29f8bf081bb11c45a640cb85ee1492024c355071100860fb80210091029625484ab0caa0f8a034c1791f0501761a78f12806f133c1e983af099e09a41e98037097e0394206403787a609a42678037075e1032020c4830a263a1a01bc0370b7e046c26785df0dea18d465285cf04720f4c205834d04d205e42e885d3055613c409a8663019614442af8243158e3a1c66b84d711f500de01b84bf08160d340208dcf0bf5010601b80dd097e102c59e801507a60c1c1a68269099e046c2e785d30b7e12c40d2814f034e11b40a88dfb00ba02941b882511b9a08dc02081c90af200cc133839b0866223c7418a670d4601a2128c2ab04a204d42d480ca84a312fc0d2814f096214f2052c3770cc60bfc3ed8ecb0e09017625f840b069a069c2f785d30b9e0aac267832d014a017206ec5d308160a1c19684bf069a133c2e782ab034e094402e4037881615142f8803704be133c1a685cf0ba60aac29040378ba6151412f825701ba173c1838015192217c41968557060e102c1a682690b9e12fc25881a509e23aa46cd8dcd0a1a144c01b824a8aaf102c1a682690cc60dfa2a2c4bf08160d340d3453d88da05e42898205021e163c2a243d384d2133c2ab83d30236133c13485570a79156e2e785d119223aca29ec49706f614f22abc55b0aae046c26785cf096233bc37a86f10c6a1ab464f810f0a2612647b28a028ab7155c13488d88aaf0984267430784d2133c08d85cf09623e04183872f188e1f3c28984990faa3b443e24307899e3a541348745099e102c1348f8102360d340dc84e50376173c08b85a70b320c1a15fc599057d14f646c8c47141514ae0bc8f731919148e29b880280bb017457f452197821d6c5d34505993e1c8c318440d98d63a5445d430795922af41838ac087a723647d988d684d3046c267840b04d20f4c25884bf16d6173c29043d3899e3a54134c4cf04c209a21bdc41f0f0509a6205837b0be2155c26784bf16d6173c2e885bf0faa26043eb8269081a1b545258b270aea15dc7998b23164214f42ef8b250a0a150421a86eb0a460f4a206c4bf16d60cf44c0426988160dec25f8b6b130217c426785bf19de1bac147826886f7155c267840b097e2dac1bd840d13010dee2ab84cf06f6103619e8b2886f7102c25f8b6b0236133c0bc85d30b7e0dec295840d0d3e126c1e2437b891e0dec02a8961070b0e146934557869a102a295c42b0d3a2142290c5211d62119c63589968a43043c324440d8b7e260426c869f0d6e10341e2440b8c0a174c194811b099e102c2df85570a5615fc24184990ab6167446889ff0a4227e426286b50d7229643568cc714b9167608b8d1911dd156e205811b099e14ac0bc855a8aff14ac2df840b0236133c2ab81790b9e12c4289810f0ab7063c62886b70a42046c2678179031e18c4663840b0b32359c2ac88ee8aaf3bdc2ab8d6713fd155e7378d19146d14ae25885d30b9e102c08d84cf065214aa2a2c819031d14ae155852b1dee16a45d28d67053a27fa295c2ab02f2119c087818f18a21adc64985218d6227fa28ac78f01663bea27fcfaf130d133e20585d30b7e133c4f68d19142d133e08d85d30b7e13fc4fa848f0a2a135c35b84cf1e1e27ca267c48f0ba612fc5b5897709ae1adc0ba84ce8a2b174c27f89f5023612fc4678c6f0d6e1ae46068d0113e614544bb834f1cd612c428145158ba613fc08d89f5119e05d463786b7181a34044f9840d09321f0a27fc11b0b9e174c25f85bf096213fc28a8b6b131616640ba85dd0dea18d434d8d37144e33f4233451589fe174c2df85990bba1bc43568bed11c9046e2e9811b1262251c284c48f156d046e284893b0d3a046a284cc6b023712fc284811b16d6240c74a890c8237046c4528e951159142608d840b0ba612fc49f8933115214242f98c6b1b12241a284c40b126616642e9811b11520ca42e784b10a123d2c2338bca8a13102c49985d3127e0ca4649411b8a12046c49d45098236174c4a383af892e3192001c3af0005046e20585d3023624fc74a8932823713fc2e989310a0e046c481450782fe190a08dc14102aa046c2e784bf09620d3c27881a50b1e11b4289810f186d13fe2cc8f7c89e312fc25881a5029e11b4102411b82aa173c2e981350b520aac33184f10b32046c5cf829d128913c62df8e3b1271046e08d859d158513ae284850708990dee1bd837f052a0cb2205c4bf09e213fc20585f31b11102e20584ff09e2174c1ac83290a2a0d5c5e08573191213aa28ac9f506ae0ccc5e044f18ba6102c27485150a5617cc2e9840b06b20ca429084f1126114ae20585d309d2257c4c045218b7e2fac660863a8a2b174c1ac8329162513fe2e9846489e30ccc5f18bc106ae240a275c33310dd13a6199833712ed133e24d840c882f33d40b4440b882e174c1ac832908162c4a23ac5991c623422233c49b0a25105e19885d306b20ca42e782ab1096105c2e98331097e06940a5846586b20ca41ff4417866e174c2df8d19131510362df84b118a2319c0c785570bb9102e2f98b1e8803022c146821687d30d446fe43d7925e0d0c48042118422072c3c641ad835a007a1e4c46508cd0f1e7cd84d4876b))))) (q (q (q (ReplayFast.packedGroup 6 0x25620c1c1ff0b7502be0c180af014e398c35b815798a208da057c183015e020476e821902ae0f145024157810202bc0c1821903be0ec42ff815683bf08641a485d30762086416686651c3a087474d8315030e0ab42708ed908c23b6c05d81de876305d4190854d1cc23e8a10cc2f504310b361a28ab084330a3c1d84183815e02042f781830cca282c18089ca8307020405785ef0b523a3c5dc8a9b175d01fe094807e815f060c05780810296289c10c8a290e02288c1a585c88433289c20f814b16d605cc7568440830708640538081015e1be40bc889b084602cc0bc8a47103e20845b58cef0302060c77d86f303261b3408782071e8e272a10cc0af16aa0202057c2cd0432262405788bc859b1be410cc219014e02bc034889b144d0866040828f059a0f6406d80af0432289c5148a1d069a134c35b819913be2db428489f287b302346d242198b8e0f641a6857104d6086467786eb0ce20c3c13085a687b3291c5208faf19dd0b361668a4504c2288a166c0af059a02341ec8a270f92002405b89de87b3102414783d519de12b437586f508be057434c8ca6859b102414780af085e0b345138a1d091a1bec5798b2f1e7a15d459642cd88120f5467784ad0dd6117c52b8a5f02ba159c7c783ec8023029c49580b501d5001e0038010854b0304548417d814e108c0ba8514815f05d40bc8988810302bc45589590102124426b86b90d5a33ac6af8bed1a4e24e4297858f123a0c7c72440af810202bc0c28b3d014e032621182cc815f020406480af0e7e1d0445c81451aea23f41a48e8709ae367c28486b7018e235c0cc831f1192057c10e8287054a09ac6b585690ae223041f8866507a6029a057c0c9092231bc35b86b918a2331c057817d0a4a351c0ba8cd7141905f60648081063e12440be8081063e0d1406480af0a7d09ce08786d28333319c6288640815f032463786b9198e1ab435b86950d6a199c04083051d8e06642ab81410fa21f347948b91022a001405783d9083e0f8a0ccc08101920c7c0cc8d6b07ce25a20ccc141069231bc35b8c510d6a199c24881751b3e3e8c063819902be0874143829b1c3e09920ccc5631ad629fc58640c98102265c47d8175117a291c7438349027e174433289cb0a6e349c1e186d90db61b840538c1f18a21b34147827303323e8c2bd80c7019227a22e8c8fb02ea3a1c6908a0b063e148607a8bac87a7071c03b864684e7106c2048a3f0752291211ac273046907360bc8fa28103020474381cd06f625120e6c0811d0e07341e9837b11c631bc0a0841f1ad61adc5f083f3136e3144030852f1f4636bc4ef43d386f614820e6c4ab083e0f1a040ca270be625640bc88fb1042207c74385ff19de1bd437886350d5a1e3c053857f132e0e746758d5f1a4e174429789cb052e073404083d28be72564743817919de1bd437886350d5a1e3c0538d270ba2272c3328bbb1682158a2f8c4bb097a3a6a2f7c31f05ea2c122e8ce871d1e2fba2e7c4c9014d172607181a88b7b0cf42d9cb1f160a0dac58945af8b8e177c6878f908b4f0cf44cb459d891e38d4785458d8ed21dac0a5834f1b1206a474a893905ea00c424e8ed112a515fe5bb8ddc8af3043c103457782f23e422b6c50913f9157e2b48f188aaf14244bf454d8a122752293c3310a4e063a2a2cec713f90f9e332828b18de1ae4356849107cd150e3118f908a7f17fc6b589a7139914f6191851d843a12da1b0c33909220d820f9c5c903e6193428e452782e606921f3cc4b1abe163c67b417d98de1ae4356817d189635ac6af858f07ce25a2292cc8512fd14864a288e31d8e27ca1f8c8ab11720fc447b43618d9e0d8228cc2751851144e1798b048a23216c678867a89e32fdc23f8dc281bb174c0c284d106aa370c06e8c0089830ccc72e8ce708ba226433c449586b2338a220c515014d0ef60bc85c711d101b6207856d00d903fe2cc8b1d17d901b624a806d077903f626882ad055211042c684c0805f03fc01780fc89db2e6c5b181f915150ede1db8ba0899f320c132447185f237c21dbcb51056e2ef2010c3b7004110b67a4898b067e266a0c6c175027e22540c640c384f631d205ecdfb07a1016e02d80d71f61005e21680c2801b00345a8400b802e002c05e440d977a2b1415d8b50881700cc0ec43d380aa085a119cb6104662ab21cdc33f15d10e2659c837315ed0c1e1a485430a4e16bc70542d58a16150a155c56f0b5e3d020f8c42b09d905ae56e8b0b03e22b4a049c16b02920ac2009c0130016024a134c12d02cd095e18a8eb90635079627081de835f342c2158e7a813b16642158e7880ff01fc0b3404d808e25ac1308962808f065c02689b9122a095c0ba86b10d6a307c6c683310d72331c35686b718a2199c62489b3028a2e443c987951ade06440128099000a22fc05b8b6d0f1900166258d5f02221a3c02380050c22183c32782c9035e0bba026c1970d3a247c12b8c4913861e7c3d1833d009a272c0f286c7118604b416a858f1bba027431d829b0ce605c20f2c7a30f3e01344e58c4913860cf42e3810f05aa163c66e8c1f0ce233240b888c30536027617a849b04d1013619e817f0b8e051426584390912165c1118c8d0dda079408e81130dd61bd41508c1f0ce216f4354869b03420c3c2a6809d009a146422484fd199509a617082e3064a) (ReplayFast.packedGroup 6 0x12ac58b878e8ba320541af885b0cf633c44fa853f8b3214fa057c1cd196e28ac413882513d6052c288889d1902267406b8289030233d407d80a9015d0ed611580c107691726537864a86bf0d7c43b45ab83de220a255c8811a6a28921afc46f110107360e6835906be12ac00085c90bde22c2255c35906be073400088ba86bf16ac1af8d3118da19ec2558c511f4516ae1af85c919c2232a1afc35f0b5617442f783570b920d6447283330c0a0cac5e045ab86be17bc1ac8ce311fd0d7e2e488cb119a0d640f78ce3118d07361af85ab0d621b0434186590b561ac435a8c1f039a17245f588b08b5707342d545ef8d621b043418658839b073435886c10d06172432c8c891059073647f849511ca20e42e488cb10b619ec62881cc86bf33842e488cb107202c413b835e8b57172446588390b5622ea2e4c5c90bde1ac435c86ad0d6e319c34a8c51091e07bc2db8ed10b2e237c015849909b517be12e88e48bbb0c8c58f45c9997617222e8c8e703de23fa2e4c3590b920c8c2ec45c98b92173e1ac8f608b930d64300835919c622ec28488b28b5709dc64b45a793de11dc4d5458d8dca349a185c2890615077e0ef822887d72f445fc8bd480fb01f421d42d7880e0faa083c36f020d077616b81dc849b174c126407f85ea01fa1ecc011129d08561ec82148b0b05042c24589892e1ba203dc91700f5028e0f580a2878312741e04565922e36ea0bdc49702f51436286856488df0ccc237458788a20b4c57343ff86b20ffa2bdc0c11519119e2c4846688eb166423a8117095616ac64e86db1ef515061ab855a806b035c0dc80348633174c1a9825118660c62275c4eb0a81068e1ac88150c02068c7bb44178296320436b849b025a114420b82c71a2115d61e98efc880b0f5420244178296320420b41578b8e327c0b8832b021e0a6c0e381568347052c06b81a315ce2c7c25982d308a115b60a58be88ab7156c655455785263cc22a8c0d706ae0a340d384b30069015e10e8056880b10146d644a9816e23a42ef84a91ecd0c6e18a8ebb063515366ba8a0e8a8b098c7a0453f98a2319c629878e82b739340ad44e1830a0d4427045259cc6296c44d85150d6e043c255838f18ce3c1c2ee45158166268c73144e188e637f21b0c125025637ea178c39708a507ce4728c7f11b1056e63786b9198e1ad463b866709220ce40a083611ca60bc4639867505da056c08881f289bf12cc0b9894a887b10f430c85508943107c26c86b718a21a5463384a089b7137c1e344a18bc6163c25085de89870fec00a44c198161b7a1e3c41f078e12863778d39071e1b9a246c27108c306647ba445f872a114a220c45f1ca6045c220445f91ce130446d41b9836e06e41324441847627da21fc5c1087d103e00a8c4e87db0bdc0458de2874b038c5fd435f867235341f6835e828f18243058147074a118a1f8c14d00ea05ba1f6c679095633321f3c18506a239d21f1c0e3077d0f7e5f5898c87b306dc0da820e81bb314433980dc87a7066433d43b188d611fc07c430b8ba60d4c15583231f32087448b82a7063605cc0c880a90616091c13181c700af015c78c40cb88d604a406543a789b6185a18ec50f07950b8e1ab8131029e005405e413186ae04c4071847f035103562fd85f908fe0352150cdc306aa11fc6ad424d86aa061418e4039849200e412642638ae2005464840dd98ce037211bc2a10b0d077e68785e282fb286c50f8a1b081e28920abc6dd05c503760b883a7193d02d626384971bae10441cf862502ba36840bd40af9cb2314440d405f81a2017a015c0af005602d406e815702fa1ac4360868310b6029a0beccb7132d055e05380b30506055c6448a2682af05e440e40dd82ae1ac4360868301ba32dc3c387851ad619644b489710aae0874146810d05ee0c8c1e940dd82ae1ac436086830d721ab46b581ef19b219644db87eb0fde262450e89df01160a340a580d71dde03ec06e81a282af265c40a8cb7148e32fc51340dd83023bca05ac011000205f2057c011005628dc302848f09ae1ad435b84c318ee319c6778a15015e052c06e8a390e0233945198331106d02be008848f09ae1adc6338cef142a1ad460f898f02ea36644df81750022202440385d30ada35ac6c6810d064627041988387050a087417b826306160c6c1e980a0805b12cc0d2402b805a00ac12e88e3189222e42e7885b02ae19ea015c0110c0a00ac58f8f8d14f900ae0168497028202bc6378c4b083e08ec3698ed107e61adc2ca85910fd21fb429883c70d2a319c2e286ef0d561a2401540af84ba289a016c01111da201424b8141146e18142a28c6f1896107c76886b50d6e16542c88d6b07e62f8434a8c67033227042988cef1b320c4c50a8323038e0f7c0168b588103131c29a840f19b60e7c36c87e702ba1282008c0af010200444858edd128a171c4ac858d091e107c4ad8c9518c5004605780810022199417a891d060224e2008c1df015e08dc008895b06860d1407a80a7015e24ac2b180c1016a2aaa008c0af03be08dc00880a708461da43b580810692174c4ac848f09ae35ac28486bb123a24e4366828b04c604346dd80791c6608540e3852f1f7624aa008c0a7015e0c8454d892b0022030405a827b06e62a7211bc1df059a02bc18f8a9b127216a42cc8bb883bf02bc4a280af04c2)) (q (ReplayFast.packedGroup 6 0x363c4f5402d803a00b435886c10d0601ec07480630cb225b2074c49501d21ac436086830cb200740f789d080c7002c763802d80160d6400e802d064e018a016c07b06b200b46718980805b00740168495023500b60058117092e18a200ec25d003a08ac005849706b2050408886b11ca6312c7268e570d6a1ae436081150056199c3568cc70b0a1a0c2dd868f066214bc030813702ae00b41b1826f030601340e3821303c60bbc16486130c8a06fc3028ada805b002c0a08e570056312c2c786b10d720d6430280f90bee11ac23f802d0a0503e625884bf01f206920abc00b02aa119209bc00b028205541ac8c5708d6140c2598f9f0632173c14d83630bea0bbc13781e31e3104460058c4902820d6408887f10fe6262c6698357005604dc302855b02ae03940d28a2508da11fc2fb85fb096215a42268081072a287a0abc00b19a600ac2598173097e32742fb810f1d9904de00584971afd0446005835919c6315c235847519a6260401583231f323e7c58282c7196903e6005846d027a09cc65640e98d621adc628800b1c9a257c08b813d0a4d018e0aa83fe803b0d64300822b0016125c0aa8141003a1ac47298c4b1c9a056c35a86b90d82043c0888115183e199c3568cc70d0606cc6af868f0a5e018407c844107be1fe43fb87f506c609bc0c189bb038e084c0f181e705de0a6c1648d110cbe184c30d80630c8a220c0df80d71de62a5c7b280e9156503e61ac86010bba01ee00583590c0205542e7401d803a363c515401d803a0d6430085dc80c71ac435b8c51001603b403181770321007600584751b1e283a005c0f903de03e435886b5183e2fac00e807b01f21ac43608683001619644b7401d839a055c07c848f0d621ae43568137003a0bdc0e38ecf0801055e07c86b10d6a307c5f5807b01f2002c6b58962826f03e40f780f90d621ad460f8beb026e01ec07c86b10d821a0c00588531dfa25ba09bc0f90d621ad460f8beb001601ec00e81cd10a604dc4b182f7050a33a209bcb4901f101ee07c8d4306b204dc62b81cd0016007403d81d302ae03e435886b90d5a075c128c6b10473066435b41d79cce25c20e9c47f05ee2b9a09bc1cd0016007409b807b02ae03e435886b718ce314419c864112e9055e17b8323160901ee0ab807a82e3163c2cb8451005501ee03d8eff0a3e03e203dc137003a03e435886b90d5a002c0e683311f120a9c19189171ee2043424783590c0a05c42e98c57180211ac23d857104c616ec00a81d30a5e259403d83cd079e143c76d843282e3123c2db83390b1e1144733899882af350c07c413792be03e2006c91100190076005801d01f21ac4360868306ba13a428480f8803b03e435886b5183e2fac07c86b10d821a0c69880f90d621b04341800b06ba0cc435c86ad0d6e31442478359026e00dc62b846b0b5a16ec2db858f078a137c18c8473055a2f7c00e84530c0a30042ad8571072a145c2a4841f085e2b2c15d8b5e826f14244c140f99b1e03e208dc27912e503e6624811b02e2002c0e68359133621640eb8137131605e42e383331cca265c24d812d04fe25ac17b80f9027a19a4673829b0cf219ec3388c5118ce055c4d08c8c826f0d6462b847f026e09fc4b541d7801605c442c899b0236075c4c583331a4504de04583b1054604da0ebc00b06c619ec6288199061625ca09bc10f132e04dc75a411b82e208e4624811b06b2002c0e687890f16260442c859903ae3ac41a98c57132e11ac23d860504fe0e1c600896b0ad215c404589950812185436589930a5e1a1a08dcc9706b2002c0e687890f1626042cc81d71d62315c4cb8605070e1c84697849312d6264c1ca811a8473002c624899a82e331240b8800b0a22262a0ebc98b08de26020b8c35901ce05c40e6860505062c4457d8b1f05ee0c8c14c4171801631244c0828306c614fc33d40a781663812005cd8f001502564eb824f13c1002e05385ef014e07340b881d70016205405f8897002a0d5c1ac8095110209dc24688648017205443b822b06b20cbc2cc835f030a0c6462b85ad133e002c05b8aa704722a920ebc1cd014e05c41cb8357017e20541ac81d704a209de05f8015029604342e98c57019613820ebc277102a08ac1ac81d706561814692425184ee02c41b1867b073e314472c41d7817e00541ab88150456052c1ac8185021a174c23984e10c0a0a642ad875903ae094425b82c107690e5e0e680a702e208ac058881506b20cbc30281a381822aa20b8c825104e15d444e8171034606b64ce818101ae052c64083ed1f1611a40d641a38aea2274412899d0966209c0b88417148e122469d89ce82e332dc515846f141d02be0c283e8814f07340578171102a1ac435c86ad0d6e319c34a8c51091e16dc2c78c890b2e029c24d83c682e332dc502817103de354a0b8ca050b1e0e5c24d812d034605c42d5439786b218047bb417188a60e3c28a40af839a32dc05781cd017e00541ab88150ba20eec4408897012b0ccc73280a719ce04b4392814b0cf219ec338815d18ce05c4646829b0b1e02546888451096606ac6fe80c7072e101444943bb8776216a208c55514590eee0e685d106ae02fc40a8511073f19f434886ad029628947338a27025a12ac4dc82a31826018450f849308220e7c2db83bb0b1e0e3c51644ab8cfe187c33d8c5104fa) (q (ReplayFast.packedGroup 6 0x39c15282f7063e251c35886b9198e1ab435b8c670d6a1d7c3b084cb066e178c25185c30b8a1654025cd6b1abe3d94347855902f614c4011804b074e01ba17bc34d067231f2167c13f054a0c7c167894710861ac435c8cc71cee245417980c2859f0a9428382cf10990a9617b82a5064a232c247831f06f6231a152c2a505ee0c74192831f06320c9418f8cd3002209843d887ad064e25ba18cc7b713c21ee44b98c4709ce3ab418c8010863b0bdc152813f02ea0c9418f831d092231bc6cf86b50d6e1ae43338c510d5a331c6b78191022a026428387af0f56001218ec34d02ea0c9418f89e1063a0ce61b881a2863b0c7c19289e1069a0c744f3856314c212b219bcf9b0d61016e147834d15aa016c171432789ce0c6475642f784a20bda18ec0db0c0d0c66236855085ef0c942b183bd063e0e2413a82f713710c2e0e587a085ef0bcc58642a5864a0c7c15282f71196231c416848f062d0bde17b8c6f0d6e319c0648cef10d10bde436806913c10a961928563016e0a92169c49908bd0b4673186b718a2319c2a142cf84f6041c63a42bb961204c421942998ab22342142c3570ae2038c2f542839bba284a13fc843108231ac41d4277921237744a0427386a634ca138c53507d508d60ba85ae83fb15a4040410b8372042c00f41f390f6002c42141df90aa002c41d41db910a002c42341d786e22c320e9c001116d073613d8563071107165328af503fa2b420dfc567161906f619f8e888367097c75241a59c6232320d1c33d160d065629b8d68817b053c05e407b8ad201ea0c5c5351f55058619b816082ef0d5c06b8153037202ec1e8416184f20d6c32d8c9882af0e3c39d415381ae371209bc3431af5046e01583d88233107c02040ef87160e34261405380a6058429640eb81de2c52074c50f0731027e2ae849f0639019e1738ba68083102420d8a3c8053165c50a4017801602cc42a4013802e019c2ff801d0026027c147802900820df204fc22b016e068a033c017001627fa020c00b069627fa00ec01d002608ac19680170a9a26042648877016203aa00ec0170052004c00b822b065e0cb41b884c910ee02c42bd401788ea004c0748017008202944fa817900ce236408d8bff0dfa31445aa8981003a027c4d840a584560cb200ec34304ea00741478b8906d62e3a00ecbb1003a2eaa020c01701d2236476e8017005315344c0401782a600a400b806701d2046c009822b023205dc17c8eb1008200440de849b02ae2d641b580a516a63d2409b417782ee0a5c1bb833118b105de1158eb10022126c02081bd1696055e0ed84c103b1054e009822b002e0cb2052c49b09a2052c2d881ec808331fc4dc40298052005e08d80e900ce029476e804100ce03a408d8013045616646b08c4109261bac4c9828f18ee005c3428db2814b31641a184c91175019e08d801302a6046c2e08013016e08ac06080a501d2019c42c822b130216642ef86f30cae055c17c896b037a08d20abcaa30a1a2a82033c06701d1054e05b81750c71029646c80e90236004c41c85c10bbe1bd434c815311f21a6c3758c77016236cc69b85690022177c37a8635095223a40ca838f014a043c201818b1c121264257844e81d3002c07489910002002c07489910236004c0ab888a81d3002c477811b196e002c07489fe82af05d45f2862d1f21046e08d88ff141e05d40098157113a283c2cc800b1476004c2f186f50de218d43568f6d139e027e17c8df1021e027a0abc59903bd046e0058a3b133623fc033cedd0235004e0098d75141e11d4033410b843e133c13540678026019c4f5804113ad019e0ab80670022004c6a5854c80cf004c0338f491e3a31642a6406782ae004c0bb810b06420d1410e8ed5062a06940878066834b126c0d2410b941e166424d832102ea0d1410e8ed5062a0a6c085810f034b119c6564177802635d447f406782ea019c5f2862d1a71055e009800b1aea28ea088c2b905d9019e1a18bfc80830d0c62c4013808204440ab8981002605542774013941e05dc1a5801313ea0cfc5d5401382ee275c1a58651030a004c14885ff06f1004e43b81551362019c53d821d0026095a0bbca0f0b82275c1908cdf13e9056e1ba8b1e82af11d402041118082002c4ff8db5147502560c38c30808301046cc89eb119625cc76e89e102f20252020c0410222046c4c0899b026f31fc4c5411b8052122c25981810232215c008811b026e0e6c4fa4137823e343208dca2b1d2e283a08cc7f1104a31fc3ea4111801627fc51d80e998fe285a020c21d01d20a1c1a28321062a0a6c0208981133616646b08c4108ba1bac3338c7705de36cc07cc1e30abd010610e834506420c5476a84b50be2061476e83e708f223fc46c85d500823582074c00b132232dc477407b8696010c0718cd080c73ac4008402d893629dc018402983e623fa00ec36d1701002e624802d0bde00b400586b10d6e319c34a8c510052018c00e849706b2334c0f7802b12de315c23584da805b018c00e897304f20074031846112e500a6005835900c600b4159801d0c022c4458f82d305a20cac16082cf16762ae41828b0315b6045416485010c2619140e28029023209c4621899a80c7018c00e835906561762031ccb9027a11b4031800b1cae1284015406386b232e423f8c5700c60f4c32c4063803a) (ReplayFast.packedGroup 6 0x1bc434d844909fa08dc05b40cb806202d41ab806f0ae6222c05f8a351b3214f450b895102f21e3c05986330a561a5c2c78410816f19c434583db028e194c0d88311061e0ba41d08462816b02d405f801506ae15cc24780311b3214f426b86b70d721a54356826103e6284c05b80290b6d02de01887e1127e10442d186050ab502d60188d99091e0d5c26b80b70d72035c14486ad198e06e4130853d11ba1f8c5f685590b1e00a408780b51eca284205bc6b10d721ab4191826111ba1f8443d893f19a62fb417187dd0236163c09781bf142101be0188d990646285c4a88179002e23bc408880d19fe28dc0d2858f00de035c282810f016a28c41ab8605050a03540fe8a34816b0b4c302854080df23bc4a8880d06ae222c1718131025e28d40df8a311bae02d431380c718a2069c0d4846d09bd005e05b80170016012c4808323120a07bc03740b78096005c7a7806f8016243449683231f41005e03780311b32005c191800104c22612037c0170062016e0008990802f00c46cc832300b61ac435a8c1f002e261443d893f028a05d45c8819b1c52031c19882830ae218142f540178d621adc628869d120e005c72c405b8062016c4a8404b845600c405b89c70096032c0378cbb016e00c4115832b022a1d343a7810d0ba6315c1a9847f1f0a242c096858715ce380425982c1044a33d208ac83b18f61ac2037c0310196012c483800100de2112056c18501ca005405640cb816e08ac01889c7009600c44a88cbb121902de11580310656338c05b804b197617bc48640b7816e00c4115804b065600046718906816f02dc025822b00620cac454884518ae11ac3588e250d6e1ae41ec869518ce1ab46638589071e108437740b78062012c4a840ad8ba606141aa84730296043462b80cb1bf501c600580b71f4623a43198637094e1a5c37b83e50bc60e3c2c78597145a28da025c03104560cac0258c3d04a200c4005899102ea00c4005822b065618141398a35016e10244a6404b80e200c4115832b0c0a02b4671800101ce131400581d30efe1df43588a5518961ad435c83370b2216543568cc70b8a012a056c30509e202b416881de815b1ac435c8cc70d5a1adc62886b50cce307c0058175045235bc0c887190e2e20cc08a80ad027e00146d14071801600c4115832b0c0a016c000899101ae0a8202dc00b0192222a018c05b006201c4192892d063e0984492407180e20c9418f813b064a0c7c35882610d6e1ec43d6896f18a20d3c5b5814b1876053c6b581730f1a15e40c7413b8f6e27843dc897301860d3c5b5814b1876053c259820702e22924401410190d63772038c32500e2040424780410d623b9435c8a491a9d040619282f5063e278419e80c3135e3b942a38a49176e0da45d940c3821e04b4111801080e305d419282f5063e030c02086b100e21ad460f869d10d205146c68e29066227742b88dff0bf9030e19280c910d901c625885bf02e21a7a020c10f025a35bc09d8010806300c402d831f0082251c080884302fa00440968071135e2454061894082fb165c2f186f5194a1a6c2698d0310ea2502080c31f128e01be247842b09aa1adc34a8c670bbe129c7ae404180b600c42e3806f066e010203fc10f025a3a4c008404180fe171c3b6876f073a24340208ee5123e09d4080406f8b8e0cdc2e3803100b60bd4426804102fa24340a58ae700de00420bec27b02030cf4080406f8912394437886ad1bd625547708d27123d0106087812d19f20042018c06f00b60bd418f803100fe01040c581cd069e052c0d48abb15ce0364008801502fa03340e58d14839b0c7c037803100b601fc020818b039a00440968071135e258c4b28519130d07362cb85e307ee1bd44c3869b1efe26ba0c5c98b0fe61fc41ce404180b600c403f82f50b8e01040c5834f029606a457380d90022005474980cd0397043c0dd8fa88317010424785c700b600c40378e3b002204b403889af12ca086c2dd40c384ea3e92020c05b00622054020803180de016c17a831f0396062c061834f16d6052c0d484b302e605c40e687150e2600c424e81dd87ee21f20e6c2b50d61030e061885283170bd418f898b11021fcc3f8834f16d6052c0d4827b096612fc018817108d612742f185fd143e1bcc2b4818a8397098402d806f05ea3994008812d15ce052c42c8cef0de61b340e5896b1dc2264c29a84291f75072e29b82d880df065c02d831f00de15fc0e586b10d6e1ae462886ad1ade043c7728d290099072e02d82f5063e3e14008812d00e226bc4dc89c90a8e09d45c38373176d010602d82f5063e33bc02886f304de0d9c1b982970d9a013429b857d0b0615a420185fb0bf211fc23d84bb19f60fe4020417b9a060042028c2f5064a0c7c0bd8011025a126c0388ae704d226bc0ee804d0a8e01444e481cb04ea07a42218b9282f711142cb8223021e26bc77289c9009a151c13a8b9307fa2e52037c251063e15fc064888080b70c94152805b11460c944968491063e0dec492405b854a016c456831f02f5016e152805b00dd06fe24c82f080df0c7c4a384c50ebe1d8435883370d6a1adc35c84a3094e170c2e2869518ce1ab466385e30b2a3d74025405b8b8e01bc1528337121a0734426832509ce016c17981be839b0c940e6406f854a0c7c03788ad02f70984453406f859e)))) (q (q (ReplayFast.packedGroup 6 0x2b600c8131002a003c0a980ad002204d42d48663023e166456141538992032e0078261119d02b60568022805f002c4688a011a5a27b200cc02f092200640078c6f0d72331c065812198de3e5435b40cb80163214500402f8032002c06588f0803313242ff80190696035c56a8ead167a0a3c0db802f027a05cc0b884031b162f8435b806118a232a40a94019801e0d2c06b8ad5051e00bc201801911ce236c3a581208033003c0ad8c7f0e6a170401180190021056e56a834b01ae00bc2018731119e008c19f85cb0a520042090c3a30207008c008407d802e3172007c00f002e1762032cd27136501262d1818a80470d2c7568023167900d62e38f970bd1003e00780350856136435b8c5118ce0484081800f0856136435c8cc70d5a1adc6068695006a01f4024853d10c61e543c98d010d1e36c46258d5f00ca16542c8853101663912081c00f0856136435b8c6718a200d40818121838e0bcc2ef85e3038634e208ac15b15dd040e01a807d009214f40dc4049801e10ac3cd403580fa003c01a8049069e005c0d98e630d6e303468082d10d72331c35686950856039c3d5868f1b62312c6af80650b2a164429886b3070501261a78017036602f201ac00f002e0e4c6b585130f19003e0818049050e003c17980cc801f01f40818049001e14f40778fbd0205003e143834f1d5a2cf456a812108da04f425982e30b1e003c62d803500550126081807d00920bcc14580cd98de1244625858f023901261a78115002e3ef407789170556061402480cd01ca0a9c00a84f918de1ae466386ad0d6e3034680802b0b4635ac2ac8f65021e0b4c43041158356139a081c07d069e045429e8103106206ac0dc4103822a040c17981c7091e359c49b81c38b1e043c0c54103822a040c143807d069e069e06b8ad5005e0b8c098800f02ee020c217411580fa0d3c00b811503561c24383848f09ae098435b8337106231446338d390556061402485e3021e0334153858f034e13e20dccd6b117d06ce1fa81b3096d06de1a586d0823b1ae4356811c80a70be402941b1802e0ac2052c0170149007600b801c835b005c6ef41ab802e2a120d3c017039d066e00b82e08317005c172417d802e0b7a0b8c0170659058600b832e82b3005c1944147802e056209dc01705b900160028558825f005c1294129802e0852090cb3d1d5a12cc236813d0da6395c0878cad0021047600b8fb880fb005c03e411b81c600546fd40ef9ad6217a066c5d71c5500be077802f0199045627381039ad620aa05ec2d1118d02de6b589ba815b0a5414b84e680fb17fc58f4071802e01be2ff837c80a3052c6098123025237ec03e404b82960962020c1b70615005e020801700de012c515831f00e1012e00b804100de01c402585c7002e0104037832513d625742ef80c30de21ab40568197046a22741478050815b0bd4412882713360d2c05e80ad02ce021c5238487148501ee6ee899a8097005c020806f009601c651d800b12b9012e0378017008223fc2e383050096266c2ef86eb183e3d24664404b80de005c020895d064a27ac2e385ff0bbe1bd431a857700962272037c0b700f601040818113022a01bc038895104f20cea038c11302ea01c208ac041016e01ec68f81128207010403d80b70206044c0378d75115a04fc0b0895082272644005890c8207010403d80b70206044c456833512a1044e48681038016264435f88ee816f0c9418f807b0b82010437c894713c2262c0ba88e880df01bc0058d990646285a03dc07b008202dc6c78950816f010403d800b0df2285c7c986eb18ee002c2e08dbf12fa28d203dc0410df20c7c7c986eb18ee17046df8db300f62892055c1bf017901fe01483f7142101060208ce10082002c00b807f12920c8c1ac86031b0101fe00b8041038601fc0058f4f121d01fe00583330ee21dcc106848f0b1a08ec4278921035a22ba025c0ab09cd01060898261016e005c18f8041064a040c25285c1120a25bc45a804b1f2601fc4d784fe80830c9418f8949131a278c08182d111ce35ac441804108e226ea089c01704c202dc192831f0206032c4a489e311ce0b440a582f511062b9c67d801107222882081c0cb064a0c7c4a489e3047231ba06accb7143102de1308017016e032e2e08336816f28641918d98816b052c57840ad82962b9a055c28d05e60d2c1bf406f928e0c8c496404b85a2214a018c485180d008e259846d0069005e00b804b00de002c0118031125a14f44a3403184ba01ba011c06f091e002c01886b10d6a1ae4360815d0d5a1a0c01180b5015a02ac72a8944815b0d5c2b9806f001600c40258e910a7a02b441f8f0106c502ae05f83570ae6002c4a181f3025a052c247800b0b6e163c1b1845104fa12cc48a81ab07aa304c06385811281008e35886c10d0601bc0058031009602ac05b806f0d621b0434180ab0d72331c35686b50cce002c29e8023183a229a05bcce31249008e037848f00160acc29e88a71abe2fb465081410d1e0d8c29780610046060c1378915038e084c0f182ef0592040c09040b58d621b0434180ab99ce01be01880b51b3214f450b80cb146e165c40c8031016a032c51b804b1b322544244853d142e05e42cb8c55022604741ab806f0ae6222c05f8a351016203c0c880ab0912165c21c84c70b8e394437686eb0dea) (q (ReplayFast.packedGroup 6 0x5c005802b008b10c45e14031810e06fc56c816d1862341200fc01b003e00c400783e3002a0efc06383510032002c24786b11a361ae436086ad0c42017c51989fd082a02cc30e805101e2060c4e040318032003c1f183bf018e039c005802b0062135c35a815d00a617040224053801628cc6c88a2e808b054c26b401f8032009c00580290cd61a7a00dc0270032003c0058045003e2864409801b1119007e0078045196e009c00c800f00161f8c0f9899d0966105c68d89ec803706140a58c8114de1b5c00d85c9003e022c08682fa808b0064013800f001603540138019001e011465b805280bf170471d4053801607cc50a85731aae0cc408786a0808b003c65b80190016009c03f402b884e221a013c48f083e135435b8c671a16123c0058019004e018c18b8870804f009c031848f02f200640078d571576023408782fb017200ac20f84d50d6e1ae462886ad0b7614bc0c980a9008a1f1c1498d98808b355c092814b14de014c00a808d157632042e4805f01a2080c07d4027804e0114247800b0032109475f4045891e002c00c842509aa1adc63380631a1627e2013c063091e05e400c800f0296002c64080ab011602e4015849b14de361c2b6810f083e135435a86b70d72199c3388c510cc21ab458d87fb0ffe20043fe89f9003e07b42db85930b360a74022833103260af4176830d05d60c242dd80270286173428d809b199502e600780630032123c005841f09aa1ad435b8c77181a34dc5ff8815140102ae247801900163c4435e4063802e00642ec405f803e30bc02f405381b22a0a00cc0630032003c76e802f00a63ac400880ab013a1c4a055c14b16d612cc033cb8b05c5014e031800f1dba052c02987bb05ea2b9c055405380c6003c0a58019069e06a45b584b31dba014c3588d6b0d7226ac35682f9005a169c243801080a7003c17a805280c7003c0a58019069e06a403182f500b22dac25e8181096603f403340b18a6e166440140ad8502041c08a409783da0042033c29d1af9018e007814b00320d3c0d48b6b0966014c02c80ad0022126c0168f1f1cc2137a029c0171609013e24d806280330d2c00c828b001e006417c80a280330d2c027801904de0dbc08a4019801e013c17a8067029e052c0d484d11b1212e40298edd0552006407380e309e610ac08d8087086a2c0457082e71641019e1a5800f009e052c2688d89035212e404b837504aa02c45728e7314da07dc0338b34812f003c027814b03520064071842b01ce10cc5988af314ce0dc407540678a8e1274240404f8696003c0a584d11b12053c0d48c3b0972025c05c804f00ce028c12a80b102d600cc5ad40b184de031c058801880cf019c2a340b9812e003c0a581a9018e053c00c816f02ce304424d8547027200f4051826f04aa05ac058c2870f1a02c421580f2814717fc1bf4097802e03da033c133012e0f0200cc00f0296134400c80b902ca16c476e80cb005e0be408f85ff0696122c0a784b90552014c05180df00ce2dba06fc48b09660d2c0a78cc501c2038c2ff814b06de13cc21d8b8b010e0f742d48435083e2f5205cc00f0bfe335476e817106961d9a00cc00f1dba032c01785ff0296006458f82f90172047c0a584d102c616c417c836506de36240a781a90966037c07184f306c20f742d484ec81bf0b6c2a9803d01bd047e42e8e9510bd02e60b4849b093a00441ee85a90a8e2b3c5ec811f135900660078edd029605bc60881670906126c087801107ba16a4545844b181a1adc26a80b90772006443940e5886e2cc2065c00f0bfe0bd400b8cd4815706ec27281b509ee16940be4019890a0062017cb55001d00662cf8e471105003e28480cb0032338c00780cb001604d200cc0cb0016003c4688c6f0d72331c35684910f7e1f0400c8871005e0a642db87dd1ba6043c2c789f913fa0d4405540cb81963b1c0d9800f09de0064215815b024205440c280e48367003c0658c6f0d72331c35686b70d2a1ad400c8bed0d1e0f740308bed0b22357c27d852f02821c342488f650a6221cc24c8dd9083e06ae1898f5a82a3032c763800f0032032c0908151085613bc15d415b88662c22090c0cb18de1ae46638491190a04840ad834b001e17fc27781ab03660b444ec41b38696003c27781ab030a032c0218c6f0d6a31dc2e082d11b7e274a0d5c3211e19056e0658c6f0d72331c2488c85019631bc35b8c670032003c7c988788243032c63786b9198e1244642815b019612440078121062e27da090c1210195056e0658c6f0d72331c2488019001e32140a8cc6f0d6e319c677886e8197003c0a880370196061474d801902b6142416888c482b7142441741518a12003c0a888da82a73c3c35b41518b82003c00c882f01960d1c0c28e6305a21ad44628c77064208746df8257074a2352065c509019502b608f81508033054c76380ad0032056c0d580d90c0a0a820d5c0ad001623ac3a9815282b702b400581531d2a23720a9c00f015a002c4688c6f0d6e1ae434a86ad198e0a64625868f1abe374c087858f00c214bc4fe8f5f02a612646c189fa82a73d7c209849908a60f547ad413591a231bc35b8c6719de27b2056c0ad1d8e132400c8131001e02b42778491026a104c63786b9198e1adc6068b09085e340462585590022163c0878499123632b209ac37b13e1) (ReplayFast.packedGroup 6 0x125c632805481571424032406f80de251a033c9151f7a247a001c00305e60bd445080191185000e055801900060be403389b9012a26c2001c0190e861d1c46c88e50b8e05e42cc8d0b053a200c63286eb0a6214cc22c845d08ae199c338829f05de0c442a5800280cf006417c89b9009a1e844e789b102962dac74b84b300ce0042055c0ab115a229474a88a681570be448a89131d2a247a053c5cb115a123c0de404583d60112050c8290d7e20ea04ec33f17fe05046b48b890dfe026e0fa8d48812b0cfc337845d1af5024e14088408113239423a89f4810302046b58007015a0bd44408839010f125c1c240819ad6001c0568881016221da03fc48f035e2292037c06f108501f64538e43108501e600c80778a1224c2037c09d126101ae472862b11010196486894718d624ea02bc88110ee31ac42c405380b224c201dc1410075001e003803f86420d14143806e80770bbc07c85e68073273c4b58d75123d001e19085d307ce0c841a4821d062a174c74d818703120aac14380390022245c029803f05ea0a9c16382c50586015c1318247049215c427180a91ac60704003803b184e17b400d8065118625ac0c6891e80cb111c0e281fb03f229a2003c00719063d8a01fc3490ba63a6c0c38321043a0c5401c82ab050e014c2d48011055a04cc01f801b009100fe01f8e8f15f22ccc0ff81f514d617b4571403f8a6e00fa02fc8ad0c562132024c9b11d62247a01fc01117ce1ae435685970b6900ee0698c4f1de607544de40398ba60d24029832100760bd410e82870072019476a8009007e1e6412380e9049100ee024805300760bfa024c05305fe0d24024405380a60be403b834700d60a4402a832100be25744568497028216646758c5f0db215a4333821d08b63c6203bc3210a39014e03582f900aa014c03b889f121a243c2488d6080ef14244ae8c711159014e19083490ba601ac17c805505e6199410e80651daa0c5418d80530b16126470585690ae2142445689550102255a035c05f05e601ac1a4801280d7017c17980130ba60c8403286a700a90196190821d1d36025418a405f8a120152029cedf0cba081201fc49b0aa61e642298d05025607945ef4039893612d410e8ed5062a00fc5478039030e10f201fced509361e646568553007e3744050824680a30bd4096813b093608640608051051600ac2d085a31bfe1512028c2ab0432174c1a482f5025a04ec086849b002e014402982a31bda11fc0a68e0b0ae200542198129025e1594259808909d5014e2e9808500f202442b284e3071613d41c6801504c629c2028c2ab06920bd4096813b0936005c028802b0b42168c131854508fe05b42b085ed04ce084411385388057062c015819a80a3151c18384dd00a100c600b801b003200c40298e1d00770d1400b85f1043a057c7b88287058e0b14161845500e232b4123803b0ba602841e44053802e148400c403180320d140184051860e30941694031803600640188049002e3872024c01702be3dc416382c50586115465689bd1db6143c0354031802e0b3400c402b85961b1200cc261003200ac00780528057003c00c86b10d6e1ae434a8c6703321ab44b7848f0036003c20f8d2712c60bcc14880cd116a04b40d684710b1e214c05385da80331a7400c8175003600ac24d86b10d6e1ae46288c670d5a06642848051083e00c4059804880a3123c00d849b0f761ef44e88d27028a26ac5c8805508e2022c06383f1024a155a018cef910dd00ae00c801b0d621adc20f8c671df2233c6258f2900fe1f0a00cc69d0032006c24d86b10d6a1adc60f8199005600c40cc8c5102ea21a435984210093012468b40318d621ad460f86b7033200ac17a801b025a05d444d80308093319c34a8e050dba017a018c0ef038e06b40d8858f0292304c0ee402b85ea006c096849b002e26bc5738093027a308c70d8a2d0662163c014829500a1006634e802b02ea006c35886b50d6e307c34a8199003200c439a8733118e123c41881b9028a363414a82f31b3e0cc4063804911c20ea42b888df04d609b41fb821f0b1e019200cc6b11a8e0cc409f86b9198e003c00c801f009a39dc0774049838e01dc20f801707aa1f2465980a90442087c03e81270092157203fc58f0932017a015c2610d621adc0158175033201fc7344065838e079c032407f9a8e0cc42ff88d31aea02da032c1270315018e2c7805f821e055c22940538a1225da028c3f713b5011629d89b48063005c0dc842b017a123c0a282f305223a7c38f402b9aea239a00ccec7001e35ac0268055003100a600b8ea6804f282400fc0170bc1006e5ab801080330a5c066400f803e006c00780bf001e00a401380190016006c015887b1cc61ae4356842b091e002c0ac8605008a00c467589ec806304b40184029804e0064005801b005621ec73186b7181a285469b89ed0d721ab4215848f001e34540878031017e00a2018c14b18260192014c0290c0a284421a827080572054007401b8032006c0058027003e286200dc01f004e006400587e10bca006a00fccb7001d006e00c800b003e006c2848a00803700c400c800b003e009c50c801b01ce180401540318032002c00f86b10d721ab42478e551471007e00d801f001e126c292402b801e0efc1f1801506c20d4424d80190296005c08680af0062))) (q (ReplayFast.packedGroup 6 0x1d8c453843f0205008e00a8b55001300dc003802d0642005c00e8046800f002400a8295069a069c0168321002e001c01b80650112008c0d18980806f00b41908017003202ac0168321002e00fa004c015001200b400b8037052a001c1a680390116379c2fe85710ade10bc6fc8c1a807300545aa802d0642005c004803907c20d3401b8295000e151c0268053021e0114008849b024a04ac1f8810b019e013c5ad804080a7059c6ff80750bfa15c46418119085e2ed45b481f5170901160168321002e00e40328223008900e60168321002e006401c803e809f036c2074049929222bc661893c807f005400c89031262141c452800900e100e674a805c806b24f40078a0e8053309416a818a802b00fc00a8035005217fc52840358072014c00c8029002a071c003803f085a01bc06e80350c7601ea01fc04f002b00e400a806d007e005601c8049002a032402f883880470ebc0114015806e00a400a805300720124064805680a700a41488054809300a41488055003100ee4ae893b0b32170404a894706423b741a388ad17da00ec36c4039809200e41a580290522001c0514049809e0122025c6b91c820472024c0290072019c01b80150092251c49d83af1159012602480771f7a01fa024c8431d2a210200ac34b0522001c662814b017e053c0708477002a37a421d804b010a07242358da7041d011e486895d128e39b449d40398072019c0148291000e17fc0248a7900a6016402380648073019c0248039009e016403280ab0a0e24c2024c02900ce001c03481c7009224344a38ddd0c7618f460686ad00d606c4087812d02f501ae0a48123035a304c2c78da912a901260e380070d621ad460f806b0362043c096804880d7052409181ad1826163c1fb827680d3019c032827f0856016426c86b5183e377403b405f88ea21da02cc90d12063a544824053908602844274049968e004201dc21d0cce31dc18a829b0075011e713859d129100e645388ad1d2a013c452402d800e2c12014c00700920a1c02c8029123e014c0238007050e247c0298347007100a6003802d00b2012401480071142248424889a901ea245202cc049050e00a40038055009a0d3c1bb801700b226c446180ad123d016600c89151d2a244a02ac00716e1014e00e83768093012400385ff16210126033802900920d3c0a78053003201ac00c814f000e0a1c2dc8aed05522bf4799405380be01f400382870b722bb41548afd012501260148067009200640038b0518ea005c1408056809f001c1a685b8809335ac02f404786960132016c0f5003100a6033802d009a0a1c023801913720a1c003802906620d3c01a89ce80531e843d2804b0052126c0248010808f247c48a8e9512260d2c014402d80ce014c00c8047005a0cc41a5834d131600d44cd402d850e006400385b90026013c02a814b1b12053c6628c3b0966038402c8eb100222e2c0168b5b1eaa010202ac0b11301013e3f987f1131627d4027804a80a7011c03380690b8e014c198834b069a20ec486890f091e1084631405380d20a1c00385b906fe399400880550bfe052c662848b00a612cc74a876d005901a60038947120a0d2c2dc8078808f01a4033804680d3019c0348019050e001c039834d0bfe00741c0407380320a1c0cb80070b72015c1408aec80d3019c1438197000e01a40328b6d1e9a29e2034c48f03e2065c421853704fe0d045b6834d109d019e00380f480ab20ec0f8890c8047239463588ba800f08ac003802303d6000c07f805480bb251c7688940808b27d40228b5c8047019c0038023003201a4039804d00ba004a039c069000e008c033829500e60174003802300d201b2039c01900da005c17a806f00e60504040899b067e02746b48bff06d61bfc04d8b8e81033d242d940739176347c47f406f931635d4515406d8032004a034c00700460064033829500d226e43d2804d00da0bd44618c47020501b61a789b913621e943d082ff1d2e025a034c06700d201b41a78017052a04c456a8b3d1d5a00541ce84bf08fe074405d85fd048e096c082406d800e019c011801900d201b417a80170b7a021c45d406d85ea262c4728145092e334c6b28011143e12641d48a250812349c36d86e318ce30d46a2806380c6178a034c06700d2205417f4069800e008c00c806705fe00242a3834d00d202c429b8981067a2efc1b88bcc80d30c044fa402380ce0204037802300bb0a54034402380de020417a806700460a5448f876f0eda22b41ce813102ee255c041806d12a9008e0378067052a017400a8023003501761a780d900ba06a425e847d195e0fec03983ac80df02040378007009a02bc17a80a712ba065445640a7814e141c0ca890e814f0bd405388ae815f0204003804d00de019c14a8d6b121a0d3419e817f05ea22b424b85c71a4e1b6460f86670ce206846bb80c703c63da4132408185fe019c5aa806f000e019403380091d2a01c6768893480df001c4a38d6b122901a61a5807080cf0204003822b00ce006403782f310ca01a44dc406f8032000c0378055015b045c0aa8505011101be00c89b1075e26e2033c22b000e0204001806705e620f43a8891f092e1ac421581411c4a1ad435b8e7907e62f846d880110d2a16542c8852f00e614c4030849903563762033c22b000e0204001806700de) (q (ReplayFast.packedGroup 6 0x8c00f87750005002601a8015002e0bec0048021003200941058aeb15f62b6c1168023800e2ce2010c0170481002601b8019015200bc0038021004600d41058008805f0094010801901521f2c009802e804300cc05481470042001c01d4021802e00c401280211731006600c80398026007a01bc0251525006600c800e805716640154035804a2c42016c00103be001401c402b800a28140894027801a2542012c0130c0900861198aad045e2f245bf800100562f6c010803d055e00d2010cbc9002e00dc5e7802d004a142c5eb8bbb004e0804544802116f100ee0098d9680731424445400f814a003a01acba905722b3200ec01d111a002c427401d803a346c000401d8bca0074426402181da0082017c01f000d00ae00f802f06e200ac59c402f961a00ae00b8f390069009e1048038801b14240004009802e000c17d4007800e00bc00080170006181479b8008800f00040068ed9000e009c015801700062f7c15681090076181477482fb01ca022c769403b802e000417e800c801f000c0ac400780760014003800f0806000c01f80410842010c60181de8087010420384210076002c0038848808300ec00580070846213201fc03b0016001c01f8041083a2552020c007007600fc005884c807f000c210841903b500ee0018007083e108c4454007883e003c001803b00160014204841b000e035c4ab8c1512a9001e20180071e4a264a01dc41f000600ec20d8a308077107c0078403000610247928a34801f003c01d8403083e108c013802b003a3c8c42640078812001a01dc571001f153c2018001002e000c00781191dce023c04683030019003e04f8118800f265451a80059e060006000801700260012000c0170076004c01f80130076005c49980170076004c000887102ea226a000c041001e001c00980008083005c01d8013126500fe003800f126500ee247803b06b2056400580171b1e338c49e403b9cbe001e009801712f2002c4814003800e000a01cc22b081500de1158c0a806b08ac062403184563c9a017c243000500b611581e0805708fc0014029847a000a013c2450005009611581d88047092c001401f8456058200dc0070ac6004c58c4019843a000a006c01b0032004c0b08243002e1814006401b8032004c0b082430c0a103200cc01302c2090c00b86051db23cdc5ef83b68027004c0eb8b38802b1b0c009c0070ac500465758adb04622a4a004cadb16060adc59d400593fe002c49d4003802a0044001800513ae004c6a58008802700140018011002a275c6e488cb0b32366400c801306021e32009c28b002500662978b1d0b69004e17c8013134a2792009c2f90936024410b8c0b1d462fc41e58777099a10ca001c0111b320054002801313ae16644b9834f029e00644f0817105520694646829d0de22e743568f6d000500666cc834f1dba3a941fa88cb04be045c6dc824d0db60a6c33082be800b0054008800f000a14244b640058022005424784d70d721ab46758d991ad61e343d487a7028a2e4406386b5183e377466386b718a2199c0ba818f032202a40128099000a2314364889b10cd005600c80151196006c6cc801f0f1a139c315886c803f005c2898d988037006400a88cb002236644b98d7513d60d340118cd3001235d44f58141092e35941e18d2713ca21b436d86e309320ea46338c3513ce35142048062803300440188d98802b00540088d99060a006400d801f0012122417a85c70186165c72886ed0dea14bc34d8449071e38f429a89e4803f00446cc8305003205e4096847110da02d4080897280371e346cc82f51cca002424d812d0056163c29140158022005400480271b3204b424d82f5003600ac2c78a05002236640288d991dba007a013cd990032278200dcd9900a2006a00fc9731aea27aa00dc3ab1b3100560088d99088a006c4f08d99088a006c76e89731aea27ac17a80150f1a14dc738810f055600a458540159b320d2400f40119b3200544518011051e125c49680270a12135c6b5892300961e32013c92d0a1235ac4b34015802a004401386a507ad009e6cc8027124a004410c89230b3228144964027804e240419e8015925a28246cc802f11460be40088297006a240400a892f091e04dc2ff802d124500566cc834d002200543c68ed115be249c1d48928802b00546cc4035805e228c6cc8b55002100be6cc8011092205040cf83b30dc619b42ac868f1a4e357c5f68d7700c21e34297811103c60a5c784402d802e0e02013c815002324b42478011107e108426a86b518ee3664013892f17fe12944928901030a010a013c92d1b3220fc210848f09aa1ae435686b5183e33ac69389230f1a005c1798027120237745038924804f04c4008c929107e24b46cc8011120206741988509004e248a011c01f0f1900464968d99107e1d541a58011125e0b8c01188a30916052c2598b8b0035008e721878d002b007c2848922802320fc494892d1b3215ac00a89251dba3a4445180c7002100562b585cb05ad004620a849107de29ca004c0111b31001e0118007005a00740118009000e00b400b8015052a00ea011c02d000e0054004802f0642005c01180350df224c2011c037004600b40038015001200bc1908017052a2cf40b9824f0ee601240814037804600b40038015001200bc19082951292) (ReplayFast.packedGroup 2 0x1b0bb2000401c8003001e06140038009004a005c5dd899d05f9000601c800300160004002802b120d001601c800300160014013400b8072000c004800b001a016a004c01500320094004801100450026012801515260024536800f002600740768afb007200a200ec025003a13c40164015804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22855 : (runProg 6 (evenMask 217) (s22855,get4 s22855 0) p22855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h38 h56 h60 h62 h64 h78 h80 h87 h91 h102 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s22855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4556,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z5616,Z1017,Z1017⟩,Z2048,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨Z179,(R Z4854 u112 112),Z179,Z179⟩,⟨(R u56 Z1220 56),Z6869,(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u107 Z2241 107),Z3618⟩,⟨⟨(R Z405 u80 80),(R Z5058 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z7347 u16 16) u80 80),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u49 Z2531 49),Z3884⟩,⟨⟨(R u109 Z657 109),(R Z5242 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1677 u80 80),(R (R Z7643 u28 28) u30 30),(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R (R u56 Z2865 56) u64 64),Z4220⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4676 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1072 87),Z5724,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u38 Z2064 38),Z3399⟩,⟨⟨(R u65 Z225 65),(R Z4905 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1267 27),(R (R Z6997 u28 28) u54 54),(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u45 Z2306 45),Z3708⟩,⟨⟨Z484,(R Z5087 u78 78),Z484,Z484⟩,⟨Z1547,(R (R Z7371 u16 16) u80 80),Z1547,Z1547⟩,(R u113 Z2603 113),Z4026⟩,⟨⟨Z750,Z5317,Z750,Z750⟩,⟨(R u43 Z1801 43),(R (R Z7696 u28 28) u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2982,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4755 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5806,Z1138,Z1138⟩,(R u109 (R u107 Z2140 107) 109),Z3465⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4946,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1334,Z7246,Z1334,Z1334⟩,(R u109 Z2328 109),Z3764⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5139 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1588,Z7406,Z1588,Z1588⟩,(R (R Z2675 u120 120) u124 124),Z4100⟩,⟨⟨Z906,Z5376,Z906,Z906⟩,⟨Z1873,(R (R Z7775 u30 30) u64 64),Z1873,Z1873⟩,(R u62 (R u45 Z3108 45) 62),Z4432⟩⟩,⟨⟨⟨Z141,Z4790,Z141,Z141⟩,⟨(R u87 Z1191 87),(R (R Z6697 u54 54) u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u43 Z2223 43),Z3564⟩,⟨⟨(R u87 Z343 87),Z5005,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1356,(R (R Z7314 u16 16) u80 80),Z1356,Z1356⟩,(R u113 Z2508 113),Z3862⟩,⟨⟨Z599,Z5195,Z599,Z599⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7485 u54 54) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R (R Z2783 u102 102) u120 120),(R Z4147 u78 78)⟩,⟨⟨Z934,(R Z5459 u112 112),Z934,Z934⟩,(R (R u38 Z1965 38) u46 46),(R u62 (R (R (R Z3183 u30 30) u46 46) u54 54) 62),Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,Z5637,Z1029,Z1029⟩,(R u56 (R u38 Z2052 38) 56),Z3321⟩,⟨⟨Z183,Z4862,Z183,Z183⟩,⟨(R u87 Z1230 87),(R (R Z6880 u54 54) u64 64),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u60 (R u43 Z2245 43) 60),Z3639⟩,⟨⟨(R u65 Z446 65),(R Z5064 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1487 u30 30),(R (R (R Z7356 u16 16) u28 28) u80 80),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2551 113),Z3976⟩,⟨⟨(R u109 Z664 109),Z5262,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7652 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2928 113),(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4733 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,Z5742,Z1093,Z1093⟩,(R u56 Z2068 56),Z3434⟩,⟨⟨Z247,(R Z4911 u78 78),Z247,Z247⟩,⟨(R Z1301 u91 91),(R (R Z7008 u30 30) u64 64),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u45 Z2310 45),Z3716⟩,⟨⟨Z499,(R Z5095 u78 78),Z499,Z499⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R u113 Z2614 113),(R Z4052 u78 78)⟩,⟨⟨(R Z775 u80 80),Z5326,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1815 107),(R (R Z7729 u54 54) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2995 u124 124) u126 126),Z4319⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4761 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R (R Z6245 u16 16) u80 80),Z1143,Z1143⟩,(R Z2176 u46 46),Z3496⟩,⟨⟨Z309,Z4960,Z309,Z309⟩,⟨Z1338,Z7270,Z1338,Z1338⟩,(R u45 (R u43 Z2394 43) 45),Z3774⟩,⟨⟨(R u107 Z542 107),(R Z5147 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1602,(R Z7434 u28 28),Z1602,Z1602⟩,(R (R Z2680 u120 120) u124 124),(R Z4104 u112 112)⟩,⟨⟨Z921,(R Z5385 u112 112),Z921,Z921⟩,⟨Z1885,(R (R (R Z7793 u30 30) u54 54) u64 64),Z1885,Z1885⟩,(R u45 Z3117 45),Z4442⟩⟩,⟨⟨⟨Z159,Z4802,Z159,Z159⟩,⟨(R u87 Z1197 87),(R (R Z6774 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u107 Z2228 107),Z3574⟩,⟨⟨Z354,Z5012,Z354,Z354⟩,⟨(R u27 Z1372 27),(R (R (R Z7328 u16 16) u54 54) u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u113 Z2512 113),Z3868⟩,⟨⟨(R Z613 u80 80),Z5202,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1655,(R Z7525 u28 28),Z1655,Z1655⟩,Z2787,(R Z4166 u78 78)⟩,⟨⟨(R Z986 u91 91),(R Z5494 u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,Z2015,(R (R Z3234 u59 59) u64 64),Z4529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4572 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,Z5708,Z1037,Z1037⟩,Z2056,Z3325⟩,⟨⟨Z187,Z4870,Z187,Z187⟩,⟨Z1238,(R (R (R Z6928 u16 16) u54 54) u80 80),Z1238,Z1238⟩,(R u43 Z2249 43),Z3654⟩,⟨⟨Z460,(R Z5073 u78 78),Z460,Z460⟩,⟨(R Z1491 u30 30),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2555 113),Z4000⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5272 u112 112),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u38 Z1742 38),(R Z7666 u64 64),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u62 (R u60 Z2947 60) 62),Z4262⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4740,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R Z5756 u112 112),Z1101,Z1101⟩,(R (R Z2097 u102 102) u112 112),Z3454⟩,⟨⟨Z261,Z4922,Z261,Z261⟩,⟨(R Z1306 u91 91),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2316 109),Z3739⟩,⟨⟨(R Z506 u78 78),(R Z5116 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1572,Z1572⟩,(R u60 (R u56 Z2633 56) 60),Z4072⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5347 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R (R Z7740 u28 28) u30 30) u64 64),Z1837,Z1837⟩,(R (R Z3047 u91 91) u124 124),Z4328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z6277 u16 16) u54 54) u80 80),(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2204,Z3506⟩,⟨⟨Z331,Z4981,Z331,Z331⟩,⟨Z1345,(R (R Z7295 u16 16) u80 80),Z1345,Z1345⟩,(R u109 (R u107 Z2421 107) 109),Z3831⟩,⟨⟨(R u107 Z556 107),(R (R Z5152 u78 78) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1612 87),(R (R Z7452 u28 28) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2712 113),(R Z4125 u78 78)⟩,⟨⟨Z926,Z5432,Z926,Z926⟩,⟨Z1889,(R Z7836 u64 64),Z1889,Z1889⟩,(R u109 Z3145 109),Z4447⟩⟩,⟨⟨⟨Z166,Z4828,Z166,Z166⟩,⟨Z1212,Z6781,Z1212,Z1212⟩,(R u107 Z2233 107),Z3589⟩,⟨⟨(R Z375 u16 16),Z5020,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R Z7335 u16 16) u80 80),(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,(R u113 Z2516 113),Z3876⟩,⟨⟨(R Z617 u80 80),Z5216,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1664,(R Z7545 u64 64),Z1664,Z1664⟩,(R u87 Z2833 87),(R Z4186 u78 78)⟩,⟨⟨Z993,Z5601,Z993,Z993⟩,Z2021,Z3239,(R Z4534 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5716,Z1042,Z1042⟩,(R u38 Z2060 38),Z3352⟩,⟨⟨(R u1 Z195 1),(R Z4889 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1253 u120 120),(R Z6961 u28 28),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u107 Z2270 107),Z3677⟩,⟨⟨Z472,(R Z5079 u78 78),Z472,Z472⟩,⟨Z1515,(R (R (R (R Z7366 u16 16) u30 30) u54 54) u80 80),Z1515,Z1515⟩,(R u49 Z2578 49),Z4011⟩,⟨⟨(R Z746 u16 16),Z5302,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1780 u102 102),(R (R Z7684 u54 54) u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u62 (R u60 Z2959 60) 62),Z4286⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4746 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5778,Z1129,Z1129⟩,(R u45 (R u43 Z2103 43) 45),Z3460⟩,⟨⟨Z276,Z4931,Z276,Z276⟩,⟨Z1317,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1317,Z1317⟩,(R u109 Z2324 109),Z3760⟩,⟨⟨(R Z510 u78 78),(R Z5121 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1579 27),(R (R (R (R Z7394 u16 16) u54 54) u64 64) u80 80),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u56 Z2647 56),Z4084⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5368 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,(R (R Z7764 u28 28) u54 54),Z1856,Z1856⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4779 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),(R (R Z6597 u30 30) u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2211 43),Z3553⟩,⟨⟨Z335,(R Z4986 u112 112),Z335,Z335⟩,⟨Z1351,(R (R Z7305 u16 16) u80 80),Z1351,Z1351⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3858⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5178 u78 78) u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1625,(R (R Z7460 u30 30) u64 64),Z1625,Z1625⟩,(R u113 Z2719 113),(R Z4138 u78 78)⟩,⟨⟨Z930,Z5442,Z930,Z930⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z7848 u64 64),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R Z3153 u126 126),Z4465⟩⟩,⟨⟨⟨Z175,Z4837,Z175,Z175⟩,⟨(R u56 Z1216 56),Z6824,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u107 Z2237 107),Z3614⟩,⟨⟨Z398,(R Z5037 u112 112),Z398,Z398⟩,⟨Z1456,(R (R Z7341 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2521 113),Z3880⟩,⟨⟨(R u45 Z628 45),Z5237,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1673,(R (R Z7563 u54 54) u64 64),Z1673,Z1673⟩,(R u56 Z2859 56),Z4204⟩,⟨⟨Z1001,Z5608,Z1001,Z1001⟩,Z2043,Z3261,Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4564,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1020,(R Z5620 u112 112),Z1020,Z1020⟩,Z2049,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨Z180,Z4858,Z180,Z180⟩,⟨(R u56 Z1221 56),Z6876,(R u56 Z1221 56),(R u56 Z1221 56)⟩,Z2242,Z3619⟩,⟨⟨(R u1 Z414 1),(R Z5060 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1465 u124 124),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2532 49),Z3885⟩,⟨⟨(R u109 Z659 109),Z5246,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7644 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R u56 (R Z2866 u54 54) 56) u64 64),Z4228⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5732,Z1076,Z1076⟩,(R u56 (R u38 Z2065 38) 56),Z3412⟩,⟨⟨(R u65 Z231 65),(R Z4906 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1279,(R Z6999 u28 28),Z1279,Z1279⟩,(R u45 Z2307 45),Z3710⟩,⟨⟨Z488,(R Z5089 u78 78),Z488,Z488⟩,⟨Z1550,(R (R Z7372 u16 16) u80 80),Z1550,Z1550⟩,(R u113 Z2604 113),Z4028⟩,⟨⟨(R Z772 u80 80),Z5318,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u43 Z1802 43),(R Z7697 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2992,(R Z4295 u112 112)⟩⟩,⟨⟨⟨Z87,(R Z4757 u78 78),Z87,Z87⟩,⟨Z1139,(R Z5810 u112 112),Z1139,Z1139⟩,(R u109 (R u107 Z2141 107) 109),Z3467⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4947 u112 112),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1335,(R Z7255 u28 28),Z1335,Z1335⟩,(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126),Z3765⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z5141 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1591 27),(R Z7413 u28 28),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R (R Z2676 u120 120) u124 124),(R Z4101 u112 112)⟩,⟨⟨Z907,(R Z5377 u112 112),Z907,Z907⟩,⟨Z1875,(R (R Z7786 u30 30) u64 64),Z1875,Z1875⟩,(R u62 (R u45 Z3111 45) 62),Z4433⟩⟩,⟨⟨⟨Z146,Z4793,Z146,Z146⟩,⟨(R u87 Z1193 87),(R (R Z6700 u54 54) u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R (R u43 Z2225 43) u59 59),Z3569⟩,⟨⟨(R u87 Z346 87),Z5006,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1357,(R (R Z7318 u16 16) u80 80),Z1357,Z1357⟩,(R u113 Z2509 113),Z3863⟩,⟨⟨Z607,Z5197,Z607,Z607⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z7488 u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z4148 u78 78)⟩,⟨⟨Z936,Z5463,Z936,Z936⟩,(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u54 54) 62) u64 64),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4569 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z5638 u112 112),Z1032,Z1032⟩,(R u38 Z2053 38),Z3322⟩,⟨⟨Z184,(R Z4863 u112 112),Z184,Z184⟩,⟨(R u87 Z1232 87),(R Z6883 u64 64),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u43 Z2246 43),Z3641⟩,⟨⟨(R u65 Z449 65),(R Z5067 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1488 u30 30),(R (R (R Z7357 u16 16) u28 28) u80 80),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2552 113),Z3988⟩,⟨⟨(R Z665 u78 78),(R Z5263 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7656 u30 30) u54 54),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2934 113),(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z5746 u112 112),Z1095,Z1095⟩,(R u56 Z2069 56),Z3437⟩,⟨⟨Z249,(R Z4915 u78 78),Z249,Z249⟩,⟨(R Z1302 u91 91),(R Z7012 u54 54),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u45 Z2311 45),Z3719⟩,⟨⟨Z500,(R Z5096 u78 78),Z500,Z500⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z7377 u16 16) u80 80),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u113 Z2616 113),Z4056⟩,⟨⟨Z776,Z5341,Z776,Z776⟩,⟨(R u107 Z1818 107),(R (R Z7733 u28 28) u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2998 u124 124) u126 126),Z4325⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4762 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R (R Z6261 u16 16) u80 80),Z1144,Z1144⟩,(R Z2178 u46 46),Z3498⟩,⟨⟨Z315,(R Z4961 u112 112),Z315,Z315⟩,⟨Z1341,(R Z7282 u64 64),Z1341,Z1341⟩,(R u45 (R u43 Z2395 43) 45),Z3828⟩,⟨⟨(R u107 Z545 107),(R Z5148 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1606 87),(R (R Z7444 u28 28) u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2699 49),Z4120⟩,⟨⟨Z922,(R Z5403 u112 112),Z922,Z922⟩,⟨Z1886,(R (R Z7796 u30 30) u64 64),Z1886,Z1886⟩,(R u45 Z3121 45),Z4444⟩⟩,⟨⟨⟨Z160,Z4807,Z160,Z160⟩,⟨(R u87 Z1198 87),(R (R Z6777 u16 16) u80 80),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u107 Z2229 107),Z3575⟩,⟨⟨Z359,Z5014,Z359,Z359⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,(R u113 Z2513 113),Z3873⟩,⟨⟨(R Z614 u80 80),(R Z5203 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1658,(R Z7526 u28 28),Z1658,Z1658⟩,(R u56 Z2795 56),(R Z4168 u78 78)⟩,⟨⟨Z989,(R Z5502 u112 112),Z989,Z989⟩,Z2017,(R (R Z3236 u59 59) u64 64),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4588,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z5710,Z1038,Z1038⟩,(R u56 Z2057 56),Z3328⟩,⟨⟨Z188,(R Z4871 u112 112),Z188,Z188⟩,⟨Z1239,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1239,Z1239⟩,(R u60 (R u43 Z2250 43) 60),Z3656⟩,⟨⟨Z466,(R Z5075 u78 78),Z466,Z466⟩,⟨Z1497,(R (R (R Z7362 u16 16) u30 30) u80 80),Z1497,Z1497⟩,(R u113 Z2556 113),Z4006⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5280 u112 112),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1755,(R Z7678 u54 54),Z1755,Z1755⟩,(R u60 Z2950 60),Z4269⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z5768,Z1107,Z1107⟩,(R (R (R Z2099 u102 102) u112 112) u120 120),Z3455⟩,⟨⟨(R u38 Z262 38),Z4924,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1307,(R Z7081 u64 64),Z1307,Z1307⟩,(R u109 Z2317 109),Z3756⟩,⟨⟨(R Z507 u78 78),(R Z5117 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1573 27),(R (R Z7390 u16 16) u80 80),(R u27 Z1573 27),(R u27 Z1573 27)⟩,(R u60 (R u56 Z2639 56) 60),Z4078⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5363,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R Z7743 u28 28),Z1847,Z1847⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4344⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1178 87),(R (R Z6285 u16 16) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2205,Z3521⟩,⟨⟨(R u87 Z332 87),Z4982,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1346,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1346,Z1346⟩,(R (R Z2456 u46 46) u64 64),Z3833⟩,⟨⟨(R Z559 u91 91),(R Z5159 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1613 87),(R Z7453 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2713 113),(R Z4126 u78 78)⟩,⟨⟨Z927,Z5436,Z927,Z927⟩,⟨Z1890,(R (R Z7839 u54 54) u64 64),Z1890,Z1890⟩,(R u109 Z3147 109),Z4448⟩⟩,⟨⟨⟨Z167,Z4829,Z167,Z167⟩,⟨Z1213,Z6788,Z1213,Z1213⟩,(R u107 Z2234 107),Z3591⟩,⟨⟨(R Z377 u16 16),Z5023,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1450,(R (R Z7337 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2517 113),Z3877⟩,⟨⟨Z618,(R Z5217 u112 112),Z618,Z618⟩,⟨Z1666,Z7552,Z1666,Z1666⟩,(R Z2834 u120 120),(R Z4188 u78 78)⟩,⟨⟨Z995,Z5602,Z995,Z995⟩,Z2032,Z3241,(R Z4536 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4656 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1065 u23 23),Z5718,(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u56 (R u38 Z2061 38) 56),Z3357⟩,⟨⟨(R u1 Z200 1),Z4893,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z6972 u28 28),Z1254,Z1254⟩,(R u107 Z2272 107),Z3680⟩,⟨⟨Z475,(R Z5081 u78 78),Z475,Z475⟩,⟨Z1516,(R (R (R Z7367 u16 16) u30 30) u80 80),Z1516,Z1516⟩,(R u49 Z2579 49),Z4012⟩,⟨⟨(R Z747 u16 16),(R Z5306 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1782 u102 102),(R Z7687 u64 64),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u60 Z2961 60),Z4288⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4751 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,(R Z5782 u112 112),Z1130,Z1130⟩,(R u45 (R u43 Z2114 43) 45),Z3462⟩,⟨⟨Z285,(R Z4932 u112 112),Z285,Z285⟩,⟨Z1327,(R Z7192 u28 28),Z1327,Z1327⟩,(R u109 Z2325 109),Z3761⟩,⟨⟨(R Z511 u78 78),(R (R Z5122 u78 78) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1582,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1582,Z1582⟩,(R u60 Z2648 60),Z4088⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5372,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,(R (R (R Z7765 u28 28) u54 54) u64 64),Z1859,Z1859⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z4426⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4784,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1187 87),Z6622,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2212 43),Z3555⟩,⟨⟨(R u87 Z336 87),Z4990,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1353,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1353,Z1353⟩,(R u49 Z2505 49),Z3859⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5182 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z7467 u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2720 113),(R Z4139 u78 78)⟩,⟨⟨Z931,Z5455,Z931,Z931⟩,⟨(R u45 Z1904 45),(R (R Z7851 u54 54) u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64),Z4466⟩⟩,⟨⟨⟨Z176,Z4849,Z176,Z176⟩,⟨(R u56 Z1217 56),(R (R Z6839 u28 28) u30 30),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u107 Z2238 107),Z3615⟩,⟨⟨(R Z400 u80 80),(R Z5042 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨(R u45 Z631 45),Z5238,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1674 u80 80),(R Z7568 u28 28),(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R (R u56 (R Z2861 u54 54) 56) u64 64),Z4212⟩,⟨⟨Z1002,Z5610,Z1002,Z1002⟩,Z2044,Z3262,Z4553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4565,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,Z5624,Z1024,Z1024⟩,(R u38 Z2050 38),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩,⟨⟨Z181,Z4859,Z181,Z181⟩,⟨(R u87 Z1228 87),(R Z6877 u64 64),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u43 Z2243 43),Z3620⟩,⟨⟨(R u65 Z437 65),(R Z5062 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),Z1466,Z1466⟩,(R u113 Z2549 113),Z3886⟩,⟨⟨(R u109 Z660 109),Z5258,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7646 u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2902 49),Z4230⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4706 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1082 87),(R Z5733 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u56 Z2066 56),Z3432⟩,⟨⟨(R u65 Z232 65),(R Z4908 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R (R Z7005 u30 30) u54 54),Z1286,Z1286⟩,(R u45 Z2308 45),Z3713⟩,⟨⟨Z489,(R Z5091 u78 78),Z489,Z489⟩,⟨Z1556,(R (R (R Z7373 u16 16) u54 54) u80 80),Z1556,Z1556⟩,(R u113 Z2605 113),(R Z4030 u112 112)⟩,⟨⟨(R Z773 u80 80),Z5321,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u43 Z1804 43),(R Z7703 u30 30),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R (R Z2993 u124 124) u126 126),(R Z4296 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4758 u78 78),Z88,Z88⟩,⟨Z1141,(R Z5838 u112 112),Z1141,Z1141⟩,Z2155,Z3488⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4953,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1336,(R (R Z7256 u28 28) u64 64),Z1336,Z1336⟩,(R u45 (R u43 Z2383 43) 45),Z3769⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5142 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u87 Z1600 87),(R Z7424 u28 28),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2678 u124 124),(R Z4102 u112 112)⟩,⟨⟨Z908,Z5381,Z908,Z908⟩,⟨Z1876,(R Z7789 u30 30),Z1876,Z1876⟩,(R u62 (R u45 Z3113 45) 62),Z4434⟩⟩,⟨⟨⟨Z152,(R Z4794 u112 112),Z152,Z152⟩,⟨(R u87 Z1195 87),(R (R Z6767 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u107 Z2226 107),Z3570⟩,⟨⟨Z348,(R Z5007 u112 112),Z348,Z348⟩,⟨Z1359,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1359,Z1359⟩,(R u113 Z2510 113),Z3864⟩,⟨⟨Z611,Z5199,Z611,Z611⟩,⟨Z1652,(R Z7502 u28 28),Z1652,Z1652⟩,(R (R Z2785 u102 102) u126 126),(R Z4156 u78 78)⟩,⟨⟨(R Z959 u23 23),(R Z5476 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,(R (R (R u38 Z1968 38) u46 46) u54 54),Z3211,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4570 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,Z5642,Z1034,Z1034⟩,Z2054,Z3323⟩,⟨⟨Z185,Z4867,Z185,Z185⟩,⟨(R u87 Z1233 87),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u43 Z2247 43),Z3642⟩,⟨⟨Z455,(R (R Z5068 u78 78) u112 112),Z455,Z455⟩,⟨(R Z1489 u30 30),(R (R (R (R Z7358 u16 16) u28 28) u54 54) u80 80),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2553 113),Z3997⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5267,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7658 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2937 113),Z4254⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4736,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,Z5754,Z1096,Z1096⟩,Z2082,Z3451⟩,⟨⟨Z255,(R (R Z4916 u78 78) u112 112),Z255,Z255⟩,⟨(R Z1304 u91 91),(R (R Z7033 u54 54) u64 64),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R (R u45 Z2312 45) u46 46),Z3722⟩,⟨⟨Z501,(R (R Z5097 u78 78) u112 112),Z501,Z501⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z7383 u16 16) u80 80),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u113 Z2617 113),Z4060⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5343,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),(R (R (R Z7737 u28 28) u30 30) u54 54),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u107 Z3037 107),Z4326⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4763 u78 78) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1145,(R (R Z6265 u16 16) u80 80),Z1145,Z1145⟩,Z2202,Z3500⟩,⟨⟨Z328,Z4965,Z328,Z328⟩,⟨Z1343,(R (R Z7289 u54 54) u64 64),Z1343,Z1343⟩,(R u109 (R u107 Z2419 107) 109),Z3829⟩,⟨⟨(R u107 Z547 107),(R Z5150 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1607 87),(R Z7448 u28 28),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u49 Z2700 49),(R Z4122 u78 78)⟩,⟨⟨Z923,Z5407,Z923,Z923⟩,⟨Z1887,(R Z7811 u64 64),Z1887,Z1887⟩,(R u45 Z3125 45),Z4445⟩⟩,⟨⟨⟨Z161,(R Z4808 u112 112),Z161,Z161⟩,⟨(R u87 Z1199 87),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u107 Z2230 107),Z3578⟩,⟨⟨Z365,Z5015,Z365,Z365⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,(R u113 Z2514 113),Z3874⟩,⟨⟨Z615,Z5209,Z615,Z615⟩,⟨Z1660,(R Z7537 u30 30),Z1660,Z1660⟩,(R u87 Z2828 87),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z990,Z5598,Z990,Z990⟩,Z2018,(R Z3237 u59 59),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1040,Z5711,Z1040,Z1040⟩,Z2058,Z3337⟩,⟨⟨Z189,Z4883,Z189,Z189⟩,⟨Z1241,(R Z6936 u28 28),Z1241,Z1241⟩,(R u43 Z2251 43),Z3672⟩,⟨⟨Z470,(R Z5077 u78 78),Z470,Z470⟩,⟨Z1513,(R (R (R Z7364 u16 16) u30 30) u80 80),Z1513,Z1513⟩,(R u113 Z2557 113),Z4008⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z5293 u112 112),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1771,Z7680,Z1771,Z1771⟩,(R u62 (R u60 Z2957 60) 62),Z4271⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4742,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1121 u30 30) u54 54),(R Z5769 u112 112),(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,(R (R Z2100 u112 112) u120 120),Z3456⟩,⟨⟨(R u38 Z263 38),Z4926,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1315,(R (R Z7173 u16 16) u80 80),Z1315,Z1315⟩,(R u109 Z2320 109),Z3758⟩,⟨⟨(R Z508 u78 78),(R Z5118 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1575,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1575,Z1575⟩,(R u60 (R u56 Z2645 56) 60),Z4080⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5364,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z7754 u28 28),Z1849,Z1849⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z4348⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1180 87),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2206,Z3525⟩,⟨⟨Z333,Z4984,Z333,Z333⟩,⟨Z1349,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1349,Z1349⟩,(R (R Z2457 u16 16) u46 46),Z3837⟩,⟨⟨Z565,(R (R Z5160 u78 78) u112 112),Z565,Z565⟩,⟨Z1614,(R (R Z7457 u30 30) u54 54),Z1614,Z1614⟩,(R u113 Z2714 113),(R Z4130 u78 78)⟩,⟨⟨Z928,Z5437,Z928,Z928⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z7842 u64 64),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u109 Z3150 109),(R Z4450 u112 112)⟩⟩,⟨⟨⟨Z172,Z4832,Z172,Z172⟩,⟨(R u56 Z1214 56),Z6794,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u107 Z2235 107),Z3596⟩,⟨⟨Z383,(R Z5024 u112 112),Z383,Z383⟩,⟨Z1451,(R (R Z7338 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2518 113),Z3878⟩,⟨⟨(R u45 Z622 45),Z5221,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1669,Z7559,Z1669,Z1669⟩,(R u56 Z2847 56),Z4190⟩,⟨⟨Z996,(R Z5603 u112 112),Z996,Z996⟩,Z2038,Z3242,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1070 87),Z5719,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u38 Z2062 38),Z3392⟩,⟨⟨(R u1 Z207 1),(R Z4897 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u27 Z1255 27),(R Z6978 u54 54),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u107 Z2277 107),Z3684⟩,⟨⟨Z477,(R Z5082 u78 78),Z477,Z477⟩,⟨Z1518,(R (R (R Z7368 u16 16) u30 30) u80 80),Z1518,Z1518⟩,(R u49 Z2588 49),Z4016⟩,⟨⟨(R Z748 u16 16),Z5314,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R (R Z7688 u28 28) u30 30),Z1784,Z1784⟩,(R u60 Z2962 60),Z4292⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4752 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1132,(R Z5797 u112 112),Z1132,Z1132⟩,(R u109 (R u107 Z2129 107) 109),Z3463⟩,⟨⟨(R Z294 u78 78),Z4937,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1328 u28 28) u30 30),Z7225,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,(R u109 Z2326 109),Z3762⟩,⟨⟨Z512,(R Z5126 u78 78),Z512,Z512⟩,⟨(R u27 Z1584 27),Z7399,(R u27 Z1584 27),(R u27 Z1584 27)⟩,Z2664,Z4096⟩,⟨⟨Z894,Z5373,Z894,Z894⟩,⟨Z1862,(R (R Z7768 u28 28) u64 64),Z1862,Z1862⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4428⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4786,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1188 87),Z6624,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2214 43),Z3559⟩,⟨⟨(R u87 Z340 87),Z5002,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1354,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1354,Z1354⟩,(R u113 Z2506 113),Z3860⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5186 u78 78) u112 112),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z7474,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4140 u78 78)⟩,⟨⟨Z932,Z5457,Z932,Z932⟩,⟨(R Z1939 u102 102),(R Z7852 u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64),Z4467⟩⟩,⟨⟨⟨Z177,Z4850,Z177,Z177⟩,⟨Z1218,(R Z6854 u30 30),Z1218,Z1218⟩,(R u107 Z2239 107),Z3616⟩,⟨⟨(R Z403 u80 80),Z5046,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z7343 u16 16) u28 28) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u49 Z2525 49),Z3882⟩,⟨⟨(R u45 Z633 45),Z5240,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1675 u80 80),(R (R Z7604 u30 30) u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R (R u56 (R Z2862 u54 54) 56) u64 64),Z4213⟩,⟨⟨Z1005,Z5611,Z1005,Z1005⟩,Z2046,Z3263,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,(R Z5633 u112 112),Z1027,Z1027⟩,(R u38 Z2051 38),Z3317⟩,⟨⟨Z182,Z4861,Z182,Z182⟩,⟨(R u87 Z1229 87),(R Z6879 u54 54),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u43 Z2244 43),Z3632⟩,⟨⟨(R u65 Z440 65),(R Z5063 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1477,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1477,Z1477⟩,(R u113 Z2550 113),Z3974⟩,⟨⟨(R u109 Z663 109),Z5259,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7647 u28 28),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2916 u59 59),Z4232⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4708 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1083 87),(R Z5738 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2067,Z3433⟩,⟨⟨(R u65 Z233 65),(R Z4910 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z7007 u30 30),Z1287,Z1287⟩,(R u45 Z2309 45),Z3715⟩,⟨⟨Z495,(R Z5093 u78 78),Z495,Z495⟩,⟨(R Z1566 u78 78),(R (R Z7374 u16 16) u80 80),(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u113 Z2613 113),(R Z4032 u112 112)⟩,⟨⟨(R Z774 u80 80),(R Z5322 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1807,(R (R Z7704 u30 30) u64 64),Z1807,Z1807⟩,(R (R Z2994 u124 124) u126 126),Z4317⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4759 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,(R Z5856 u112 112),Z1142,Z1142⟩,Z2175,Z3489⟩,⟨⟨Z300,Z4955,Z300,Z300⟩,⟨Z1337,(R Z7263 u30 30),Z1337,Z1337⟩,(R u45 (R u43 Z2393 43) 45),Z3773⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z5143 u78 78) u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1601,Z7429,Z1601,Z1601⟩,(R (R Z2679 u120 120) u124 124),(R Z4103 u112 112)⟩,⟨⟨Z920,Z5384,Z920,Z920⟩,⟨Z1884,(R (R Z7792 u30 30) u54 54),Z1884,Z1884⟩,(R u62 (R u45 Z3115 45) 62),Z4435⟩⟩,⟨⟨⟨Z158,Z4800,Z158,Z158⟩,⟨(R u87 Z1196 87),(R (R Z6773 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u107 Z2227 107),Z3572⟩,⟨⟨Z353,Z5011,Z353,Z353⟩,⟨(R u27 Z1371 27),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨(R Z612 u80 80),Z5201,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1653,Z7507,Z1653,Z1653⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z4164 u78 78)⟩,⟨⟨(R u87 Z968 87),(R Z5489 u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R Z3232 u59 59) u64 64),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4571 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1036,(R Z5646 u112 112),Z1036,Z1036⟩,(R u56 Z2055 56),Z3324⟩,⟨⟨Z186,Z4869,Z186,Z186⟩,⟨(R u87 Z1235 87),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u60 (R u43 Z2248 43) 60),Z3649⟩,⟨⟨Z459,(R Z5072 u78 78),Z459,Z459⟩,⟨(R Z1490 u30 30),(R (R (R Z7360 u16 16) u28 28) u80 80),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2554 113),Z3998⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5271,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1731,(R (R Z7659 u30 30) u64 64),Z1731,Z1731⟩,Z2946,Z4256⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z5755,Z1098,Z1098⟩,(R (R (R Z2096 u102 102) u112 112) u120 120),Z3452⟩,⟨⟨(R u38 Z256 38),(R Z4920 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1305,(R (R Z7062 u16 16) u80 80),Z1305,Z1305⟩,(R u109 Z2315 109),Z3733⟩,⟨⟨Z505,(R Z5101 u78 78),Z505,Z505⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (R Z7384 u16 16) u54 54) u80 80),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,Z2628,Z4070⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5346,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z7739 u28 28) u30 30),Z1833,Z1833⟩,(R u107 Z3042 107),Z4327⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4767 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1147,(R (R Z6273 u16 16) u80 80),Z1147,Z1147⟩,Z2203,Z3505⟩,⟨⟨(R u87 Z329 87),Z4980,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1344,(R Z7292 u64 64),Z1344,Z1344⟩,(R u109 (R u107 Z2420 107) 109),Z3830⟩,⟨⟨(R u107 Z551 107),(R Z5151 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1608,(R Z7451 u28 28),Z1608,Z1608⟩,(R u113 Z2708 113),(R Z4124 u78 78)⟩,⟨⟨Z924,(R Z5411 u112 112),Z924,Z924⟩,⟨Z1888,(R (R Z7829 u54 54) u64 64),Z1888,Z1888⟩,(R u109 Z3143 109),Z4446⟩⟩,⟨⟨⟨Z164,Z4827,Z164,Z164⟩,⟨Z1201,Z6779,Z1201,Z1201⟩,(R u107 Z2232 107),Z3579⟩,⟨⟨Z372,(R Z5016 u112 112),Z372,Z372⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R Z7334 u16 16) u30 30) u80 80),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,(R u113 Z2515 113),Z3875⟩,⟨⟨(R Z616 u80 80),Z5211,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1662,(R (R Z7538 u30 30) u64 64),Z1662,Z1662⟩,(R u87 Z2831 87),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z992,Z5599,Z992,Z992⟩,Z2020,Z3238,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4604 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R Z5712 u112 112),Z1041,Z1041⟩,(R u56 Z2059 56),Z3351⟩,⟨⟨Z194,(R Z4884 u112 112),Z194,Z194⟩,⟨Z1244,(R Z6945 u64 64),Z1244,Z1244⟩,(R u60 (R u43 Z2252 43) 60),Z3675⟩,⟨⟨Z471,(R Z5078 u78 78),Z471,Z471⟩,⟨Z1514,(R (R (R Z7365 u16 16) u30 30) u80 80),Z1514,Z1514⟩,(R u113 Z2558 113),Z4009⟩,⟨⟨Z724,(R Z5298 u112 112),Z724,Z724⟩,⟨Z1772,(R Z7681 u64 64),Z1772,Z1772⟩,(R u62 (R u60 Z2958 60) 62),Z4280⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,(R Z5774 u112 112),Z1126,Z1126⟩,(R (R (R Z2101 u102 102) u112 112) u120 120),Z3458⟩,⟨⟨(R u38 Z267 38),Z4927,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1316,(R (R Z7186 u16 16) u80 80),Z1316,Z1316⟩,(R u109 Z2321 109),Z3759⟩,⟨⟨Z509,(R Z5120 u78 78),Z509,Z509⟩,⟨(R u27 Z1578 27),(R (R (R Z7393 u16 16) u54 54) u80 80),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u60 (R u56 Z2646 56) 60),Z4082⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5367,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R (R Z7762 u28 28) u64 64),Z1853,Z1853⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4778,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1184 87),(R Z6577 u30 30),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u43 Z2210 43),Z3531⟩,⟨⟨(R u87 Z334 87),Z4985,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1350,(R (R Z7300 u16 16) u80 80),Z1350,Z1350⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3854⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5173 u78 78) u112 112),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1618 87),(R Z7459 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2718 113),(R Z4137 u78 78)⟩,⟨⟨Z929,(R Z5438 u112 112),Z929,Z929⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z7845 u54 54) u64 64),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,(R u109 Z3151 109),(R Z4452 u112 112)⟩⟩,⟨⟨⟨Z173,(R Z4833 u112 112),Z173,Z173⟩,⟨Z1215,Z6801,Z1215,Z1215⟩,(R u107 Z2236 107),Z3613⟩,⟨⟨Z386,Z5036,Z386,Z386⟩,⟨Z1453,(R (R (R Z7339 u16 16) u54 54) u80 80),Z1453,Z1453⟩,(R u113 Z2519 113),Z3879⟩,⟨⟨(R u45 Z627 45),Z5236,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1672 u80 80),(R Z7560 u64 64),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u56 Z2850 56),Z4192⟩,⟨⟨Z999,Z5607,Z999,Z999⟩,Z2041,Z3260,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4674 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1071 87),(R Z5720 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u56 (R u38 Z2063 38) 56),Z3395⟩,⟨⟨(R u65 Z221 65),(R Z4904 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1258 27),(R (R Z6992 u28 28) u30 30),(R u27 Z1258 27),(R u27 Z1258 27)⟩,(R u45 Z2303 45),Z3686⟩,⟨⟨Z478,(R (R Z5083 u78 78) u112 112),Z478,Z478⟩,⟨Z1546,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z1546,Z1546⟩,(R u113 Z2602 113),Z4024⟩,⟨⟨(R Z749 u16 16),Z5316,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z7695 u28 28),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u62 Z2965 62),(R Z4293 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4753 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1136,(R Z5802 u112 112),Z1136,Z1136⟩,(R u109 (R u107 Z2139 107) 109),Z3464⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4941,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z7238 u28 28),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u109 Z2327 109),Z3763⟩,⟨⟨(R u43 Z519 43),(R Z5138 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1585 27),(R Z7401 u28 28),(R u27 Z1585 27),(R u27 Z1585 27)⟩,Z2670,Z4098⟩,⟨⟨Z904,Z5375,Z904,Z904⟩,⟨Z1869,(R Z7771 u30 30),Z1869,Z1869⟩,Z3105,Z4430⟩⟩,⟨⟨⟨Z139,Z4788,Z139,Z139⟩,⟨(R u87 Z1190 87),(R Z6657 u54 54),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2216 43),Z3560⟩,⟨⟨Z341,Z5003,Z341,Z341⟩,⟨Z1355,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1355,Z1355⟩,(R u113 Z2507 113),Z3861⟩,⟨⟨Z594,Z5193,Z594,Z594⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7478 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R (R Z2782 u120 120) u126 126),(R Z4145 u78 78)⟩,⟨⟨Z933,Z5458,Z933,Z933⟩,(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u54 54) 62) u64 64),Z4468⟩⟩,⟨⟨⟨Z178,Z4853,Z178,Z178⟩,⟨(R u56 Z1219 56),(R Z6862 u64 64),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u107 Z2240 107),Z3617⟩,⟨⟨(R Z404 u80 80),(R Z5050 u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u49 Z2530 49),Z3883⟩,⟨⟨(R u45 Z634 45),Z5241,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1676 u80 80),(R (R Z7629 u54 54) u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R (R u56 (R Z2864 u54 54) 56) u64 64),Z4215⟩,⟨⟨Z1008,(R Z5612 u112 112),Z1008,Z1008⟩,Z2047,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),Z4555⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22855 ok22855)
