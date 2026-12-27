import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 12550627467) (lf 918828892184739864) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 127557510103144) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 97867272749106) (lf 6778560549) (lf 6778560549))) (node (node (lf 40134926016521) (lf 105557613084700) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 864793387331960860) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 116011228954686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413930598604) (lf 9003074047650059616292) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828891648401540) (lf 954870335869190202) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130854635782286) (lf 1135009372222488634) (lf 130854635782286) (lf 130854635782286)) (node (lf 5436465229) (lf 7674647250169005228040) (lf 5436465229) (lf 5436465229)) (node (lf 9298262528114529304756) (lf 8781695112063214223410) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29138736029715) (lf 9297915697060171284496) (lf 29138736029715) (lf 29138736029715)) (node (lf 3825541145) (lf 7822347334334842257472) (lf 3825541145) (lf 3825541145)) (node (lf 729113) (lf 87970862792724) (lf 729113) (lf 729113)) (lf 3162371))) (node (node (node (lf 1204363) (lf 810737552788455440) (lf 1204363) (lf 1204363)) (node (lf 104463940632718) (lf 7600896311467144855576) (lf 104463940632718) (lf 104463940632718)) (node (lf 7822338331541218279556) (lf 950352991003951142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 129754989854828) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325701) (lf 878304193193394216) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919873962120) (lf 1144024264971190300) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162573) (lf 1062977069569114216) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718415) (lf 9002812842170206535722) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171595) (lf 1135012667535654947) (lf 1171595) (lf 1171595)) (node (lf 837768498751226002) (lf 1144030865128407124) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 663569) (lf 9002947931467330224136) (lf 663569) (lf 663569)) (node (lf 2056315) (lf 1098992666072973368) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190661) (lf 9297969740255699828752) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001394393267) (lf 950349690455752712) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056413) (lf 1062930883168043028) (lf 2056413) (lf 2056413)) (lf 3195149))) (node (node (node (lf 10000343173) (lf 107213927677976) (lf 10000343173) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 9298086838244058185752) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 950363986388828202) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 6567806592340562624548) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 116561320181844) (lf 2885804043) (lf 2885804043)) (node (lf 12550758539) (lf 1135001675372658728) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 7674485120582419595272) (lf 121510062301325) (lf 121510062301325)) (node (lf 59380607877168) (lf 130849266139184) (lf 59380607877168) (lf 59380607877168))) (node (node (lf 44533509398537) (lf 1144027568137027662) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996995749) (lf 7822320306140008218676) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 6567779557548658819084) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 1098992670905106512) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237139) (lf 9298059812248247402512) (lf 1237139) (lf 1237139)) (node (lf 139100905971885) (lf 116009215311886) (lf 139100905971885) (lf 139100905971885)) (node (lf 827459) (lf 8781532965983954173972) (lf 827459) (lf 827459)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 954870333587488792) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 102266124582940) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 950367285460631602) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8781451909986754379812) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 954870335466537012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062952877763674252) (lf 7822338313941447966760) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 495439944778039310) (lf 738665109437841416) (lf 495439944778039310) (lf 495439944778039310)) (node (lf 13724904574675183108148) (lf 1071984262045827120) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7674566190327676371080) (lf 756683904920027152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825623079) (lf 7822320309438543102010) (lf 3825623079) (lf 3825623079)) (node (lf 531473140044840982) (lf 87970460073998) (lf 531473140044840982) (lf 531473140044840982)) (lf 9335178535360133824700)) (node (node (lf 119307280490633) (lf 927825091356753944) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325179) (lf 116011094409236) (lf 17114325179) (lf 17114325179)) (node (lf 1892515) (lf 91270202916902) (lf 1892515) (lf 1892515)) (lf 3277113)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 1946320908) (lf 1144008873553674264) (lf 1946320908) (lf 1946320908)) (node (lf 46734412161093) (lf 950350791846445092) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 12617777208) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 113262784528412) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 954865381221548060) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 129756533588076) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 936839987327270950) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1215980696489771014) (lf 1135014320964337722) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3288670225) (lf 927847087897952320) (lf 3288670225) (lf 3288670225)) (node (lf 44535523123217) (lf 1044909887320424456) (lf 44535523123217) (lf 44535523123217)) (node (lf 974951) (lf 104466221613112) (lf 974951) (lf 974951))) (node (node (lf 15944596496389) (lf 864785696119324688) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953443865) (lf 9372081002112122585152) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 6567779561946705330196) (lf 14564368537) (lf 14564368537)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 878307490117713936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105563922038928) (lf 7379562404179991855128) (lf 105563922038928) (lf 105563922038928)) (node (lf 1630279) (lf 116011094556710) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1044949473497514064) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 1144021519011135528) (lf 110511187435657) (lf 110511187435657)) (node (lf 127554691563656) (lf 954876376337989660) (lf 127554691563656) (lf 127554691563656)) (node (lf 486432745389113356) (lf 1099008065611399276) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 7449976881) (lf 1062952877561839658) (lf 7449976881) (lf 7449976881))) (node (node (lf 13892706439) (lf 1144019869408149568) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 7527109350565335220276) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912724066449) (lf 7010402336126691033100) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389615675) (lf 1099008059235991608) (lf 8389615675) (lf 8389615675))) (node (node (lf 810731505810817156) (lf 7527109330774125920272) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 950357387037261832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728667) (lf 846774596413046804) (lf 1728667) (lf 1728667)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 878300893584719896) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 9372080980121890029592) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 1062965521945559082) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 90163711967268) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476770955) (lf 837768497676632116) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 7600869298665473605672) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9002677715489687502856) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 114361826410544) (lf 16443662515) (lf 16443662515))) (node (node (lf 360314359609655304) (lf 1144052856904466556) (lf 360314359609655304) (lf 360314359609655304)) (node (lf 134702322573477) (lf 7822347327737772490804) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 103363488645132) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389607540) (lf 1099008064067895404) (lf 8389607540) (lf 8389607540))) (node (node (lf 31337759285257) (lf 7822347307946563190800) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135011022429913260) (lf 950357387439915022) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 876611) (lf 8707908119275567382548) (lf 876611) (lf 876611)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 92369915805724) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 113261241024540) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 1071972721737187378) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 936838887815708708) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474236461060) (lf 864793393975787578) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11476983951) (lf 9372080988917983051816) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 747672308155727880) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662517) (lf 882803388063350834) (lf 16443662517) (lf 16443662517))) (node (node (lf 936836693155217544) (lf 864770297587531792) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7986470969) (lf 7822347331036307374138) (lf 7986470969) (lf 7986470969)) (node (lf 1777815) (lf 103363622862862) (lf 1777815) (lf 1777815)) (lf 69827176546366)) (node (node (lf 972865490711134356) (lf 774711505085333528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356228145) (lf 1062965520469164052) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1044926383753330726) (lf 1990851) (lf 1990851)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 10805764239) (lf 7527082313574408159256) (lf 10805764239) (lf 10805764239)) (node (lf 117111747322053) (lf 116011094540324) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 127554087092280) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454791) (lf 116561319460892) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 918839882200645660) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 1062965523287736382) (lf 15772262603) (lf 15772262603)) (node (lf 7449927759) (lf 103365233541158) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956875) (lf 900827140743299136) (lf 9731956875) (lf 9731956875)) (node (lf 3959857203) (lf 1135017068803883080) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 1044938476770623496) (lf 5436448841) (lf 5436448841)) (node (lf 17114783987) (lf 129754989428792) (lf 17114783987) (lf 17114783987))) (node (node (lf 46730922074117) (lf 954857688666898448) (lf 46730922074117) (lf 46730922074117)) (node (lf 67623924949035) (lf 7822347340931912024140) (lf 67623924949035) (lf 67623924949035)) (node (lf 680011) (lf 9002749779680795328532) (lf 680011) (lf 680011)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 1134996725959720976) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 9298023787849274884120) (lf 417827) (lf 417827)) (node (lf 6912794631) (lf 1044951123167608870) (lf 6912794631) (lf 6912794631)) (node (lf 9076870068535266164902) (lf 1071984265401319528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379382255801213173892) (lf 105564659515427) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1342130966965346338) (lf 1144052852273938460) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912724082829) (lf 630578717843881992) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315726417) (lf 1062947375842476080) (lf 7315726417) (lf 7315726417))) (node (node (lf 26939175854093) (lf 1135017070347386952) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 9371783757939645825076) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912656949392) (lf 666609714423037964) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114833147) (lf 1071961177536184382) (lf 17114833147) (lf 17114833147))) (node (node (lf 954862087049461892) (lf 9371783738148436525072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 950367282642059272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867216195738) (lf 882786895388934164) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 878304192119652376) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 864783491727163420) (lf 99517413499013) (lf 99517413499013)) (node (lf 3837319128084159971396) (lf 14160429104) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 7315742763) (lf 1098968476816900132) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 864790088998453300) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 7600896320263237877800) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 87970057486344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 134153036005424) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992841) (lf 6641512492847125954576) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702859460757) (lf 9372080995515052818484) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 801717703244398604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980599029) (lf 8781713156148537688168) (lf 16980599029) (lf 16980599029))) (node (node (lf 3246879172297385738248) (lf 9372080975723843518480) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 69823350956091) (lf 1071972719321268238) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 747687708834709540) (lf 1892581) (lf 1892581)) (lf 3326251))) (node (node (node (lf 1122313) (lf 98959536447516) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 837768490630152220) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 116011630624824) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590604) (lf 1098968476816965668) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95117487743109) (lf 900822184887869498) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419471) (lf 954862088592457780) (lf 16040419471) (lf 16040419471)) (node (lf 131405532684431) (lf 7674611221371986198536) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549845) (lf 855787295239290930) (lf 16980549845) (lf 16980549845))) (node (node (lf 10134659219) (lf 954842291477118992) (lf 10134659219) (lf 10134659219)) (node (lf 531458844648685590) (lf 7600959383852160712768) (lf 531458844648685590) (lf 531458844648685590)) (node (lf 2023623) (lf 103363622928398) (lf 2023623) (lf 2023623)) (lf 17114816703)) (node (node (lf 1269787) (lf 7527028270378879615000) (lf 1269787) (lf 1269787)) (node (lf 4362534960) (lf 116009618112550) (lf 4362534960) (lf 4362534960)) (node (lf 7852597349) (lf 103365502828586) (lf 7852597349) (lf 7852597349)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 878285499884830736) (lf 1597573) (lf 1597573)) (node (lf 87971266216078) (lf 9371756720948718764056) (lf 87971266216078) (lf 87971266216078)) (node (lf 117111478853765) (lf 1044951123033391140) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 104466222415934) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 139651063988252) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 1144019866924613660) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 1071972722945146948) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1062952877293404198) (lf 16040943823) (lf 16040943823))) (node (node (lf 113809185431687) (lf 954868679756480547) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816485367955) (lf 1144026467081896012) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436448785) (lf 7674728314962298044424) (lf 5436448785) (lf 5436448785)) (node (lf 2007273) (lf 1098982770468175928) (lf 2007273) (lf 2007273))) (node (node (lf 83418980840614172431630340) (lf 7084360451406527102992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559987) (lf 9371900865823608832078) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007643) (lf 801722100888240148) (lf 1007643) (lf 1007643)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 89620398440472) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 7822338305145354944536) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 116009885630506) (lf 13490512007) (lf 13490512007)) (node (lf 7047028777) (lf 747687701855387684) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454317793767399556) (lf 109962706092067) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 900814494748966952) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 720654014831771656) (lf 121510062301381) (lf 121510062301381)) (node (lf 60480388137040) (lf 107756703383600) (lf 60480388137040) (lf 60480388137040))) (node (node (lf 44533509398543) (lf 1135019269370642508) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 7822284277342989189172) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 103364831576076) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 1071964476071067716) (lf 17114816755) (lf 17114816755))) (node (node (lf 188423) (lf 7822284257551779889168) (lf 188423) (lf 188423)) (node (lf 139100906021045) (lf 116009215295500) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297895628) (lf 936852086518841364) (lf 138553297895628) (lf 138553297895628)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 954855485616750620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 3837319128084159954952) (lf 134154579509296) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 15906726091) (lf 7231925407792333471780) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 927848737702264884) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 7527136365566029725736) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1062937482117349384) (lf 1695823) (lf 1695823)) (node (lf 68727329300533) (lf 1044949469739221040) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114908697043081) (lf 7600743184681767469072) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675319574676) (lf 7822284280641524072506) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729159) (lf 936852085981970444) (lf 729159) (lf 729159)) (lf 16980549821)) (node (node (lf 84122774184073) (lf 837753097467166744) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575611) (lf 950352989795991572) (lf 12953575611) (lf 12953575611)) (node (lf 1876131) (lf 103365100175396) (lf 1876131) (lf 1876131)) (lf 3162419))) (node (node (node (lf 13745036271621) (lf 102265520603164) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339370061863) (lf 927840484519739420) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668906121) (lf 129756532932664) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590605) (lf 1071960076413943844) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 774698310208405636) (lf 927848738104918074) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583311) (lf 900822191598796858) (lf 16040583311) (lf 16040583311)) (node (lf 1071971074416623758) (lf 882780298319101960) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443416757) (lf 1098981675117740082) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013756563) (lf 6641584550441164013584) (lf 12013756563) (lf 12013756563)) (node (lf 3825639465) (lf 7600977398250670227520) (lf 3825639465) (lf 3825639465)) (node (lf 729173) (lf 8781587005880947834894) (lf 729173) (lf 729173)) (lf 2089213)) (node (node (lf 1269907) (lf 9371702677753190219800) (lf 1269907) (lf 1269907)) (node (lf 12953559201) (lf 14161281080) (lf 12953559201) (lf 12953559201)) (node (lf 7315693637) (lf 114359947362352) (lf 7315693637) (lf 7315693637)) (lf 3228003))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 15944663597068) (lf 927836091439497240) (lf 15944663597068) (lf 15944663597068)) (node (lf 1630403) (lf 129756533358700) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 103366039699506) (lf 15906709733) (lf 15906709733))) (node (node (lf 40134926082057) (lf 107215269134364) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 900822184887795740) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 116011631607876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135037413930598572) (lf 9003083054849314373668) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 1135009369000722467) (lf 1171471) (lf 1171471)) (node (lf 130854635749518) (lf 1144016571477246010) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535523155985) (lf 9002812823478508863496) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023543) (lf 8781713126461723738162) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 9371702673355143708688) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953542185) (lf 9298086860234290741312) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 855771900063236116) (lf 5973286937) (lf 5973286937)) (lf 3187075))) (node (node (node (lf 1597579) (lf 837759150552727568) (lf 1597579) (lf 1597579)) (node (lf 10805780625) (lf 7822257240352062128152) (lf 10805780625) (lf 10805780625)) (node (lf 8412634141899923931268) (lf 116009617195046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 130854501482606) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 878307491728326696) (lf 110511187370117) (lf 110511187370117)) (node (lf 127554691580068) (lf 927853678659469340) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551661581) (lf 1071984268823871592) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983758) (lf 103365501976618) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892706443) (lf 1135012670153392192) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376486105250) (lf 1144052855360962684) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 114912858317001) (lf 720654015100207116) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523849851) (lf 1062977062656868408) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108257235077) (lf 9371756716550672252944) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 950350789967396872) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 1071938082557001748) (lf 1810587) (lf 1810587)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 810731499300347928) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 9371873814539030609944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 950367284923760682) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 765702100364902436) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033287691) (lf 138550009159804) (lf 5033287691) (lf 5033287691)) (node (lf 15772115115) (lf 1144008874627416104) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323533) (lf 6567707497755597504520) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 134148203675696) (lf 1990771) (lf 1990771))) (node (node (lf 360297316978098184) (lf 1135023667417153620) (lf 360297316978098184) (lf 360297316978098184)) (node (lf 103915996995733) (lf 7600977391653600460852) (lf 103915996995733) (lf 103915996995733)) (node (lf 522465940991524932) (lf 738667308461096972) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 9372081034555501134010) (lf 1062977068025610344) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1237127) (lf 7600977371862391160848) (lf 1237127) (lf 1237127)) (node (lf 864795044787683500) (lf 950349690858405902) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 876647) (lf 9002893894868871446548) (lf 876647) (lf 876647)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 1134996726496591896) (lf 13355786375) (lf 13355786375)) (node (lf 6912532487) (lf 105564659515420) (lf 6912532487) (lf 6912532487)) (node (lf 114912455614601) (lf 950373882530496562) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 9002812838871671652388) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797105876965343236) (lf 1144013272338382900) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 7822347321140702724136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300615) (lf 846766899026231304) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936101521842143284) (lf 1071986461069115440) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 936828446616682632) (lf 94567663894544) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7986421811) (lf 9298059835337991585850) (lf 7986421811) (lf 7986421811)) (node (lf 1777875) (lf 103364831592462) (lf 1777875) (lf 1777875)) (lf 2089087)) (node (node (lf 119307817394313) (lf 954846689523630104) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325179) (lf 950363984912433172) (lf 17114325179) (lf 17114325179)) (node (lf 1990891) (lf 91270202982438) (lf 1990891) (lf 1990891)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 10805797015) (lf 6862999526919656341528) (lf 10805797015) (lf 10805797015)) (node (lf 97926681079912863791333380) (lf 950352990869733412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 104464342564920) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869320014209030) (lf 116553869975580) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 1135009369000722460) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181295691) (lf 130856045215854) (lf 7181295691) (lf 7181295691)) (node (lf 1135037413527748780) (lf 1044926379994775590) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1216014781417381898) (lf 1144016570873266234) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 4362477585) (lf 954868685662224448) (lf 4362477585) (lf 4362477585)) (node (lf 663631) (lf 1098953083654176776) (lf 663631) (lf 663631)) (node (lf 2023667) (lf 107764756545592) (lf 2023667) (lf 2023667))) (node (node (lf 29139004497941) (lf 900814493138354192) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511056563710483300376) (lf 7600977402648716738632) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777865) (lf 738671706507608084) (lf 1777865) (lf 1777865)) (lf 3252619))) (node (node (node (lf 1089541) (lf 918841536031588368) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 7527136356769936703512) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 950363986120392742) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 1062963872007028816) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 98967590559796) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 1135020364117164060) (lf 1400875) (lf 1400875)) (node (lf 486432745389064204) (lf 1099009165123027054) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 7449944145) (lf 97860293378096) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695887) (lf 1144021520621748288) (lf 1695887) (lf 1695887)) (node (lf 1482805) (lf 7600896326860307644468) (lf 1482805) (lf 1482805)) (node (lf 114912791199944) (lf 7674485122781442850828) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523833459) (lf 936853188714823742) (lf 8523833459) (lf 8523833459))) (node (node (lf 954846693886673028) (lf 7600896307069098344464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 116007603994632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 8707664924895688933396) (lf 2056395) (lf 2056395)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 837753097467224088) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 94569274605596) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 1071972721200316458) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 103365099257892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 878304193998700596) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 9371756729744811786280) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 738678308946083848) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880243) (lf 127555966140464) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 684626310076760080) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 9298086853637220974644) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206549) (lf 855760899175481356) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389607532) (lf 8707908152260916215888) (lf 8389607532) (lf 8389607532))) (node (node (lf 252215324504653832) (lf 9298086833846011674640) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 1135012671898681516) (lf 116008006647822) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942147) (lf 8781695095570539806740) (lf 942147) (lf 942147)) (lf 3244331))) (node (node (node (lf 11208417415) (lf 107213658325020) (lf 11208417415) (lf 11208417415)) (node (lf 127004935774343) (lf 116559775957020) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455598217) (lf 1098994319501459506) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 1044925280483213348) (lf 8389501035) (lf 8389501035))) (node (node (lf 95117487743115) (lf 864793387533336634) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040419495) (lf 837768498280611892) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717255) (lf 747672308692598792) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 936846584397103154) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 900799095143366672) (lf 1204243) (lf 1204243)) (node (lf 4228276263) (lf 9298113878533520130106) (lf 4228276263) (lf 4228276263)) (node (lf 1728711) (lf 855761998687109134) (lf 1728711) (lf 1728711)) (lf 69826908110910)) (node (node (lf 972861642219094152) (lf 6641584554839210524696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362584120) (lf 1071972719723921428) (lf 4362584120) (lf 4362584120)) (node (lf 1990819) (lf 1062940782262845478) (lf 1990819) (lf 1990819)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 12819112087) (lf 7600869289869380583448) (lf 12819112087) (lf 12819112087)) (node (lf 125907840344261) (lf 950363985986175012) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 129753110380600) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499207) (lf 138549404860444) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728186064937) (lf 927847081589604380) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 1071972722542493758) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 936839987327336486) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956875) (lf 918841539252813888) (lf 9731956875) (lf 9731956875)) (node (lf 3557187603) (lf 1144024268058640456) (lf 3557187603) (lf 3557187603)) (node (lf 5436448841) (lf 1062952875280138248) (lf 5436448841) (lf 5436448841)) (node (lf 17114783975) (lf 130854501072952) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 1135001673762045968) (lf 46732801155093) (lf 46732801155093)) (node (lf 549473243359494170) (lf 9298113888429124780108) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 679963) (lf 6567806583544469602324) (lf 679963) (lf 679963)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 1135014318145765392) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 9371810764144247308312) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1062965521677123622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1071986464424575084) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 105564660326464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342130965958639626) (lf 810742502201393192) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871749) (lf 846753704886501384) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726385) (lf 1071954575231434800) (lf 7315726385) (lf 7315726385))) (node (node (lf 44531361898509) (lf 1144024269602144328) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 7379562419573154644020) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 9002677717688710758412) (lf 696403) (lf 696403)) (node (lf 16980599027) (lf 936856487249707076) (lf 16980599027) (lf 16980599027))) (node (node (lf 954862087250813060) (lf 7379562399781945344016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115557187765) (lf 950373879711924232) (lf 106115557187765) (lf 106115557187765)) (node (lf 14832804045) (lf 936830091722686484) (lf 14832804045) (lf 14832804045)) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 864774695634100248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 900812289282998300) (lf 125906229502117) (lf 125906229502117)) (node (lf 3246987285079943315464) (lf 14161510448) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 7449960491) (lf 801730897383931940) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 878307492533633076) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 7822257249148155150376) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 103364831543304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329415253) (lf 936853181466918960) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697059465) (lf 6862873421732043227152) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 7379562422871689527354) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 9002812825677532119052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980599021)) (node (node (lf 396347555212083208) (lf 756688302966538264) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 8523358271) (lf 116009215361044) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 90170691289124) (lf 1925349) (lf 1925349)) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 98966985670684) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174565) (lf 864790088797028380) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 114354779979832) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127639757) (lf 936852087592583204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787525) (lf 900827140340645946) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819161231) (lf 1135006073687605300) (lf 12819161231) (lf 12819161231)) (node (lf 1071971074416656582) (lf 74770549178376) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980549813) (lf 936852088532107314) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094675) (lf 1134986279256293392) (lf 10403094675) (lf 10403094675)) (node (lf 531455545711050774) (lf 7822320312737077985344) (lf 531455545711050774) (lf 531455545711050774)) (node (lf 1630359) (lf 936852086116188174) (lf 1630359) (lf 1630359)) (lf 17114783983)) (node (node (lf 1946378259) (lf 7600815246673852039192) (lf 1946378259) (lf 1946378259)) (node (lf 106115691421857) (lf 116009886548010) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258181) (lf 97867272699952) (lf 7047258181) (lf 7047258181)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 89619861569552) (lf 1204359) (lf 1204359)) (node (lf 104464343318678) (lf 7084387477402337886232) (lf 104464343318678) (lf 104464343318678)) (node (lf 125908377247941) (lf 1062965521542905892) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 107764757299268) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 94569275613224) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 918844280247222300) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1044951125986181200) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 93462246850602) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187983) (lf 954868685058244672) (lf 1187983) (lf 1187983)) (node (lf 133603213615283) (lf 954876382243618894) (lf 133603213615283) (lf 133603213615283)) (node (lf 663625) (lf 8560226073697495678984) (lf 663625) (lf 663625)) (node (lf 2007257) (lf 1098986069003108408) (lf 2007257) (lf 2007257))) (node (node (lf 99516071190675) (lf 7527082309176361648144) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559979) (lf 9372081013107238862932) (lf 105016045559979) (lf 105016045559979)) (node (lf 67075712827418) (lf 81367618945044) (lf 67075712827418) (lf 67075712827418)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 107212584484888) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 9298077831044803428376) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 950357389318963242) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 7674593222366639472676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 112163273670732) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 918828893258481704) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 639585917098639368) (lf 130306155323589) (lf 130306155323589)) (node (lf 60480388137008) (lf 114354578456624) (lf 60480388137008) (lf 60480388137008))) (node (node (lf 26939175837705) (lf 1144026468625399884) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 9298023803242437673012) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 936836692819181580) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 1044949475376562256) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893331) (lf 9298023783451228373008) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021037) (lf 950352989259120652) (lf 139100906021037) (lf 139100906021037)) (node (lf 843877) (lf 1062952876085444628) (lf 843877) (lf 843877)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 927848735823216664) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 1134999473395925020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 116010422566962) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 7674647265562168016932) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143932939) (lf 954862082686615587) (lf 42333143932939) (lf 42333143932939)) (node (lf 846771849111306380) (lf 7822284270745919422504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 495439944778072134) (lf 6125057697579801018376) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 68727329169461) (lf 1062963868517138480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114909770817677) (lf 7822104113566684741648) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098977826827436180) (lf 9298023806540972556346) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729111) (lf 1044938477039058956) (lf 729111) (lf 729111)) (lf 16980484285)) (node (node (lf 88520954929289) (lf 864774695634042904) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581247) (lf 116008409235476) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 936838893184614436) (lf 1925351) (lf 1925351)) (lf 3195187))) (node (node (node (lf 40133852209157) (lf 107214866432028) (lf 40133852209157) (lf 40133852209157)) (node (lf 26940786663433) (lf 954862082686615580) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 130856044576824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127590573) (lf 1098981674178215972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918813498284261508) (lf 954865381221548067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104465014505614) (lf 918836590108311610) (lf 104465014505614) (lf 104465014505614)) (node (lf 1071970524325265550) (lf 936823494652854280) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664461525) (lf 9002893911361545863218) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 6862945479326081286160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 7822338327135587500096) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 738678309751390228) (lf 5973385289) (lf 5973385289)) (lf 2089153)) (node (node (lf 1269899) (lf 810742501127651352) (lf 1269899) (lf 1269899)) (node (lf 106115624304800) (lf 14161510560) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693605) (lf 127554087092272) (lf 7315693605) (lf 7315693605)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 1946370068) (lf 954857689203769368) (lf 1946370068) (lf 1946370068)) (node (lf 1663171) (lf 130856044986478) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 936846589766008882) (lf 16443580645) (lf 16443580645))) (node (node (lf 79790579942186610048679940) (lf 109964249595932) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 918836583665713180) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443753096) (lf 116012436914256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1067481769849749676) (lf 91263223595046) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43431850270731) (lf 1135009371618508858) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416572945) (lf 900825490133680192) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465225) (lf 103363220275208) (lf 5436465225) (lf 5436465225)) (node (lf 974963) (lf 9003074055346641010738) (lf 974963) (lf 974963))) (node (node (lf 29139004465171) (lf 810742500590780432) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 9298113881832055013440) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368585) (lf 936836693356052500) (lf 14564368585) (lf 14564368585)) (lf 3195139))) (node (node (node (lf 1335443) (lf 878304191582781456) (lf 1335443) (lf 1335443)) (node (lf 12953329817) (lf 9297996766251510611992) (lf 12953329817) (lf 12953329817)) (node (lf 8412670170696942895236) (lf 950357389050527782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 936853186835775550) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111941) (lf 927848736896958504) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 954875276826345500) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 486432745389113412) (lf 1099005866588143720) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 7449976937) (lf 1098971775351849002) (lf 7449976937) (lf 7449976937))) (node (node (lf 1171591) (lf 1135012667535679552) (lf 1171591) (lf 1171591)) (node (lf 1089970077883973778) (lf 7084387492795500675124) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858316945) (lf 639588116121894924) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389615731) (lf 1071984262045827128) (lf 8389615731) (lf 8389615731))) (node (node (lf 117110136316053) (lf 7084387473004291375120) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610995) (lf 950352988990685192) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 1098959680723877908) (lf 1728715) (lf 1728715)) (lf 3293453))) (node (node (node (lf 13221568645) (lf 810737553325326360) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 9298113859841822457880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 950373881993625642) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 9002776810074652622884) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 138551552737404) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 6862999535715749363752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960629957) (lf 666607515399782408) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679219) (lf 104466221613104) (lf 7852679219) (lf 7852679219))) (node (node (lf 360314359609671692) (lf 1144030864524427348) (lf 360314359609671692) (lf 360314359609671692)) (node (lf 134702859460787) (lf 7822338320538517733428) (lf 134702859460787) (lf 134702859460787)) (node (lf 396363501956268052) (lf 9002749775282748817420) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 2072701) (lf 1071984267280367720) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 9298077826646756917264) (lf 1253401) (lf 1253401)) (node (lf 1135012671898730676) (lf 950350790370050062) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 843843) (lf 8781587009179482718228) (lf 843843) (lf 843843)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 1135014318682636312) (lf 10134610055) (lf 10134610055)) (node (lf 10847144904496058220550) (lf 109962706092060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 1044951123972915250) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 103365099323428) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797112474236461066) (lf 1144021519816441908) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1062952877763625100) (lf 9298113868637915480104) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131405666967751) (lf 7674584199774221926408) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549875) (lf 103366038847538) (lf 16980549875) (lf 16980549875))) (node (node (lf 936836693155233932) (lf 810727101253779472) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228325415) (lf 9371846811632964010042) (lf 4228325415) (lf 4228325415)) (node (lf 1777863) (lf 936836692953399310) (lf 1777863) (lf 1777863)) (lf 69827176611950)) (node (node (lf 720660063086346376) (lf 1134990677302804504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2089151) (lf 950367283447365652) (lf 2089151) (lf 2089151)) (node (lf 1925315) (lf 103365234393126) (lf 1925315) (lf 1925315)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3178869) (lf 548883) (lf 548883)) (node (lf 10805797007) (lf 7084360455804573614104) (lf 10805797007) (lf 10805797007)) (node (lf 97926681115941660810297348) (lf 950357388916310052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 107762877497400) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209028) (lf 116559171977244) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 1144016568389681180) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214667) (lf 134154580099188) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 801731996895559718) (lf 1957999) (lf 1957999))) (node (node (lf 1216014781417381894) (lf 1144021520219095098) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1369129474381381648) (lf 1135012670757371968) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 5436465169) (lf 882808890184990728) (lf 5436465169) (lf 5436465169)) (node (lf 2089207) (lf 114361826410552) (lf 2089207) (lf 2089207))) (node (node (lf 46731190542357) (lf 918828891647868944) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 9371900862525073948744) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 846766899831537684) (lf 14564270233) (lf 14564270233)) (lf 3285391))) (node (node (node (lf 872488965) (lf 954852740864573456) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 7600923333064909127704) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 950367284655325222) (lf 6912860231) (lf 6912860231)) (node (lf 16577781927) (lf 1098992669026058320) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 102266125443130) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861259) (lf 1135023662652096540) (lf 58827831861259) (lf 58827831861259)) (node (lf 114912724082885) (lf 5239505895649074839560) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 103366038798384) (lf 7449944113) (lf 7449944113))) (node (node (lf 1187857) (lf 927851487487967304) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 7822257255745224917044) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912791199888) (lf 8781289767206029213708) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523833403) (lf 1044939579771912254) (lf 8523833403) (lf 8523833403))) (node (node (lf 954862087250813074) (lf 7822257235954015617040) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150619963546) (lf 116011094310920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1663131) (lf 9002812830075578630164) (lf 1663131) (lf 1663131)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 837759151089598488) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 810740295393411100) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 1098994318964588586) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 936838887815643172) (lf 1925227) (lf 1925227))) (node (node (lf 10403045515) (lf 864790088797028387) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 7084387486198430908456) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 747685508200841224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846315699) (lf 129754989428784) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417992845) (lf 6198790635077291409424) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 9298113875234985246772) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 936825693676109836) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727664967788) (lf 8781695128555888640080) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 396330512580509704) (lf 9298113855443775946768) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 1564735) (lf 116011094360078) (lf 1564735) (lf 1564735)) (node (lf 942115) (lf 8781713109969049321492) (lf 942115) (lf 942115)) (lf 3260715))) (node (node (node (lf 13356032135) (lf 11544059932) (lf 13356032135) (lf 13356032135)) (node (lf 1035920284480454790) (lf 138550008840220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906181) (lf 14161510456) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389501029) (lf 1062939679261130788) (lf 8389501029) (lf 8389501029))) (node (node (lf 112709673787531) (lf 878307492936286266) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819193999) (lf 864790096044884020) (lf 12819193999) (lf 12819193999)) (node (lf 113813078204559) (lf 7674593206973476683784) (lf 113813078204559) (lf 113813078204559)) (node (lf 134706483601589) (lf 1062947375842525234) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3422724115) (lf 918813493921284112) (lf 3422724115) (lf 3422724115)) (node (lf 4228276247) (lf 9371900854828492554298) (lf 4228276247) (lf 4228276247)) (node (lf 2023635) (lf 936826793187737614) (lf 2023635) (lf 2023635)) (lf 17114816759)) (node (node (lf 972865490711134344) (lf 6862945483724127797272) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362584112) (lf 1098994317488193556) (lf 4362584112) (lf 4362584112)) (node (lf 1597603) (lf 1071947981517602854) (lf 1597603) (lf 1597603)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 12819112079) (lf 7822230218754297856024) (lf 12819112079) (lf 12819112079)) (node (lf 112713432342661) (lf 950367284521107492) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 130852622024760) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 138551552344092) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128457) (lf 954868679756480540) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 1044951125180874820) (lf 15772278987) (lf 15772278987)) (node (lf 140203773485263) (lf 1044926379994841126) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731956871) (lf 927847087293972544) (lf 9731956871) (lf 9731956871)) (node (lf 7718002739) (lf 954875282731991116) (lf 7718002739) (lf 7718002739)) (node (lf 663629) (lf 1071960074534895624) (lf 663629) (lf 663629)) (node (lf 2023669) (lf 134153036005432) (lf 2023669) (lf 2023669))) (node (node (lf 46731190509573) (lf 1144008873016803344) (lf 46731190509573) (lf 46731190509573)) (node (lf 549473243359428634) (lf 9371900864724097204300) (lf 549473243359428634) (lf 549473243359428634)) (node (lf 1007691) (lf 765693304271880212) (lf 1007691) (lf 1007691)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 1144003925214478352) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 9298059816646293913624) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 1071972720931880998) (lf 13893181639) (lf 13893181639)) (node (lf 7047274569) (lf 747687701318516772) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793297612932) (lf 105564659540032) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380117200906) (lf 837764099965665320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713566560397) (lf 7010393326728413020168) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315529777) (lf 1098976173398310960) (lf 7315529777) (lf 7315529777))) (node (node (lf 26939175854089) (lf 954875282128011340) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 7527136372163099492404) (lf 64324987412517) (lf 64324987412517)) (node (lf 679955) (lf 87970325856268) (lf 679955) (lf 679955)) (node (lf 16980599019) (lf 1044942878306795588) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 7527136352371890192400) (lf 1237015) (lf 1237015)) (node (lf 106115557187757) (lf 1062965519663857672) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353237) (lf 1062930883168108564) (lf 16980353237) (lf 16980353237)) (lf 3195173))) (node (node (node (lf 1105927) (lf 864780748853870616) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 918826688060915740) (lf 125906229436549) (lf 125906229436549)) (node (lf 3837283095438648967176) (lf 116012436029488) (lf 3837283095438648967176) (lf 3837283095438648967176)) (node (lf 16040960235) (lf 846774597486788644) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 918833290969448500) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884133) (lf 9297996775047603634216) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 936836692550746120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415221) (lf 936856480001851440) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114909770817679) (lf 7084234350616960499728) (lf 114909770817679) (lf 114909770817679)) (node (lf 846776247694688404) (lf 7527136375461634375738) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9002984002601856041108) (lf 103363488710668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980598973)) (node (node (lf 396347555212066824) (lf 94568200765464) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 8523341883) (lf 950349691261059092) (lf 8523341883) (lf 8523341883)) (node (lf 1990885) (lf 801730904363253796) (lf 1990885) (lf 1990885)) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 98960543219740) (lf 22541666164743) (lf 22541666164743)) (node (lf 22542605918217) (lf 900818886352863260) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 116012436029496) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127639725) (lf 1044938478649671716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552868493) (lf 918836589504331834) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583335) (lf 1144013272942362676) (lf 16040583335) (lf 16040583335)) (node (lf 936862535504150670) (lf 103363220209672) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443547861) (lf 1044938479589195826) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 1143993478645252112) (lf 12013707411) (lf 12013707411)) (node (lf 531458844648587286) (lf 9298059838636526469184) (lf 531458844648587286) (lf 531458844648587286)) (node (lf 2023575) (lf 1044938477173276686) (lf 2023575) (lf 2023575)) (lf 17114718399)) (node (node (lf 1946378251) (lf 7822176175558769311768) (lf 1946378251) (lf 1946378251)) (node (lf 12953575613) (lf 14161281072) (lf 12953575613) (lf 12953575613)) (node (lf 7047258149) (lf 10737877040) (lf 7047258149) (lf 7047258149)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 107212047613968) (lf 1335431) (lf 1335431)) (node (lf 104464343318670) (lf 7379535382582227583000) (lf 104464343318670) (lf 104464343318670)) (node (lf 117111747289221) (lf 1071972720797663268) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 114361827065936) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 107213927809064) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 927851479636181020) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 1062965524495695952) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 103365501911082) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892722831) (lf 954868679756505152) (lf 13892722831) (lf 13892722831)) (node (lf 133602810945683) (lf 1135020367338766414) (lf 133602810945683) (lf 133602810945683)) (node (lf 5436416017) (lf 8707800026287440527368) (lf 5436416017) (lf 5436416017)) (node (lf 1908953) (lf 1044949469739221048) (lf 1908953) (lf 1908953))) (node (node (lf 117108257235091) (lf 7600869285471334072336) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399648939) (lf 950340894362599432) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 103364025516052) (lf 1810643) (lf 1810643)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 878294296514854936) (lf 4630814725) (lf 4630814725)) (node (lf 10773132748219717271556) (lf 9371864807339775852568) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893165191) (lf 116009885696042) (lf 13893165191) (lf 13893165191)) (node (lf 15638257865) (lf 8560036937906308562980) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 113262785298510) (lf 1812045835) (lf 1812045835)) (node (lf 102815948431499) (lf 927836092513239080) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724033677) (lf 846754804398145544) (lf 114912724033677) (lf 114912724033677)) (node (lf 60480387940400) (lf 127550328602672) (lf 60480387940400) (lf 60480387940400))) (node (node (lf 44531361882121) (lf 954876383787122766) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 9371810779537410097204) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 1062937482385784844) (lf 1728659) (lf 1728659)) (node (lf 17114816699) (lf 1062963873886077008) (lf 17114816699) (lf 17114816699))) (node (node (lf 1253527) (lf 9371810759746200797200) (lf 1253527) (lf 1253527)) (node (lf 106115557138605) (lf 116007872430092) (lf 106115557138605) (lf 106115557138605)) (node (lf 876645) (lf 1098981673104474132) (lf 876645) (lf 876645)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 954846689523687448) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 1144006672784883740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 116011094655026) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 8560090981101837107236) (lf 16846282987) (lf 16846282987))) (node (node (lf 42333143965709) (lf 954862087988478004) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 9298023796645367906344) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 360331405865566222) (lf 738665108900970504) (lf 360331405865566222) (lf 360331405865566222)) (node (lf 13724936101522781798452) (lf 1071971067906097200) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 114909770817673) (lf 9297843639466133225488) (lf 114909770817673) (lf 114909770817673)) (node (lf 1098981675319459988) (lf 9371810782835944980538) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 974919) (lf 1062952875548573708) (lf 974919) (lf 974919)) (lf 16980353213)) (node (node (lf 88520954912905) (lf 900803493189877784) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114341567) (lf 950357387842568212) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1044925284241702948) (lf 1990887) (lf 1990887)) (lf 3227955))) (node (node (node (lf 22541666230281) (lf 105557411520540) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128487) (lf 1135006070465789980) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 134154579509304) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307497500845) (lf 8707800041680603316260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401546) (lf 954865386523361338) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130854635782310) (lf 927843789363068986) (lf 130854635782310) (lf 130854635782310)) (node (lf 1712209) (lf 1044909887320358920) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 9002947954557074407474) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 7084306408210998558736) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 9298077853035035983936) (lf 4362543145) (lf 4362543145)) (node (lf 5973385241) (lf 747685509006147604) (lf 5973385241) (lf 5973385241)) (lf 2072769)) (node (node (lf 1532059) (lf 837764098891923480) (lf 1532059) (lf 1532059)) (node (lf 565315) (lf 116011631378500) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 129753110380592) (lf 7852564549) (lf 7852564549)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 1946370060) (lf 1135001674298916888) (lf 1946370060) (lf 1946370060)) (node (lf 1613893) (lf 134154579869812) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1098976176351641650) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605864921497911300) (lf 113260637044764) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 927843783054671900) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 127557510332520) (lf 1663051) (lf 1663051)) (node (lf 1135037413930401964) (lf 103365233475622) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 43431850270727) (lf 1135009369000796218) (lf 43431850270727) (lf 43431850270727)) (node (lf 4362477609) (lf 918839888643194944) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 936823494652919816) (lf 5436465225) (lf 5436465225)) (node (lf 1040503) (lf 9003083062545895768114) (lf 1040503) (lf 1040503))) (node (node (lf 46731190509587) (lf 837764098355052560) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638497305) (lf 9371900858127027437632) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777877) (lf 1098966279941685268) (lf 1777877) (lf 1777877)) (lf 3219847))) (node (node (node (lf 1597587) (lf 864780748316999696) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 9371783742546483036184) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172895966150788) (lf 116009617260582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 936856485370658884) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001391241) (lf 954870334661230632) (lf 92919001391241) (lf 92919001391241)) (node (lf 127554691580040) (lf 1144026463994478620) (lf 127554691580040) (lf 127554691580040)) (node (lf 360330306353922060) (lf 1071986467847127148) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 7449976913) (lf 936852087995236394) (lf 7449976913) (lf 7449976913))) (node (node (lf 13892706439) (lf 1135014321366990912) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 7379535397975390371892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858284177) (lf 846754804666581004) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389615723) (lf 1071986461069115448) (lf 8389615723) (lf 8389615723))) (node (node (lf 117110136283269) (lf 7379535378184181071888) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010609527555859234970) (lf 116007603929096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056403) (lf 801722101290909716) (lf 2056403) (lf 2056403)) (lf 3326221))) (node (node (node (lf 10000375941) (lf 810731500307120152) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 9371900836136794882072) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 1044951123436044330) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 801730896981262372) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403029131) (lf 139651064365182) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 7084360464600666636328) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 7674512142180183867400) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 107764756545584) (lf 16846332147) (lf 16846332147))) (node (node (lf 360314359609671688) (lf 1144030866671910996) (lf 360314359609671688) (lf 360314359609671688)) (node (lf 99517816152213) (lf 9371864822732938641460) (lf 99517816152213) (lf 99517816152213)) (node (lf 522465940991524884) (lf 76969572433932) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 68727664967788) (lf 1071986466303623276) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 31337759301641) (lf 9371864802941729341456) (lf 31337759301641) (lf 31337759301641)) (node (lf 1135012671898730668) (lf 950352989393338382) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942187) (lf 9002947938064399990804) (lf 942187) (lf 942187)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 112161729380380) (lf 11342766215) (lf 11342766215)) (node (lf 119311039013061) (lf 1062965522482430002) (lf 119311039013061) (lf 119311039013061)) (node (lf 9224444023324234301610) (lf 855774093315080228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797112474035109892) (lf 864793387331960867) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819194023) (lf 9371900844932887904296) (lf 12819194023) (lf 12819194023)) (node (lf 114912858267791) (lf 8560027915313891016712) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662549) (lf 855781789896474674) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233928) (lf 837748699420655632) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228325399) (lf 7822338323837052616762) (lf 4228325399) (lf 4228325399)) (node (lf 2023641) (lf 6567779558648170446862) (lf 2023641) (lf 2023641)) (lf 69827176611902)) (node (node (lf 7969714099905612644488) (lf 1143997876691763224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 1044951121959649300) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 936839992696242214) (lf 1925283) (lf 1925283)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819112091) (lf 7379508360984463310872) (lf 12819112091) (lf 12819112091)) (node (lf 97926681115943859833552900) (lf 116009483042852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 114359947362360) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432583) (lf 116553870237724) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 900825483422728220) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 950373883335802942) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 9002812839971183280166) (lf 8523735143) (lf 8523735143))) (node (node (lf 1216014781350232070) (lf 900825489529700416) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1466419) (lf 1144019870012129344) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 936852085713534984) (lf 5436465169) (lf 5436465169)) (node (lf 2023655) (lf 127555966140472) (lf 2023655) (lf 2023655))) (node (node (lf 29138736029701) (lf 927836090902626320) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638576115755) (lf 9372081006510169096264) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777817) (lf 7674584206371291693076) (lf 1777817) (lf 1777817)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 954870333050617872) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 5302181895) (lf 950373881725190182) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 1062977066146562152) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 107214867365946) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342104577679573002) (lf 1144030862041055260) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306155323595) (lf 720652915320127496) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449747505) (lf 1044932977064558640) (lf 7449747505) (lf 7449747505))) (node (node (lf 9346855575561) (lf 954873085252239432) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 9297996781644673400884) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912791167120) (lf 6567707499954620760076) (lf 114912791167120) (lf 114912791167120)) (node (lf 8255332411) (lf 1062953978281427006) (lf 8255332411) (lf 8255332411))) (node (node (lf 7822230218758660702340) (lf 9297996761853464100880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224218816401005428890) (lf 950363984107126792) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056347) (lf 103364025581588) (lf 2056347) (lf 2056347)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 837753098071392280) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 837761893560287260) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 116010422517808) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1044925280483147812) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 864790095440904244) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884139) (lf 7527109343968265453608) (lf 130304812884139) (lf 130304812884139)) (node (lf 8117504253868195217548) (lf 87970057420808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056519836713138) (lf 130854501072944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 774702708455309328) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 9371900851529957670964) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406084) (lf 1062926485121531916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389558380) (lf 8781713142954398154832) (lf 8389558380) (lf 8389558380))) (node (node (lf 396347555212083220) (lf 9371900831738748370960) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 4362592315) (lf 950363984509779982) (lf 4362592315) (lf 4362592315)) (node (lf 106994141370981130044981282) (lf 9003074038853966594068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 13087637532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 139649520484380) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 116011227922488) (lf 119310502109321) (lf 119310502109321)) (node (lf 8389501005) (lf 1071946878650089508) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 900822184887795747) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583339) (lf 927840490828185652) (lf 16040583339) (lf 16040583339)) (node (lf 131405532717199) (lf 8560036922513145774088) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549861) (lf 1098976173398360114) (lf 16980549861) (lf 16980549861))) (node (node (lf 3025491222364862709779) (lf 927820693310242832) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7986470963) (lf 7527172407557188288576) (lf 7986470963) (lf 7986470963)) (node (lf 1728663) (lf 9002812826777043746830) (lf 1728663) (lf 1728663)) (lf 17114816751)) (node (node (lf 972865490711117960) (lf 7084306412609045069848) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738289111088) (lf 116009483894820) (lf 35738289111088) (lf 35738289111088)) (node (lf 8929278100447367282850) (lf 93469226237994) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 12819062927) (lf 9297969744653746339864) (lf 12819062927) (lf 12819062927)) (node (lf 125908377215173) (lf 950373881590972452) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 134151156957240) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370119) (lf 139648916504604) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999369) (lf 1135012667535654940) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 1062965523690389572) (lf 13893197963) (lf 13893197963)) (node (lf 17114718443) (lf 1098969576328593446) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956871) (lf 927848738507571264) (lf 9731956871) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 1135019267827138636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436448785) (lf 7674701293364533772296) (lf 5436448785) (lf 5436448785)) (node (lf 2023657) (lf 936853181466918968) (lf 2023657) (lf 2023657))) (node (node (lf 46732801187861) (lf 6862999522521609830416) (lf 46732801187861) (lf 46732801187861)) (node (lf 549471593488007194) (lf 9298113889528636407886) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 614427) (lf 9002776801278559600660) (lf 614427) (lf 614427)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 1144021517400522768) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 7600977376260437671960) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 1098994318696153126) (lf 15503794375) (lf 15503794375)) (node (lf 57731273269289) (lf 6567788577942053109796) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7379454317793767399558) (lf 107215270019136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550774955) (lf 864785697729937448) (lf 12550774955) (lf 12550774955)) (node (lf 130305886871693) (lf 7674476113383164837896) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047094321) (lf 12616925232) (lf 7047094321) (lf 7047094321))) (node (node (lf 44531361898505) (lf 954875284275494988) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 7600923348458071916596) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745107) (lf 87970325921804) (lf 1745107) (lf 1745107)) (node (lf 16980598971) (lf 1062957276816310340) (lf 16980598971) (lf 16980598971))) (node (node (lf 204823) (lf 7600923328666862616592) (lf 204823) (lf 204823)) (node (lf 103916399665325) (lf 1098994316682887176) (lf 103916399665325) (lf 103916399665325)) (node (lf 16980353229) (lf 1098959680723943444) (lf 16980353229) (lf 16980353229)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 864774695835664408) (lf 1006706695) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 927833887449874460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3837319128084159971336) (lf 129756532932656) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 16846266603) (lf 7010564478907416199204) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 927840490224205876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 9371783751342576058408) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1044923083607834632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329300565) (lf 1044942872669356080) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88520417976457) (lf 7526956208386795044880) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675319574692) (lf 7600923351756606799930) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002017000365523092) (lf 1098955282677432332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549869)) (node (node (lf 88520954929301) (lf 810731499300290584) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575611) (lf 950350790772703252) (lf 12953575611) (lf 12953575611)) (node (lf 1876163) (lf 90170691354660) (lf 1876163) (lf 1876163)) (lf 3309873))) (node (node (node (lf 40133852209159) (lf 107214463729692) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727112241189) (lf 918833285130780700) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 127557509644344) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900154029) (lf 1062952877159186468) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 918841538850160698) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040386703) (lf 864793394579767354) (lf 16040386703) (lf 16040386703)) (node (lf 1071971074416656526) (lf 855758700152225800) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16443547829) (lf 1071960077353467954) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 774711504548462608) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 9371846814931498893376) (lf 4362543157) (lf 4362543157)) (node (lf 1108004269683425430) (lf 1062952875682791438) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1148555360443678910)) (node (node (lf 3959660571) (lf 9297915701458217795608) (lf 3959660571) (lf 3959660571)) (node (lf 12953575585) (lf 116010423418930) (lf 12953575585) (lf 12953575585)) (node (lf 7852630117) (lf 12617777200) (lf 7852630117) (lf 7852630117)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 107213927612432) (lf 1597575) (lf 1597575)) (node (lf 104464343285902) (lf 7527109335172172431384) (lf 104464343285902) (lf 104464343285902)) (node (lf 8412670172896167502018) (lf 1098994318561935396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 127555966599272) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499205) (lf 837761900606865448) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 954873077803057180) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 1071972723750453328) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 801734195918815274) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 954870336271843392) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 1135023665873649748) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436416017) (lf 8781587002582412951560) (lf 5436416017) (lf 5436416017)) (node (lf 135256306680024) (lf 1062963868517138488) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 117110136283283) (lf 7822230214356251344912) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399648923) (lf 116009215262728) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810635) (lf 1044916484390125588) (lf 1810635) (lf 1810635)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 94568939978776) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927599102173218) (lf 7822347312344609701912) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8486430125394151096454) (lf 116011094589482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 9002758795676143108132) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 116559776604244) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 954857690277511208) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960662733) (lf 7010402333927667777544) (lf 130306960662733) (lf 130306960662733)) (node (lf 60480119504944) (lf 129749620293680) (lf 60480119504944) (lf 60480119504944))) (node (node (lf 44533509398541) (lf 1135020368882270286) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 7600959377255090946100) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 738667307924226060) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 1071971073140834384) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 7527172381168909221904) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472885) (lf 116011094343692) (lf 139101174472885) (lf 139101174472885)) (node (lf 942181) (lf 7674701299961603538964) (lf 942181) (lf 942181)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 954846689523949592) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 98967589650460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 950363986925699122) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 8707664933691781955620) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 954862082686738484) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 9371810772940340330536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 495439944778072078) (lf 6567779555349635563528) (lf 495439944778072078) (lf 495439944778072078)) (node (lf 13724936101522781667380) (lf 1062977062656868400) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 720655664502898824) (lf 9371630615761105649680) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228325427) (lf 7600959380553625829434) (lf 4228325427) (lf 4228325427)) (node (lf 581655) (lf 8781587004781436207116) (lf 581655) (lf 581655)) (lf 139104664527037)) (node (node (lf 119307817394325) (lf 918817891967795224) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 116008409301012) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1098968479770247204) (lf 1892547) (lf 1892547)) (lf 3277107))) (node (node (node (lf 40133852274697) (lf 105564055535644) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 1144013269854748700) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560226109437932765320) (lf 104466221785150) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 9002947946860493013028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 954865381221621818) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130853293572238) (lf 954865387127341114) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523156041) (lf 801715504221143048) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 8707908135768241799218) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944596496403) (lf 7822176171160722800656) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543129) (lf 9371864829330008408128) (lf 4362543129) (lf 4362543129)) (node (lf 729161) (lf 87970862727188) (lf 729161) (lf 729161)) (lf 17047716032)) (node (node (lf 12550627475) (lf 864785696656195608) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 114359947386960) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 130852622024752) (lf 7852564517) (lf 7852564517)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p34825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c7ec8f5884c73f6c678822f04c63f5c3c582ad20151e2e7ed8cf1045e098c7ca4787902e1e82131cf9904c63f6c6768cf104de1f243c387c11f262022131cd071fb633b4678822f0b86171430f8d1f1f720d8413183651a02345c80587cb0f161e2468782d3200e32dc0b58175017e003c0198cc6a0173f6c678822f20153ee6676861f1a3e3e646838fb90092093480682f91f893ee61198f99054e182412f8fb919d9402e15980c110113e5615986511f291f0e3e587c31f25401e7cc824719da08cc1908399200e345a7ffc3f919a91e063c0800e9fb7402c68b8fff1fb63ee668383611f714016098830c9fb73f6c11990050c12097c024900d05da402c68b500d996e193c67d8cc102c604c44c2500b9f32401414d900999da401e1b28d06a00b3e6467d8d1b054e0bac7cf4ff386ca016c68b8ff304c91e163c2800ea007183c3415001845a09941b5805b1a2e0bb46604ff38c3e3fca7ffc2e719d93ff64098804884f100426484269ff70ff42fe8541081d3fe61af8d069fef08cc026834d04bd3fd626284b30b613e667cc8d0e8fb320543ec4ff385de347a7f8c5ab09a53fbe38b85769fcb10042134fdf80da15da7e4c6210c95204640588109f8f0bd468b4f999f8e348467d823317663e641a68cc71a0e3f2402482d304b63eac3048d191a3615041498fbb157d3f267cc83411a020d346638fc71a42193c1198cb700663f7c7d58d1907fa17f42a0878d081e126c7e484a31a3a183c32d825b0d12004c1dc82c49f9332dc7ef8fab1a323f1c69085fd1f320d3466385410c9e0d0468086c519e23f243c1880d0dc13f2605f8f99068234041188d070f8e3f441598fc90ca60d8468b8d1f05ea33b23c6c6c50fd61e3440886e09fbf3e641a68cc7068234040b68fc71a421b141188d070c9e0b1c16a8cf11a3a194405f82b30f961e2c3ee83171f920d8468b8ced05ea3d627ccccfb1fbe18243078f989fbf3f1c6908feb1a3217f41fe823304b2097416382d305aa00ac0268cf1196e3474663822f017e194425185410566103c3e388150fc93f1e30982331f8e3f647f24f999f32346a327c64f1a0d3f5616a8f989f2b3f6468e464f9faa34047ca864f071a0cac7f78d21067a3f7c6634fef9faa34047ca864f071a0cac1198fed8d920c8a7eacf950622193a7e9cd1f10130be466047938f2620227e7c8150f7d3e561178cf11fb608c4680822f1fa633c2327c32b1f9e08cc327860f1fb20962327c32b1f9e3fac68c83fd046634747f28d210bee193c7ea8fdb19e23e5412e802b0092013465b8cc7017e128c7ce8fb705693e5668e8f9519f53fae11980510c2a09727f4c5f707fa00dc251840f0db619c27eacd1d065633ec11982591f2b18247ea464f9a3a0cac67d82330c9e194468f8cf11fb63eac12b8d19009232dc26882f109463e527f2cd1d19f61acc38c8d1a9f9f3f3c6808d071fca343c16a8d1d19f61acc68d829b06c233b23e1c78b0f853f9e7ee86510fa21ff62e787930ff93f961958233065e0cc46638d21009a184c12f4fe3880601a42788629087d3e867d08cf09fbb19441584fcf9f9e331c119832b009a3f7412f85d51ead3f766838fdd19f6343c16a83991a3a345c3598d1b05360d946764fe18cae19642d84fdd9f9e331c0ba832b1fb93f7e0ba8fdd84660c827edc2c71a1d3f4e19582331fa6174c2ea8d0f073a0c9c01082c49fa70cac119825f002600547d083270bc60b127e7c32b1fa63f3c690833d1a0d3f4e7e98d069fb30b546874fd79fa20ac465b865105ae34727e9ccfb067a343c69082d51a3a3f4c14d8fd58d66346a7e9c719054d3f4605f82ae9f9f08cc364861304be00541924fcd8f823f2e40b87c89f930e3c7dccfb91a013f1e12c834f1a1d3f161b28d168fbf1e343ef4f979f2e343a7e1cfb70f3d3e5e11983411f2d3f0620080510c2a108a7dfc53f0a8234647dec40100a218542124fbb8b0e15527dcc3411a1d3ede40a87c68fb7205c3ed4fb580aa09b226bc3611a01134626b859f09a13ece24984d2900f19c407388070f4b1fd43d24fb18f463ebe40987e89f5b1b241934fab8466014430a825a9f5315045024fa790261eda7d2c5fb007209127d1c66501aa0b127d0c39d1a1d3e6e7cd825e9f3f1ab468f4f9d8f3e1f940738197081d1fe63c587f90b9d3e6e3078f998d6634727cbc39906420c8c00a85d504bd3e5665b8cc102c604c44c6468b85b21a1e34385d30d153e4e117805b04c93e462cb84da9f1f016430e82649f1b03542d8446d88da11742bb4f8b9f161adc35a8f229f173af43588ebe9f1319743514f878e821cfc2f74f859ec20884242c1fb005111fe242856508fd197e200854d0c22109a32ec65f0cba16c27c1c58d03d53de67bc877e9f0316340f64f7f83f6035a7bec489094d3dee24b84fa9ef315dc2d8870f0e161cd42f74f778aee1db42d84f7587ca2db27b9c1a503d53dc621a848f0a4613d27b7c2b706013db639b82b707760eb27b5c43509f13da639b87609ecf0bc41d64f6599d233cc1408cfc9ec7163c0f643a983ee0e4a0f7c6650b6107960f7856903c90e9e1d485af074d3d860e081f9044119ce33986790bdd3d7e33a867b0bdd3d760fe821a9eb7145c2534f599a3e34743548cfa818f031c06585b09eaf05d41924f55845609027a9c04701f5) (ReplayFast.packedGroup 6 0x409655b902386ee36ba810c7bf157e1be444d86f504b22acc80c89e9201234646638223156e25dc1858e4b06723ada3dfcced15861de4560901913d2402455b8d190da214cc2bc85471a2e05f43df8ab4a03f1b9c37a901b8d2e1a742f750198b021b4480c8ac10de21bcc55f8ab30a66064c2a350198da2402455b8719198e0dfc3a783f10d663c3a80bc6e90dee17ba80ac7210e91404e3508abca01706347d0500999da1dec5614d1999da2b0c68c8ffea00f0ddc7044d199a32331c7f6ce0907d237da68ccced1586331c68c8e191566226c1f18fed156934666768ac30da21bcc560900707c63462803ccc71c3140061888ef09fdb0c447f68e029fff1dec55b4ff98b1e07a27f9c533032e15f42a34fdd83f63f4e08882189fa30c441d44fa18a66151a672c5330da233927cbc7231a3f1c1c1e9876699db347c6768abe9f2b064c6784f5982562af434987649a431b443a44d1f8de22b0468ec6d10f6d331e6638abf0de22b0437c86d107961dec3db8ac29a371a1c06e866f1a79346655a8d178e521d22683c17d031a27a4660c58f1981331e6638ac319db33b45254cf18a663392676c5330da21edc56086f31566065c672c5790a8d331e5258cc70ef62adc2bc85330da21d6438d83cb06a2151c0c689e90f7e32da663ccc70eb22b02663c7450ef60f1a660c225196f06f40f44bb38a6e1bd432e85ee8fdb1b9437785ee8f93163c0de81e90f8f05f410247bf87c2163c11181bd03fa08844bb81eb02060c2c2908071028d1ede39187488d1706f47ae46898b6a161c2a94241807a090232fc5b308221542317c0870f7e20543ca462d8c5e18b42bb464f846a18bc32744cb8bc6179c0bc8326855b0ab468b81011ff23402158c00b19ca04041588d0087431f643d942ad855a002c6728cfb050a341a156c1011a02002c672822b055a33b417382f505e633c468f8cc11ffe1f2c40987b707410ab60808d010016339415884cb19e2002c67282ad0f921ecc660881505f23e52265c1011a020bbc68f861f20021efc40a87b3020234040058ce507430ab4158c32d1a0d0ab60058ce5045608f411f802b007a00e401a85fb0bfe34646638cb71a3a3484264865e8203002c672822b1a0e33ec14281012016404c3d988150f7e0ac467683a11a2e0ab467882ed1fe63302156c3a11a2e0ac467681012016404c3d988151a0e002c6728cfb050a0ab43e48fd287434024158c2b11a2e040480590130f6620543e3800b19ca08ac17382f505e6401c67842b18202402c80987b5102e1f543d988150f8e341c0058ce519f60a1411583e9061a0ac465b813119820bdc1748d1f19e2194c80b42b199f6040468383e92016002c67282850456404c3d987b50f76205440b87f50f8e1f543f6830d056233c41d08cc105ee347c7ac86530d5a0acc6878d1b00060b6430187190eb6348434590150936132480f8cc6874304b4080900b20261eec3fa87ed0f6620543e38239001633941158bb30182343c15986511a3a0b6407e849b0996132468c83a101f2008406386cd06510e860058ce5007a040411c8015008e0c8466383451ff63482158c10104720bac7ac865b01920b4416241019f42343c0808d1719f6002c6728d0707d20e34142822b17660e841cf82b120261ecc3da8815102e1f1c3ea8fd11fba0c3465b8d1d025a3f1416c80fc856333ec0058ce51a0e0a141158bb306560ce419d8cc71a423e5c80c82410f6620543e38fd11fba0ac465b8d1d0c9a3f1416c875f0c161a2280cc00b19ca2ecc80d50139a1e341c0058ce519f60a148099018a03f3fec68c41018732343a07ec0fd0026040280ecaed06fa2aca80dc6010bf6346468e804f1fea197a80cc00b19ca08ac11f823d0bfe3e5c6905017817e0aca80ac23902ea0d0c19385e309ad404e0058ce504560d141a18d21198e17fc01c8242a023163c807c70d0e3d40363ad83c6a017341c0058ce506720cec6638d211f5b08e47d650079a3e33047ffc6531fb11f2602d822b0f9209942dd85c3047e3f547ec47c984561efc3e08815102e1ecc3e4823f0b7a3f627edc0650aed3eb60ba834b1f593f6606082b29faf162c324871e881f0ff4251840e9fab3edc3d94fc78fea1fb27e2c4b7099616c27dfc04703513ee626385b09f3f19443384f9b887200a27ccc3fd0a8210327abc2391ead3e5e0058ce5005600f401c8d19198e15340ba81b09f2b347c156c61f0ca60ab23ffc0bb0262037a3c5c5850aed1e0e027854d0361193e036826c84c7013c32f400b9a1e3e64005826305361e2a005c2631fb633c4119800b0ca2194c68e8d1f0c1e193c12f804905ee4032327c2631fb633c400586531a3e341c68783411a020d7c7e3400b9a1e3e64131829b1a36002c30d8d1f19f608cc32782f7201a01247cd464f9f32098c14d8d1b06823404005861b1a3e3fe47e3400b9a1e193c1a0800b1a01193e6838cfb0f06345c1f48d0f0c9e3ffc576478384c63e6414d8d1b19f60bd47cf400b9f32098c14d8d1b1fb633c4117834d069e331c69086c50be21ffc3c187c70fee0acc00585ce8fff3e64131829b1a3617c4137864f0ffe203431d86e108823efa404c20103fe00a23d0c3d7074d1e2e68d8fd519f5135e3ad868284c733b468384d71a0e33b47e282631f2d0ab611787bf0f8e099400382b284c7)) (q (ReplayFast.packedGroup 6 0x23c04d81f90909408e35c84db0cd2408a81fc4350a4e40fa855c11d16112af62c48abca15303cc01445458a661512853c1bd04460f34852c11b043d428e8268b08a14310ac22b50878b0e421a84fc0710152262484ec309028d426e0cb8204a1331de458750958a2a146c2858b07160a3dc45845071832e3e823c7c00f0fea1e3a82ec37d07dd2af637f8abc9fe714dc2da905c8ab714cc0be854683ab188435141cb83aa156c0e5468b9fe60ee42219071212a1de457a868b13f640761c4903a8d170ee41ef868b0886088c4c28305203a0fc284bc59904094256838844321270e0c848c30707e1421e29b9086a06b14dc81a508f81ba140c0a250838a6e197a838c77920e141fe20984d0a0e32c3c1dc8aed08860de41ef907f0e0e07f40de868b0442088c081898902562c24286869320e141fe4ff818b20a306dc8244ff38ef23fca2a7c4170a9d3fce83f8b0f0886423c5048389036e3fcc1ef90830ad215bc824817d031a41445904ff38da21bcc3788af51fe62c82847c443161e423c1be83f0a11f0c144ca908d84463ffa83fd07f2112110a845c17d204d42261be903aa10f1bc4828508586fa0faa841c1fd1eba412e82582209a0f15f46834abd8a6e16d455e507d837a088c10c81ed03d2044483e507f8886420c1ef907f070227fa83fc73703fa0eb40de8221019e163c1d588b3116e110c1bc8aed0de60c640928029034207ac021835c9ecb3a2c14b8f649fa70e044ff81bd04463f4c83f508387be07f4221908313fe06dc2c09085131201f40e95085836e046c11085690ade41240be818b031a2bb458586f320a1420e383873703fa0eac1878443037a1a2c1108223020626240958b090a1a420c1b9855f0d261382841c50d20f60c24840c6930d7d41fe45988b706f207b40f48aed20fb066c832507b82060a0c13e81470a1a04ac5845079831a081283bc1a7033e00a2344c1f70d1141d62da8760a0e7037410150718eca165426f506f891e16c2836c5ad09a941ae3348760a0d31c8c3b350678b1240e27c0c0a91f01419604d808f0051418e2158560a0c31c4438985eea0bf166468f505d8b12154a82bc66f01ba12a27acc07f03a534f618583f09a0f06340e74ac381ba34f2560c3cf07d52afe1f18f5c957b06942a94abb823a3dc255cc53b0b612ad6313864a949714744f4c07f055925de06380288f930484014468983160812221ca4b0f9227a4344858120ae089c4bb84430b0e162c55f8ab91a0e226e03f854b836e0732221c44315861a243be8ac10e46415c1fb854b156a07f444d85750e063d64110454ba0ae1a2411389771496152c0fb8205040e05f468380dd1575226e2a5871f08862b0c0fe889b0e0e1d943468693157a04ac11083030386189c136505b8abe073282cc07f0399415e344844315861df456087230e0e1d9c3b283cd07aa1a4c55a8abd03fa4156095821c8f931a2411287c8a0a7182412c504f83f200a2822c575156f0f647ae46899496110c5618ab7209e27a41bf81b7208a152c824817d031a2afc29b8688a0a316d42a9504f88862b0c1e98707037a413c8198ab4a09f07f43b58693157a0f7c826c12b0441412e08d82288f93292c7ff8ab503ee1f22824c581039d411e387870b0bdd41167cb8ac0a0671cb468f4abba0662aea407c813101d40ee1e983eaa04b0f7c7ae4fff87be1a2a221c4431ffd404e39d87390bdd3eee29d87390d9d110e2a587791582292c2218abb0cde14543a5874f0b32165410284a502fa101c2a08abf19db14dc7dd44439496152c3868ced0886404c812822313d240c455a81f7040a05f40c69033a0722afa812ca4b0e1a163c2c389e9157e063410281f72065404e5258ced0d1a404c81d8565204a2af4821c5252083123c81fc11d09e940ee2218a4b19da152c81d8ab503ee08140be9039157e063411189e8a07314dc81c503b88861dd45258ced0a9607f411189e90b0240ec08d8220a07b10a42bb503b836a15bc1bf81cf02fa063455f90398b66154a81bcf0d067239ca809c50b202540be29b855288871de43868443205d40d6208854ea05f40bc819cab520631cf41f08776a05f2b041f3838d0e520f1c3a58e230d5240b61e783eca057149424784cea053180c3415023890e1352221c7750d1a1de45608ced0e1a292c22190130a96142c812871f0c661ae435f866f07d22aec8118e24a04b163c2c3858b13d22afc55c818d08563e467c8820488870fc4560868d0d2e1a8455e850b1c1e110c33786b31576408e2948ab9085615fc22b84db09c201c42cb8103040e03640af44439c1e2b04709874b0d721a1c341860d0b2a14a470684db08862ae2810c66f0e9d406629b854ea02b05d41905009836e073a68cc1f7040933b64bb83e70e1a152c1858521156633b43bb868d0d7e18cc38f89770b1e162c4f480b7157201fc1148cce99db25dc39e8ab5198f0f3c3df4ab3879a0fb205cc1c3087215da05bc0b7002202e244ec37f07d51efe18583ec8a9733b4561854b0e622b0436890148a97292c6768ac320122adc3868cc70f7e2afc37c8ab3204240943bb90230f7e2afc373853719da2b0c80c89e90b1e3464386889b113a152c0eb85770c522ecc813c1f10409409637c8ab30dce33b4561901913d2402455b8cc7113640940ce832506ee3b9418883e31569) (ReplayFast.packedGroup 6 0x2c342a385370b0e110c4ff8f731f4a13f42948b070d0e19bc3bf870d19b201c423184771bfa15dc7178293036a42ca66cc44319b23ed431986c10522384a7daccd90b0e110c71790df050610dc21c826d1bd53e967b98a631f4a27fa1c3c587210640d40be86f9070e072a7d2c5470d162c342218fe71f6a145484a8b0702963e927dacb0d1f6a2c1c34390cb8cde38aa7dac0710b0e16cc8418fb502fa38a40e582931bf13f9e2c38fe70a2a142c5838b09082210d423e4fe78b0e110c66a8f8f21d61c64707903505222c1c33786c09ee7298c3458b0d0a8e161c7b984fd0a4e14a45848b07091219bc25284070e961d3c84b86d11fb305f42aa4fd3809a15527cec7070ec93dce7ce807102a2024c04f8f729f6b161c38c847120313dce531868b0a8e161c22189ff116622dc3bf83e51f0a06d41058f7321653e962d98411206a1344267860b09221a0a7cecf9d21560ab27ceca630d162c342a38587088642ac7c786330e3240d458386870cde432c78f4f8f88fe438c203841121c13de67bb8f788c6f1d1431b4f7386fa3f4a5d9c6e71765205e1fe8f9c902b162486b4813870a0fc2405c22f1fcd1e36198878c900308d47da42418c0209023fdc22d1fb1103e2fc840e8fef0a0c7c747f584563e923f3c5891ee50c5e118831684cb08b413242b3845e0aca157c22f055d0ad611782b488170ff4205440d87fa103211fc22b047d091611582448a8714cc2a142438456090a11ec22b04791e2640987888f5f204c3d7479990261e623c2c8170f091f8e40b87e68f6b205c3da47918fc61e423f9c7e310011fbe3f187ee8f5b1fd43d6479b8fea1e6a3f0c80b0fc11ec640587b08b9f20542e74781902a1e023d4c8150f51173e3fb85ce8fe31fec2e744338fe210ca3c8c7f30865003e3c8800e8f131e2400750358b0a16cc81a50ed837a086a2a7c5b50a9d405611c90149ff700ec7fd425f8466097a12ec23304b9107e200841e884b100421246cf8a761b3a0bdc53d02f5096e119825a84af08cc12b426d846a09b22abc5370aad154629b85508aab14dc2aa4499880a1262210c4010841108e2008422887f100c21f42c5846e0b12680c1011a010c9e11c8326865308e4194432584720c92190c23906410c8e11c83229f771c447dd4fa3846e3e8a875c633051e11fc7d58ddaa1d3011405750e78d0e19bc70950e5886e15da86fd0e31612120c2408529080e437c58350e3886a149c24150ab8a1642ac84a50e1960e2c2486fc66f21bb122425250db836e42ce2c081d29cfb123c26946fb9fba00a232fc03f015d154e294847c8a9f14dc37d854e84b3151c2c38537116622dc85e84430aa6096457686f9034a197c2aa8fab08320d6c1ae83c707320c6473e871f0aea3e0c04b87c89cfb2c1c586846908e21a1c28a866f02023c7c1458e7c84b3110c85e85470aa6161c29b88b306560f2c85982590e2a1c5c1bc8e091e2a3c3c86d8daf0aaa3eac86c50db83ba068c6828257051e3992859c32b07962c342c3853706f238240eb865f160e1a1c3378f1084b342f419583cb0aa6151c2c385371166110c8518b0906f215dc3278e9104b211842858f0c84b3161c38f8f0f0dea09dc12c8e64a14710d42bb46378ec61dfa2a9c5470b0e14dc85e8b050afe18dc57686f9034a154c81c85550b462c1c2038fab0a220d6c1ae83c7073242cc2ba81eb00e2114c21590a2a1671c7c319845900e241ee0de81ea9d4718cc22c4637960a42f458688b1116a110c19583cb06f2382485985750e061c3438a8717161e3c54787872302ce41a436c86d50c6e1d2c57b83cd1fce07f41118ea304422624174907b1d2142ce85e832b0796110c1bc8b051c12151c2c390b30885436619e833f1cc9435e0f481ed033a419286ac4650aed434636d87489a9f42f46a784428a8f2c2c221854713fe427e0c68ffd870241422bdcd1915ed151e85e8b0b0af6162c221854702fa1dfc3868ffd213e1b442a0871f088606f411181eb131211c423b852106123b5284fc57b217a2c34585858b0886151c0be8ffd0efe05f445988b7037a088c0f589890146025c290909f02063e143a483e30e522bda7fec58b196d151e2bc85330a8e34643688af70efe1c3438f86332192088c81889890d1a148418486be8fd33ff43f4457b9616110c582857b0b1e43444ff457b8af62c2a838c6db20e115ee582857b08864346041818d0702072a2bdcb050af642f458684430c72146c86883c715ee07dc39482050e961d240be81970a8219bc3688aed08b21144583808108560d744c48b091f56149479950d1a17a2c144ff844321a21dfa869c42b040a150422850d18e1a4324859c1bd044642cc4c450cf8c12192a6a7c9890612353a866c111022a00a26a7c989161a2c1c34380fd0cde03746a750cb85221b02864c1bd157d431e0c68d18a18b141485050538466414a848c37d2121430e183838907e143060be902ea17b1a2c221837d217942fe39a87330bdd1f263e48f84a17b1a2c8488442a177168c85cc5af0ec142de0be8d188fbb204c3ee4387870e2bb2345c7790d15315662a8e890c9e15da345cb0f0d1642d68588af6a1670c24290857f010218e422b81470d7e10a421581030d1a15dc58485a509f542c639690af87aa42b6383876682cf1cb41ea8fd0811f06f408d81670432))) (q (q (ReplayFast.packedGroup 6 0x150a45ac4910b6101ee855807a9163063458585b31b7d15263499098888f10242a241c78a921dda080c1c1005101ee4ff8581038e04041c388b3116e111c03d8071012202740a981cd036a3f74827821880f727fc0db844717fe2c2c53189ff0b02071c0808387039a073c7028b0700f622c48808587116a2c342da9019009e108c32290f29c5b16b427d48b59a322bdc0fe87450a56047410e83e30efd22c6880906a80f72c1c2c381c702020e1c13789ff116a22c41bd8aed0df215547168b051f8201ec03b8d7b047a1ecc104820501b607cc3c04e2da10e2c3432490de9c0b381436886f1161a389e84b87489c0b16cc2c39019097a361608d815e97ff27fc0db838713fe16040e38a631f421b442a2840721e22c142048b070a4a2c2421585330ac22c242158f908a931a342704447838e0e1c4ff88b3116e05f4531818d03162c2c5768587210e36fc37c859f0b4616cc2aa844701220274055815302b23f041ae835b078e0e7418c80d70051111e4ff818d1616111c0e4858121ee071a223c17d13fe0404531818d1616421c6df85b3160e439c58641c7a19627fc2c0854b13fe040488690d71616432c6c285870b020e1c0e385490b6a1bc480c84471c5a013c57681a9066205d47024549820227fc2c090cb221a435c5858d8514c6071c2c38bff070e0dec57686f921722c1422385491c4e11148898560888f161c37c90b9160a2ffc80c8407088e15842288703208318cc38f4447960a1be42c38447208238a43229102a1970e1c08089ff221a07240be8cd50156027486b8b0b0b0e421c5868a631b7e062c2d98aed160e1be42aa84230c1a432a887c6110845435e86b910f13fe16042a550d7a21e14cc4ff8581221a04041c38071038e151420390d7160a11142b08a6322261c1c84c51138efe346457b83e306d23892888c42b09c1443e4ff818d14c544360808e0ea21707040bd51099f820d72883c78f0fe1437e2c2855508b6437a882c607084543fe0a8809d1f0943ee33786b8a1df19841624f8f80a2185412f4d4f8912136a080c10102ba3e3c6a78a6313fe160487790f78b0e0e1c4ff817d031636fc57685b30df22c1c2aa840720d62c147e084590c660aa2080cf8f13fe160408090efa1fe0732080c9ff14c6353c2c08f8f0b0e0e1c0be818b1b7e2bb42cf85b30df2155420390b9160a3f04229835b085210ac0808b0902a213d285cc0ab0c9243bc2414f8f94c6353c7c790fb02aa01c485c89ff0b0243fc0e78b070b0e0e1c880906b0a5643cc319864521ee421c2da8fa4a1ef2c1c8808587161a34643378af70d721a341bd8aed2206167c27d857121ed440e80c902f034e108a835c8b3116e149c3248b090552122483551018da21bc48108b0ca0d7161c38f85710e1a1c3c240877f080e105c84385b5094a42fc7fb906aa1ff06dc4ff50b994c6353c7c790fb13fe160403885870a6e0e1c45988b70b6614a42928b05161210ac0db81cf06f62bb437c90392032101c25d841b095a1144319871f055215d42b8870d1fee3de485c877ea1fb1c7c203863308a143ee2c389ff02fa062c6df908715da16cc37c8555080e2c1c58690f98cde438625285950e953e3e4ff85811f1d3e967d290189f1f27fc0db8f8e9f4b013c2114f8f9a9e3e944ff90e1039e0e1c6a780711f1e2c147d290e1160e43e4214844508562c2408e84f502c6121c06c84a6a1f30e1c6a78a6313fe3e3c5828b070b0e0dec57686f921e618cc2288407203216d45868d190cde2bdc35c868d0e2e43de818877ea1e7161c154871f1f821c3480c85b50efd3e3e2c3864909063e3c2b88b0d0de21c7a870c9ff02fa07248438b0d160e1a1c3378f1e9f4b353c038838713fe3e94582858313fe01c40db83871a9e298c4ff85b31b7e161c0e7837b15da1be480c84071f4a2c1482084510c6616cc2c390f321c2406407986f90dea43d612f82a8a08310a42159041161143ce20d841d1f4a2c142c384510c66438406c82030552164c12f85610df21c0c38f4fa58822435a6dfc58702fa062c7d2902e9a9f353c53189ff161606342be854a9a9f298c0388dbf160e27fc585818d0afa0e1c2a28fa11a9e10243688b0521e3162c324848121df15c438f4dbf94c627fc5858dbf0a5214945828b09085606dc0c6857d0a663e442b050eb895e16c27c8c7031a322bdc3838b0f20621a347c850e38b2e08126dfc07114c627fc585818d0afa14cc1c38545080e435c582844521c60364079814d040607dc57b81b71a0e15841b48707161e0f8c7b081ab1b7d438e03890e18236058a86bc64908fd353e585838713fe101c2a2819315da353c15486490c0e107a6a7c24f049a3f92345c7890f450e1e86b844313fe1a2c4c4807d14c6151c6a78309199e0e1c05b50db8e3211ea86bc68b045133661c090da8d171a2c66c8b05088618e427e89ff0b06020c22b855f070242ca7d2c6f915d91a2e66c8b050a36298c66c844313fe2c140418fa50a8e161c345871921ae02d402080450aa9435e38b85370b0e3ed602f8fe68d17110c66c8b050c72298c3458b0d0a8e3ed42d98b070d0e19bc7a54fb58886336458286391f69425602080450aa13f9e03185769f6b27fc2c184430106298c34585470b0e3cec22c83cb080e1be480c4fa5960a146c1564f738836406266cca630d16) (ReplayFast.packedGroup 6 0x1e424c5c99513161c1c2228560a007196c8015169863617ba8b3c19322cb0dec0e74b05880a16c2576c07b0efa2bb4582856915ee01ec5358a650a6627540db877b14de42c43838a610ac20f640fe842b044204ac53451318db6345a82dc77b14112c165368a6b15ee2bb453289d50a3601ec582807f0ef629bc85887230e0e29843b283d903fa1a4c3a48a690256416c897c575044143d631086050bdd416e368904120b52bb62c5807b0efa2bb2323c6410c8e17ba7bcc267054132de3058b098caa17ba576ca6b14da2bdc5848aed13a92c2658489d487571cf41d54b09961201ec3bd87b714dd2c26584807b15ee32dc87a8f78a203165c25450f5836e1b441fb83f915ee1dec324871f0e161c3c4ff81cd02fa0d641ae824f047221bc53785ef216229840fe8f87207b0b0c1d649ff80e207244ff90f09ef30e042214cb78da2148465b844307f2192438f8703160f06dc0e781d302fa01c45834cb7861201f475d8cf3039611ac2a08eb8961f3ebc2054b0d8ef629ba584cb0500f52c1e1ac82a7061e09841b94b05844e258a57bc5790b022812576d12b14bd298e03e8cd88d371fbc3de46958d361a542f749898c1a108a45bc43f0aed22ce034843e8a9f184420f44ab89261352253c6070551106e06280f884b31cf43bb41df886a13ca03dc07b03be12ac5318259217a068c55e8aed0b6a162429b88b3116e1bc43bc9019161e101c2a78b050a36106c583911f0e3e15d40b38af70e6e07f42d88487094e03744c482230af73f7440a441b80f6077c2558a630a9e2c1428d857f0b1209642da86f12032101c85e81a3033a14dc45988b7083615ec0de81ed00e202542298029085207ec2498f788af701ec0ef84ab0346096455e85890b6a1bc480c841b04be298c2a78b050a3615fc20390bd0a6e07740eb82a90c661c5c81e84508a9f01ec0ef858904b212ac53190bd03462af42a78649015a43d2255c1df210e096603d81df0efe1c3412c817d034a298c1e584ab219215ea255c07b14c605f40eb82051a3207c457b873d07c640c47b3822084b301ec0ef8589196e2c345318259160a146c2bf807b03be16248988b070cde44048178555225e167c20386330956129422886b901ba1224214868d13122c2427d815509e544c6586807b0efe1c340ef85890a6e22cc45b85b320721b4468b8af7037a40c40fe85770c522eca12cc07b04b2077c2c49083226244045835163812a06fc8a351618912166a8afc70b0d9d45760258420a2b315d40f451578b5a134a8aac42b1a9d111e2bc8446a29f08848a6c121024a00a2827d1250ec12c2e39b83b90ec11526133806e8a8f029c0f241df80f6163c2a481df116622dc5858a630a8e06f40f6809500824554095821903f605cc0144b0b80f6152e2c78cb68a93077c03d858f037a298c0f4817d1a322bdc864877e83bf2c2c2a58579229a05f42a2807b03ae077453181df044615240be904f0256409c110454993122c1428d852f16120ab42158549089a2ffe27081350d7d077e585854b160a146c2bc914d02fa3e8403d81d703be298c5868bff1a321b6c3198af715da1dfc0d0870d044607f481883e313121a3411086bf041204ac092813b229e2c228a6c07b14c6151c8a680950142076c8ac88b3116e455c8aac54b160a146c45988b7161210ac2a484e1020645528adc5650ae607aa8acca630a8e01ec45988b7229a01c40ed80a1012a453c5849157825645568278f84a2a71c1c834514f80f6163c586854b160a146c5858579116622dc21584570c662ffc68b8af7229e2c3c8a8c7231f3b1a4c7ce514f8e1a0f8c8188f850d1a040c270514d80f6452e0de9146a29319142f751478b1e07aa8a2c6151fc9450e7148de704ee376a8a0c1bd03d944d62808d4e8a972c2c531854b0a8d444e1268028a18314a423e8163082a03b4014454b80f602b42bc86490a9605f47d085450da2101c8784dbf8e160c8a68dc4350a592ffe368912e93ff101c2a248b18e461a4c3b2855d09c1157e34687768a972ffc7c1438780c20a8a03dc3871616152c2da89ff14c601ec4c485210b021bc42c38dbf2032101c44d8b07206a2c1403f855e91370374889454b93fe01ec4c48521161a152c4588b0500fe0e1c58585b30b02161c44d9135080e4062458c387161640d444dc6d114c627fc4588e268a972c3403d898914c6430458380fd1a350e1e4ff858114c6063403d89890a8a101c7d086d1070e226c582438793fe0e1c87880710a9544fe2d58760a27b1a343b2513b8096108a89cc6cd1ead44de84a82a8a26b3a8c8975133879a1d9a82dc45908ae150482d51318b161924897c71f225b1c343bf4bff8b1615cc2ba848117fe1c7a895c19322531b6c7d051278de24062892c5ab09a9448e2c286f5082e4062890c1030441447e32486450845447602e80b0a237006c0d45119a17e16c22adc6d10ab5445e3918764a22b1c7c3198456a227080c2cb84a6a21b12442f751038b2a1d9287bc2c1075943ce052841908f9439e1e690df83fa088286bc0410161432e01081a8a18301ec114455f8b0e421c378817d20320734203855f08a542e636890c089df19742778498a16b10a427050ab836e0dec0e94bff8da22ffa84cc42b09b941ae0228420a09f0f941ef90b5161d3e461f282209c0b182c3414bff880e)) (q (ReplayFast.packedGroup 6 0xc1c185894ca5170c1c221528998ae32843568ca6a2cb178411b85e722c94a1e16285d304bd4a1620185390aed4a0e07580f100514a0618c927ca4ff158c2b781e6a4fb06ec0bd51598ace456293dc1bf00dd152621c8548967f1a4c59f4ed19d8e3b442a08d9ca4a714cc2cd408d911a2244014408b8116000404651f386ba0d543648328a1e70f7c8cf4f8b8bc208d411b85e70d460bf26d6cf8b1b5906ce0db81b287ef07041fb4535867a47ca219c58521e505be29a816e87ff0ffc2194eef8c22494a120c1bd1ddd03fe06480fe845708ac120440f806e103a93cc5790a892ade0de8ab6a4ef0c6c7dd5275861e0e5c15582e106820b7a8dfc693237e1da2939c51b0d812ade1128ab68f1714dc3c544ef8a0a10ac26d40d18b62034427747e7815a1f9a938c06308be10fa937c1fd0e6e16dc2d8526d844606f40f68fdd20c949ae29c84030b1e49a63868576a4cf1cb478e52659e560fa47865263a4be2312930c0a70c95497e33788baa4b314a492c525d83b215da7a6c72d0e4624227a5cf4b1db21aa47a64d919b1236dc1968d9084eb336c13a525b8a02122425452598802100c054858d08f9495e2c385509e27091c1544e799dee3c4c1968e78a4ab091c1ab52538a9a1092928c3b7056e094c16d51498c7e4522927c57d2015493605686490551492e1e69152a4931a4c3b45217826a485a923c719055149163ab8682884f012c3068426a48702447bc5241847208dc1d7523f8cce17ba3fbc22d0fed0e861d08316a3ab01248ea523da02e1c7a91dc6090092096a91ccfd523ed48de3628316a46b0a24221523380ae0214918c7990f9548be1a7871ea45b1c641ad522b8c120a7c021825aa43f0a7490f52298c5609b2913c4890e463c72912c4770165488e313826ca443018402e82fea43f189c90ec06104d9486e32882b2a43304bc90bc05701094856220852aa42708e413391dd0bd200a2908c2690545483e2bf8b72a2e745cc06f520d80b247fa905c65123d9482606082b2a40f11dc29752058ca60aca901c12d01f5480602d91fe801b0c5c00687fc84cb016c13251ff8c3e09928fec3b7075947ee33b85ee8c3b016c30e8264a3f31bcc3b04b1396260c328fbc035047947d67ea82b287ef3d841fb8218a3e70ce473d40e1806e102c7d880e0a3e300d47aa51ef88d63f02589cb1305651e763f7879ca3db02fc159518387b6460a8f5c42b0a0a13728f4c50b09bd460e1139182a3931b24192414b807e052c8e44b8b8a2a142c28d8b8aa3cf195434051e580be07648f051278b0e16d489351198b6e44628f1c4710c0e011421240cd82e603340144f1f945240d45154f1d8a161a4c3b2855d09b538ce322871e9c631c7c0f58dff808a181c23884229b5b3c7c75d86b31e3933a632d860f05961a12673ce331bfe1acc71840ff8592012407f427584ea39ac71e827f19cd09d613a8273051633ba13acd0904ea3a5266ec5b50b6e3f9266dccdd051209f414a8cda99bb3374147827719d133766d68cdc99af335c6f482751bb9478602080b4a3bf0d748eec1750651476e009802103554766008801b0355475e02191d58c1e096a777c2250435398e06e81489b5b0a0c71a4da7804206c26c4cda71b5a398c19e8d889b5b0cec19c8dac9b4f3bbc6d3833f1ca5474e02381b0a3a3148428a8956a39f0f748d351cd824e048c01451cb8096472606280faa38f032407d51c5846a08cc15251c3809a01442a851c1856e0e9c8db91baa37f165426d51bd843e16b42b984faa37340648dc902e9c47387c3568e22a37740bc80c81752373013c0d451b78b42168c1d651b584d218c28d9c52f210614b28d8cf61235e08847c285ad087a13d28d7c573038613d424b8028a35b13e427b85730b5a0882841c585210546ae023804b0aa1469e8cd91a6a2730eb489c83a6a353099c17d51a7a19a12168cd821f043a070c24251a5813a0244014505b8092416a8d1c5d5064546061139180a34316ac266519f83fa08728cec5690ae6120208cc43d023213d28cdc1f90382086a8ccc6db19e1465e3838370a32b1a6c205510b83f2442a8c9c2b705c14646274852ca31f00fc07d518d8a02462e24484dea3130adc1d351878d261daa8c2c6cd064904060e18100a307046c10e518187b642928bfc3db043d3f2e1da8fcaa2fb19bc8bc517b81ba081a8bcc7290e9545de24c85b0a2eb1cec3bb51739f4e1e8a8b8c57d225545be309825ea2db11cc2308576a2d718943118576a2cb1a8c17f505b8c1e0b5c12f50578d963d5a7e5c3d719730adc1d64b1b856e0b6a15fc2bf0bdd2c4e7e587d495ef348c65c813b1ac12bb60c5904893ff07dc10341b3831645920d6c1b3002a06b24c5c12b1ee103e602480f8819f033c014400f80f61df400748b9891e04ac27d400f95da01ec007822713222c7c45c8aff21621dec59048b98a421dec0fe83d916421c8c38387650d1a1a4c58d812b044215cc27d8487091e415c58a400f95da01ec0078a07044e253c45c89fd2162416a45cc5210ef607f41ec8a090e461c1c3b2868d0d26280c09582210ae613ec243848f20ae28023c8c72321a1003e57b8aed00f6089c03d877b031a08140fa81f30b3206342a283fd1f421b4429981b71ffa41240e68443006227fc4c5807f00e62c4c45c800f0e0e1d942b0868f0d26) (q (ReplayFast.packedGroup 6 0x437c095810309be2722416c70d0b1e1dec4178e33105920be4dc909312fd20b63bd89b906ee06f42c7882f105a1c34560909307d626b44bf83cd2062437c7eb901b1fc614ec2bb53d1870a0faa897d12f0eed4f3e3c787cea79b16040d9510fa12a443a9e5c0ef01ee00a2825d04b04353fb67f68e188f871f0c3fd43a18b7a171c1d08244a47f14e429d85a50b4e48fa9e4d37f0eed4f1e3038424a41319449044df19c320e3c6f852d58f963e9c3ee92d4a78b194415a53c38c4e01ae327826d00d615da9e0c3d7259d3796165922a9bb337646fb82711bc94efe0998d34a77b05b40cc53bb8bfe0cfc01c82428297472c0a5847ca77316bc11053b786fe2b02804c37f20114ed62c18f58a0ab0f6c82a47698e5a0f443b453b3837a07b49368153276307e410c53af837e088c08a8218a4770b4c91d53ada756346c298434b86963d5a9d5c58b0a614ea624a84faa71f0f5c9c753a78d264e129d2c64f04da189c24053a3846608d415053959fd609743048480a55b1224280866f0951374e9ca8dd28f3b17cc226808b0f3a102a12bd2ad05c2095a98bc42d262d4e862c7939f83da07a402e804101994e76021939b8c1209729ccc53d0a6e06c28bfc1bd044a45fa9cbc6c906454e0e0de9180a57b03744ff515586a64af23fbc5f30fee102c3f187c08ccb0f8c0fe873d0cc93d9e0fe873d1ece40c277cc58522a939ee77c8e7b065a3c52943c341058e0e749c1832700424a1a735ce491cd609f471c4dd39ba6375c1498ddc9b17362c19b8e70a72b4e5414482851c214e566fd828d1be94e4e31688b686eb1c1c1ba53918776464a9c7c3b507f54e360b981a8a71746ac07b800ea71314dc29d8700a70f046c11081631ec2070c941538589c2137c2ae9102a7070054009839d058e0b142f18326902f17e42518816a0fb41f40fc926c958703f4561538182524a829bfc6430c7a404a9bec69316b93dce37a85871ee5152604c85488a8715e42a14659896619621fbc1f907ed2ffe2878bfe801b08c40064817806e205a909c175242546be0e091ae97672ecc81a537b8922199a9bcc6f120694dde1a493758d921c0289ec4290aba44f427d53738e1a40c29b8c6a120614dbe1bb83eaa6db478c02284250c221c7a9b5c38307e14da631e843708f54d9e3098700a6cb18e4939536381620a9a9b0c269054d4d7e3058700a6bb1cfc3a091491f0e1c3c38f4d6d8e461d2a695cd2b027635b29adc53d0a760c929acc6a126714d5e5d9934ea0ff14a483f53558ed615748df53538582035a9a8c07121e14a8624792a096e3146c5b8534ba2920aa203ec07d26954d3e2c39038a69b020c66c534b8702074a9a4c0ad0b1a46740f55347820646329a2c49301ad2c1629c8b04a687077415353418d1a13ba99fc51b0a4226ca99ec4d509a2123c297529184724a4299dc0971f054ce608f8525091e13da99bc67f0ec14cd61788258a27f1344269854d227d4cce29e853b065149ee133927aa66302b47c1532f80e207aa996c41d0aa14cae2858958a653130c25b84f2a64f1a3435e52cb88564b2a992c309010233f20efc48f0a46077a55cc5ef1f0e2ae25b8c50b16e14c8e3d180e292ef15bc0df8976a643098434682fea63f10ec2bb50f7901243dc014531d8d262a4a98dc017004a06a298cc3c12571155e81785570b0a3f0298bc42f220d2dbe28d851516dd4c563068fe4a62700bc2fd8242a62305d4987c04d03614c362fd823e9ddf013c777510f8aa2443c81752db8b6e03d433f92da8ce719cc3b0528183364a02985c2b705f54c263e3902ea60f1abc707530584a20b6a981c27b24194c063ba8e24a5ff29fc0c98aaea5fb08e411b83a6a0eb2ca47b88b2a8dff1bfc83a52fb832629d297cc30125ef019c13652f58c1a182c80c52f3808e06aa978c2b920ed4bbe12382b7076e0b72976d28305b54bae3688554a5d302740af4fdb80d23f6a973c05d00514b964e689c108122712940c1ff2501457625e915ca5c701040d552e187c23df61db8f7ca5bf1bb436752dd890e13ba96dc48f0a4a134a96cc5f504894b5e1f092cea5ab0c5c2df8244a5a7275412389d2a5a316543a452cf876e46228aac419212a46ac8e1805289ff13fc8aa52cd89ca15da94ac2b705bd3df615b91b68ccb19942d846fd8c1a107a375c6fd0dd617ba332c73d252a0eb424cc6650931140e2818f7c93e727cc1238a02a597101c2284f9b88063e6a964c40709493dae391872916b918be3fb80590c5d1f6e3e087db062d149e2938f6aa58f10f403752c580924a8a961ce651dca0ccc6d752c18c5a09b2954c5d12551459611a9164a57f02b4153514580a24512253c421083e3f0402284a6a57b013412e52bb82fa4ae6123835ca3bf477c1ab52b782ea0c9a95ac233046e0b6a959c2690bdd4ac612382daa55f091c172510588d2441232cc60d0cb21a02956c60f04b94aae32d8680a553176c3404f278872026424041d181060742791cebf1e461ab479352a78baa178c34052a58872120a951c61304b94a8621e84fa8f1710d43c5529f856e0bf294ec66905c90e1e15483870161346e2408d1b08fd4a6e03080b2a53313dc27d84350a614a5e3059175a3ce45d434052938b62197494952958e7a3e341d652938d421262948c23306a94a3e127835ca51b0c1c1858980929b) (ReplayFast.packedGroup 6 0x2c469f890b114c12c0628593a695e708642d6903e94db0ddc52f4a0787a64d524c9c48308fe10547cd48c584e63af2461d077281d151e2a38a0711862bcc1bd81b72889230e2a38a071326230c113807b113a151c50389931186089c03d837f15822c044628b2307c64d5a462c54712e2281a461c9930a8e281c46288c300f60dfc53648c58a8e281c462807b06fe264c536cac127e22c02462c8c5034e29b4588858508322c1e37c855494db11042c386f9269e15543bd8fc116460d7485883b31601231653689930a8e281c0db8b1f0afa06346838ffd1f420dfc22186d100f62c1ca0e81cd162201c420488c3162e03cc6c248c3918a230c8d383d9239e4daa583c5471fae1c3459190b116022c1c58ec3e70efd2c1e03d800f2089264e2a38a070b02264c0db8a6d14c6110c5838b1f031a50748059059039a101c368935116212c1e2a38a07132629b40db85870df22c1c1bf807b0ef62c8c8588b0107662c74588905902fa40e48848554963b151c50386f90b0e264c53184430ef62c8c8588b0107b207f446288c30c923f5c81a85750ae22c5c110851701ba040c0a18071024a0484095848320ee46ca583c6f90a8e281c4c98a6d14c6110c2c081b71eb22c443248fd7206a1c0c3868b1701fa2c8c06e90b11a6e2c0411483b3160d151e2a3807b156e2c0485890928a8f151c4c9945116460f4c82e84431a3e16548588b01037a231446183df21be040c095936f163a2bcc8f59281162245340d09330a8a3151c4c9830b07e251441f181bd03fa0884081854713262314461837715e64a042c7914d0a42514e18581a1265d514658083cf0a8e1efc4c9544f86ee34f2a26c0dd0411512e28b8e62a89306942aa536b960242c45914305860a4daa849c77b1645151e2a3938300f5151e536908d1602512457982231a32424c0be85470885512646288c327f1511e0d2940ea6ab1a4c2879354a88b2bb45365357838a2314461822703fa01ec536904b0ad206d42ba83d315da341c8248b2315e62c7c0be90310df24d5c34686a124ee155458b8b1d203613fc20b8b10a8870c2c6fc543b837a046c10c543981a209629c9d43b287141662c190589d2f45242214e939fbe4e4a0f7c1ef07613a3674b8e39066a3a321a5c6c9069539362d086669bd337a41468dd09c7738ec75d8e9304e239a271dd4431c9a09e471d544384e60a147444ce199e633ac1388ce0a88303147a9543f9d2a0a24742543d8a52134aa1cd43914bd01f60db807ca877062c0c68af0a0030f3c80054398326062c5355437897a441289dc60722751b8e3a286e2a86b08bc06080570f0150ce1c68328a863162480c4f9980763e6291bc16d246d50be2a0878d081d50b60228988a8571d6c34354298946150451c516f869e45baa13c0a71ec54176182905ca84b1b448dd5423870a2bb234dc601081a1a6c1155421845206f486f53578a6e1cf42d985b10926161c3869031265a4d5c31487eb820215da284c42b0a1213822e6c3fd0bfa102c3f287eb10221b742e686c502de1e02611cc51189e0d84611541f8d521acc6514b4b82562d2a881d10309dd50760c68544a837089c9f854198f121eac08454178236469c8d5909502bd505611383faa827091c1ad4b1b848e2c6aa01c1a7280550460d38ef8a81f1be49a7540d877a0feaa05c0b105595026203889aa80f063410154058e1a3f5a84cc5092131500e0cf914c8a0703742815401a0ee40ba9ffc51711354ff60fe81bd0446086a9fdc1bd07be437a4d6c6f313594fe62c7907ca7ef02840f553f5a2d6192a9f9c32906b54cbe99781469567040c0988ab3044149969328ec89fdf017c0318feea7e3046c87953ef8b16428a9f6c5ad0b4614a420a80f3099d4fae20a809f08f9413e2db867f209d472e25e91caa2ab184c8aa53e98aee11940f64f9383fa1cf41f183ac8ff73f3c7db8f930b861fea9f3c6030d014f961f2812b0eee16ac2d784fb0ae608829f1d35b1eae1b342d853e1a4d624aa9efc52d206a14ba9eec32d1e094f6e11c823707614f6629d83269a6b1ce41944ccf9a6a04bc66753d79f62039a7f3c1bf1fcd4e8632891f50fe94a4e2318063087d25de0dd8976a1b31dbc949504d8c4645ac2368f158b0e10924e7c1fb043127264e48dae939b2734198833b1ca9273673283351dc9272686c8f149373088c86449ad8b6e19fc58549919a9e15743b2482d905a26e44d6877b139e1c1c3be89cd0e460f643b2868d0d2627240958301056e26427b6c7010e3d26b641689b9135a1dec4e749ada16226b24add3a1043d0ea639483a8905b20b44e783d30e0e3db44ad90b10ed626b434981bd03fa0f7c82689c89edb20b44e7897187a62272416c779105920be0fe8f6c905b27344168f97139d20b64e6882f105a25c44c8499f86fe0fc24b8c95b0b020f8439e897127ae06cc4cf53d7856e0edc0fe83ac905b0f840de90df03fa1cf4386882d2062267c17883ad076e2642417c82f13594f5668b817d061e1b441ad53d3848e452415148b5916a17ba7b6c3df1ed947f615b91fc92ff0b841a682de905f0f3c394882f133e2b041be897f0e9619a44b881f713fe26441ca80d9048e0aac16f482f92e20f3c3948fd0905b20b43bc89cc905b1dec4dc8377037a20b43688d170e921d3c1f583f1135a165435a86a9079a))))) (q (q (q (ReplayFast.packedGroup 6 0xc24840890c8b9b152c42d84010032100c00f852d0b9a23dc282922711e624342c5847d08f639c432480ae8b9b1d142eb85e50d0214b442d80b10a1a1734715925f103247ac3bf4819876a38722e6c52d10b602c428680190bca008c2ef85cd0ef61a8c07d881912761a4c9c28d5f02623b7240cd227255a037444c45cd84521d147388ab70efd04162c584808163216c41585010bca175c29680b110661a043379227106e1dec7158e71045102c62a58825105e207a046c0b11c4e023442d84050a7249bc419810510521dec8a88836820b101429c926f020a20642c08401036e40241bf817d118220b4683881c820b20cc7388ab7106e3e5c41440b1820a02c2083c707220504167138ab71ce24aba058c85b0a1a389c04684050a7202c49378865020a08a43bd915110cd041620285391c4e49bc432885b21e6040c08288b110cd04160fe8877108102c6082858110b6143400c88bd011a007c058852f036e17342998107110a10ac03f93b50ac20d8c68045cd93d224ba083c1b7031a41648048911212e1dec7ce8932820b160442d850d1c4e21ac2f285df011a08a43bd86a307b2006401388bd03561104202853924de126c20088a70d264e140818107020a437c0da9151112a3f0c4a18dc1039a402c9e68f9d00f216642e648a78b0210044a38899031a402c0db8ffd0da207349a888a890d7162c20285391c4e49bc2c0885b080200640138403117a06ac81288a7112a06dc531886b0c92120403881d306fe220c3bd91511131229e2c585810802100c0c68fc3036e298c4538649090201c40e9837f123e1dec8a8893ea4b31c1c88b50258b16100420183df204a360c0da81cd039e01c424086490bbe007c1368d7d86ca35f2713c08d0a96209428288f31c4e21442c0858b0802100c0db8a63114219242408071039a05f44608901031a21ea713c85b0a960234412850d1ce224343499355270a0f3408181bd043e08941e988ec9b8b1b440be8e268a0b152c42d8825088214bc2828851085614346e284e10d2639c44864dc5820639c48bf890d25d623b2282c441104a143400c801f038a01fca05408da4b202342a5850510a2216c00c85e5004e177c2859377273a23cc294887b117a06ac480818d1b8a1dec351539d8a96023443d885b0a96023492c93770a0a214445e8901031a4e729bbc69326ed4e7687184eea4b302342a5925911d9440e3499102a4b302342a5887b011a152c282885106fe06dc45e8d0712011416046854b10b64964479842b0a0a4e0c4768e7125d624329bbc77b12194bae1e991bea14318e485052e187a6461a852c0f516370edc58d48bd8802006401385870b66406445e88c18b66495a43bc2b707c21cf420285e90a72009c2d88f7d214902369f884050a7249bc0fe8223044e4bac39e83e3160a16cc82581b526ee02344328895128621861bf8d06811b00640138023003e218441d808d22e221bc970887690c32304430857920e22104970884891831604804818d0316230497088e0a6ef220c42c8927123e160483888d31efa01ea975c227255f101429c926f0efd49262c09008927f062c49f88e4a3d71cf458283e303fa17a40138f7d056e429619283b09f8705f40c6908312850f761ee82409b17088c0de8d8a9f03088c0de8f809b170f948524d898446429241ec72922c1152e2a590b1107a219c44c81f70d122394102893f880205f40c68889128d20f63bd883c86670ccc6c48331066a362a41ec54b107a216444184011f861a242c388d30df224fa7e1d0c7123d3e8639687668a973e84112854b02fa1dec8588d19113139ee4e68e7a9f4320f40de90b127c12c8e39489ff1a321d2c01980bf160f038c7e1921a9283088c59149178d521d2a47cc3d111f120f69db89171ce220f43bc8864907b1ca4738838d0bd2009c1e7832910760fac1bb837d109220f468c874902fa1b44a098840927f3f6468c4917a76e245c8198866922f0f3c0de90b1113234641f6817d1ff2088c185883691f31cb492448d98802251c8938948917b1be40d448a58e6e2c1242dc8a5122e216c49f48898b0e2c1a42dcfa111f21cf44a0885b0b022c141f18889036623647be88bc9f43250442d88a5276e245a738c1bd24d525064528917037a49ac49fc94107a6454c49f90b111f220bc45e493d8df224f22a8c5890aa12c160fe8b049b230ef4957493d8b125122199cd891b220cbc1998e70925b0a7c9ce48a5914a23e43be893f0e521dec8578940914b2adc3bd8941111247ac49e885b0afa063429984011f421b44a0e8707036e3ff42b081cd114a01c422290f1125947ae200858723d61be444490190aaa16842d1817d1a3223e47e588bca3d74bac47c8ab723d54bae46c888902ce1dec4a051eb8802449c49f858710b623642008019004e22240d492eb23d54dae2d38576a18b15fc8625121840e050c0f89120a6af16d480c40fd82b603f2000c7a50f5a038c00081088dbb1b143ef8811246e1b741c68745078d47ae0c58e26a39f184c9bb51a3897a03ea657c131195d44261a792a28ffb08b430f87fca1df468c12e5093844e046c9f891832302424c2d481fb0ad215d403585db0c560b141805093844e046c9f8918305f60c0c0fd90eea08b08dc11a811b07b60bea7acd16b0e3d2c8e0de9426963f16dc8374b1794de) (ReplayFast.packedGroup 6 0x34bc6208c210a6e2eec01a823d0f761ed43d2879b0faa1a6c4798ba5027634c422080391886181c9e3841f009e126c5ec80e30392001c0424039806a34bc11e87bb0f361e943dc88110f6200e430080bd03920214003800901c610240cc40bd88962f6469983510686313461d86c50dc2102407180bd040934c609d808b06fe0c32479c627177608ec29b829d23c6110c62182df0c06192c2208477114a127c622469b977600d46978c39050a08f43dd879b1f8e1e946208c21046a16942ce8c470d360fe47168d0917b234c462188f31c7a3fec4528c4d08921d64622815d1c9e13542984e4f8b4e169429d85390ad615b4305852f0efe1a5427d82150eed38f624d849f188a057429848f39886311c01a823d0f763f1c22086ad114a23cc625849b094631346248e398ebe182c8f34d319882308403082350b52169429c853d008a00a469880d69c6b011429b84250c1a129a716cc4718722eec01a823b0a6e2e94154813b246a021404582df000e110422680e31886126c37e469b988e30e401c856d0ac61a6c5d281c917b20d4438f469b838a2eec6208c21046a16a42d285390a6e14f40308e350d36310c022802901ae054488e882d08d604fc622469b97760a146208c210a6e1a6c2248c4502ba20b40988e2c9c6b34245ec80351a5e0a1411e87bb0f4a3104610818d0ffe38b65e38d318d5a0bdc625403980722e946208c21243e30e46238dbd19c2129e3598c48807334c45ec8d2f1882308411a853b0a7214dc2b7856300e20a2c0e481eb13d6285401c8c4d277615043dd8c430f3636f431386071872389c2f78e2d177604ec04589fb088219dc2534e2d84760b7c4fd4e278a6e012c9e39437088237066228141011536f62b685630e3d00e669785631a6215bc03881eb17b2072414589eb00723104610823b19c2312498987bb0f3636f45e38057010a04d461c4dbd80e208d42d385a505ee199c29d8539269534c66978537035a07142b785630a7a06c402081ed174a0a2c0278c430c0236245dd803504861eec3cd87a512722f1c29b8c390276021404580070896038c62284091a613626023939899c31d7c6704c4198820d8461d853b0a7a0ca41cc8c3e9a1314dc29e80411a1134ce622853701be03a405d8447178e34c60aa882c98830d946204d2f86560cb49ad8c3a9a1700fc29c853d018a4b9a684c1dd0355340629b853d25e533ce5f181c9175d33be5f081c9175933ae5ed81c9174d339e19d93dc99c3182c9c44cc98942325a4e4c53507320cca276c56b09da16c2279c5a509e514d64e485351b1a0cec6de49e996ea10245c249918ca648347e682b292931dfc38c8760927f05d40d543ab83fa0eaa49dc3e31ecd1fde01887f68f3b00c43ce48a5807a229249cc02d243124ce04a927a8d3700f434d49318afa5072497c5fb1f3d245e165900292270cdc91b49098caa40a247bc14f239523ce2fe8f9889330b5c8ea40d581aa1262462c5b31ee522ee2da913e9153142c35f45178a2e051220dc03f0835229e50c818d14fd229630091950455228e13d827919c122862d9932c84ff09fc4508f6505260a4467748a184fe33ac74282951d2909fe13f88a104f609f468448a184fe33cc1418ebc84ff09e4140827f19f90a3614688a11cd609e41408e4e851b228ca1f8285051a3a2a451ce391c6a0a4c71e48a184e209dc46248858b6215bc10d48779dfa371c1978f2090d7342c664832f1a0521966988d33066234ba42dc9df143e059c51e483782ce257a419cce710661aa43568e2e906737f43528dfa8b773d542dd826490572afc2ba903090530f6408e919e904b1a849f24819a2fa2c8a345c3e50d4204ac9f2876d225d177e35081bd07ca04ac9f282210ae238b22e6c0e300ee1a2a2a5d1e302c512a62c78225228102c612382a0811b06f46c440238b6a229200fc08d003e02c4011854b03fa216c2808489025a1734386877920621cf443b868d160a498c27f85b90a7e462c89a84a5095210bc05d803702121eac7d7840d0be61ae22e6c5cd0a964234433889906fe06dc49f90488b9b152c0fe85cd03fa1dec43b807a8b9b460c495454b8a96216c48685cd0ef623b22e6ce7110a21c3420084030b9a23cc2c59285036a0dfc859807109020fc432483071141173673888510e1a13fc346877912120dfc1f583f1079a1ddc39089168163216c046801f004602c42e68693015e14122e6c85b0a961404476869313221df47a640b1811a007c011885b01621c1c8c340b183fa4fc41e6876307a6100411182271106216482585750162247c893877e816316040c6900b088e3ff436889111fae228a057c5010aba353a011c54b11ee008c49d91eb1175008e2a588f710b61a4ca0d89130e0e141200fc08d10b6173400f81fd015e008c3be89491272122478e87211f96151a011c08d015e216c058850d0032008c40c891301f6220c06e85de903b0f7c2f2d42121e5177e495885b0bca177c29686a30d26357a40cc08d015e007c42d80b10a5a281c00c802301f6143449d8899061603748478d3b02060f7ca10450587a61daa057c01f0b9a216c058850d0802100c3bd870d0ef240c4296892712721a3418584ff0d7e24c4319858b08f5007e42d80b10a1a152c20080190806007c296850511e6162c23e847b0c66192405788a11ce2)) (q (ReplayFast.packedGroup 6 0x154356840d245a3062206c389190e0d3c652438987120a6c123824d185245bc61b43898886488c1288c29221230da1a6c25f069a0a6c629834118450d3612f840f0c120d341c4825b009a158c2b781eb0a6e31445ed8ceb1f510e2616a8c52869b103c12f80d90b3a101c2d284d50a6e15bc2b1834d03d62f6c6288c5719d650a21a6c40f04be0d3406c897e869b18242b7856304b601340f5834d17b603642ce84070b4a135429b8541140a2c540e484a318f10d3606c859d080e169426a8537176a10345ce425f881e101c06c86090b4a14dc2ce838909aa0d343c68bb50946097c12d8b15009a15045ce425f976a128c06c8039017e0b844bf8341173a097c5d4478d81b200e429b856f0ac604ec3c682e112fe0d040f587fd05221ec45f48541039227d23d8c037017e1ec23fec0bf18f22f7c62d84a304bf150412f478d81b2167420385a509aa14dc12d8443009a0a445ef840d18f10d361c48039081e00dc05f8609048e1e3409d834d18f21ec62518b06869b18242078389048e1e3429b856f0ac60d340be8541039207ac502434d8072182414d82470f1a09bc2fe803707fa08cc29d8539069a18842f7864d0f622f5c7fb8c288f6304ec05f805923da2c4c3e5879906fe02123c6c0d90b3a101c2d284d50a6e2ed42518b150a822e747fb8bac871300e420785fd07fa02fc11985370ade158c05e838904de0a6c123878d069a05f42a081eb140a07245cf837f001d0d3614d826f007202fc3d8834d17d62e744c88bd68f630a6c1378039017e322c32992050fa21ec45ce8ba3068e1ff43628ba88f6302fc4c88c288f1b2eac63d8991184d0e2611980bd0072103c1c486e318da103c11980bd00720e24371878d175a04ec01b80bf191648144c887cb18521e6431388010f621104043478d85222eb2371c34d05aa2f7c5ce829108850e2601b83fd017e14dc2b7856302fa15040f586e306820b5450284430f1a0a441c4800f173d1e361178bab18b631ec03a816d279e4812371c17d0ac615bc0f5853718da2eb4677829113e9103e2fe8039017e0cac119829f0f1a103c05e8bbb0a822f6424d849f1916321490284770f621f2c954880f0dc52f6605f8ffb0fca3edc9028c8a9777103c3c685fd07fa2eec24f829f007202fc1178bd90ca648143e58be1190a0d1c23b8c5d0f621b1430c87f897e70bcc06b4bd9846602f46454bbb881e1e3414f8037007202fc11980bd0bfa0ff4304822f17c2322c1a3865318ba0acc36287cb1f5e1fe42058619174b1104325440f8f1a00e42078c6d17c20d1c62e921f06c230a2207cc890a8202fc20787e5156b3edc90d478d853e48ac20380d90b4a14dc2ce834d06820b541de84d5243e1e3462d8c6717ba309462784a30a8209e4570478da43e1e342a08bdf06c22f5a3c6c0d90b3a101c2d284d5053e00e405f85370f1a2b845bd825f060e2f6a3c6c49f0946327463c84770f1a27c61b08c328f1b0a7c3048ab484bf17f47fd87e50f1a3edc90d8c78807314dc01c8c0b187e097c4f8922b125a478c16982d5069e0d341a08c43177631246268c3d17b230ec2fe942e93e300e46058c3f094e36f234dc56d0e3d129e29d85370c260d3c3ac870084bf30f45d28c3f0072302c2b7856318422f640f581c904be311c4f884a7177601241698bf30d3645bc507833d1899129e4f8825f188e00e46058c3f187231047c782d5094d310661c8ba5027627c412f8c470072302c61f8c2117b207242b1856f03d60a442b58c4309021e7422684a3141e312419e8ce1189927c612f8039181630fc2b188f38ada48ba12fcba50072302c61f8c2117b207242b1856f03d630e414882330b4a14ec29c85370b3a182412f88f30536189c4fa85ef13e20d3c6268541188645147de8fab08d219dc26949f1977630fc01c8c0b0b4a16748298feb05aa310c26a8c49094627c2610c5370a7a01341a681b091e73104610425f8072302c3048c3f00920b4c91d825f05360d044798c2097e714dc2b585630902120c25e9144978f14dc29e930e961311047de48f386c230ea408c04526291fde0ac82de8f63180c32540bd8c4202f234dc5370d3510362a084a316290a7622687f681fb0f7c1d84039987a00e461f40bd8a7614e43018b0880732fcc61c8039017a055c6208c21007e01841428537081a03f4623829d23c6110c0598c4305b211dc4528c49093a311207ec0fd0d6e3112206cc411842018401f8157088202cc14e8c471c6a310c2248c4501fb03f425340bd807230e429b8ba5017a311c206869b888211342278c4322ba3112206c02f1a5e0a1411e87bb0f36310461086ad0332312c17b8bc6817b2e9401782851a5e310461082350a7214f411e87bb1f8e1e6c05e8199178e019c0628029008e2f6420681c91b81103629c853d046a019c0628029008e2f6431380fd189217ec47b82f7188648fc20686050a8231320ccc057026a021a05ecba5005e34bc142823d0f761e6c6208c210a6e110405e8bd91a02011c0e293c71886112c62280fd18921aa462582f7242e2f1a05ecba5005e34bc142823d0f761e6c6208c21046a15bc2b1817d039207ac7138c430896311405e8135178e0bdc62580fd0d52312207ec2d9098603f205ec44b188a056c29c85370a7a0214416894f00ae10245e3895701ee453201ccc39050a) (q (ReplayFast.packedGroup 6 0x2fda02ac00518ba00340048349017e0aac29b8c2919163234636827900aa26446438bad04be478c641416d98fa1504638400d80120014195822f02da3044004832b000a08bc0b6800d04e230a2006c32b017e14ec29e91f7001a1eca117c0bf18d23094606920504e248e20b6c32b0a7614f40b68c0f18120d9417a8c1282db00d40b687b304860e2411e416d817e14ec29e800d9f6e50cc1574009800a02fc195800917c22f745f58bdf068248141178bd48013001400680bf065600240b683f3068a32ac63e83a1183d0fce05f8c8b18da30441d0d205045f3f54121416d86920d046464009800a003411a82ab0a7614e429b816d00120d0464386270536182412f923f0bde320c8a286771f550026002816d0da200cc00680bf06560d7411792050f963e9c1d08009181d0e8618b832b0a7614f41218bef18260fa41c883b706510e461fc807a862f14ec29e82f587320ca2117c235017e14ec29c8c7b183a328c12186270f663edc159864d0ca217bc3018ca682db1b442b68563208101563568c8a801b02fc155832b18d2317490287cb1f4e316c1218c0d001a1ab4632400d869e31ac11a86270536182412f923f18c20b547d540098bfe0912002c005001208ec18780bf06562f7c1ad82430f663edc9028beb06c22f5c11a862b0112486c5f44005801200d405f822f065605b40068005240a1f2c3e78fa7047a0914137828904e217043c78055184e488c63b4005801a0024002831718f60e3c17a8c6f05f22f2a17ac2f5071309c461342f5865647dc3da87d505e90c5e006838885eb2b04802400d801200d411d8005071e0c3c05f832b0a7614e4142824306aa0d6c3d987bb0f7a3edc3d287f3240a003411a921b056619342de85c3062e0bd46028ca707e6182c3af85ef0c4e328c31d86b708821a0464f849b01c604b47274317846a324c648862b011314ec29c8cb6801b02fc902921b06c230d46158c330c161d7c006813105f22f12006c0bf01c6126c8f34009801a00240448361181102260048bd500660034187835b000a0e3c60980bf065614dc17a8c1d240a1f2c3e787990f5e1e940448ba102760a440e4808b01c64ef4220849b0812153c60a4089806602fc90287cf0f4a2fbc11a86d1071e304c6088391055603642d485a50a7214dc29e806105e6035c5e1802902621ffc02280e3182a126c251849f1836305c3af815d0e9a20b4972924f01462572004c005071e103404483a1001a10340448005071e0cac1a785bf0b8e02fc155822f01b2002402a806105ea2f8c5d78cf3006605b414889390f2a3edc18b87808b8f04c41c7838d017e14dc5f58c93195600cc36285c705661f2c3e7880f0f4a038c24d9145193217f42a086e08b8f194465382d507ea40322dfc40d011200141c785bf05ee0bcc64945bf871e2f4417a8bce811300342068361046615b42b18c3501121b442df826d186516fe15585370d6a1acc6178c3104be30b42348fbc881b0034002838f017e0cac90287cb0f9a1ebc206836117ae02246148c2b00662fc41f985bf0d5230ca2dfc2d500f60dfc3ad86dd277a1b5c2a3440d817e48143e7868d000a0e3c206825304a2171c31385be8b8f08cc05f82ab045e03642d485a50a7614e429b853d0bde48fc33b82d5262a2f846408c83006605b41fe878f00aa2fcc014440d8b8e02fc90287cf0f96194c15584431f560a4c148840d24562eb45d8834f069a2eda206c0bf045e2f9c6438c95006605b41a7840d1949171e14d85bf9b7a0d3c207c6ad190d003605f822f001a303c1c48653240a1f2c3e78bdf18da00cc0b6834f18fa103c14d86ad18ed103e2068c711f560b543548c78881b1b141fe85fd0f1e1fe430c88008743320417a8c8a871300141c78c6f05ea31ea18bc5c905650ad63568c18801b303c002838f046602fc2b6856318da309c637834f001a486c9028c7918f609b605e871e801b02fc3e787ad17f208545e5813100b60422002c0bf000a09b46078bdf18da0d3c0068c7c84db001405f832b006a09b40b68bde84db0e8496a82b4801308d42d485a50a7214f431582f704da035c8894005817e0aac11780d9065616a42d285390a7a00141c487b304861034019816d0012244c18b85cb0b8e0d841af82b50f961e2402a8089046a18ac17b826d01ae0bd4014824d18251036002836106be2f5c17a8be287133edc1574005800a02fc1958beb191605b41c48c1d04861ecc7db87d9056a171c18b4389817e0d3c655800d922600263ef87cd055d001605f82ab01b20cac2d285370b3a48143e58fb71f4e1f4c0028009001a2f841218bd5069e2fb412f836117ca2f5c8a28fbd23c611a414d86e309a5090e01a8285047900363ee8fa7017e08bc195803302da244c18b836106be16fc2e582450f120154006826f244602266148c37069e3022006d00507122f0c60482f31825002605f92050d5a1f2c3ee8fa7065600245f38c87194a00cc0b6834f062e30642df82851ea9002648986ad17cd001605f92050f961f747d387d10ca60aac195824317c200145f382930c3647dc5ea834f17da17c4362800c800b1e643ee830f065614dc38c8bed06b6097c3628be5062e3ef48f1837d06fe0014004844101122e72121c0bf240a1f2c3ee8fa7061e08bc195803302da244c18b836106fa16fc2e582430f12) (ReplayFast.packedGroup 6 0x36bc18981a90056011c0208d551a0a02ec09780572831090e39e873107ce0f14803422f8e7a1cc41f383c50e722a2c191816d879e0c441f28ef080ab14f49ec400d87be453a002c05504be0914006800500720e6c0b6853b0a7a090c1179288848709140068055000a00e41cd816d0a7614f4a0f822f8e324fca006c25f00aa0ad4006805504be0cac121816d074208bc11e87b50faa0c5c1f4853b0a7a0c3409d835f06ca0ca45d48c67184a487ca0f431798f21aa463d400d848a05b40028039073a0edc2d4856f001a0ba411042b599221aa4649425f848a090c00280390ada158c32d875b059e110c12f8e330d05091615a824302da001401c853d048a09a48f982b708850ad615a80550ad615b4318824582da091400280390cb608dc29c853b0bde182c1ae42b582da1c641ae426d88d641aa117c16d00aa307415a816d045e0154136422f82da001401c8c110c06196c16784d682db08bc0b68055081e322a17acbe91952150464b422f8ac623cc0b6c24300aa001401c80d90b4a14ec2b7859d0ac608bc13284d505ea0b1c943834f245607ac18b8443053605b43548bea82db05b46308c7106c230b20b6c53709462c54500854102da07245db43178ac615bc0f580d904ca14dc5f48bb5192e319c6548c790a8207244fa829b13e10bd6117824580aa32243548c8a845f001401c8ce90936245c12286271bca090c02a85370eb61d5c6148bad17c2322c646813b005a4c0c02c87c10f8a1f8c3cd8ffb045d090e002803904de090c13c827b062e0d3416582f4869b090c1388279181d0c5e121827100aa09b4121827d04f609e40028039175631b4163922b18ed0bd68eb8baa8487090c17a8c3300aa1aa461a42f585ea090c13780050072196c165860f04b6004c1628917077230a217ac24318120a14613426d983a1aa460d42658b4a14dc2ce91451f7a11a42694245846e14ec29c865b0c1e17ba121c005007216a42b782e905ce088202ac00500720bc402a408984fa187202ac089074201541958245048508b602d822d1f9e1e042e28264848b303c5e58271017604c402d823d0f661ea4084424380aa001401c82eb184d0036916800c845f021c5848c828113001401c80550a7602246378c6d250e0bac62d836b184d022600282ef0071015602a80050072022416382eb05de08bc61583e900f60fe45f8422f800a00e4330805501120b1c29d834f0ada08dc29c856304f2110c12785ef0c421c7a044c00500720bac002803905de090a02ac005007208dc06c853d045e01541ae82e5011218ac8f98355000a00e41d1824398520d946404055845e14ec29e83b727e6001401c822f059e198411b832b068a0154122828d0486306c3598c18848700e411b866100aa0bc412187b31f9e09b417a8c250c3a319217ac36106be0bbc615426d97920d845e24245800a0bac01c422f800a00e43308237048a09b4117835a84db0e74999425f8ebe3812122c0050072198411b835d045f0bac00680558a7614e487a400d85460a342214009876e01ea002c0050012003402a8563068a15b411c826c80ab0cac002822f001a0d0415580d905be0c5c02a83e9072209141218bee848b02fc3d98fb72436300a02ac0bf1826324417a8242801b0364117800905560cac006835d05b6304412187b31f6e482c64486550c164912006c00506920034155856d0ac6323412280551905091629b91451f7a12ec234823b99121acc643422f800a08bc6368341181d08be636822f006a001405f832b068a31f42ff82450f661eec7db87a517f20fe403d830b01c6486c24d942b18f108be11d80050472002415580d90ada158c16d82df068a09b2006c00500120cac0068341068a0d341d0838907e608bc63a86b518f108be05f8243050a1ecc3dd8fb70f4a1e6c90d80bf0a6e2fa464e813f01c6097c28991e3045e2ed21c4c38919421ad464d43898556036416f8239017e14ec29c8dad05260e242218617054618ac2f7864d07e647d496c43f398361ad460b43a1806a00cc5ea438984720aac06c85a90b4a14e429e829308860a8c1548061008a00a417b80d6869b00140068345047200242b6856304d9003600682af990a1ad4644425f893e3322006cc85000a002411c80bd0d6e321a002c009000a2f7462e8033017e0aac0068c0d069a1eec3d2825f0ffe039c06f8bc9093604b409f919118c5097e01982ab017e0034606834d0f761e9429b856b0ac6097c1578c63027e038c24d84a118ce4c5437e8017008a02f4241434d8656090c62d42af84be2fdc15580bf001a0cac157834d0caa18348f383c10d090d3660693a118cd0bd655a87b2855f303401980bf0556036424d84bb05be319c3fa87bb07f21e9403d830b01c5097e15580bf001a3034019832b18c2180412287b30f761e947e3879b04be31ac62d8285055e22940718441025a04fc0988c63179213a429742af8936128c71c8c6684bf0ff45fb80330a6e15047fd80dd093e20b4631815d02aa2ea45e48287286a05fc49c400d8ada158c1a78c5b18d600346308055869a1c7a006c0330a6e45147de849b0882003407187a30f3201545d48291045f072404540558a6e478c2358c650d6e318a006c13f0276318c2358ba880130014004800d00aa0d046348c2518b6194c30f82790f862f241b28c5f042a)))) (q (q (ReplayFast.packedGroup 6 0x4fe451c93b716ce07f41f1811b0d16437c2dc856f0cca241e1db8b148f43470c89b45838b06020c85043a3846e08e43d0431387460c4c4ed490386ee0dec4f740fd8e6e03f2479d22905f5229639b83ae9093167c2d180d68b8311342e0483d8536189c97b480f9d6e36741978eac804b0cf46ef4017802e00940d841e183c24e6492e4011803600440d84801a29a12123fed09302364ba23fac04700920cca3f9c12b003d1fa61ed86e28fc71f8c6ca8ea5066e3a7a3f1c7e31b2e0cbc75047e3867a0cc46c947df8026369a3eec33118191f660ee87cd808206a23e1d38d0b611c4e77683351e510a060a081351a5509de34e8713206109ce1398de91bc509ce13b8e1104e6377213bc2770502375a3decccb04ee3332091c1231ef51ec61d3918507591ebe39b878f8b6e4cda3c6c04d256e175412e4771837e4cea3b6c737077243da3afc31b0d9d1d362d9858720311bf6294867f09a11bee33f85b726791b9685b8cc08dc708940de895b21d91b161ca917d0d8a0fb236ec3cf1fa11b161858b228d0b108c2aa41618a3219bc88040f38b5a168c0798525023a133c02281608cf3145487d4671815643c232dd0351b8a420a329c14707da040c1e68f848c9b0f0495d463b8e7a0ec2318c51901ba19bc880917a8c5f17e42e587e90ce1187e0d6893f06ad18767118df68c3719e426a46198c32186c75a832d1ca1186e19d83311c8d18667618e49066a3aaa0e3c7030aba071a2fac56d0cba411a1d5c3e30755172e2fc8037081517266fc8cd5027634ea2e3c5f5051e3d522e0c2830b81171637286ce8b8716dc26945c1805a18ba2dfc31d0d9d16f62d9906e8a9f161c2bb45398b1611f2273d1b90359135e3c49323040d103e29a92b71cf50ff66f88e0287bb08d411b82fc869b004488d42b581ea134a118c77b045f0ad4118834d045e1ce4398873d078a0f741fe8323062207dc39090d10ee21dbc2c783171c063bdc38685af0e42247c48d82230d1620b42908ef30a5e4f2477a86a50e95103633686d70e990ff611783dd056a08c41a683fd0b1e1c340fb87710b5e16ac39085a70b42088c0de8221133215dc8bd8b35040e1d2c06c866909aa134c22d84e70a5d0ff62d7877121d90fce2bc907087bb0d341ee873d0e720c8c3868731078a0ad4118822f0e7616bc39085a10ede1dc4188868921a2216442a8a2f2096161c2b981c123721c6437a8ee50bde0de4318826913dd0f7615a8231069a07dc1178a0d20f22ce42c383168747065c0c58a2e8743004c865439ba75e1bea1a6c22f0e7a0d343bd8b24869b08c4386822f0e721cec39e87210b4e1dec47488ed069a06f42c787490e961b4436d866f16b22d544628f590bdd0d3615a822f0e7a4f3450d42b58ef608bc1a68a5114e61cf45408731078a0ad418883791dc90d36117834d13b6163c38688830e7a2a0443f82310e721cec8a483918e3e0e263688d16869b08bc3bd834d0e621cf41e2823115021604441887f0e1a071439c873b0b42345c89586d1152a161c38f9019237645247f589cc869f4134325434d845e1dec539431383262a52118c731046208bc3bd8a96846316bc1a683dd069a06f4189822f0e621cf42d785a116b607dc3b8821b044626ec2c78205213645ec0be8b8516fa40bc9cb81bd0b5e08843988927124608c21a6c34d279a0c4a1a6c22f0e621dec51843138e6208bc3bd8b3a845f1cc41178313069a2684398873d165e0f9404693b7142d0d36398822f06261cf46638b2e86270c4c2d7877121da088c117873d0e620f9c1e287210d160d3c1a683cf06163b121a6c965069a26740fb8c7f107a2c8c1ca434f8b5e1a2c18981bd0ee2088408190ed044608bc39e8a71132e2cac28685af0b56169c2d0858f1eee0c2c214932f09ba05f487143138e7a08bc39883e7078a1ce439d85af0e4216841a7838906fa0dfc4f58845109245243b783e506250e2639e822f0b421c842d783eb069f0f9c1e683cf14e2282c1bf81b72096341c2b481c1165a34848dc434d879e265a189cf311e5a1ab4762422f8e621cf41f383c5045e0c4a0f3d06503cd091638f892d0a6908be1e687310e7a0f9c1e28739064640041174231a4fa22848a6422f845e0d341bb873d079a1cc41f383c507120e442d085af044206f47b091b90ae60ddc39e873906461cc41f383c50e7616ac3b784fb1d22007c11a834f06ee3b94118817d0a9a09141fe8f0a87231cf439c832307210e261bb873d0e720c8c39883e7078a0e241c8c26107210e261bb834d045e0e6c10887310e7a0f9c1e287390e7616bc2d585a70b421db47bb92851d2208d4316864f071217ba1cdc73d0e620f9c1e28e0887233b941b58e9087131bd4719434fa4ae40bc961861125663faa117c3cd0b5e08bc10d81b5037a0ddc39e834f15122bb4511422f86ee08bc39090d107ce1cf42d78a891a7a20b4111904b144606d4576434f835a0ddc11787310e7a0f9c1e2917113b2065c6d7434d8b5e0f341f385690b1e412a18bc7210b42081485c874886271dc41bb8f08856b1ce439e832284bf45ac21f424384960b6c16e867d01f508be1f2873d0e720c8c39883e7078a400439e82430e6208bc111944f135d08be11783e70b5e412a117c22f0e621cf4512818b120e240c39c832304860f9c1e281c1042209161bb8d711dca) (ReplayFast.packedGroup 6 0x60445c88db1ffe42341ef9421105a040c095852111f6237c00f908d105a0f7c0de81fd2502163c48d88bf28a6453a48dc3b7056e3e4c3bf48df8256007c09283df03fa4a0439b882f07724f6c87b83ad05d242f412688de91f714845c088fb0db201ea46dcfff211a0f7ca1081030256246c846882d0a420f7c0de81fd0b1e250c49b82b711b61c3431d903126b61a342bb842909c2513c5a448db8a4206f446d830b1a7a4cbc0be9097040a165c78e8377169d250e4178937a89e2bc248dc10302562e04846882d0a4223ec1ef81bd03fa163c38690310d1a0bc431d8913a6b623fe85a857691f74e9c5c348df81420a8246ec37707e1236e5cc8f97172d1ebe1dd87ae91732adc0c047f38d1a4a7a3f8c4fb003d1c1613b92ef25ae19f433b91688c6f18cc789459181ee4c1220ac67705760b820c0c907082a060431b85810fe622e45b58a8916b223ec47f81b706fe3e5c1f58b6d079a074c1f880711a7a2bfc416811b26b203d40b18b6909fa14a45b080010d1a1aa43a5872101871c343bb40018856138427785970b2a1644061848b040e1d2c2b080010cda1c2438287f09173241c0fe81b70b02236c1ef904b0ad215d445c88dd06fe074c1f888df12261cf413b868b20624f6c00f8697202e49dc719901a922734f459090a51059238607690a891bf0dfc0fe83df209607040e185750ae615a446f873d04ee1a2c81893db003e1a5c80b9277203634f4945882d01ea494246fc071128a251c5738a63010620b45c6811b218123760fe83df209615d42b985691236247c5c382770d1640c45c08697202e49dc80d88dd1c662b6a46ec50b14c6160c66c882d16e601c4294841308f922e62b987071f2e1c8c3b2868d1f3a22e45c048db83fa2e141ef897117361cf48fe85468fe718dc3f98b6b11b6237456983db036e1c1c39187650d1a3e745b48aff267204ac0ef83bd048e20b47b08b6123e605f482c48dd87b606dc48088fd0b020e0453181d3105a020c113918302362d849f6848491b71dec5b6488f856e437c18082fb038648a2445c12b10bf13ec42ec57321bd1fce31b87f310161dec4a3885d1641202e0fe9183105a298c3bd8ae68fe70ecc1ec83e70e0e202c1fd885f0e461d94346800f07b221743f98f6e90bf250c2a3885d87660f6497e81fd27820adc123831905b603dc07781010019202e38381fd230620b453183d915ca1c8c3b2868d1f3a110c4058ae28dab12f41724637948a288c36a8637148e281436cc3b7056e3e4a36aca4503fa063c523873d1f9628120c7c3d90e0e1c8c3b28f9d0d1a28144058a3e8303105448386d50b021b64445888f1122223453d8aad15120dec0db885f152a3e5c557873d07c607f438690ab039e0fc43bb80710302063c185868d14d620b4825868b270e0adc08d81c1155214a41d882fb153e0c3c42e832490bf06dc1bd877b155e1c1c39187650d1a07f48c1882d276a2a7c0ef869315511b6636a8415120e16040db93cd11ba237c5968b4d11b6238436c8b3906fe40247cb83eb03a606240bf8b4f079a01c40fe904b0d161cf438681c1169240c469e868d15e220b415b938702360ec429482fb061e0c945a0885d84c21b0c277807706e61654245848d0e121d2c33691068db34f3459686d9279a1c1c39191531f3a445c1e68b490d1a2bc4405c12b1edd1b663bd8b4e8dab105442f885d13c629145118a150daa28bc1bb8f9703fa291c118870d07c640c43468d3d105a1b641e5904b0d16046c15b81b5038228fc1d882fb064a142c18782610d860dcc2ae8709038e136c2cb859509161234103874b000219b43f846d9945e3e5c52383e303fa0eb415b8a048dab285452286d50ef6291a36aca230daa0ed450246d594461c8c383885f0f6e1d2c36c86d5140a0adc88b868f0d52202c74e4415920e1df448989ad082a2a544b88a38926b0f4c395c37f07dd10564d685b7082a2d6457f867f078224dc68f872123f1105619583b9082a1caa3edc82f16411cae1dc87790de61ebc5904415836e1604383841506fe40241e98d1f0ed6074c1ba817f06e20fbc2a9c72b04f61f6c90644158e0e1cdc2db891b123e07f41ef904b0ad215bc2b981c3038249bc83790f7090e2e0449a910302062dcc2f28415013e154a4d6ca23135a2812489c77d122627ac53d8a9513e228e63bc8aae93e30dec81d49eb8efa244c9e68b39279a25c43bc8b4e922728bc50a8939122524de3bc8b6c926b1a4c8f449138ef2291a483c90716ce27c4489490793d6241c4f88b9503fa1df45c987231f3a41545c84907920e2dec1eb8aa5162a0ed45708b45126e24d437193cd14712b8615b89f1172a1c1c49b893507ae4f0418c8b0715c2091c97782db0cd207f441783ad17261c843b287470d1a1b447b7835d008e4532583cab7044e28e4531882c95db1d2c0be80d90da22ad6334927506b127c63bd89eb920e2dea4e6c3e30e7a07f42b985710ad650e486f491786ee2b02483c90716ce0f3c4e68913a1622e52483c907168a0ddc48b8d3d1059241e4838b951f2e2e4c4178b14920f07f41f3873d07c61c343bc9031172616e4489882d0bca14848c880d1120e32124e6c7791726244c4adc7bf105924e61bb903a9227244c7cb8b949227244c5a28917954a0ddc9e6936f158228e41e693fd16cd244e3a28937126a)) (q (ReplayFast.packedGroup 6 0x3441f387790e1a2094114818f079e1efc4d6895c831f15e42998a2512a62884838830b1a7a1efc8488a0b06be0d9c1b489ed0ac210ac6fb8df3143a0d14a0240d187ce1de4386882507ca08a429f81fd0e7a40c47ae919f01a2063c9ed86970ad20bdc0cb801f072637841f8836507d90e4e13b873d0e1a25344a3830b0e0a25420c7c70d07ca1ddc412801f03fa3d748cf93db0ad20bc47c9863b031e06b46c18d7f07d236020c7c6970d3a1c3480b83b706360d0c80d8d7f1c664a2a000c95b031e00020cac6f32631000638683e502361de44128f61003e00045128863148207dc1e789171a32424450b817d0a8e27dc1238a39280a0d6c51a830f06520e4c39c859526821dda000c70d0af215140be9071003e04b43489091135a213450589ed14720004123868d06b634d43bb4001803e000451089f309ad00060ca81870af2142c48e800113da07dc2fe40018d22091c26b884d000228e4a0244d7879e2402000c50b1096213c50e84ef0002165c24681b909ad1a464d689fc8bfb0f3c5918729072915162bc812d19e234642a28209040a425c36986d71096213c510840701b200dc2cb81f50e9619a4337866b143e038c26887a30a521fe43488a1c831f1c3481883e30e7a07f49ed877907ce046c412827720961a5c7b0801f036a070c2fe8197031e285c80b875f0bde151c9419250831f0f8c1f381fd209606d42fe819707c60f9c0fe904b036a1c34412801f20621a5c13b868d0e7a4f6c2bc812d12860adc7c983b71086211c509850b123a0004508818f141d250e1f381fd209615a400f93db128e0fc41be89fb1286110a4a3d28b13f6250e80b875f128517f63868825023640c4346877907c607f42fe8a410a16151c15b8f930c760bec1db830f04c2081450b859709b615741bb83728bfb33c42bc85450bfa04b48cc9097041208143a580d9006e165c0fa86690cde038c3d18faf081613bc5018947142528e638686f70dd2406c3bb830304d2404a068c1fd1eba08742b780d08d231a4427749f18d2e1cf4386875f203609549288e970c2d27ae283858281a316e406849ad83ee1ca41e788190729256e0c6857d2011251e1db9192928738cc2f749378da2408248ec66f20421504870490187524f5468c48db8d1a3dbc03d4891879a040c2f24115822a01ba3f4c3e30bc906160c29106831f14a40fe904b117e15a42b993eb020106060c78181112222343f44495892a199a0c0c18f156e0602414d1c705b9202e0df81ec8303063c46d8181120e202c95e882c90174e0c0c746879bf238ac3598e28831f1df40c78aad13c616040c08907120219bc0fe83d90ef62abc39192270e0e445c3a38aa90d1a1b448c1812b105a437c8d6807d0aea14c47eb8a5884374a64296418f8efa060448085b9031e2914483891d07b207f44838227233e086c414856f147e489c523873d01a220aa0c7c18f126e4f345a6418f92021a1c5228181120e07f48c1882d01ba4ab451f868b031e291a343c9010d0e0ecc0fe8181230620b45318ae50a8e4f047e5874112851a1e4808181120e0ecc0fe9183105a1a1c9e08fcb0e4216ac3a08a631286202c38392270eca2b8c346812b2531250e15b92ef048e1a0430582db06ba011c49f4687905a060448383e70d0e19bc0078ac2926f24040c0890703fa460c48ec6311059246e123924325d924063be890116d60604483866f0ef635b45b649018efa060448d877b1201246e8be890692334f345964901a1622e6a31bc6370d81237e2d585ad1f95060624d81808d131aac765418183020c54344890111be2a541e787bf1b1620b2480c9e311be4edc54a48df8ef61a268588aae862b1a2418a818111be01ec1e7895b079e250494583ec91bf06043448315120e237c1e7890112b6362c18a4901879e256c0de80f504463f7408d81650432057c29281f9003e459483248df91be240448c85df170a345c36887290e9619a40fb820502fa081c06c81bd0b1e1c348a3871f23c6481c26849198ef2237a480cd8b11bf42c45c346c58b4216ac267468983021b9418a455f8152498218ac1810abe1b1446f93b70d122ce40fb870d0ef220945c28b81040a081c39487490e9605f406c86d10cd201ec18a882d14c62b6c47ec2470dc349d41ad4315a76e1ca43a5866b0e9217dc0fb820701b2142c48e8919036e1a242c08907025a046c40c8395072e0d7c18a81d30dc201c440681630b9e14a4348800116e5237e36281810abe1ff685893b7170d1b162af8181145e07dc1e790b1148e1de452287290d89157e483855f0301194e09d8df48abf1dec46f81f70abe0f6c3fe882d21621df45908a630ca62e6c1de8ae713fe1d2c12380d9253923ee68c89ff15da1d223fec22702364114a06820701b21ff40b291a70a4a007a46fd0b1148d22e60818f848ca71cb43948b9a8abf42c45a78689148d06060c0855f15122adc0fe81bd211a0f7c54a8221105a04ac554830b140e2abc3bc8a6b07e2246c1bb8a7a8abf060448388b911b62d6448088fd11be2db438688fb105a0c2c2908f7515fe34f41bb837d165a2b4c12386530c66191431f86bf2026157a329c1bd05460aa413380710142194a47dcf750119237e1e988fb11be256a47dc7070ed5237e346869326722da246dc90111fa1fa245fc0ed0926080408993529173) (q (ReplayFast.packedGroup 6 0x1a5c162873b0d0646e239dc5870a6e238212dc587023616cc1f28f6126b2007c1f3904b043a070c12d8231237244bc341d01f109a245c422425b8b6614dc462868307ce0f1c9ac801f281e069c41f85ab0e761ce43b7825a907f16cc29b85b1092620fc83b43dd800222ac4a880638b66161c07a811b07ca3d849ac801f0e1a0f9c1ee85af03f61ddc4bd870d07ca1ddc46285870a6e03d49ac801f0236503c37c890d12b61d3411b81c3203615dc96f806306860d1c0b184bb05c90f769ac801f07ca1c3408d83e72096070c4c1877707ba0c0411882b91185260e1f283e72096070c08d85b30b0e14dc07a8f6126b2007c3b785b10926256c4bdc3c523724ad480f495ba6b2007ca07890d046e41da4a8c49b00020c52455c49b062a4d6400f83e50e1a25440f885af040a1ddc0be818b281e4d3c455901e92a3046c2c083e51ec21c344ad877712a208c24adc5b30a6e161c9ac801f0ede16c47d189512372407c11a82fa92a3503c0be9008921b161c29b83e526b21c34470c11b281e1be40d3903505f6007c11a81011d25096e1ee830311c217bc31384d304d2057412d928b1c963b2c67a828f08851b8600086e08d073f84341490b81ea044424982bd1efd22fe08e885d20851b861f3877f07ce251c2b99043003e07040e183df117e046c0fe849b0e7a1b849ed8029062a107620e901f0e99237600f90cc8ab7156c1ab478982563d82348c1bd0446046c10c908b1ff110c60de82211f0a07c43e3916283731e243fc81b90862158226bc2b7076e094416e419581ea413a00bc6291f11000600b8001032a135c4c087bf1a7a0ddc1e78b3089af065400b895100022604185882f11ba2bd20cac00112a2005c0ca84d71302256c379897b037a0f0418587bf21220f341e78ad7121a242c45393190d2205d413387c892b7331c58144d7832a0b0c4a84017832a00044ad84d7002e260c0fb909b2162268a4c1c997127226c200bc53f037a088c08d821903f2088c0de858f002e07a400c81b0929b0c0418182b92425135e4a886f3032a256c000898309ae25324bdc1a113d925364a6817d07a60fb418389f9263242c44bd49f9a162261a26bc58f037a135c046811b0806101400f9285079a13ec381868d0ed5260e37989f9136234640be909113064c644ca49f9837a135c1118ff9216e24324adc00112a2256c0ca49f38e6e1c2c18d85c492b7423441793fb020604ac161895b127226524adc9a316022672161d3fb0256007c092873707be07f49ed81bd07724a04379876d03420d740219146832b0b0c4a8800112b606524f6c3c104a20d72453c3c124a906568488195127242c468f8a0b13fa27b484b864d8de619320caca2713f2346448b817d114e065450448618b6e40aa161c9510002218416183d307d90b0e1f381fd105e0f7c4a3928b0ad215d44b88841127227ec39b93db07721bcc3af83ad0e3e0b0c8a4486187ce20bc4a38a09036a2182209c90909a2134c209910c8a3314640408e628ab7156c1aa49f1a08e1c7a4d0c0ef01ee04048a7498187a61efa4bcc1fd07be32e2047c12b27f5005e0de858f1ff2005c9d9808e92a3000458e494da12e347a4a3c1fd07be412a4a1d30b2515247631c8458921319f48fd4901a5f24a7a46ac1a127ed227e1f2884f2336007c400484f87ca20940958575043d1b86370903090970f94181483187ca0c02370c3e30aea437a2fec3e303fa0ec22afc4b1098216c22a2c01b037622da20dc2dd258a0b82117c37f06fa27b20c7c6a1003e406a068c6690dc100060c7800101a208ba12fc5450e3d08be1f3822f037a163c38687790bbe0f943bb868d0d3a097c20d830b0a421af435f86690c661c7c3688cf10a8605f40cb8407265e07ac08180711ec208848908e630b4616a42d681fb01b215dc7f384d5087e23540518f9a8837106c48b89ad1341106e4cb83f3135d097e38683e7045e0f943bb868d0ef206f42bc858f03fa179408182f1076217f412f830b0a424cbc35f834b2081097e848898120e225e2068c001031e14fc20d855f07ca177c73881bd0b1e1c34418884b0a42213c12f87770b5e4dac1108069020603440a386d100e233c40be9146909f0fb484883cf113d212e1f69091079e25ea418c55f1ce206f42bc858f0a66212c34688310a42097c35f8235046618cc151484b87ca1c343bb936b08520fc41f6884786d20d9c2b048318ef220c481689ae906326b4425455f860e0c2c3bc855f251a26b44bd455f8ef2211c1f28e710b1e1c34418877707ba157a423c30b130e26b42a3483186161de4738884b135a151c4188846909739c44c38823108d106e1f287791ce206f42c7870d07ce07f439e90310bca4a0413b93db0d2e0bc400690171f26068493b871f076e451c8a4928b083624248f183f106fa27c22afc73b0e72157a423c5df037a163c386869d0d2e405c2af8fd70a763a4c2bb80b1012a10fa421cc85190e1ac464446919d6e3b141b28e868bfb0bdc0de858f26b615dc7f18649257d0346386877726d6169c068425f8e1a1a3434e86970d7e405c82040d18e3e034412f455fa2924f4c38f8269202d15160be8ce489af088c4a081bd0b1e41f47fc91410bb2178411a823302fa157c1398d19113d0e4e0fb88190e520e5a0c7cd8b00010346386858b27921c7a000c95b0002) (ReplayFast.packedGroup 6 0x1be49ef8e25276e4caa455c58712a626bc41181b72492227ca11817d132e228437c88ab1351132e265865c917b3eec0c7419f8b0e1be40d2819f127922d66ff871e91531c341e282311e561ddc80f93de906b0ddc80f93df1e19067ea238e3082c303540008063105a0c5406e89ff040e05845b540d580c6000406a8835033d22169ed914e906b22a40de9087033a20d41ee80230ef2161c9fd8103110920d68939087009e008c3bc81fd106a0032454d127210e013c1ee802307ce4c6c1d088918202251a28bc537118a16cc7c388b4858306740d1914c833f000403180d50b0e067c160851701ba51340be917b0b2e16647ad84070aaa1b4437c8749289e2d4228bc8e113a10b062c3853700c60f9c38687e92062040c3468891037a15dc27882c101ba0c2c28b42c18a2a463416089ca9123126c1f387e90e1a40c48c882f7045214549808de706ca383a0cfc0d507ce067c3bf4885837a07f418585211a7a0ddc471932f033a068c00648638bea3e243148576845f41bc3a08f87208e4c7a0cfc5870a6e07f41f3870d0fd20f8c39e903127b60bdc117819f037a39c42bb86291fc60dd48c8830b0f7e148469e83651d11067e117870d20620f9c3f48229033e21168c883e704521db48e894428edb0dfc69e4691883215520cfc3e31eba07f439e93db0e1a40c445e819e845f1c34818868d07c607f439e93db07ce1fa408185870a6e08bc0de8e710aee10a427886291fc60dd44e185538a1613821bac5b3176508be1f3822907c63d740da81fd0e7a4f6c3869031104a227c00f841d12ae2634a1186d91335067e2d988850926107408040d5905a0c5406e882d07ce0c2c3df88910a2d018e031800101aa1a4439d819f210e449c200817d06ea161c68c8939141623240ce926c833f0dd4843817d07a634641f58abd224e1004843884d045e27f41e0819e86eb0f9c39d8375210e449c02781fd0e6e008c0de894104464ebc0ce8fdd005249041dd90bc86eb1cec8439127009e1bc42c383e70b6a008c39b81fd02360f7c4a38f6127b6070c3b691b8833f067c123891b24864bc21b8c5810e0e0f4c1bf81b7126a49241ba8d1f0ed60dc40e9817f0aa51f6e2d181f126111cee3b18b1c8d2325c403143dd80460ee437c81fd0a6e1cdc42285b5224e3fd47b440d581aa25c434890b1144503564b880d5105e423450240d583fa25c47cb8a450197088ca1d406380c6000406580d50e8a23643ed908702fa0f74111873a87bb1b7484386f10b6a161c1f383dd108b1cdc0fe83b92482218a3edc74511b225143ed93f9211a21123edc3e7148e1f6c3fe8b6c90c716d40fe8537210e449c02786f10b0e27cc58589891fc24bd482385ef0c7a1c7a422cb4f122e2db2338c19d24f9035658e80cb8ef2032c03180d5108a08c43868d8b07ca20943bb801f115219c44618863203d230e0968d8b0e1a2094461801f07ca19c48be884d203d22a62c388a911c24edc9e68b2e91c324dc45548a9a79a4edc59448458e1a20941f28d8b0df222a4338c12d1186007c2c38515108a28944318d192122151c0be89f7205e155438f8fd70b4637fc33848c3943e26b451d48a98e1a20941f288a90b0e1be42c088ab003e0dfc0db9249276e074c0be890500e2151c81785550b464e1c29584690e3d22a68618581003e1be42c3837f036e49249db81d302fa23d4567807115f640bc2d18fd70ce314ac9c340cb81aa018c33888c301950b0681086d11089032e4dc83e70e1a40c4346873d03fa0f8c9ed85870a6e046c4a3882504ee032c00f82c1203e01ac38f863311c228dc4a188a891871c34818868d0e7a07f41f193db1372161c29b83e70236251c41282770196007c160901f00d61c7c31988c311c314544a186be9187250c40986bf0a162d0a424c4f5003d0b0639e81fd07c64f6c3869031104a007c80f81c302363d8416082eb1f2617f41e5832525064a9c42482df04920402160c11b1ec2161c17d82b70582469408082a11f1e3f4a455c515108b19bc3a590e1212e101c7ec46718df249dc38690310d1a1cf40fe83e327b626e42c3853702361b6413b818f1c6601ac3388a010a8e19bc28a928b0d7919c64a1899e882f105c2aa40d580c6000406a870d0236362c4128671148a4edc5b54671920e19c48be8a228ce3241c9db858106fe06dc5b4866f0a2a4ab4870902103a6430c06c84070da201c456986710ccb14ac0b140d5908a16e41f380cb8e1a40c439e83e3137207f408d868b0d3a251c7b085690ade16c486c866501aa032c1e585fd064a472417d92a700d60b7c14d871e908b0f9c386903107c607f439e93db0b722c144dc811b0d161a744a386970ad215bc0e190170b6249dc06a818f0e3e38cc91182fa907f42dc84146e1846a08dc17d40638002018c370849b062a088c843817d0e77409ca1d46e187ce1a0e6c5877e80c70004031868309361de418a86dda10e05f436e8d19144d1b760be92488d0716dc24d83e703fa1cdc18a85370de2421c89385871fea2c2c1eed1b902e2251a162c17d0da24d3a12dc52926d1018e370849b0002018c18a825b144e29240fb8729058a1b7450c42c58f8e503a12dc6e100c6000424d83150b0240240be818b281e4edc5984063893600041ee831500c6046c2d9858707ca3d849ac801f0e1a096c2d781fb0eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34644ff8d170e9605f406c86d101a108261db83bd16b623ac50d88e70e1a16040db83e5041223a4476870d0df2161c480871f0c6618fc80987770df21c34474868d031e19e43678b550686503a104cb59249e41e40c689310da216640f981f5039a08240188fd70e962d4c25190590b990db64ea83b713b106e62cd848b03721f2c1598397072a0db498b8560928b1b8412982c712892ebe0d386918b0a1a4220bc585082d2eae1c08adc97530dfc1bb89d6974705f484392fe960f1c8c3968a8a8a7f14fc000818d160d2e860ee910e973f00041864aab955600045c14b9d8c72274a5cdd0b116fd2e6634f91b491e71b84479802893db00044f64b97899a0b6426749b3934a00044b3496b936600044b54b9586f629ca5c9c24f11692e468588a1a971b25d4858896692b7256c518465399a2194c69b4b87953242c45404b8185e2467a400d19b10012dee1f2811b1b0a1b84078848496e70004185896296db0004183830b12c12dae3378d6c8a1f143c9d34b69827204fc6564b67827a34925a1cb431a5a04f46bc4b43826e04bc6af4aed95da2d0a5b0c4c30a612d3e000897c969b4a4480b4b4982ee0c825a2c58b22392d0e79d8d0f089a3cca5a0d0bf0d9e3d7a596c1c127612126201840510912b9600a8320800b001462942978ade07aa14ac2951d963adc14b8cf485130a247258cf5051e3b2a552caa515ca33d2594c29b08ee010c94d4ad38022458a4a1cad312852c8e0ab918e81f3032416480f895cb2b947644b21888214c258ec043254528de0218a4708ee14bc0598a3725412c562c3858b1f792c2e2d08ff0961316848924b0786262832582c5a322ad12d625a8fb895ff18247e447f199de31b22f4c5e9080a063c3f84af786763d02576caed1e6a113c6864af1817e28ea576c44908963442573cae71caa0cbc6c64ae7865a0ce46d4454f8a6e153a0a5c4350295250e4a18d4895cb04dc6b4407f93ce01fc5504ae383c6076c2bb4ae182020882552caa51a1e04e465e4387870e0aa2074c04900a21352072c0e5000603a2002c005177d2b4e5698cb3026232f2569c1350276349a05bc0b3016e163c7f34acf991a320c2a08be0852b0a5468882911e1d0a5614a82931a090a261448ce3052a39d2144c289050e34423f8c4030fe12b0e2208422955b1104225913b1e6d2a960a081351ae52a560ad8e2094d706ec960429980c20a649144a3780ba28da523c477137d29162348fc0947f00fc0ac9224893f148424f4a3b806e4f5c20545cb806e128c2e58fb101d128de0a980b2937f188414f90ce893f14544df40e18892127c2f980e0937f146c4df4a35817604bc06f4a238b1602e250ad31d1531284650883cf07a62a32508ca8107aa2a62331c6630e850e1e01f8386941f05d48e94a05a73e087a4fbc3b5238127d68438b3893e71df42a348f3857223cc18049ed8c622d524d6d37d16ad241e7c38906931b05f40c6934f0301260e1ed941493034e5c8dd44eb89d615da3f9c2610fe525ee1ed9055025646f24adc66f1455255e0e081f920952546038809d0122074c8d381b521fd25160c78300928733d40978d68926b07f400648b980e2028c45c81469233116c2bb491793120b92486c247054515262a487c8920f0afc1d649058096468a480c6f71c65186e2db861a8dfb03d437e45fd8e7a17f23c6c3470f19171e01785c68b97128c2e5475f8e7e1d7a2e2c70b0b8923d60c08a9491c3012ca1b48d98b1a4fa2461d2fd21ed22d69d1934a91571c349e448a984464eca448caf7199e04d46574885a1060d4481a485d876e25e2422c11b0dc2505a0e5c385039520d68d591c305bd079e0de82231fba079a411d0130eed208620184050fe11a169a786848e77097417141ef9f0e07bc2f746dd9012145a333cf191cce0cd4773464d88da0d3a20ec41d105910c637380dc883b45ec18a43dd8b1e1be40d29447127a07948ac88b486e3199c9bd859f1f4a40ba1afc2b71201087696884ee82c349dc06ec18f20610356386882480c70f7c095885d09e90006031800101aa058410e80dd06be421c0be8d1913022af449c899686bf20b418a905f22f5037606e908702fa34644c0924912a50376416831501ba27fc5118919062a03744ff8a2306560dc2161c5870df250020b0c0d500c6000410e835f037a1cdc1618023210e06740d1816085870d7c1e9882f05860fac1bb8af086bf0f9c1af8023210e449c1ee931b0742013c448435f87a60e3441683151a3e41749b7859906e2285450290730c9a27d210ec73b01a905860fe83df11090356031800101aa058410e8779083a2af4843817d086234641af44319362245c4d1441d8ef21b7210ec82d0ef20c5495e8b6c82c303540b0821d16390d7ea278b30843b018c386821d037a067c73885df07ca0d7c663821d1ce21c340de819f0bbe0f941af841d289e2cba20ec70d037a067c1f282310eee39c42c38d3d0c620ddc1be88c916522b1480f9039083a0b04218435f8e1a08c43bb83e706be0f3c48b899d1042142c454435f87ce0f144d58823132e142c41a421d9156331c45583e704520f948cd821d078a0c8470c8e0306be34f210ec70d07ca0f9c11485870df2230ca07902f0b42168c3bb88450439230e0be81a72492213444f48ab8e1a20941f283e7045222ac1e78e19078a) (ReplayFast.packedGroup 6 0xecc58183bd076629841de83b306ce22bc456924b0dc50d9e383872313fa06dc3a486d11f3a1d945b58afd0d1a2bec0958f71131a4ce457c9059130d0d0e13990b106850d6e368898c86870ef400483430dca29ba1a1c3bd001229bc00483bd068328240fb917d1a2e2c64368898d040909ce004877e82ff42344de40098e1a002400083e702fe06f4738827306820f1c1f1903121be040c17885fd0686451c0388963061614840a34341876e05fc00480011ce209cc1a08a8b198e25ca139c94127f2088c434854b046a08cc1394341876e1c340de819f00020f9c6c5882506822a244d98a870a6615e469e87bf06ce0df41b48a4f20c6091c9268a8286830f3c1f683e50e1a20946c581bd1ce2163c00087bf16da206c4b78247249a23541a0850b1002323c1c88e93043b160c0ee80b082ff00241f3817f043a0f1a1a2c51513bd087638681fd0e7a0f8c9ed838d00020f9c4a380750ad22404945899f06d905fe004800107ce0edc0bf821d13661db41b6421d801205fc9db8001198e252a0bfc3b70e1a0024000811b104a0f947b0801f0dc205fc545836d150e142c2c090c3149e091c9218a39280a4a0c541837f201210ac4a8817d05420aa40b182690c661914295901308a2503c3bb8a890d1a150410e417f801200040bf8317a76e27920bfc70d104a1ca400083cf276e27848be89df01ea345c3a583ed210a1b4433486a913a64b4ca0282df13ba0aac2778597072900263bd800882c315e490740758e1a0374374816080130f9403a817f06a20d0473893f9068a06f4386858f00122b344d983090a420c5a1a8c239046e17821a2c0750b1e06f446a817f1ce21c341f285d90e3e0d441a2916322160d6c3e485e18bfa23a22ecc5df07ca163c0de88d50e1a24044a08e710c924cfc297858302fa0d440cd85d910fe058454045d9840a07c42cb8221229e040c413890f213224522c1c6490c7e451c7fc9163243e10fc5718c8f185e0d9463a454ba7f23e042ec85e10c950e462c7839086b708dc0678f848683362c2ef83e51ce21c342c781bd0a5e0d0438f8351068a451c885877101461f221a0c70d22da22ac321831d8a76063a18bcebb1da60d9462a417f82fe01d46c585df07ca06f4386838d078e163c18b8add152e26ec0fb8521061245ec1028b7d02fa451c0388147020608842d185a90b5a16bc2bb87770c524a4c9388b96862f362c2ef83e51ce21c342c781bd1a2e0c5c368887f14a225a438f8521061218cc35f868d0eee22ac2d385af26d645ac4598220862f07dc3948e711a2e1b441038d190e9603640be86690bee0f9493a910b1f760d6c128914d128905fe03a8e71037a1c340cf858f11aa0e341e38d8b0bbe0f940bf8923152e26ec0fb820722f6081406c8b7d02fa451c998916326da14bc3e484d10a7a442c33b8e93063a4f4a0bfc58f0e1a24043948d170e961b443348fd70e3e18cc31f817f10fe2a4c5478969202610ac86287770d1a2ffa0bfc72903ee081c68c80d902fa23f203ac77b00e903462c585370df202e45d788f280fb168c2b4884480eb01d41a08075062e01d4068800915022b340e8838120a2062437c858702fa22142aa8b55080e145487c40758a96276c51880d100ea1c3403e8a2f02fe162c1c8417f83ee27bc514851b0c72345c412817f1459152e1c683c700ea1c34068854b15ba2a5c7fe818d00fa2e122a5c70d0e5201f42cd8a5122fa2a4438688250a962a4c374871f0b1627ac547454b90fe20941f28a9314c625a407a874b13d619a4547907f0a52063c585877680fb1be42c3871e80eb01d403e83418012286a18bc00916b501f603a80d100fa0c5c0048a80862f00240e8cacd213e2d620c4cacd269a2d4a03ec6f900ea1c34412807d10fe2a0454981612062190c462868d151e13fc548407d8e1a20941f285870df201d406887db209606d403d801f0b020edc56688e916ae0e047fe8a630a16160c0e9817d134a2d4c038855508d24e1a03ac07501a228c403e8a2f22fa28ac4ed81f713de215442c86330e1a20941f28a2d0e321c742858d1702fe190c31e937f1156063c346853b0d9e1afc0358341061238ec294895482ff15e48698a2880fb28c438686f900fa2094516407d80fa45f478f407d8a1615fc215917d041228aa03ac38d078e0344195858103a224945d58add12422a5c7fe81b703ee05f40c6818902fe2e1437c8587281e40bc2aa820700fa074c5be859f137601d4041851501b61e045ba880d207e11a45558f2118e6458439786de83a31ca438681d10b3629448be8a91104a2a4c5318969023603d43a589eb0cd22a3c294854b09a107462c0831714a206dc8be83811522503c442817d03a22a3a18bc70d104a007c1f285870df207dc18b87770c421f6c68c817d281e15543038dff0c9611a434885cd0bef08e4119835a8b9b4e1c11488008b3745f4863831481a31dec03d826f06560ef41db824701a22a5c540887d1102276c394870d0b0206dc4128a9322fa142c5488d170e961b442fb866b1fae2a3c215820911ea14cc36990630e12173c3d9879f0fa608fc2cd82290a5e376a2cdc12d01ea03941868d3e8413161c87e874c81a30ef410481f701a228c4386858120f208145c2817d104a1be42c3940f15563f5c38f855517162dd431992ca81a308240fb82470e52)) (q (ReplayFast.packedGroup 6 0x4bc41ae40d18236249c56e80d1269a2dd21b7c70d000206dc49389230b020634a038d07039a03645d58071048e0ffc15082a90c8a1712171c1f70c9e0034004872913fe345c68c874b01b21b442cd817d0cd2161ca0787db0aaa10043bf870d06de08e418783a9072e0f3415582e304a21c7c8828dff0b990dbe68c817d1a2e1b441ac41b981ea152a0c3c001001a28c450d872903ee215c42990b10dbe28cc3868825145a081c1028d170e9600cc0be866d0cd6503c51785330af2494c0c386d3091a06e438487f90f96486c1ca836f072d1b7e518895b0e95093e37987330e6a160c8a4824f13e11a3e000818d12620ef40e6840726a22d4a327c001001a01ea31bc001001d18be28681428c5709341ae45d3848e0d5c1ae8175034e17dc4a6407d844e0f6c8c0807d2305171613482eb104500363bd800c8b2720ac5c08f92801b1df400645918b122e822c1c00923bd158600491f28ab721248d74545909246c228cc0011751135e0168a348997002495c43ff80124ac212dc58b04b50f2e00485908793002437f435980120d621aec00906b90d5e004835686ab00241aa43c780120f221e2c00907950f0e00483c2878300241e243b98e6617121b8c00925210d062e98370858b024487f42458656091210dc3090a3107d6004855a83e714f42a241e18082078208cc055099501e6251862e80e70984451400d801a0b1403981f503e604641ed8001118e298c2218079001e0eda0fac5490c5507ce03982c5001a04642a383db00124bf40008a6308860edc0078079004e101400c801f0bee135c42f40798b0e00241ed81fd07ee4bf403c8575208e437ca01928e80f31d7c8a4871e80e70b14006807300f2002408c81f314c606dc5748247078e477c82c870b1fae2e3a0f9c119001207cc53181b715ae091c1e391df20b21c2c1e041f38e520ee203cc54706822c0a039c2c50a92003410d8009023201cc8588a63036e2b5412383c723be41643858fd716c501ce08c858107b6002439183b914c6160c12383c723be0d743858fd70c9e18dc10181f10b26165c0f981f504423c740da81cd20b201e403988ef11e21e1438391170ac21a3c1ff46378a42160406c8d910cd206dc0e68071027618da327c103024a04ac28790d70a5e292c5af45838e461c1c7ce911715a21a3409591ad0606193c27d85ad091e08849d585750386488c38f43b9801207dc4ff8d1922f203640be8ab48437151c00682c5023215241ed80010e4642c40db87071f3a445c57e868d02560edc18091ad001e3e8c10d898d206a416457c42c58a9200341dc89d1132a0b1431589b0858b431c8be8d191a2e060416289c6877315240068583077218ae42e85a707b64b3c18c88df1efa0adc00492fd03fa04641df85f721be0c0417d8575038648a43158b1b25de3f5c7c48b6100c517de095801f22990efe004825106ba011c16d43b98a920ee41df90b1135d0efe2c083bf0e46046485881b70e0e3e7488b89ab0d1a17dc5b589a88bef123c4c5913d09f6269c2b88209077a06021dfc103025622c485889aa8773002428585150a360ee439183bf03ee346468b881902fa1b441cb830f06b10efe28a850b077e26ac4c589a88b0715241ed8001001227e40fe8547103e1c8c3838f9d0eca263c346812b10be41548d68f6121be167c2d5848f001e070c46194110a610fde3a0903c8773272c4e2898b138100363be800c86bf040c09583f6801b15241ed800907724bf42c182b710ba50341af8a4910ce00342b485750386084417d8301245218ac4808f86801b219c9678319056e002497e81fd21be003409582510b22290c16d8a3d01b24ab21afc85d0e42237c1ed835f0e0e3e743b285d914810d7e1ed940d056e0d7c108830109af1a3492c435f90ba1d041ed92cf06320adc00492fd03fa437c090812b003e003438382510b22135c88b82db25524f9c346918f1e260d7a2f0c95d12be1c1c7ce911712b21766346888a8b07253c50483db0b06151c00492fd00021c8c420800f1f3a1c1c501911702561a3486f885f0386167c24b82c28b0707f41ed919f20aa040c1fbc50f14050ee62a483db00120ee42c185d9144e289442688510e461c1c7ce911714421a3409591ad07ee0c0c18082b90bc2088457085690ae6070c12884fb23e6123c02780410a62346c32493a48bc30f6c7ce8a2102560c0415d82b9060621444268521281a000400485a303e216b494c84fb227a262c9c085650ae210ec3278a1d00524e2c80b82470afe364438f91f30cd218cc0be927308ae04ec10145d9801207dc8588a490e5223ea2c1c95f2162254a2a5c90905c915261ed8227076d0f1e004817d031a0d7437c818087833f5c5b243bf8a42146c4d343b9941242c44fe43b780120fea08cc6d10df2493c0c040f3891e149408c906f03f607e4079802880130f1c00483bf0ef20ee41db800114220fb41e08b7310da21bc9fc43c7878e0edc000800907820ee41df8a1107d60dfc00089d488a306f4998819b034245342a444458ef228ca1e3c77900110ef6299818d1262158422281cc876f00241df83c100f50ece396851b0ece1c0c2ae911486db06f450290ec86d300045464367a11a23a447693f88687168c836427397120004558400980121dfc13983bd0a8d0d061a08a6e84e700241a18273077a) (ReplayFast.packedGroup 6 0x450681b7035a2ce429f8d071afa360a0efc07d06dd0616006807d000201dc1148999167a0efc87981030256143c59b407d8ef61df403e85810366077c0c2800d16a2151c0fe83db076a25e415b87210f623e745a58f6083bf01f42c081b3030a01f40ef800d14c607f41ed807703de23944718acb15ea0ed44bc82b711be0fdc2d085a70e7e1ec48a48021002a07047b0824302562ae413482fd054e2d1443141ef83fa0f6c03e8077001a1c8c38387650d1a0d6c095905521be3d8442f8821235a15a42b7859f0b56125c24788df27b604042988637212a448c20c8ef9233a46e41a5863d0dce07ba1adc72314c60d6c0c08587003e1c8c38387650d1a07f41ed8f9d15de2b2446b83b512f20adc8db873f22720bf481782690dea241a1adc7070eca298c0db8581031a493c49883bd039a1b442038b3f00e243c47ce8ac883bf01f42c081b303fa0f6c03b800d13461c8c4c283b5056e1ec47ce8f61025626720c2c07d001a06142c081b3165e42c45a8418580fa16040d9835b00fa00340c2872307b60d6c03e858100ee00341af8d190a423e740db870714c62cac82c81cd0eca2b140958b2700e21a348d6864920ea077ca0493ac86bf0f6c1ad872300fa01dc006817d031a06042c387072162298c3b288c911962b14346869316562bac0958f6106060c048d68267057200a445092990a62167c77c435b80fa160403b800d0366265c68c8d1722fa1b444c6899a834f0af43d8418596622d4495e8d191a2e0d6c5a3407d8ef601f20b7c5370b7901f63be816f149201f4006854707b207f41da82b71f961ec43908f611f3a04ac520416f82de06141f981810b0e01f41ec81fd001a18c40d38a3d141216cc1da82b71f960e9c390842c834f18c41ec87b70da227dc500835f0b663d848dc418580ee257c391807d07b2253c46f85e082df003450c8a170e46003403e83d903fa27ec1da82b71f3a1ec43c48a1280fb1dec0c2816f144e01f41ed800d0b0e069c51285b5210e1bc48dc817d038210bc10241a78b0e214442687230e922dac7ce86d1143e069c9a787db0e9a04ac1d0804f15c110be0f885970b32088478e812b144110b6a12874886c742fc3c741858efa05bc2c3807d03ee06148bd885b0b660d8c68b90b91a310d8e0b38a48830b01f403b883682df01f40c0816f144e1e443be8a2482df01f406dc1971a3101f63bd800d141642c450c407780ee4f3403e870d104a1114000885710a601f43868077001a08c4516816f0ef228c4285836303fa0f8c818868d094a28ac4ad86df255a19e46a790e10e9e1c9c3929097006e036c2f8842f085a0612252c5870a6e216442a849b0b6616c4243849309be13bc0818a291e3e3d845708529013e1c644c94363888a000403e87791462286c03b8311025a0e4a0b7c077088a01f40008313145e15e43bc9129146101de03e84450002003429381fd00ee1a2c59b4077801a1114000807d0a4e1c34818868d0ef22cec0b78b350cf218cc337851507c6463403b84ff0912353c0818b3916661294214919f21be161c203919d02ba11ea0b7c00d088a000403e870d0a4e40c4346877916760f8c0fe823102de22fc59b416f8002142c03b8b390a6e161c2d985b1090e13bc26d8b33085214a481a841121b501de0008a0d036e160446688d10a7e493c68389310dae1b4c7fe81cd0da200c45638fd716660ef427780770e120d8c2cb848b091a05bc8834527888a0dbe000800d141a149c0008b2503ee0dba293c001164a2cec68b8d1922fa166c368817d269e2cd2222c77b00f90efe0008b3d21622c921b7c4450409069e0b38a2080fb069c2c0807d001a0dbc0d9811b001a000438390b1164a0f7c1df82e316751116000817d031a27d21dfc00111b6445a1b7c00103662cf20d3c07d001a00045068a3302ce286c4a38573034e0b8e417807a83a3425c7ce41a7800228c439186df20863e74516407d8efa089c9f881a70b02089c00681b303a22cc4472807c83a316040d990b10e0e2cbc88b868d0d2625ec595407d80fa431c0c041a7844e4fc400681d11492289c50c8867034d074600681d102ce2894428872300fa43440c041d18e0e282c1ea8fa0834f44c4068c07d0301003600680d1105e193a006c0d10c9e1b64006877e81a3193c00680090002034437981d106de23b4474877916ba1c1c1719087224e161c0be81a71ffa2b3412783bf0f1e26241e443bf848e1bcc45385830d963f5a1b7c0090de61de41b783a9a16e421a1cacfc1122d0dbe85881f70b0200043fe818d280e24c40db8ffd039a03642038adf00e2413c8788b9b088e2dda0e8c0d1001a00045c884448313111c5aa41878c0e1932068c1870b02193c006800101a223a45ad836f0e1a0f94412895716ae142c0e886f90b0e0624a0285d316a61a34215820909fe2d520c4c50b0002062456690351ffa2d540be866f09124b242aa41d18e1a000447488ed0b0207445ac8247249e15840fa86d1035601048ee83bf054217542e2436f800223a45ae8f6b0e0e454c7ce9117079a2d5c346812b05c61be42e98189159a149c53189a485c700040db858103a22d6492786d10d1d03460c3864f001a00040fb82e31246249c8588b890e1a0f944ab836f170a1be40688229100209440d3835c81a31be4493892300120344123891b2486))) (q (q (ReplayFast.packedGroup 6 0x6f4386817f16b2067c118802316b627b432d870d037a14dc0f78b530afe2d4c38681bd0a9e10a447688e907ca082480f877682ff026c0d9808d00022d743bc809b036600045ad808d16ba008c006852107e62c940bf870d11da23a42c781bd07ca114456683090312451c3b888b8831306f40d0819b06b505fe01180010366026c5ad83f3164a01ec2908579011a2d74386800d104a2d4c38688ed11d204b42c781bd16ae14bc1f2836d01b62b3412381f526663a4c10e890c81b702048504023811a026c0d9800d000205fc06d81fd0312449c84380230ef2013c0ce8929040e26f20c4c00d0366026c046817f01b606f400081df0e1a26e43f490310a9e040c34684f10852154c4db417f801a02340d980010312065c3bc817e832f0624046809b036600043bc8b5c83130034046809b0366000406d81df0e1a26e43f4882d13760fcc4cc80f3801224ea06dc001134a362c5ae40cb83660004171408d8366000406582e30119032e3b181de811b026c0d980010ec6077c04680db16b2449c3789087080e05f40658b53206a4ffc5aa40cb813606cc000876303be036c5ac908702fa449c203800d03460674065808d0a3a226c5aa807b091e15fc28e88e911da47340798acd023a00a415c81fb01de035a08ec43d126503ce040891c81b703cc04680cb001a163c04d81b3000206f4095898b16aa1c1c06d817d20e607c42cc91330441036e00681bd013606cc00081eb266201c406d8acc81e70234065812d013606cc000876303be00340de8b53025603cc592819724f2111c03d840716aa19fc2db933d01b2080c0f8859904420f3485640f3813606cc0008b530de603cc5aa821b088e2b340be931900f503ce04d81b3000223b400688e90de600245a9851d025a163c0de80f302fa49e4203811d159a093c3c7807a823b04b40008081061201ec0a480d90df503ce2db86f30012163c12083590752093c365870f0ce5032e046809b036600043b181df16ae032c5ac9127080e140c5aa937901e5032e04d81b300022d5c0658b25032e0742079c10716a5032e046850d013606cc000876303be00340de80090de64df4287935502060f3411090bb00f619a433f86bd16aa04c492d408d813606cc00088e90ec600344d2808d044606f47ee88e911da2052046c00d011a023c04681b3001a000406589b727f6040c58040cb811a4234006408d801a07dc04d81b3037a000447689b316b22c9411181970196168c2d485af011a0474079818916a50236383808d079a26b43b54207837a088c1cd41f7813606cc006800106ce269438381f716021a4c081876b079a1792102cb3707e62e0a0fbc08f136d05860d286f9127a511c7e0835c81b70c24a25409b813607dc1a587790f8e05841d9870d03ee0e340d9800d037a00041e0820522f6036c20e90830f1646cc59a8b7d0e520c44290807b1de60c8c9cb8397040e17549538fd70d220aac06c873a81b706cc1d9870d02c208141c683c1001a163c0de800101b62cec2908d170da23f5c563830918a63b4448c8ec8840b06cc0fb8001133226ec06d841d107e45f44da416187661c340fb87790f8e00040d9933f03ee0e4c8bd838d03660f04006858f037a00040f5807102c2153c21482050da2345c5ba8b7d0afe114c20388c0840b4d3c1228b3482c307dc0d98205001a00040b0841d032e2cec5998d17072215047514393800226644dd831107250ef6272852e876707dc3e383b3001a06f48a380a300e21dc4998837124d61de4386858f036600041f28f8506b6040c090853d0fd611941c889bb15ba148484e43b383ee1f1c00681bd0e1a067c3bc858f071a451c1b8936d07521b4437b86e90366000468b81f7083a081c06c854313d22df41f28825031e1ddc29786c48753451c2c7835d0e3e0a7c120434b813606cc1a581df075207dc00083b301b610721d9d0b116790d8e29b86f1224e11b438f434b813607dc0ef87c706950d6e94285f70f9208842d480b886970034379835b0b1e0e340d981bd228e0d741ac933300ee0dbc37983a1071a1c7c3858329004e00240fb8001069645ec03d8b9b04a60d8a1d0c23904660d5a1b7c71721a90d7e41482e486b700341c681b3037a00040ef86f31a3205f403d835d048e09021a5d0b1137909062c7914706ba0d6402180b300360ca429d870b1fcd077e0d9877e813700346c5809a82cf146c31c86be8137077c1c681b30002026c11985eb1252059c46786f30b05026e0ef800d03660004120809a823b0474579409b8b1e088c0de914103d2026c1a5926d03f2032a1a5c0270802449c0d842418b1e088c1ee86f327f2247c7c09141125624442bc807107aa0eca0efc00d0d0606ce1ed800d198205f48138240830b1a9476e407da706003203bc70f21c90036006858103660612006c07700fa00044aa800d03be08c40c28229069607f44158abf0fd21de4346856f020628c429083f30c6228bc51585b302de16c4516848709bd0d2e0008a1b03ee036c188917b145e28ac2c387790b660f044c08e0283df14742868b5327de2d5a0efc185279a01dc000807d045225545198b9121e6040c095850f14590616006807d00ee08a4000818503be0f8c3f4882b05ee07bc0818abf0ae61a344cc8a0d14c62b1c46788d3109e227c80f8b3727be14242198b3283df) (ReplayFast.packedGroup 6 0x3c437886d07a60f3c0db837f14de298439e811b03fa44bc86f8f610d1a070c2c0838703a601c43bc83c5075a230c17581cf03ee01d41c0844304aa336c35f41cf844e01ec09183cf14c20f4c537873d10de0f34007811b1ec2437c0e18779078a230c1d5839113aa06dc2c0837f03fa44bc0e7817d0d1629a4346939323921a449a78a6509fe299a113c77b14de003c1138b108723048c853800e8247048c3bd812313e6454c5374387801e142c28a851b14d2299c55d8a648247048c44e807a870301ec945886f10da07de386807520621a5c2ea8b928247048c53789d51b16003a091c07b001e21bc436812312e24fe44ea412394be01ec9e889d50ec6003c1118b16801f0e0400780d514dd003e1c0812b12c621bc436838700f60f6c8bf8f6113aa1c1c8588a6314c2110c86f90f30ad215cc0e1800f0efa151c88b868d03ee13ec09193a90b3e0b0c3d091b90dce45221c3c38102560f9c858881d14c10e061c0807b161a29a41c0807b0e0e1a4c88b89f2870329a44b18381140e29ba1c0c3e714d2258c2868381070e4dcc1e183e510de21b45b983ef06fe0df41bb89d50886297c228852f1e550e1e4b18a690a1a21bc436868d0d2e1a745b986bf0c660fbc1bf837713aa297c2c7870d24790e061f383cf14c21fa49b982f11f262dcc0048a6d07e10dee114821e86db0f8c2c942e385c60c621b3c45f08de15da1adc00115450d5e006887e86a3233c0008872857f08dc15f434b81da124c2e14185830a3b6476f86a71dc106160c286b10d563b8a0c2c1851db50c667a586af0d6a3d42171c6ad0d6e3d3a046c08d1b01080619a8dd683a30bac13f415182ba054442491a482ff06f42bd40238efa008a068c201057a229203ec0f50b6605fa011c77b05c60ed4011807d03a20b8c3bd802300fa0ed400480d10366081e8588a7081a30d2c18c82e30ef6008c03e80092162226410380d086970c64171802300fa0ed443d89d922e2034218cd38300450c062d9943085c7260c011425b8a2a2a12127c6f90e99089608f88dc840f279c8b88a7e819717b406542058c7e0a9a0f8c63f26c1008e3be8022839b169c8b590be8367003453f41a7801a25b20d0c5891fd6470c951943080c719bc3a340238366018c0118a8b0ef62ac458390ae8047018c44a8893034e00240d0802303fa0f6442e8f7d23124bbc58d83f70e7e0c641024023834e008c0d041a780c61dec10381cd03e20f5c0d092fd11be069a103c063076a07c600681d1956242c454541cd8ef6093a079c6b11d9502c604c92a480ff02544054023876a0f5c8c4831b07464e3c2c780230162458c26587150e321bdc789890d03b609a403f40b1a71e008c2c783b507ae462418d83a3048e07740eb80b11e263de413486450e2e01fe9428809120d018e00681a107b607441db82250ef6018c5c682470012081c2c081b703e21ca48588897113201fc36887190e8e0a8c334826901e60b7203fc35d06ae160c0be86cb039a3f5c03f41f1836e091c546887b10f21c8c3838f9d222e2a1c346812b060607dc1808f6104d20aec2b0901702fa0104027905921e22a0a0e8c0630ef606841278b8d040e16040f88729040642c48b88d17215606043a586d100fe40d40e841f1836e16041ed8a8d10f621e453881f10e461c1c7ce837b2156060488b8a87276a01c4346812b150607dc8d686490832262c9d64207840e2762127c3db044a096a121c35d02ea0d5a031c1a1076a0f5c1d188df056e46248db81fd156e25e41fb873f034e4bbc58d8319040a175c00f86810986018a102c24727a645244d088b504d20e1c340918f202e448c8ed835c834f25e439f85a703fa0fdc15b91b7034e1ec400d8015004e07041218ab9229209a403b936283ef07dc2b9843d1f0907de7bd84fb0b5a2b820d0c1a103ee06cc52d41f7836606843bd8a5d0e4642c47ce83db149e295c095888e834308141fc81b3034101de2c5807683e327648b88a708343093c3bd81a112e6298c4f241a183ee1c1c1ed87230342081c0f888df1f3a445c2ec89e0834307dc3918381216207c415b83a7061e06820fbc1f712e9093e1128205801a1dec1028a5d21624e3c52742058ef6093c9c7800d03e2081c1c083db1bea382c1ea8204849f1dec12783f504b73304254917f233601040958f8b0bed093e1ed83fa848b0dbc9fa42418aca15cc0f6421d93a629348b88a5a84372b948774207a162279a102c30912e9080e8588a7e83ef298c4f341f5a16225d20f8c9d914c6259a0f7c5ad0b46133c16b84cc83bf12ec36a41a78402069a0e8caa70cde2ac20d3c021034d06860db870706e61fcc3b241978a1614844b740cb803e047c06541899a3a40d20bfc411206a096c29486e70825008e12680230142491a08ed36b0eed03ce15d90168197175c2f4409b82520472046c33b1af5008e0d0862a801b02340fe8023025a00340de809b0366000407980cb24d61de438687e906a240c42a781030d1a10a47f184f10c520dd4000852109c22e0c3188b7881e7032c3868825000206cc01180cb0ef203cc18a8631170903ce04683e303fa00040d98023025a1fa4081852100f60adc31d800d01e61c34818868d0ef206f42c7891300020812079c70d01e5032e0ef80cb011b023404d81b300022d743bc809b036600040468b5d001a)) (q (ReplayFast.packedGroup 6 0x3a03ec07d001d07be0f7800e8bdf462400745038a06003a1afc35f001d077e0ef800e872b0e5400741b98372003a270c4e1001d12be257800e895312a400744cb8996003a2f6d30b001d17ae94a800e8bd320d400743ff87fe003a221c443001d10ce219800e832b065400745e192f2003a20dc41b001d10be217800e882b105400743cb8796003a216c42d001d176696d800e8baf1bf400745d38fee003a2e6d04f001d0fe61fc800e8b8b25fc00745bda722003a2cdd29f001d0fd61fa800e8b33464c00743e187c2003a172c2e5001d165e33b800e8b2719d400742d585aa003a16bc2d7001d0926124800e84a3094400742d385a6003a1ddc3bb001d0b26164800e859b0b3400742d185a2003a07bc0f7001d0b2e165800e858f0b1c00742bb8576003a15cc2b9001d03be077800e848f091c00742df85be003a2bdc67d001d159e33d800e8497092c007425384a6003a16dc2db001d03ae075800e81e303c400742bd857a003a2b0c78f001d154e33f800e81eb03d4007454b905e003a2a3c3d3232d14fe4e780288a4f048406b451787ba143e20e871e87030e047208e450662390a286c00d12c107361a691e0803300640e642bf80320afa03ec01900f905fe00c817e8a1300648e6450380324f2a1bac01906e9114600c845089e300642e241b9803206e2270c01916f5137e00c8800895f006447944a980322d02252c0191699121600c87ea88df0064570445380321b720f3c01903cd0b0600c82c0888b00643e4444380322422219c01913410b0e00c82c28863006428b422f803208ba217c019123510b600c8704883b00648234419803217d2209c0191269101600c91a48807006480f440180321baa080c01902010fee00c897687f300649e943f7803222a21fac019270d0fce00c935c87c3006494143dd803245221edc0192231033600c80cc87b3006440443d78032469a1eac01909090f1e00c8646878b006434a43c3803220521dfc019217d0ede00c9016876b00643f643b3803241821d5c01920250de600c8f8686df00647c242e580323d7a16cc0190bdd00a600c8028859f003453b42c583761e0a15bc607031509de0d481ad009e4d5a0a8c2e5001d02e615b800e80f72bdc739405386f2240a020c04100a6089c3bf822707821b9c305800902da01ea046c70d04b101060298041044e0f1416a83c113924d3c2c385550c1a0eaa029c041044e0f1416783c1001205b41c982c500a60f8c86485fd137206f413b85e503d61c3438f9031017a0dbc7f18ae2804b023405c8339004902e670b833f1bad014e16283930082089c1e282d5059e0f0400485fd04ee014c05c85191c2e375c19f808c81730c4c0464053844e0f1416783c10bfa002411882d505b205b4114870d2062006432a81fd0e3e180c31093e7017a17bc7fa890b063e054432580b90052027c029415180320544029810112690b1600c83930082089c1e282d5078200240b685690b1e1c6c38e89c907660aa455f82c5045102360468d868767089c1e083c505aa010438d8333073e0e4c2b38009046227243bb871d0ad20ecc14682f704410ece2c7800d14b2296c8b889d284ef182c9ba4041801209dc0d6858f044e44b400482770082089c1e282cf07820e4c38f860b26ea17f213bc5870082089c1e0800902da1dfc386871f0c1610c2020c2270efe006413b8621001205b430186550bde1c448f3849b044e0f047c380bd078a0b5416782d90e323eec1cf8ff50e9a4dc402084bf095e4f8a020c175001206c402081ad00221c74310817d076610fc0de8576876700641e0839f07320f14004816d08823f5c9c3800d07520ecc5b68e491d363ae47618d470bfe2bc21d9c8f523322a5a1d4c37706f2294213bc71904ee089c1e0877f0e7e1c447dd83990eed09de00c8227078a0f04004816d0752242413b877e8753180c11383a907571dfc38691748753089c1e083a387c20e4a1cdc397181e31f419a8c5a872f0e5c3ee8c1e872f0cb419d8c6a8727089c3bf43918b1e1c7a1c3d19b064a17f21c2c3851aae0cd46a84385865a0cec6a9438187023a941968ea087030cec19a8e9e86a30d441c08eed066e3ca21c0c351067a0cbc782435785d2057a1a8cdcf1b560cc46da402380461df41e342e19cb639fc1988e6885bb142c28a8521138505b60b68225844e0d5a0e7c00110f105b6113835102da000443c81cf10720e1469e881b07d60f3408d86e0839f000411b82390bfa42349fd808f112e040c4438197274d05b61c68225044e08e40e782dd078205b216ec2270efe089600082370472089443c81fd01f908963bc9033044909561138929044b000444b41f7a56a003a0e9c2dd001d073e113835083971ebc00741938cba0d020c5c5a12341033e00c8237019d032e1468b1d0e3d009e7d692b70d9a1d8200fc37f03a5006611380cb03ee1de4000818b1132000400f8019080a009c2f68403044a13ec346800f105e1da443d40cb8efe032c0c5c227039e062c42c8001107506360c981ca8317089c12a818b1106073c11480190bda25c444f8898831705f42008001031a062c48f888911a5095600682272492220a113c023001d07de0068882839f007c738800d113242c4047887a82470b84007407b8e1a037203ac1b722cd003e006822700f60e444ea8123079a) (q (ReplayFast.packedGroup 6 0x1ab478140b5888202d216acd4106623512167ce6106623a0a161c1dd045106be1d58776826f163c0d74133827204cc6584115826e045215acd2b02822d9a14ad1731ea9097e02a839a8403385c1008e0081cf00dc7fd85410fde1e9c18a80e6849b12fc875421d80120e7c0bc8320840f081c6c78e7f067a39a2103c2071b8e0cec6d9420786720cfc790420586f20ec20f3c6210c4e0bf20e3c75b0083010403b41b59bf234ec0988d648367169c9ad83b083231454285835b03210656290850b136d053e5b88001029d064628a850b16f10626182807683070674014416f8002279a057c61126da4e241b34077801a002403b822714e501f63bc802380460f0203bc0010012064453e818302de29d403b81b303122dac53b4077800200240b78a750322060c29b83e7078207f40b683e30e1a096405782cf206a01f41ba86e70fd202e403b8211070d02be004800107ce06441e081fd0e1a1a2c53c83e304b21a34057934727f502be1f38191078200240008a7d0e1a0f8c12c868d03fa1a2c53c80b90bfa0c3c057866f0a16275c4a38107036a4ab433c8d3d216643842e0837282df0024000819103060f9c1e081fd032a29fc11883e30e1a0964346816f14ee13fc3458a7882df14dc2d9816f0b624b7453c4195801200040c88f9714f90646004816d0322060c2da90870de2449c0278195037a067420941958012060c2c383e709ce07044a3419180120004538877903660f443df8965032200040048941211229320c8c97113ad060e0c1800d0012008c5398009032206cc1f3877907810646004800d040d060e006800903ce089c1dd8a7314fa060c7cb81b28307003400483bb14fa21c443a822714e615e40fe816d07c61c3439e82590d1a06549fe851913ae06dc8598071104a0fd408d80b912ae402453c84fd0bda17f40c8818304c20c3c19283730d86157438481c709b6015c2ca848d09161034883419580120f8c38682590d1a003453989650fd234f40818107219206f40ca41e7801a002453d4195825a148418582290d7e163c319825f265d06365388001164904561408d2b025e3532088c101022a00a2083c519172a276a037c00d01da046c1f28d8b0d3a3d84088819500de19a42a982cb05f617d47c98107031a010c9f68aff052a296c8bc8a4e831b1a7411984430a761a5c30783b300520184035871d052a29444e993b7149d01be07681e70d3a04440ca80f507ca046c7b086970466166409182eb0572063402886151fd611bc0148101031e0eac1d985a30b5a2c14a1e815d1f7a01bc37692df0aca1e34342418d81da1a7408880f502460ae41f2811b0466063407a84d101da079c0ae869d022206542948aff02460bac6c5800d009a09443bc88c104fe087452c41e78466227c02184e0831b11bc2d185ad0319065607683e502363d8434e82330492092c12383ab0bc20c8445e8719032a0bac15c8405054d06562fa91a90051063607683e5023608cc07484cd09aa056c1ea4111801203b41f2811b1b1608cc07a82c705aa0bec2fa81070b4616b407484d502020dbc8d48fea820f046c119904b08de15a42b78575049201aa076c22702221dfc07680510092218402680150b6e08cc0ca810700121d6c00684d5090e0634161800d0632079c4ee881314e9079e00684ef0d260ad20c6ca93151e28542774107801a1dfc076811100a20124430818d15322a4c0838a8e831b0814319877f01da01440248861224e0444026814f046600540ca82c3049a063437981e7069615a42ba871e86970d2c529901d15410d2e31c8a5714ba10ac349911111f246fc08190e7149d079e5ce89dc832b163c0f3418d869621840a7819513ce27844f1869303190d2e53a8639149906560ca86d11f2a2aa454f89eb14b10936028804910c22504126834b14f6204c4f1434b829e063415a8693063327844098a78856b06cc40989e6831b16dc35e866909aa2c2424387610da233c42a1818d25f627720c6c4ef089a27840c68a78840b1dfc076805100922184088804d029e0054119820500a2012443082b5029e16dc1618a8f142a10ac81142c380a2012443082b50b6e0c1c2a9824909aa29742de848724ce293a15aca93060e092452b42058efe16dc89388610d821afc3348b090ec21b44379871b03ce08143498a7913c23e5455442058366279c7ca8aae829f146c2858a9c82231dfc07680510bad03b63bf80ed0a5216dc11985530bae176415a834b0c2a16942488101083a01dc23686a3030903b608882330b6e154c07a85d901da13542688b090b4a121c2d68491092604040a7876125461c6c1da862d040a10140ae81531659053e1dd800d029e08cc08d810108de08641e682230a320faa0a7ca811532499c54940ed8b6e002437987612176062c584814f02b603b4080821882230b0c076811105c707ec15c934485873ef43bf823302020b0c18c8b150de216cc2a980f505c62c2c1e48fea86331bc458a85b30c2a08cc25d82e31fd600241e485f100321c7a171c01b048e25048dc42c384663ef43bf86f1269e2c542d985370c2a0b0c014825d03f205d41dc83db0a2d06160c282e30d660c621edc5db09220f6a314c41d0a9d182e177846e8beb03b40fd93448be31c2c38783bf05ca1d82068cdbf0721003e068800e856b0ad400742bf857e) (ReplayFast.packedGroup 6 0x8cc29d84430b2e109c8f180bd078e189c0738fea809300ec2b68563009214dc01d9145097a0abc629404984ca1c7a01dc0490012314c024800918da00ec149829104f2321c614921f175900ee01d80d70092091c11380f901fe19bc56c40ff807603e4024824701ae00043378a5480770124004803b048e03fc636822702222b740008a5a82230a445d68d0917f503fe2d38049007600241a9859d0ec208cc29d82e50c7a36f206bc049001203fc01c80d705ae322207fc04900120b2c64440d7809200246368233009200ec1a980ff00120aac2e284410ada158c06b871f046602f441e921f19062efc5d68c8b179a00dc05f8291240a48c40cc40ff8ada158c38f82ab0b8a02f407384770012314c64586af1909039e0048c53177e30a45d68c8b017e09ec4c8403b8076035e08880488077012400484410466039c07f803901ae342c16b818108ee2f846418bcd1912321401d85f92412127458787ca83030b5c11d40ff809203fc00240e781ce158c2b587190901039e02480e70223002462940e781ae01240048acf01ce04440ad8bfa822308cc29e856b0ac6044423e40e78a6e20b40248537044e091c07340ff81f203fa088c09307c1039e184830b15b5035e024800580120012024c23300920444021856b0ac624b423d8181058e07b401c81c7094e2f1c2d485a50a7a15bc0d580970052035c07382150889039e0e380e683db16a42d2853d0126054c06b80288357089c11480e6830304444968043009208cc29e85630302184c9c48b1d1e4e1d5c01482b902450606088892d1b7904461138181038e01dc5e3811124fe158c2b5848100921104324805324fe194c0d541818ac615ac2408719178e044493f81808223158c2b584810e322f1c2b78f830222060629b8acf0fe20602088c5630ad6120423e8bc70092089c0e382c7022201dc220856f1f0608a40968053035714dc5ef8bbd18f231c418980010b95044611382330b52169429e856b0ade092414d8f83045204440aa80d681cf2ee46018bfd0946039a024cd89044e01242b585630356120432493948357416c2b58563125a11ec0ac81ab015a08a46018bf50d6630020d5c56b0ac624b423d815905a6314c82d82d3258a321c0d592c520b614dc9ad86b316da319c5f482f5066e2ce20d5c6b3195103e607c8bc70b4a167420584d50aa614dc29d80f926be123416580390936039e29b8bb917fa301c5e980bf01cd03e624685a50b3a102c26a82330a76110c1658227070a14a4220856b0ade158c1e581ab1ff218f407c8480835714dc29e856d0ade158c0d5835303da0a041c8448d8b4a167420584d5046614ec2218227070a14a42b58563091a0b0c31e8480891b0e1429482270b4a167420584d50a760b2c0e385530b4e14dc29e848d26be003421785e1064e2f84646833718b912361138229046616a42d2853d07961dc4293802888170e1429482330a7a15bc281840b012e3e0c16985370a7a474c123822718a62db416a800d06122942205c2d3044e0e14294822917f503e61148bfd093608cc29b853d00860a040d58c0117a617cc01d840b0fca3edc24682d701f2342c601803924122f02246c5a50b3a13540e38bfa870b16942ce84cd05ae133a0c0c181145e00044f142b385660e146a1448b8062394a243c175005110f629e81731fe904a621e812909e911be38b93c2885f080c53944138a0243721f3c2eb03a5080e000820313ae0f9c4b88a7e87cf0f9c0008203020e01dc11885e115820632207c70725c110361f1919e840700041f3840d031a080c20680011b1625941f38cc703191036000807727f642341ef808f12ca29e45038a7f1f260fd6178808c87e70e841f943db8742143a1e8c32b081d036e28380da84af095c16d40758afa01d20bfc22302fd0f260a6944080cf08d4033400f8776003a1d0c3a102d90dc61b8816c847308e436482d8875f002421743978ace12a2140c29f146d06d600484a4826703dc15a40cf80ba033a08ac1b5022a348c09f8d60822b04e49df400b822a002c140813319750ad61248150822b045415a43878aa61342033c0c500ce00a21b9c3d9075d0a061b9828100150e060f883b4852f158c14b437385022da216ac00d12d100c60018e7b0666071c72f82d505660b3430c83810d6a0b841b986b31cba238472c8cdf00620a443548e61044e37540ad8229038a0e1c17b8d67241204d49194387844e0a845b68375801a29421b9c2270ba60dca16ace7b038e036416a82de86e70b0c6ea43678cba0b6216ace7b0c32000c0e38e5f0d52398417782eb1cae0d9471b40039cf60cec19681c719ce17ec00182b3006a0b547508619050a1aa48f88f070f761ed417887a50faa35bc3ff835b8002401216ace7b038e0aac16f4003800639ec11383c1059a0b52001c33b065a39ec0e38ce70c32000c3fa83970d6a3bf43aa875d018e03ec0ad8e06800739ec0e38ce7059a0e043288619050a17ec113849b06b60f043a28003125d0d6e73d8227059a0eec16ac5fd0efd0ace1c282d48007200c4028fb71f4e3d5400182b28697055c16f431987761dfa182c30506323afc758832f1b410c6618c833f065e368c3528d9e867f3af43528ec086333acc3528eae860b0c1435486b31b963c041978f24860b3c8c182832f1b921ab46e643059dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x52c166937b1ea5052e03b82b302761862088c0770012097a071c077001217748b592b7073502de13b81ad002a14f48938363069d0156010822700361c6438e871700a6008c03b80090666015405b800d22d6192c9f7846d22da081c0cb85d7032102de03b833300fb00245a4400380ee002431080030666015405b80e3169201f2071c077066600242f18322816f01dc10e833280073f243108009011a16a40b984e7043a000c0de820f11b1000e03b80b703ae000a05bc1730b52008c03b800906c611b48b693ef11b2474c1c38223001a0b7450883a91e2d02360049015001205b403b839b22be0d9a029c22700a60c6203cc1c1037a139a029c71720621de411387170e3a1c6400d80210eea3f240fe80090c4200ac0d98a230082014c27e85fd001205b416f807907c2140c2f2814b05b901e60b6831f01b9014e0fe8009036617f403b82df009a05d40bb916d040d0136004816d00ee0f8428185e523225104103402b857e0e747dd401b801224b400d939b009a00ac38e907a8057014c38c800900363fac9cd804d19da1c5c009802b044e08749ad821b07760e643bf825900de16e486c40538012006c9cd804d1fd600ac16981c7058e24b4113802100ee08a404687190ef233b41e082831f92110402986531bde34dc7098e0d1c2e20b432886db00f10236004801b0056089c3bf83bb043501ce2688539086a45da00dc649001200ac9ad821d00e60a6c16382270e3a1c5c31f877f0eba1d541dd832316920c842f1801b00fa22dc2bb84ed05fd01f635184eb0b6101ce124829b00560b1c11380730ee61dd438e87790c920f0403e8177001205b42fb82fa80fb00249ad85771fc6437a039c02b050601f202cc11100b200ca015c227001200ac026939b00e60f0401087190e3a1c5c3bf800902da0fcc36780dc80e70024015804d27360a6c9cc81c7058e24b40b687590eba1d5438e871722be18fc32483dd006645040de857700b219747f1820f05f501661a0849503e606c2019d399271a064c0d6402b85a6071c1638077016e008c3a2875900e60d443f180bf011a0004843802b24361f2c3e78fb70f321e940198058805701dc1698073038e0d4416387e3017e19440e6802b01c607863248fbc839b00dc0e6402b80ee071c1a882c70fc619441698073017e00247f5939b0056038c0e6c5f90946201a071cf1b1b620cdc774408d816e008c3bc8227001a2a6405b80230eb242c404640b7871a1c64046c2d3038e0b1c004892d00ee01cc1a887e3017e19449e287cb0f9e1f447db8faf0f321e943c9803300b233146db8d9b005a04ec7f480e31b62126c2508a451b65016603b81c706a20b1c3f1865105a601cc05f8009125a0aac02c833119860a44016813b01190166435802d0276038c24d84a1094621dc5228dc2806701dc16387e305a601cc05f81c706a200244968817006602dc155833d065e340c77d8291027607247f580850536016474740b780ee0b4c0398033038e0d4416387e30ca202fc004892d016e21ac7618f1b0276038c24d84a1148a21da05bc033017e00244968077066e3aac7748cff1fd604ec137808d81be00045894073853a2192035c4ed087d000e10082af0006377a010c22700ee181430480090baa00847ab839b0c32181c30185d10e3a1c5c3228643011a01cc38981cd0d6a01ac74680b71dd607840d68375001205b41fb8b6c83c3449c3a683c10efe4dc429540b7801205b403b833506ea02dc79041cd8736186413893c31d1901ce03b8619011a0e6c0048e6d00d63a34189807323ca3ed40e681e1087e1aa435a8e6f259a38ea189c077091600240b686b505c20dd405bc00116da0fdc1b593d113a502361cd82af006201ac19683611c7d00862ea86090c0a0c4c004807706660c8c9ad8325011a180c303871d0e2e33b403b8333073a0b7c004935b07760054010800902da089c07a877f0b722734242408d8c1201dc302833302ee005411383bb0efe023438e87170c8a190c05b81eb0aee3f8c1bd431380ee00244e4832306650bd62958b8b24c90ad607882b4832b065c0008194855f0cec198848a85570aac19e832f1d690aae6d283311b310a7614e8d53065e355a14ec33d066e3542141c3990119034e0698f8c809301244ba40279ed2009a140c233046e074a132c0090e7a178211dc7510e8507b65a7896083570a0c6e8418192e63e5c4ba41118b3e393207fc049137a00044ba40f99e860a7479b40e795ce4b0a06bc6610caa074a05ec8930002248a058c05d005101260068049044e25a2024c93900ed00ee0068966807320b4185831511e9001629e8537000a002401d80510362451416985a50b3a071c269846b0ade451c01c800500760b4c0e382650b4a14dc8a2859d287a089c1148c010d66300a01cc53d0a6e0014004803b00a200e40d8853b07760c9c03b8bdb189e0cdc3ac8c58807300ec29b800500120b4c0e382650c2a14ec2b685631ed9001601c8719007200ec29b91450466169429e8563009200142a985c30a0602c437992c4800b00ec29b8049000a109c4214005807200ec30a853b0a6e1c041a98004809300e429b803b0c2a14ec02480bd0e01012602480bd86a600ec29b9145097a0012024c5370076451423584bd04663fac20a83808073158c024869b059600e429b803b228a) (ReplayFast.packedGroup 6 0x35dc73b802d02423a6402d827123fe1f043da822b120a3cda090c003019600fc0e980c9050200b464480612536197c014847514d504362208eee805b000c0168f471d9a04340a886af152a3cf2086c003021a3b3401681211d320bfc0a582791e21052e001810d1aee016c0168f4724021f143d682c9000604346bb812d02990486001802d00a6000c644829b0c12189c325858b08dd00b6001802d1d32052c090829b15fe000c2c58c8908dd04860018f431d9a00b474c80ff05d60484091414b800600b41f38e98805b000c0168e20810f05dc0b88358805b000c043815b1aba0574689802d1d9a09ec0868d770176048c0a8814b00b604b40c48199010a11040e28aff048e0ad478881c91b76058418687d3045a05ac0d44161800605820c4c7970f361e1c3eb8b9f09ad021e001814b05020434644808702c605440918043137e1824330846508f210742bb82b90201021e0018f3d029604346bb8ecd025a055c689827b01ea06240438e7705923aa43fd87950fa6022c186837f1e21021e13d805b005e021c3ca87971f9e1ed42dd418980062ab20c1c605047105fe3f0838a8297000c0a58f4282c30fa41778f2e8297000c766810d1aee02243e287ad00b604b4710814b029b3574084c0bb0211052e001812182b61adc79e410d8006043409041259e7a1abc7664121800603fc0a681231e7a3b3417886af1e8d04460008a9a821b0554710410b800605648f7815081ff000c71040fb844e0b52079c00306d903b60018aec81c7000c70f40dd837e3ed40f540cb80060542062c003024502de7fa9314816306a418081b0815f00fc06280b0811f15340d64035806a0a52046c0ed045101fe2ee85d5077e158203ecec90d123b3a03cc6450c2d01de1948325057a094401440739f6a00a2035c00d1421001e08580070219016602c86b501e5016679d86b31d91014e7668f430d5a3d1a026c3472621008e35886b71d990026012858900fd000e113804d0efe002400180530ad20704011870d0e3e472402ac0b90bf9014e0268053128e008a029c00d037a01340e38023001205b42c7805300aa4fec090808f058201640358015063e01cc84180fb0bd64cc4004825d2212105a039c04d0046023c1ef93fb0a6e163c0de80731d26153c7f1859a80e7013401193fb001205b4160812100aa163c0fe81bd038e1c3c38a843103d615548c78fc10bd501ae092816d0bee472419286910baa17742f1843f0c51016605c83df27f607f433883b10bee16842f44055801205b40bf40538b1e013401181fd037a000c03b80091ffe4fec84683df017204940d9805302fa0b0c02a92c104fe296c8cc8a5880ab02e40b682a903e24c44125820480a7013401193fb017242340de8053001205b403b80550bfa442c07f85f703120164050914680b3296c52c879114b90156026802303fa0f7c00480b903664fec0818125011e42340e38003225a06f42c781eb072215dc05791cf26ea174421f9349258201c416f80cb01b214343178a5680a7014c02680231372014c02680230fd2040c38690310d1a06f41f181fd12d214842c78009011e02e454981b311fd014e3bf804d809a1de400083bb0efa01dc508936e809b00343be83bb0ef22e1a024c11b048e25041f285490dc2255c1d782b905d610141504041844e01044ec876d150101061138a810616010454485330af201241f68a83044e28442ef8a870856211c1138d3d150101261138a810f7e089c54083cd1a7a089c540887906ee0df42178451149d01060de822715020c2c0208a110e1a067ca278a708083089c54083ef00820ddc0b0842e8083089c54083ef20ba0ddc52787e7085d00ce178860a806300344ed402b85ce3d82012c1a3030500860f08fea803705cc8e940038056008400183bb00f9000e01580210006192438b87190036089c1e080410efe05dc0e1937105060e641cf800902da17ac2198b8b0099008601580030c921c5c38e8227004200240b6802507821dfc1cc828321be3f8c2bb853b01b9009601580030e2e1c7438c801b044e1d6c3ae87550ef20eec0049015077604442bb86490c7e00240b6802522c607ac4a0843f014200c40bc81fb005100c603b85b1163e138c24f8206804b0eec324863f004a00c410e904b023608641668025210e00341dd8077079a0b9c15091e302ba0e1c1038033068900c60128009001a04440b6807705be03c407a8031069605340ad82a1040e3a4c1a28545079a00ce9e88b86806315dc004816d07ae00c410e82188063085c034806a804b01dc11480248057000c38b871d0e32006c113802100a600ac3ad875d0eaa1de4004816d00560ee41ee8077073615dc19986490c7e0eec0068a110062199c15d82df0fea00cc02c808d0d32083c03f843e806301dc1578031065a3a0403b8031065a002408389410092186429086a905c20ef4167402b8c7e0f043bf802b0bf9014e38c807700360ccc001863f0e3a089c010800900f216843ae915f07821dfc15f85fc80071c7438c800900a6008c3ae805500f2006c38c80530222015401082270e3a1c5c011875d0eaa1de400181c700ee002400680b701c6192c1b18f810fbe012412288d927de11b48b681950562052c95b8a0f0bc601cc1068b43142a34f41c18a4f14ae23e452e414b838e00240b6915f05b2)) (q (ReplayFast.packedGroup 6 0xcc400082652162297219ac2270a961dfc132c3310002099419c8a4e84cb09941988001276e274a132c33100020cd419b8265149a0fc411383a886731cf41704337844e0cc400080851b16331c4b043358662362c5b64331844e0dd2197c227001a2a5a060c22701810cb615c80f886530bac01f432785460bac07c43258cd2032a18fc227001a2a4218cc35d0e9a0aba18ac1bf1fbd0c4e0dd819b03d504461138b6f0a2a146c088414f844e053a03fc3dd083a0e42001c00300fd01f6001807c85eb000c17a405980060162186c0030c390a060018280804f000c01340d78006035a099c00302650c060018aa485fb000c1b942e18006178216ec0030be10b6e00185cc85a7000c2b0407b800601ea0fbc00303ed0b3e00183d0859b000c2f742c780063762161c00306bd077e00181de8583000c1ca41b9800606e2144c00305110afe0018942856b000c20d42b380061052158c003101d0abe001861e84af000c12b42ab800639ea14ec00312910a6e00183fc8533000c7c94295800614d2141c0031ed109f600188ba84f7000c7f640e78006039a13bc0031cf109c60018d5a84c3000c643425f800639d212cc0031e8108f60018f2c845b000c763421d8006386a10dc0031e6908660018f32842f000c641420780061d82102c0031ae508060018f3883fb000c79f41f380063b3a0f6c0031a29078e0018f4483c3000c67141db800639920ebc0031de5074e0018c52839b000c76241c980063caa0e3c0031dc907160018e188367000c6dc41a980062eb20d3c0030759068e0018d10833f000c765419980063c3a0cbc0031c9506560018ec88327000c6ac4191800632ca0c4c0031a7105fe0018e7282d7000c6fb41618006334a0a8c0031e1905360018d488297000c67a4139800635d2095c003074d049e0018ea6824b000c74e41238006358a090c0031d6d043e0018d0481ff000c78440f980060b6a06fc0031e7503060068a8e815f000c70e408b80060b6c26181d2811310ec5cc4085959a0004527405b80063822029c00317f500f600190368073003467888f4806f049c1e292a0805f0034217402d8006154c0e94023844e000c7108023006e00b401c81bd034e0b5428a8003006e00b4000802f1e8e322479e85310a5a163485187030ee614144ba4039805a08a2011c003007a00e401b802d04520b5400080231d9a000c1498f108047000c01b802d038a110424d850d015a344c3ce808b1e6e1e5c3c380e51aba12f4011403d800600e401b802d1e8600f4324850c807b00bc01b802d04de0b545b686ba807300dc017802d007200f431c896a8073000c7668037005e00b401c803d92d6146c35c403980060a0401b802f1e8e00b411481bd0a1a00e479b803d0047008c79e403d800612f40ef852f082a092c7de84e50c5100e60018037005a0b540008229037a25ac0178f47191211242268f3d1a26078c2978f11259a1a841f487030ed625d201bc003005e3d1c0168c8905023b34113803700a635dc09a81311a2638846ae803d148e3d0c02d849b097a130479b822905863c440ed81e30aa236ec14980390a820c2c7a483750c2602b404a852f0a064b340fc841880b7000c0298d771d9a04c46ae803d05923aa40608037026a344c0178f47148e3d0c016852d09b20a6474c805b01121f143d6810e807b000c76680531aee04c46ae81d3019239dc09a8d13005a463c0018ecd00a635dc0988d5d026a344c7108037044e00b425e8f3704520b0c01e8f11038a36ec19c8285047a0c2c0bf87b880a7000c0178f4705e2000c01b802d005e3d1c8c88123097a0bdc74c8ecd05f213a4297849b044e0a040298f4301f209f468980af061607040fc904b015a0dd2029c003006e00b40178f47232212c426084e90a5e3224310846108e6388410682111eee3e2201bc0031d9a3cf409c8d77044e00b40958194805f000c0928003005e021401b8e9905363d0c3568ecc806f000c01b8d131d9a014c09a8d7701fe08540018ecd006e344c130868d005e014c09d8d5d05920bf2042c08500063b341858052810b089c042837480a7089c042802d03da00b407d80031e2203fc01b8d131d9a00bc346800107d23cbc029829b1d324c0c3e0878701be3574164821505fd037e00184d7042a35da01bc227000600bc346814b0006037c02e803702461a3451f805281bf000c01b802f1d9a00b49908e9916521ab47a140378006037c01b8e9881bf000c017868d005a2ca40294037800600bc1648d5d1d9a1a3406f87c10f0e04846bb8131017600dc0a5c29f00a50486001802f00861a34016805d00a60a7c91240df80063c44042836524023cbc1768d76806f000c042802f005a25f400080df01ca00dc24d91ef1e6d02160018ecd010a344c788829304f23d0c90f8e98810b000c76682911e2100be001802f03a6021474c82ed1e5e0d947884085800600bc17481d2807f000c0e9402f80063b3409080031aee3b3401f8d13026a39dc143802f00ae032c0a681c5010a1e5c3da814a829b000c0168227045238820a5c0030b8e08ac7a188e11e6d00fe0018ecd007e04863578f3c807f000c065803f03a6032414081210057018401580288243000c090826f019635dc73b8e9900b647fc3e087b5000600b41158f37097a11ac29841218006032c0e980c91d9a) (q (ReplayFast.packedGroup 6 0xcfc35486b31e49002e00580ad82c600ea039c6f105ba1c7a030c04500e6018430a91451f82337455e80ad034100f601e81b280c3011403082630c22421c7f240a981724e5a030c073008a018455e8421102202a2030c0731bfe01842c9856710221624148406180e6011403080a981520b0a030c10b022205b40398dff20d616d47f9859103b2009400483c300c2021424f914282170114235826d084616d42ea8283059e00ba039cdff008a09cc17480730842042c088c2b9007d042e161810b1646032a085c0ab058101ce1398dff021601cc08881570583374c042411184e60ba40654073821601cc874834d210d042e1748273008a0b0c1748dff008a02ac160810b02ae0444343407385d209cc022807305850ba6a1688111bfe16142b382e884e737fc30a91451f82161413982e98b260a4637883da84e73f04022861519ba45146ff86f10b0a081c39a83da841f1d4c58541c588fe03040e2820f052233ea107c449089e33e20e2c47f038a0302105c2e904e9035e10580d6838b3b6467e844b1dad03ce31e83be81af0834107836e817b08cc11b802c80d3142c19d404980920004197404980ce0d440248273081e0bf2024c2fd009203cc1f28a8b079e0712033c0d5072501261c9806705fa02f411183e500760124185806f15160f3c034406f87ca0d049fd4069a0ba0fbc042837708a20d82033c2fd00ce0c5c545406793ca06dc17e837f07be02e41668299061e151c13940658576035a023c047048e092c9d1806700d20194314801080cf08549d183c90a0605d402382c90496079c16c83b9072619240374047808e4e8c1508f7905d2019c13480cd01ae00fc29e860305b20bcc1b283c885e74e8c15082f3008e137a1b2cfc5005a1ce41c9413782ea04dc82b871e826f161c09b43638b1a0302147c2d906f20a3a06bc5e70bc600fc2ed82e5072600fc32b80d706610d5e15d803e868b0aa414480848547189431084f880e7032c07a8159007e032459180af007e032c06480f5164603c414082a31bfa300c35b80731c5d0a8e35886b517ea37ec039c7190e2e1c74121807281070a8c0414105820a03020b2c16500450ab617384f085233b542268ed88517403c1c9428789020302130c51f0329085e1df85b7040d06a60d48217089a098210ec13b031108063b7839283e71cc410341918d66008a0b2c20103e61acc0f1414182c2038c226821c827f052c1a2819e827b04fc0a08195027a05320a0c1410276064a09fc14b055a04fc0c8412f99ee352c0978d6a822b059408a803a83c30bb407c415f82be0782142c35705d20786448803a83b71c341c94197832e1ad435381f2832f065435481fc821f043c0ed814b0516065a0edc291050a0782087c10f03b60a1c090435b8522016a1a2c44d0459080635486a5033d07b60f68201089a078a0facb2d0a7d060606592ab01f1026604c80c081ff10d4060403b81fe06042a5803a81f74fbc060403b807603fc07d800103e903fe07f8345007503fe3bc806f0e1a03ec000897301fe0e247eb40ff81f602141f283cf06fa03fa115c2f101f100d6098822b0c021ed401a87d506b50ce64ef80010671089e17880c480d7089c035408d844e0232017c227005d00c61138030817b089c05e4361844e10ba139c22704e50d7e1138b86831b089c0c64107844e041a1a9c22714290d461138aaa869f089c4ab434b844e251a14ec22705390cf61138b7e8677089c5494339844e28aa199c22714650c9e1138a80864b089c5aa431b844e286a181c22711d10bf61138a9685eb089c54c42d5844e2d7213ac275054a0212147c31b05f906ae66b828f0355060611382d500020602128c19d0b6600942818fb28443162c78a40058a6e00147de420985720312101c0a9018103b607681b988fe03020a7c227150e00045ab40db815a0302041c28d010901be024806f01821de419780d5029e089c38680d502ce10ac394800d0afe45f4440887d10fe0c7c3a587490cd219b433586d1041223d489886d3005e036c22b807101060dd41238f790196090c28140db844e00bc31a86390d66173c1ba87b3048e4c340cb4083844e03540b3808301b600c46c582d482cf089c0068a9280df089c00683391502012619c833b018201bc024822702360f9406185af0442070c1188d8b12ae0c0c3708085095e0f849b28251064901266c5868d02ce0214024851907e101be11383e50676362c4ab811b01aa0ce418386e1010a0c0c0248203064206e403782f483731a740dc87190806039c979832683730ccc7dd8fbf0f9a06e4332430387ca1b8438683031062030c27882310e72092c37b85828677089c386834b06760cf44d9433b8182146c1e7870d07ca0cea1a5c70d0002030428e834507ca2094020852f079e07221a2c2270e1a0cf61f18299266a1fa219bc24707fe07c41ae82bb0369073633780228183089c0e680c100022a841f28337067a0f3c54187e906830fd414c433d844e0734060800115420f9419b896b0a421c3419dc8250a5e072219bc1cd018200045508339018200045418337276e277219bc0c1000207346c58aa0866b0c2c0b541cd844e03041e98001066a2a0c19b896b06160f7c0e64337818200044b8908d13b90cd681980c086630f94061426588862c22114c227045102161138335010a) (ReplayFast.packedGroup 6 0x3cc11dc36905ba0f7404440e98b6e154c01680fd043a03a4007825d27363fac30d80f5010a18e4184819e81fb154c15a800d0e3600b430980fd001e09241b2809902f216dc2a9816d0ea21c6438a8369091e13541b081ff15a60fec281853d20de4b3400d830483ff00340b4805b820e016a07ec58701f904d60b4805a81fb154c3789357097a031204cc55301ea0312007c14f001d01561488317050d003e141802d02f216dc2a9816d026a1cdc0e5800f01fa16b40ff80e900524a8c1568099018a12f41438055053904d63bc813483d305c40d84135864600b41a3813522aa08ec2db855302da0a7419683b526f607a425e91d3035a2f1c0b980db002e0a1a196c323005a0d1c09a9155047616dc2a9829d0522031425e828701b606b211dc7350e6208ea09ac02d0aa605b4001813505a6087439a832d0e6a05b41258516865b16dc2a9802d01d209749cd85d10d460592191c33b02f200341b0877905620c2c1af40a9815200b20bcc1790646154c19643598b6e154c2d2800509a905e6191875102f2157c29e91c882f305e48e4432d81520312191c16d0006072c19140978146025a0dac24700ca132c37481b507ba4842193c42d00010bfe0cb802285f345141a880f101950b361ef82cc812f025c01442c78172000214dc13b072109e6281832c84a74e043508392848b06f47c840198de6000c16985830e6a094c00c83da843b167c2d5820683d31d5c062401f837e007a0ecc54b000105de44f839282c305a402e403b867600ea095c4bb158504560b5821d02c1033e3108ba480ef00fc26480f880bf021402ec16b06b601dc149826f02c2017401f80c50c1204540ac8a3f019e0c2402f8bf50489045608a805d064e37ac6fe82791c250456193816b0d6a379c13c8e0e80bb09bc02e849903d101760b5829302c201dc07c804303ee180c193826f061207641638a470c4219540678115174a107402e83030aee05dc14d812a82ef05dc0898028858f0c9c18482c705f209e46f686af1bcd0be69838e14858f058403b832702a60bfa0ecc1d917e10a6e52382f9022902d691080b480ef0a6c03b81e9864e0b1a064c0c9240501de19380cf00ee2fc45fa81d984f22fe2067c71d052501de149826f008624b430480cf06ea07a45d285dd0c4645ac7da81d900ee0d621bac29304de3fbc05a40cf85260b24021860905ca0454067837702e20dd21bbc293125a010c16482e5022a033c1bb817706b31c641ac4377852618241bac29304de09120f4c19b037607a219bcfb501690c9e149921f05370a6c0b5410f852609bc313921d021d0a4e0b5805b0526038a14dc35b02c104ae14d812b000109b606586031749096e1a68061018108d604f809306dd087e28e80ae839f03d41c340c7818e480a0d0c3b3034106de1488576831b035c559414f867a449a01dc0f5007500060068001064d018e07a836a80831444057401f855a15da000c0010082007c11a81bd0356018a020c041039e25c411a81bd035601d4842808480eb029c7b1406387ca046c10f4041879a007c11a81bd0002046c0d5821e80030004020401fa76e0dd4000837b00923e5c0e781b704da096c03180d9003d018e95680d5029d007e0248f97039e1c340db826d0cde000400f8071249205f406a814f0826101c1bb8a8900ea15040c68063066e1c841f280850eee0c1c9934377809224dc67641b7800201247cb81cf003e01c4924817d036e03d41bb8379029e0cec4f58085066e1c340c6823100ea4f4454483cd269e100c3bb437ba76e1de44b881ce86f3046c05643778446047c056437580020c2c39583cf00810dce14180ff018104b607f84f4816704b4059436d825a2c821b4c12d06d108a6096852c82d304b4114403b82d200ea19dc33b0075027e04f803a815702ac01d4093812600ea101c203007503d607a803a8447149401d415582aa00ea0adc15b0075054e0a9803a82bb057401d415982b200ea04ec09d0075047e08f803a8237046c01d4091812200ea08bc117007503ae075803a81e303c401d415782ae00ea0d5c2230075044e089803a80ef08dc03b407f80e206aa019c237006500de1d0807e803b007401b42178aa6085a11dc6c7047509f62a9827c86d7154c2e140b3888202ca1b4c4410a5d0d9e220841e86cb1104212435188821082060c48301810d3623d80c0868f148c060434188d2030219fc46b01810cf620880c0867714a4060409f813e0302199c46301810cbe22f80c0864b1174060431b88b60302055c0ab0181029605280c0862f1904060430f8c7a0302181c46501810bf632180c085e7118406042e988e20302172c47701810b5623380c0858711d406040938126030204bc0970181028e05180c08583161406042ad88720302148c43701810a0e2c580c084e705b416c426d864a00045424235863600044ec41f3867a0004553416f82de0cca0e7c36905a906de0e78302834308d4156401f8b0206dc00f4163862600a209dc6490181029e053803a826b16dc2a981f2825f04bc0b18135027634a20b1ccb5026232fa079c3bf05ca081a02cc059004501ce8a286f100e60144079911f1fd503ce8a280510c2a33742ab80731f8208cc1a380f3040e0b7431e839681e73f040398615046603ca039d1451f821614028861519ba08cc039410b9e46)))) (q (q (ReplayFast.packedGroup 6 0x304363800b22b6033405b4179811a003c25984c50b2e1854028801f00be3fac00282330a9a1b9c8b18273072608c42d881f101ae00ca08cc00b060203d2007c01f011a003c7f580510c2a08cc0bc8365021a16cc3739163012609cc28181bb228e0a7c885818508a604620bcc01f1fd6023430a805101fa017c002833d01b604ec9b380c10d8e09048ad81b102e612d49a1818505ee002a08bc7171fb60c02049c00f09a61244139408d803e3fac30a80511586036c02f813b00e6098c8a54073a0220e4a02fc00300e500ce00f861500a23fac203807101b62b0c02f84fd097600cc0c8816a80bf029c10f80da803f007c8a2805f0df218540288ac3058201cc00281bd03b601a202fc01f00a201cc024808d00be024c381870d00d641a40314093848e007c8a286f9010a0014028861515860b040b082330e3e01a41748341020203ac1bc405f848e02140b0805e811b007c039808d148a0e4c00f91450df218540288ac30582403a046c247011a021418385150329023604290c30671017e1ef834b02360d3c0e184ae803f05e408d8b15003e017c046870d02f203d41718051000a007c1238093066e017c04282330202121408b80d700da061c13f411780a2007c02f823302023e440464093848e05e402f801f011a1c3408b80510c2a088419d80f5015a024c0e381c1042612ba08bc0510c2a08840028233022e044c1088029035a01a20e3c051000a15dc19b832e830f0144002818680bf091c02f41ada2aa0d248854179848e017c00f816880d31c7c1928576803f007c0bc8203048e0214184833f0a420652019c4550ab2116200fc61500a203f4123801f22aa41ea00fc01f0b5e16ac0bc803300d208cc0d68575037e06ec2818615046606dc1078341072106de1c98391061e0eaa0d6c61500a203f400281ad004e0c9414541ad8c2a014407e82330031007e0bc80330c2a014407e8247000a06b40df801f03d6455416981da835b08cc1898029092607ec2d841798c2a01440bc4033898a131c104861500a216cc1b285b701fa00141198033033600a40ed801e8067185402885b3098a12e42d180fd037a07ac8f181ad006606120d6c4c5098e03120bcd44706c905c631c8ed8829f0584042406985c21cdc39e8392801b00340344107801a041a099c00d174503ce006835281d3003451d40e1801a0382072c00d01c9039e006888c81a3003455740a9801a23d2031c00d05e900ee03e80df0d5a07f2016c2290006076a013c39305063dda00bc13d0452000c00b83930ede0bc412680c4802f04f4114800303b605b4114836900060a0c1c980c326d61ce418d829104c900461668000801f0bfc31080588007003c3bc8553005a004484380030dde005c031802701ea02ac065808d0075018e02a8553039e04cc1b240558a3e00de0b480ae802f00b400880030dde421c00787790b6e154c0b68ad30b1e00dc2d285ab0b5a123c2488493053a107407385b70aa6092401481bb002d00de84385b70aa60dac26680f70a060d940dd80db228d000e0068361001e154c0b6800303960b4c10e873500c60f7401380d1006d009e0b48521015d0046006802d06c2003c2db855302da004407a805500060b4c0138735006e06b40b4821f029d00de01b824b0555015600880f72732003c3bc85b70aa61bc43a8871b0e2a1c6400d81e920de005e2bb801703090046007855302da09f41c3836b0fbe06b4008804f0b4a124410e858f00520ed438a810d037606da016c00d06c2003c3bc85b70aa605b40428055015209f41c3820f1cfa1f7c0088feb009e0a74014802d02ea05c401140a9801a01541b0800f0b6e154c05482d3004e062c7f582aa8153003402a80f7273202141b087790b6e154c37887510e324b14507801b004600b4837817080ab00340428361001e154c02a80e9070e0dac7f580a9043903a6007855301ce4b147f5818b05a5039e0068361001e154c01682950e320614041c2eb0105015602a80f506120ac202ac00f070e3fac073400f801a154c0bc800f01d20d8402a808501e6455458e871903a20c12079c00d01e60154042836101d2003c0bc87790612154c38c802302e20d1c31c819e82e305c413b82eb051905c600683530d4a0e0c0cc40f38aa603d40654055801a03a4378805506c205e42db87510e32039c0d680f301ea03dc00d9399055241bc1b480da81e7154c0654055801a0d84074800f02f216dc2a9816d0592184c1ac824900aa0cec07986f106ca135425584910e361c641da82a705d609ac316830502e200a2079c055014e057402dc00d00b5015600782c90b6e154c0e384d5091e01541b480db03fd01562a9800f059216dc0e384d5092203a40b680f304760d8c02a83b48477154c00782c90b6e071c26a848f06d1071e124800f059203a430981c70476421c1b2423b867e452c07941c7895a003c164835901d216dc3c181730ea216c207ec3630b120d92074c00f01d203f41648feb05b503f6006817905560d82074c00d02da000c007817906c203a4155833b05a61cd4164824b05b600dc19f80f382d20452074c55305a61cd40b6800301d203d416d80cb02661854110851681d300341b08179055616dc125816d000603cc16987350475026618881c6801f16dc0b6802d001e03f400182d30e6a03a4125809902da) (ReplayFast.packedGroup 6 0xcec0258639010a091c0018392808b00d4006833b009618e4042815b03ee00ac0ae815500260924123804d059608c40d48045049a1dd417d826701ad01360c8813e809700340ad815502ba00ac24d81a304e204e4072879f0f52015c0844035801a004c0aa815d02b600ac19d827501160bac022813f051209c409c825f006a086a022c13f0d5a07b2015c04b01ea0acc0fb800d04460cec024802b0c420134065808b04da180c15c82eb0e320a84010809d00890136025804900561a3407a8633001a13f402680c50cd21ae2026c00d00960124015833b0c12033c1238a47044603d415981d503ee004c05c82ef0e321c743a688bd1692013419081eb069d012e0068043802603d401dc2db0de6000a015c0f5056607dc006801300562c24065860900760ecc1f2877680771d141c9402b8e8a0e4c30180f5056607dc006833b26e61c64015863f07ca00ca015c603174a177401582cf0b0600ba015c2cb07ca079a006c02b093603d402582b30aa615ec00f803b0002016c00282cb01da010c1c987750d421a74006821901be049c0e481930be60e3c05f80e501d2075c3d1863904723ebc042874d04b23fec053893f03650036006806d033e08f41f4819880db1adc116814d024a02fc070405b803e020c07c403b81ea02e407c80f500960b2c00281ef0d8a154c1d181a6805703d40158379013a00ac07a803b06f2024402580f90c7e07dc2cb82b90c06154c014805b1ec2017e1f2839280b708ac1768033072500ae02f80f5007603e415c81f70096180c1bc811b020201b4015805a80db046c17780cf0469016e08d804b0aa6016a02fc04b01ea180c2a98379013e046c5d280cf0c4e016e4258392807703d401d804306f100ee07a804b059600140f7805b00be180c01d82830b1e033c05a837880b7044c9a2403b81ea07dc3018597083a0b2c12b800500da00ec3628029035a016a036c59d0b4a133a02dc0f50076016a02fc0f5053e0de202dc1f704ae00a42df8443010e45aa028c2af0041012e07a805b09a101160ea8621174a1c640488487117900ee7da8fdb015900d605d803480670ecc0d74015809e06942a6802f026e0aaa009c01306820cfc002803b0416001401d82bb002a004c1a0833f00660a94022804b0c1a01f2025c2370341011601d8013067e0d040028033054a0b9c05c801500fa01ac168812e807700540098341067e001401d805104521a7c01991c5007e03e4036860d008a012c29b8cdd00bd00ce019808480db00fc21380f880a3001401d801500260c6c07c804b00a2480c7bd822880a30014028405f877e031a028c8f701f1011630691e6807712ec25e82de80670014009833f06820a2200ac03b00260cfc1a08015000a00cc0428cd700fe1ef201dc033010a0054002810e8067004c19f800506820aa2013c28501f10056002815b0196004c19d80270eae18342c9834105aa0f6a009c005002600cc0ef815b019601440278014806700140ef836c80430a541ae802e802700140098021009603e2010c051007d0056065860d0042421c1b3401380260054028800503be032c03e91050065004e0098045009600140ef815f06da047c90a4013846e004c02f800500a200a40ef803b01960be4561910511ee05642c3861104ea40bc03682eb0b3e13ec90a401380260144002808d01d6032a046c05100f9017e027805100be01f600281df0075017e002805f11c205641a2405f809e014402dc00501950146306812a8077032c01f804b019100ce0ac827505d620ca013c15b019618340c040219586012c0c0401f807601f435b86af03c5001600f805f07260014007801f00421c6401381071b5a0b2c14c402180a21854110801f1fd61c341188005001e1c7c88f813b004216cc9a78055237246ec07a843d1f76024a013c01f001e4e5c000802f020e0262002c00f003e0014047801f001e016c00f8feb001e009c002871902d2056c0aa82a70066007c02f8feb00a208cc133802905723dfc32c80c4806707e40e0817b1ec20f7c9cb400580a21854110800f003e017c7f58005072608c4386871f223e04ec25c84ad0f86014430a8ac320720d92013c01f001e3fac0288233053e009c8f784bb097a0314083813502ba054c1ea82ef0215009e00f800f004e041c0a84027803e003c083800f026a007c7f5851b0155003e00f805f1fd6014430a80050466023400784bb097a12e40668033004e0cec0538365021a03143739163228e06ec01480d3057a08c43314033819a007c0198f63058a0792013cfeb095a12e425e84bb0c2a014407e805f000a06f408b810d0f060c6c0b98026822f06f41199163228e045c06b80db04621b1c0628369045e198a08bc0d70b61033600f8feb011a003c25684b9097a12ec02f8005046601cc010892d018a4d3c1c9823101a616c400481ab016f083415f400f801e185402880fd003e3fac05b80db02760a6c2b880c0816f007c7f5808d016e003c30a805101fa017c002823306ca16cc8338251012a03342f1809301ea045c03940cd8c2a0014119841d1fb6046205bc00f011a007c30a805101fa017c7f5800504660b5c2cb84c5096602dc1b29067083a01cc496839300163f6c11880cd0b6102de20e829a801f185402880fd003e017c7f580050466003c16b817906ca0084569936701b6)) (q (ReplayFast.packedGroup 6 0xd3414386d11a2e00ac0a9815d0001005e002800d00c60894319830f05fa19e41d5868d0661005600284290ae215cc28a800d00c6003c0b3848909ba44d4081868d07ca4ee43bb400f801a003a008c00d0ef2018a006c763216207641c9400b8e1e18fc0444009805a02ba002c009001a002c0218033000900360058003002206ac9db800c8023002c3a2805f04f5003e06a806280070c2c090800306fa0212001c33502d2163c001833502d206f41858011002e07ac00781c5066a05a40de944f005e091c290830b0c661b0433481110029005e19a8169037a14841858071012a0774050814702920dc40c6400380060cd40b481bd0021005612388d50052032a007c04f001e005c00a80268023163c09d80db228e00dc06081b90ae215ac0088068806f00ac00980ff020900260248779001200c685881d88007000c1b6402d80064852015c003045100a60019202804f000c1a840258006096a00fc00300c100760018b228037000c94b4019800645d200bc003223d00460018262801b000c19c400b80060c7a004c00303e500160018f9703e5000e005800300920014004800d07261c340088037002e0c2c11280450d2e1a741c88403076e02a4898802e80170014004801e800b00642c7800d0a42000c02480090016006c04280af000a00640de872903d604f418083930e96011c34b81968037006c0064019801a0064042801b8612002400881948033002c004800d0276147c00c803106160652005c027003a0a7c006801b00ca0c2c11280250a3e002c017858f01420254014853d0376090c0cd916b03060d52014c2790051006e006801b0049009e004800d00aa009609d801d801a02140b0800d010a0c2400e830303a61c5c571805c803b003404283090037002413040198012292c00640118a420032002c00d0a420012005c0090035001616380090032001401e800b00ee0cac07b801102ea472405840058016002416b80050316010a00cc009001a00bc00c8247010a0c240ca4019801600bc001804901ee002400682c7007e180c25b8597002e0c241858085044a0c9c0318707222e1a340799329025210ec025401780120652005c633002e002c00c802f0cd20034123808506121b02005c017001200341958019059600140f7892d0d8a00b400582150b91006e38c807b02a1006616380f8802f00242688005058e0b7a001c5530012016400180170c421bcc2a985b7017a002410382b7042d005e004855305fd002600480190109002601c80130036093c0b6874d0dce23142c3802b002e009c077800d033a009400487d9009a0da400e83928073005c009801b049e14dc015802701ee4e3402d8016803700ac0be8017004e012407b80ef0026003400d8225015200e48cc86d1005e091c18c824300e600a4029813a803700ac00b802701ee015c9cc801b00b7157c118839280af00ac0be8057074233940734057801a0c2c015801701b203dc077801309fa04040a28103029201c402b802903ea066c0b44057a3b2163c026805381360da2026c13b055a0a1a015c017004e012426080d901ee03bc00984fd001a01340b48551037a0dc48a3916300e2036c01480d706d214f4885906f00560c2c0a4402b8152050c081836f005644c40da802e809b005c07b84c3050205dc013c0170986000c1238357017a009c2ee826907f10006206800080970a3c000404580de0002021c2e1000100ee1c6806a806b40c400040338e7a0002016c1a7000100ae1d28000804f000c12380170986004c2008079042d006600c80270056000c006801702c2130c14080f7061200b40408369174e163c38b83130a0614240df8315258d00b600c80270056005c261828100061bcc18782fd042d00ae001800d02c2004c015863906c60a1c2b886f3072100ae006801702c2130c14080f701de004c9928363050e0ab40b140278032003400b816104de130c14080f701de009c015858f0e2a0d148aa92c5052e03740b1402b804e00340398160804f003400b81610b1e0c24261828101ee13040a5808105fa0bcc187839307560fec0e992688033005c013804909860a0407b80ef001a0584080854b0006163c00c4027802e130c14080ef001a1d1401380170e8a09bc07b800d016600341298368804f0b0c1998161012e14f40dd92690725005e01380170af6089c2bd80cb0c120592013c0170af6032c0138013002e15ec1a1800d02d209140154027802e092c04286090525005e009803b002e003401680130056009c0198017001a04541b482e480670acc0fb8017001a1a8408a805d010a0a7c0f0863f006500b6091816b02620622013c1f7002e0034016802700ce0da40bb80a3014a053a016c01703ee0174042824902ed005e0068169037a004c01583e501aa0da41b1803502da08c401680c3031e14ec2bb833302d206f406a83e5016e005c15f4035801a05a4009802b01aa0da41b183e5037a1de43868035074201cc0db82f301860c742bb4035801a05a4009802b0e1a03541b4836307ca06f437481f70566063c16c8291023900ae01d8392804745ac5d2400d801a010c02280350056008c1864027804e09d2011c0f503ee012401a802b001a0cec02980e302d608043598023097609340a08091013a0f648bc8000808b021401a802b052500d60228035001a) (q (ReplayFast.packedGroup 4 0x4c0068005010a002c1164005800a05f400b80a703c9005600b83630356005200fc779001f003c024400186fe000200ec3d30001006e8448000803340240004011a10a0002002c44700090036204800480170c1c000400787d60002001c0010006003c002801d001a144c08f804909b2004400d8085003208cc02c8593000e002c1da4019801a004400d8085003a06ac00780490552007c0ab809d224e032c3ab80508023003c002800d0a26047c0248021010a004400c86030c120ca471d4021800a00740068513023e136438c800784de06ac0a88259040a001c3d58fa7020e0cac123817f0bfe08fa00ec00500820036006800f023e04b42d280ff009200740fb80ad013e156c14180fb0e2e009200ec11f025a125c2d280ff01e200741b982830e321c5c1d08484802313dc27c801100320084302821c804315cc2b286030045006e00280010a260c1c0b8401985462e92008c56b09e5003e3a28393003200043a280030e1a0f9408d827b001e006c0088f610356180c38f8021068a161c9714019839a001200bc0030001005610191408023183c00c400f8e1a1de400c400d800a14540574001802a003c008804900020014008800f001a018c024870d02ce13fc346917d00690006002866f02ce104c203800d00c61c3414180170e3e) (ReplayFast.packedGroup 2 0xc0028001003a001a002c003001e16040028085003e095400c817d036a04ca002c00f03b2007c01d80108007003c001801f006205ba001c015001e06f400b81ab0012000c002801300ea449c042801f00360342004c51b002e06ac00440058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34825 : (runProg 6 (evenMask 217) (s34825,get4 s34825 0) p34825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h46 h48 h56 h64 h78 h79 h87 h88 h91 h92 h112 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s34825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z664 109),(R Z4958 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6274 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z160,(R Z4151 u78 78),Z160,Z160⟩,⟨Z998,(R Z5138 u78 78),Z998,Z998⟩,⟨Z1887,(R Z6570 u30 30),Z1887,Z1887⟩,⟨(R Z2781 u120 120),Z7484,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4532,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5462 u22 22),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u48 Z2051 48),Z6833,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2997,Z7724,Z2997,Z2997⟩⟩,⟨⟨Z462,Z4797,Z462,Z462⟩,⟨(R u27 Z1421 27),Z5768,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R (R Z7178 u16 16) u92 92),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3998,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u79 Z776 79) u111 111),Z5005,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1779,Z6350,Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z181,Z4272,Z181,Z181⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5164 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1959,Z6674,Z1959,Z1959⟩,⟨(R u87 Z2833 87),Z7586,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4581,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1301 u91 91),(R Z5498 u22 22),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u56 (R u48 Z2069 48) 56),Z6872,(R u56 (R u48 Z2069 48) 56),(R u56 (R u48 Z2069 48) 56)⟩,⟨Z3105,(R Z7757 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z499,Z4836,Z499,Z499⟩,⟨Z1499,Z5970,Z1499,Z1499⟩,⟨(R u109 Z2316 109),(R Z7234 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4064 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z906 u22 22),Z5040,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨Z2664,Z7412,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),(R Z4348 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1082 87),(R Z5325 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1984,Z6742,Z1984,Z1984⟩,⟨(R (R (R u56 Z2866 56) u64 64) u184 184),(R (R Z7649 u88 88) u92 92),(R (R (R u56 Z2866 56) u64 64) u184 184),(R (R (R u56 Z2866 56) u64 64) u184 184)⟩⟩,⟨⟨Z372,Z4672,Z372,Z372⟩,⟨Z1338,Z5619,Z1338,Z1338⟩,⟨Z2175,Z6935,Z2175,Z2175⟩,⟨(R u109 Z3151 109),(R Z7785 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4874,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1563,(R Z6106 u16 16),Z1563,Z1563⟩,⟨(R u49 Z2493 49),Z7275,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R (R Z5091 u22 22) u78 78),Z936,Z936⟩,⟨Z1869,Z6506,Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z7441,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z269,Z4448,Z269,Z269⟩,⟨(R Z1145 u88 88),Z5391,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2021 u47 47) u167 167),(R Z6783 u92 92),(R (R Z2021 u47 47) u167 167),(R (R Z2021 u47 47) u167 167)⟩,⟨(R Z2970 u60 60),(R Z7679 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z401,(R Z4752 u78 78),Z401,Z401⟩,⟨(R u27 Z1362 27),Z5719,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u171 171),(R (R Z7056 u16 16) u88 88),(R (R (R u43 Z2225 43) u47 47) u171 171),(R (R (R u43 Z2225 43) u47 47) u171 171)⟩,Z3209⟩,⟨⟨Z606,(R Z4914 u78 78),Z606,Z606⟩,⟨(R u87 Z1613 87),(R Z6198 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2514 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142),(R Z4965 u22 22),(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1742,Z6294,Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,(R Z4164 u78 78),Z165,Z165⟩,⟨Z1002,(R Z5142 u78 78),Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R Z6586 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2785,(R Z7506 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z4548,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨(R u56 Z1220 56),(R Z5466 u22 22),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2056,(R Z6843 u92 92),Z2056,Z2056⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7733 u30 30) u92 92),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z470,(R Z4803 u22 22),Z470,Z470⟩,⟨Z1430,Z5788,Z1430,Z1430⟩,⟨(R u107 Z2272 107),Z7191,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z829 u78 78) u112 112),Z5012,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1784,(R Z6366 u30 30),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z7383 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z4312,Z185,Z185⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5172 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z1967 u46 46) u166 166),Z6694,(R (R Z1967 u46 46) u166 166),(R (R Z1967 u46 46) u166 166)⟩,⟨(R u56 Z2844 56),(R Z7601 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4586,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1306 u91 91),Z5600,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2088,Z6893,Z2088,Z2088⟩,⟨(R u45 Z3115 45),(R Z7764 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z506 u78 78),Z4851,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1514,Z5986,Z1514,Z1514⟩,⟨(R u109 Z2324 109),(R Z7239 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z5056,Z921,Z921⟩,⟨Z1849,Z6434,Z1849,Z1849⟩,⟨(R u124 Z2674 124),(R (R Z7424 u88 88) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4426,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,Z5345,Z1127,Z1127⟩,⟨Z1988,Z6762,Z1988,Z1988⟩,⟨(R u113 Z2928 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4732,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,⟨Z1342,Z5632,Z1342,Z1342⟩,⟨Z2199,(R (R Z6973 u30 30) u88 88),Z2199,Z2199⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R Z7792 u30 30),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z579,Z4883,Z579,Z579⟩,⟨(R Z1570 u78 78),Z6126,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2500 49),Z7283,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z969 87),(R (R Z5095 u22 22) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1875,Z6522,Z1875,Z1875⟩,⟨Z2734,(R Z7447 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z273 u22 22),Z4514,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1186 87),Z5417,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R Z6794 u88 88),Z2032,Z2032⟩,⟨(R u124 Z2976 124),(R Z7690 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4758 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1367 27),Z5732,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2230 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R (R Z3235 u47 47) u64 64) u191 191)⟩,⟨⟨(R Z614 u92 92),(R Z4937 u22 22),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1630,Z6218,Z1630,Z1630⟩,⟨(R u113 Z2518 113),(R Z7315 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4983,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1768,(R Z6314 u30 30),Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z173,(R Z4168 u78 78),Z173,Z173⟩,⟨Z1006,(R Z5149 u78 78),Z1006,Z1006⟩,⟨(R u109 Z1924 109),Z6614,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2793 56),(R (R Z7522 u30 30) u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u79 Z328 79),Z4556,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u27 Z1255 27),(R Z5479 u22 22),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u48 Z2060 48),(R Z6851 u30 30),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u107 Z3037 107),(R (R Z7737 u30 30) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z474,(R Z4807 u22 22),Z474,Z474⟩,⟨Z1484,Z5817,Z1484,Z1484⟩,⟨(R u45 Z2306 45),Z7200,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5019,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1804 43),Z6382,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2626,(R Z7389 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z189,(R Z4329 u22 22),Z189,Z189⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5192 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1973,(R Z6719 u88 88),Z1973,Z1973⟩,⟨(R u56 Z2852 56),(R Z7639 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z356,Z4616,Z356,Z356⟩,⟨Z1311,Z5607,Z1311,Z1311⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6907 u92 92),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u109 Z3134 109),(R Z7773 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4858,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1518,Z6002,Z1518,Z1518⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7250 u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R Z5078 u78 78),Z926,Z926⟩,⟨(R Z1858 u164 164),(R (R Z6454 u88 88) u92 92),(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨(R u49 Z2688 49),(R Z7432 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4431,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z5366,Z1131,Z1131⟩,⟨Z1992,(R (R Z6769 u16 16) u92 92),Z1992,Z1992⟩,⟨Z2946,(R (R Z7658 u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z384,Z4738,Z384,Z384⟩,⟨Z1352,Z5652,Z1352,Z1352⟩,⟨Z2203,(R Z6982 u92 92),Z2203,Z2203⟩,⟨(R u128 Z3185 128),Z7843,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z589 u140 140),Z4903,(R Z589 u140 140),(R Z589 u140 140)⟩,⟨Z1576,Z6158,Z1576,Z1576⟩,⟨(R u113 Z2506 113),(R Z7293 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3525⟩⟩,⟨⟨⟨Z141,(R Z4137 u78 78),Z141,Z141⟩,⟨Z990,(R Z5116 u78 78),Z990,Z990⟩,⟨Z1879,(R Z6542 u92 92),Z1879,Z1879⟩,⟨(R Z2759 u22 22),(R Z7451 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z285,Z4519,Z285,Z285⟩,⟨(R u87 Z1190 87),(R Z5437 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2041,Z6812,Z2041,Z2041⟩,⟨(R u124 Z2984 124),(R Z7697 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4762 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u27 Z1383 27) u155 155),Z5754,(R (R u27 Z1383 27) u155 155),(R (R u27 Z1383 27) u155 155)⟩,⟨(R u107 Z2238 107),(R (R Z7128 u30 30) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3241 128)⟩,⟨⟨Z618,Z4944,Z618,Z618⟩,⟨(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),(R Z6238 u16 16),(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u49 Z2524 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u79 Z772 79) u111 111),Z4990,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨Z1772,Z6330,Z1772,Z1772⟩,⟨Z2575,(R (R Z7362 u16 16) u30 30),Z2575,Z2575⟩⟩,⟨⟨Z177,(R Z4188 u78 78),Z177,Z177⟩,⟨Z1018,(R Z5156 u78 78),Z1018,Z1018⟩,⟨Z1939,Z6642,Z1939,Z1939⟩,⟨(R u87 Z2829 87),(R Z7535 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z333,Z4565,Z333,Z333⟩,⟨Z1286,(R Z5487 u22 22),Z1286,Z1286⟩,⟨(R u56 Z2065 56),Z6863,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7746 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z483,Z4828,Z483,Z483⟩,⟨Z1493,Z5842,Z1493,Z1493⟩,⟨(R u45 Z2311 45),(R Z7227 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4050 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5030,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6402 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2647 56),(R Z7401 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z193,(R Z4333 u22 22),Z193,Z193⟩,⟨(R u87 Z1071 87),(R Z5318 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1980,(R Z6732 u16 16),Z1980,Z1980⟩,⟨(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R Z7645 u88 88) u92 92),(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R (R u56 Z2861 56) u64 64) u184 184)⟩⟩,⟨⟨Z363,Z4644,Z363,Z363⟩,⟨Z1321,Z5611,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6923 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7779 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4862,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1552,(R Z6038 u16 16),Z1552,Z1552⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7259 u30 30),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,(R Z5082 u78 78),Z931,Z931⟩,⟨(R Z1863 u164 164),(R Z6486 u88 88),(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨(R u113 Z2713 113),Z7437,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z4444,Z247,Z247⟩,⟨Z1141,Z5374,Z1141,Z1141⟩,⟨Z1996,(R Z6775 u16 16),Z1996,Z1996⟩,⟨Z2964,(R Z7673 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z392,Z4744,Z392,Z392⟩,⟨(R Z1356 u92 92),Z5711,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2212 43),(R Z7003 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3197 128)⟩,⟨⟨Z593,(R Z4910 u78 78),Z593,Z593⟩,⟨(R u79 Z1601 79),Z6182,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u113 Z2510 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3553⟩⟩,⟨⟨⟨Z152,(R Z4146 u78 78),Z152,Z152⟩,⟨Z994,(R Z5120 u78 78),Z994,Z994⟩,⟨Z1883,(R Z6554 u92 92),Z1883,Z1883⟩,⟨Z2777,(R Z7458 u30 30),Z2777,Z2777⟩⟩,⟨⟨(R Z294 u78 78),Z4528,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1194 87),(R Z5455 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2047 u111 111),(R Z6822 u88 88),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u124 Z2988 124),(R Z7703 u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4786,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1415 27),Z5761,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7160,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),Z4951,(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u128 Z1667 128),(R (R Z6254 u16 16) u92 92),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2528 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z693 u16 16) u46 46) u142 142),(R Z4959 u22 22),(R (R (R Z693 u16 16) u46 46) u142 142),(R (R (R Z693 u16 16) u46 46) u142 142)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6278 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z161,(R Z4152 u78 78),Z161,Z161⟩,⟨Z999,(R Z5139 u78 78),Z999,Z999⟩,⟨Z1888,(R Z6574 u30 30),Z1888,Z1888⟩,⟨(R Z2782 u120 120),Z7486,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z300,Z4545,Z300,Z300⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5463 u22 22),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2053,Z6837,Z2053,Z2053⟩,⟨Z2999,Z7727,Z2999,Z2999⟩⟩,⟨⟨Z463,Z4798,Z463,Z463⟩,⟨Z1424,Z5772,Z1424,Z1424⟩,⟨(R u43 Z2251 43),(R Z7180 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4006,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z808 79),Z5006,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1780,(R Z6354 u88 88),Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,Z4276,Z182,Z182⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5165 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1962,Z6678,Z1962,Z1962⟩,⟨(R Z2834 u120 120),(R (R Z7588 u30 30) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z4582,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1302 u91 91),(R Z5508 u22 22),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2076,(R Z6885 u16 16),Z2076,Z2076⟩,⟨(R u45 Z3108 45),(R Z7759 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z500,Z4837,Z500,Z500⟩,⟨Z1503,Z5974,Z1503,Z1503⟩,⟨(R u109 Z2317 109),(R Z7235 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4069,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z5041,Z907,Z907⟩,⟨Z1840,Z6422,Z1840,Z1840⟩,⟨(R u124 Z2668 124),(R Z7413 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4362 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1083 87),(R Z5326 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1985,Z6753,Z1985,Z1985⟩,⟨Z2893,(R (R Z7650 u88 88) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4688,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,⟨Z1339,Z5625,Z1339,Z1339⟩,⟨(R (R Z2176 u46 46) u170 170),(R Z6936 u92 92),(R (R Z2176 u46 46) u170 170),(R (R Z2176 u46 46) u170 170)⟩,⟨Z3153,(R Z7787 u30 30),Z3153,Z3153⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4876,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1566 u78 78),Z6110,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u49 Z2495 49),Z7276,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z956 27),(R (R Z5092 u22 22) u78 78),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1870,Z6510,Z1870,Z1870⟩,⟨(R u113 Z2725 113),Z7442,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4466,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1146,Z5397,Z1146,Z1146⟩,⟨Z2023,(R Z6784 u30 30),Z2023,Z2023⟩,⟨(R Z2972 u60 60),(R Z7682 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4753 u22 22) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1364 27),Z5723,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2226 107),(R (R Z7059 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3211⟩,⟨⟨Z609,(R Z4915 u78 78),Z609,Z609⟩,⟨(R u79 Z1614 79),Z6202,(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u113 Z2515 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z751 79),Z4980,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1754,Z6298,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z166,(R Z4165 u78 78),Z166,Z166⟩,⟨Z1003,(R Z5146 u78 78),Z1003,Z1003⟩,⟨(R u45 Z1904 45),(R Z6590 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2786 u120 120),(R Z7507 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z324 u15 15) u23 23),Z4550,(R (R Z324 u15 15) u23 23),(R (R Z324 u15 15) u23 23)⟩,⟨(R u56 Z1221 56),(R Z5467 u22 22),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u48 Z2057 48) 56),(R Z6846 u92 92),(R u56 (R u48 Z2057 48) 56),(R u56 (R u48 Z2057 48) 56)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7734 u30 30) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z471,(R Z4804 u22 22),Z471,Z471⟩,⟨(R Z1439 u60 60),Z5789,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7192 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3322⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z5013,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),Z6370,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z7384 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,(R Z4318 u22 22),Z186,Z186⟩,⟨Z1042,(R Z5176 u78 78),Z1042,Z1042⟩,⟨(R (R Z1969 u46 46) u166 166),Z6702,(R (R Z1969 u46 46) u166 166),(R (R Z1969 u46 46) u166 166)⟩,⟨(R u56 Z2846 56),(R (R Z7633 u88 88) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4588,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1307,Z5601,Z1307,Z1307⟩,⟨(R (R Z2096 u112 112) u120 120),Z6895,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u45 Z3117 45),(R Z7770 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z507 u78 78),Z4852,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1515,(R Z5990 u92 92),Z1515,Z1515⟩,⟨(R u109 Z2325 109),Z7244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R (R Z5073 u22 22) u78 78),Z922,Z922⟩,⟨Z1850,Z6438,Z1850,Z1850⟩,⟨(R Z2677 u120 120),(R (R Z7425 u30 30) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4428,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z5351,Z1128,Z1128⟩,⟨Z1989,(R Z6764 u16 16),Z1989,Z1989⟩,⟨(R u113 Z2934 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z380,(R Z4733 u78 78),Z380,Z380⟩,⟨Z1343,Z5636,Z1343,Z1343⟩,⟨Z2200,(R Z6974 u88 88),Z2200,Z2200⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),Z7833,(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R (R Z586 u16 16) u140 140),Z4887,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨(R Z1571 u78 78),(R Z6130 u92 92),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2502 49),Z7284,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R (R Z5096 u22 22) u78 78),Z972,Z972⟩,⟨Z1876,Z6526,Z1876,Z1876⟩,⟨(R u56 Z2736 56),(R Z7448 u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z276,Z4515,Z276,Z276⟩,⟨(R u87 Z1187 87),(R Z5432 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2034,(R Z6796 u92 92),Z2034,Z2034⟩,⟨Z2979,(R Z7691 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z406,(R Z4759 u78 78),Z406,Z406⟩,⟨(R u27 Z1371 27),Z5741,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2232 107),(R Z7110 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z3236 u47 47) u64 64) u191 191)⟩,⟨⟨(R Z615 u92 92),Z4939,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160),Z6222,(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u113 Z2519 113),(R Z7316 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z756 79),Z4984,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1769,Z6318,Z1769,Z1769⟩,⟨(R u113 Z2557 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z174,(R Z4182 u78 78),Z174,Z174⟩,⟨Z1007,(R Z5150 u78 78),Z1007,Z1007⟩,⟨(R u109 Z1925 109),Z6618,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2795 56),(R Z7525 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u87 Z329 87),Z4560,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1257 27),(R Z5480 u22 22),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u56 Z2061 56),(R Z6852 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3042 107),(R (R Z7738 u30 30) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z475,(R Z4811 u22 22),Z475,Z475⟩,⟨(R (R Z1489 u30 30) u157 157),Z5826,(R (R Z1489 u30 30) u157 157),(R (R Z1489 u30 30) u157 157)⟩,⟨(R u45 Z2308 45),Z7216,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5020,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,Z6386,Z1807,Z1807⟩,⟨Z2628,(R Z7392 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z190,(R Z4330 u22 22),Z190,Z190⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5314 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1975,(R Z6722 u30 30),Z1975,Z1975⟩,⟨(R u56 Z2853 56),(R Z7640 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z357,Z4620,Z357,Z357⟩,⟨Z1315,Z5608,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6915,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7776 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4859,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1546,Z6006,Z1546,Z1546⟩,⟨(R u109 Z2360 109),(R Z7251 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩⟩,⟨⟨⟨Z87,Z4081,Z87,Z87⟩,⟨Z927,(R Z5079 u78 78),Z927,Z927⟩,⟨(R Z1859 u164 164),(R (R Z6458 u30 30) u88 88),(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨(R u49 Z2694 49),(R Z7434 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4432,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,Z5367,Z1138,Z1138⟩,⟨Z1993,(R (R Z6770 u16 16) u30 30),Z1993,Z1993⟩,⟨Z2952,(R Z7661 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z386,Z4740,Z386,Z386⟩,⟨Z1353,Z5708,Z1353,Z1353⟩,⟨Z2204,Z6990,Z2204,Z2204⟩,(R u128 Z3186 128)⟩,⟨⟨(R (R Z590 u16 16) u140 140),(R Z4905 u78 78),(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨(R u27 Z1579 27),(R Z6170 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2507 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩⟩,⟨⟨⟨Z146,(R Z4138 u78 78),Z146,Z146⟩,⟨Z991,(R Z5117 u78 78),Z991,Z991⟩,⟨Z1880,(R Z6545 u92 92),Z1880,Z1880⟩,⟨Z2768,(R Z7455 u30 30),Z2768,Z2768⟩⟩,⟨⟨Z286,Z4520,Z286,Z286⟩,⟨(R u87 Z1191 87),(R Z5441 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2043 u111 111),(R (R Z6819 u88 88) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u124 Z2985 124),(R Z7699 u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4766 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 Z1384 27) u155 155),Z5755,(R (R u27 Z1384 27) u155 155),(R (R u27 Z1384 27) u155 155)⟩,⟨(R u107 Z2239 107),(R Z7139 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u45 Z625 45),Z4945,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1654,(R Z6242 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u79 Z773 79) u111 111),Z5002,(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨Z1774,Z6334,Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z178,(R Z4254 u22 22),Z178,Z178⟩,⟨Z1019,(R Z5157 u78 78),Z1019,Z1019⟩,⟨Z1943,Z6654,Z1943,Z1943⟩,⟨Z2830,(R (R Z7568 u88 88) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4566,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1287,(R Z5488 u22 22),Z1287,Z1287⟩,⟨(R u56 (R u48 Z2066 48) 56),Z6869,(R u56 (R u48 Z2066 48) 56),(R u56 (R u48 Z2066 48) 56)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7752 u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z488,Z4830,Z488,Z488⟩,⟨Z1494,Z5862,Z1494,Z1494⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u173 173),(R (R Z7228 u88 88) u92 92),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u173 173),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u173 173)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4052 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5034,Z883,Z883⟩,⟨(R u107 Z1827 107),Z6406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u60 60),Z7405,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4340 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1072 87),(R Z5319 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1981,(R Z6736 u88 88),Z1981,Z1981⟩,⟨(R (R (R u56 Z2862 56) u64 64) u184 184),(R (R Z7646 u88 88) u92 92),(R (R (R u56 Z2862 56) u64 64) u184 184),(R (R (R u56 Z2862 56) u64 64) u184 184)⟩⟩,⟨⟨Z365,Z4648,Z365,Z365⟩,⟨Z1322,Z5615,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6926 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7782 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4866,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1554,Z6050,Z1554,Z1554⟩,⟨(R u49 Z2490 49),(R Z7261 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4096,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,(R Z5086 u78 78),Z932,Z932⟩,⟨Z1864,(R Z6494 u92 92),Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z7438,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z256,Z4445,Z256,Z256⟩,⟨(R Z1142 u88 88),Z5376,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2017 u47 47) u167 167),Z6779,(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,⟨Z2965,(R Z7674 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z394,Z4745,Z394,Z394⟩,⟨(R Z1357 u92 92),Z5715,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2214 43),(R Z7004 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3199 128)⟩,⟨⟨Z596,(R Z4911 u78 78),Z596,Z596⟩,⟨(R u87 (R u79 Z1606 79) 87),(R Z6186 u88 88),(R u87 (R u79 Z1606 79) 87),(R u87 (R u79 Z1606 79) 87)⟩,⟨(R u113 Z2511 113),(R Z7301 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3555⟩⟩,⟨⟨⟨Z156,(R Z4148 u78 78),Z156,Z156⟩,⟨Z995,(R Z5121 u78 78),Z995,Z995⟩,⟨Z1884,(R Z6558 u92 92),Z1884,Z1884⟩,⟨Z2778,(R Z7459 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R Z295 u78 78),Z4529,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5456 u22 22),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R Z2048 u111 111),(R Z6823 u88 88),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2989,Z7716,Z2989,Z2989⟩⟩,⟨⟨Z455,Z4788,Z455,Z455⟩,⟨(R u27 Z1416 27),Z5762,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2244 43),(R Z7173 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4953 u22 22),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z6258 u16 16) u30 30),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2529 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),(R Z4960 u22 22),(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6282 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7347 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z162,(R Z4156 u78 78),Z162,Z162⟩,⟨Z1000,(R Z5140 u78 78),Z1000,Z1000⟩,⟨Z1889,(R Z6578 u30 30),Z1889,Z1889⟩,⟨(R Z2783 u120 120),(R (R Z7502 u88 88) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z304,Z4546,Z304,Z304⟩,⟨Z1218,(R Z5464 u22 22),Z1218,Z1218⟩,⟨(R u48 Z2054 48),(R (R Z6839 u30 30) u92 92),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7728,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨Z465,(R Z4800 u22 22),Z465,Z465⟩,⟨Z1425,Z5777,Z1425,Z1425⟩,⟨(R u107 Z2270 107),(R Z7182 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z809 79),Z5010,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1781,Z6358,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7371 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z183,Z4288,Z183,Z183⟩,⟨(R Z1038 u88 88),(R Z5166 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1964 u46 46) u166 166),Z6682,(R (R Z1964 u46 46) u166 166),(R (R Z1964 u46 46) u166 166)⟩,⟨(R u56 Z2841 56),(R Z7595 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4583,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1304 u91 91),Z5598,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2079,(R Z6889 u88 88),Z2079,Z2079⟩,⟨(R u45 Z3111 45),(R Z7760 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z501,Z4849,Z501,Z501⟩,⟨Z1505,Z5978,Z1505,Z1505⟩,⟨(R u109 Z2322 109),(R Z7236 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z908 u22 22),Z5045,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1841,Z6426,Z1841,Z1841⟩,⟨(R u124 Z2669 124),Z7421,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4364 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,Z5341,Z1093,Z1093⟩,⟨Z1986,(R Z6754 u92 92),Z1986,Z1986⟩,⟨(R u49 Z2902 49),(R (R Z7652 u30 30) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4690,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,⟨Z1340,Z5626,Z1340,Z1340⟩,⟨(R (R Z2177 u46 46) u170 170),Z6944,(R (R Z2177 u46 46) u170 170),(R (R Z2177 u46 46) u170 170)⟩,⟨Z3158,(R Z7788 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z565,Z4881,Z565,Z565⟩,⟨(R Z1568 u78 78),Z6114,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u49 Z2497 49),Z7280,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z959 u23 23),(R (R Z5093 u22 22) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1873,Z6514,Z1873,Z1873⟩,⟨(R u113 Z2726 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z271 u22 22),Z4468,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1147 u88 88),Z5406,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2028,Z6787,Z2028,Z2028⟩,⟨(R u124 Z2973 124),(R (R Z7688 u30 30) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4755 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 Z1365 27),Z5724,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2228 107),(R Z7062 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R (R Z3232 u47 47) u64 64) u191 191)⟩,⟨⟨(R Z612 u92 92),(R Z4919 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u87 (R u79 Z1618 79) 87),Z6206,(R u87 (R u79 Z1618 79) 87),(R u87 (R u79 Z1618 79) 87)⟩,⟨(R u113 Z2516 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3842,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u79 Z752 79),Z4981,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1755,Z6306,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z167,(R Z4166 u78 78),Z167,Z167⟩,⟨Z1004,(R Z5147 u78 78),Z1004,Z1004⟩,⟨(R u45 Z1905 45),(R Z6594 u30 30),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2787,(R Z7512 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z325 u15 15) u23 23),Z4552,(R (R Z325 u15 15) u23 23),(R (R Z325 u15 15) u23 23)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5471 u22 22),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u48 Z2058 48),(R Z6849 u30 30),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7735 u30 30) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z472,(R Z4805 u22 22),Z472,Z472⟩,⟨Z1466,Z5806,Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R Z7193 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4026,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1801 43),Z6374,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2616 113),(R Z7386 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,(R Z4326 u22 22),Z187,Z187⟩,⟨Z1062,(R Z5181 u78 78),Z1062,Z1062⟩,⟨Z1970,Z6713,Z1970,Z1970⟩,⟨(R u56 Z2847 56),(R (R Z7634 u30 30) u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z353,Z4596,Z353,Z353⟩,⟨Z1309,Z5602,Z1309,Z1309⟩,⟨(R (R Z2099 u112 112) u120 120),Z6898,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u45 Z3121 45),(R Z7771 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z508 u78 78),Z4853,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1516,(R Z5994 u30 30),Z1516,Z1516⟩,⟨(R u109 Z2326 109),Z7246,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R Z5075 u78 78),Z923,Z923⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨Z2681,(R Z7428 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z231 65),Z4429,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1129,Z5363,Z1129,Z1129⟩,⟨Z1990,(R Z6765 u16 16),Z1990,Z1990⟩,⟨(R u113 Z2937 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z381,Z4735,Z381,Z381⟩,⟨Z1350,Z5641,Z1350,Z1350⟩,⟨Z2201,(R Z6976 u88 88),Z2201,Z2201⟩,⟨(R (R (R Z3183 u30 30) u46 46) u190 190),Z7834,(R (R (R Z3183 u30 30) u46 46) u190 190),(R (R (R Z3183 u30 30) u46 46) u190 190)⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),Z4892,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨Z1572,(R Z6134 u30 30),Z1572,Z1572⟩,⟨(R u49 Z2503 49),Z7287,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4130 u22 22) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z986 u91 91),(R (R Z5100 u22 22) u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1877,(R (R Z6534 u30 30) u92 92),Z1877,Z1877⟩,⟨(R u56 Z2745 56),(R Z7449 u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z277,Z4516,Z277,Z277⟩,⟨(R u87 Z1188 87),(R Z5433 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2035,Z6800,Z2035,Z2035⟩,⟨Z2982,(R Z7693 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z414 1),(R Z4760 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1372 27),Z5742,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2233 107),(R Z7112 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z616 u92 92),Z4941,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160),Z6226,(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u113 Z2520 113),(R Z7317 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z758 79),Z4985,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1770,Z6322,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R (R Z7359 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z175,(R Z4184 u78 78),Z175,Z175⟩,⟨Z1008,(R Z5151 u78 78),Z1008,Z1008⟩,⟨(R u109 Z1930 109),Z6634,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2827,(R Z7526 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u79 Z331 79),Z4562,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u27 Z1267 27),(R Z5482 u22 22),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u56 (R u48 Z2063 48) 56),(R Z6853 u30 30),(R u56 (R u48 Z2063 48) 56),(R u56 (R u48 Z2063 48) 56)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7739 u30 30) u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z477,(R Z4812 u22 22),Z477,Z477⟩,⟨(R (R Z1490 u30 30) u157 157),Z5827,(R (R Z1490 u30 30) u157 157),(R (R Z1490 u30 30) u157 157)⟩,⟨(R u45 Z2309 45),(R Z7217 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5027,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z6390,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2634 56),(R Z7399 u88 88),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z191,(R Z4331 u22 22),Z191,Z191⟩,⟨(R Z1067 u22 22),(R Z5316 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1976,Z6723,Z1976,Z1976⟩,⟨(R u56 Z2856 56),(R Z7641 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z359,Z4626,Z359,Z359⟩,⟨Z1316,Z5609,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6920 u16 16) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7777 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z512,Z4860,Z512,Z512⟩,⟨Z1547,Z6014,Z1547,Z1547⟩,⟨(R u109 Z2361 109),(R Z7253 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,⟨Z929,(R Z5080 u78 78),Z929,Z929⟩,⟨(R Z1860 u164 164),(R Z6470 u88 88),(R Z1860 u164 164),(R Z1860 u164 164)⟩,⟨(R u113 Z2708 113),(R Z7435 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4438,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1139,Z5371,Z1139,Z1139⟩,⟨Z1994,(R Z6773 u16 16),Z1994,Z1994⟩,⟨Z2953,(R Z7667 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z388,Z4741,Z388,Z388⟩,⟨(R Z1354 u92 92),Z5709,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2205,(R (R Z6992 u30 30) u92 92),Z2205,Z2205⟩,(R u128 Z3188 128)⟩,⟨⟨(R (R Z591 u16 16) u140 140),(R (R Z4906 u22 22) u78 78),(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨(R u27 Z1585 27),Z6174,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2508 113),(R Z7296 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩⟩,⟨⟨⟨Z149,(R Z4139 u78 78),Z149,Z149⟩,⟨Z992,(R Z5118 u78 78),Z992,Z992⟩,⟨Z1881,(R Z6546 u92 92),Z1881,Z1881⟩,⟨Z2769,(R Z7456 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z289,Z4522,Z289,Z289⟩,⟨(R u87 Z1192 87),(R Z5442 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2044 u111 111),(R (R Z6820 u30 30) u88 88),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u124 Z2986 124),(R Z7700 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4767 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u27 Z1385 27) u155 155),Z5759,(R (R u27 Z1385 27) u155 155),(R (R u27 Z1385 27) u155 155)⟩,⟨(R u107 Z2240 107),(R Z7140 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u45 Z627 45),Z4946,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 Z1655 128),(R (R Z6246 u16 16) u88 88),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2526 49),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3980 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u79 Z774 79) u111 111),Z5003,(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨Z1775,Z6338,Z1775,Z1775⟩,⟨(R u49 Z2579 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z179,(R Z4256 u22 22),Z179,Z179⟩,⟨Z1025,(R Z5158 u78 78),Z1025,Z1025⟩,⟨Z1955,Z6658,Z1955,Z1955⟩,⟨(R u87 Z2831 87),(R (R Z7569 u30 30) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u79 Z335 79),Z4567,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1290,(R Z5492 u22 22),Z1290,Z1290⟩,⟨(R u48 Z2067 48),Z6870,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7754 u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z489,Z4831,Z489,Z489⟩,⟨Z1497,Z5962,Z1497,Z1497⟩,⟨(R u109 Z2314 109),(R (R Z7229 u30 30) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z904 u22 22),Z5035,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1828 107),(R Z6410 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2662 124),Z7406,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4344 u22 22),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1076,(R Z5320 u22 22),Z1076,Z1076⟩,⟨Z1982,(R Z6739 u30 30),Z1982,Z1982⟩,⟨(R (R (R u56 Z2864 56) u64 64) u184 184),(R (R Z7647 u88 88) u92 92),(R (R (R u56 Z2864 56) u64 64) u184 184),(R (R (R u56 Z2864 56) u64 64) u184 184)⟩⟩,⟨⟨Z366,Z4652,Z366,Z366⟩,⟨Z1323,Z5616,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7783 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4867,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1556,(R Z6062 u92 92),Z1556,Z1556⟩,⟨(R u49 Z2491 49),(R Z7263 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4097,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,(R Z5087 u78 78),Z933,Z933⟩,⟨Z1866,(R Z6498 u30 30),Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z7439,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z262,Z4446,Z262,Z262⟩,⟨(R Z1143 u88 88),Z5380,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2018 u47 47) u167 167),(R Z6781 u88 88),(R (R Z2018 u47 47) u167 167),(R (R Z2018 u47 47) u167 167)⟩,⟨(R Z2968 u60 60),(R Z7675 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z397,Z4749,Z397,Z397⟩,⟨(R Z1359 u92 92),Z5716,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2222 43),(R Z7005 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3200 128)⟩,⟨⟨Z602,(R Z4912 u78 78),Z602,Z602⟩,⟨(R u79 Z1608 79),Z6190,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u113 Z2512 113),(R Z7302 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3557⟩⟩,⟨⟨⟨Z158,(R Z4149 u78 78),Z158,Z158⟩,⟨Z996,(R Z5125 u78 78),Z996,Z996⟩,⟨Z1885,(R Z6562 u92 92),Z1885,Z1885⟩,⟨Z2779,Z7475,Z2779,Z2779⟩⟩,⟨⟨(R Z297 u78 78),Z4530,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5457 u22 22),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2049,(R Z6824 u88 88),Z2049,Z2049⟩,⟨Z2990,Z7721,Z2990,Z2990⟩⟩,⟨⟨Z459,Z4789,Z459,Z459⟩,⟨(R u27 Z1418 27),Z5766,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2246 43),(R Z7174 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R Z4955 u22 22),(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6266 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R Z4964 u22 22),(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1731,(R Z6286 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7351 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z164,(R Z4162 u78 78),Z164,Z164⟩,⟨Z1001,(R Z5141 u78 78),Z1001,Z1001⟩,⟨Z1890,(R Z6582 u30 30),Z1890,Z1890⟩,⟨(R Z2784 u120 120),(R (R Z7503 u30 30) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z307,Z4547,Z307,Z307⟩,⟨(R u56 Z1219 56),(R Z5465 u22 22),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2055 56),(R Z6842 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7730,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z466,(R Z4802 u22 22),Z466,Z466⟩,⟨Z1427,Z5778,Z1427,Z1427⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7186 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z811 79),Z5011,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1782,(R Z6362 u92 92),Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7377 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z184,Z4292,Z184,Z184⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5171 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z1965 u46 46) u166 166),Z6690,(R (R Z1965 u46 46) u166 166),(R (R Z1965 u46 46) u166 166)⟩,⟨(R u56 Z2843 56),(R Z7599 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u79 Z344 79),Z4584,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1305,Z5599,Z1305,Z1305⟩,⟨Z2082,(R Z6892 u30 30),Z2082,Z2082⟩,⟨(R u45 Z3113 45),(R Z7763 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z505,Z4850,Z505,Z505⟩,⟨Z1513,(R Z5982 u88 88),Z1513,Z1513⟩,⟨(R u109 Z2323 109),(R Z7238 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,Z5046,Z920,Z920⟩,⟨Z1847,Z6430,Z1847,Z1847⟩,⟨Z2670,(R Z7423 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z225 65),(R Z4368 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1126,Z5342,Z1126,Z1126⟩,⟨Z1987,Z6758,Z1987,Z1987⟩,⟨(R u113 Z2924 113),(R (R Z7653 u30 30) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4692,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,⟨Z1341,Z5631,Z1341,Z1341⟩,⟨(R (R Z2178 u46 46) u170 170),(R (R Z6972 u88 88) u92 92),(R (R Z2178 u46 46) u170 170),(R (R Z2178 u46 46) u170 170)⟩,⟨(R (R (R Z3179 u46 46) u64 64) u190 190),(R Z7791 u30 30),(R (R (R Z3179 u46 46) u64 64) u190 190),(R (R (R Z3179 u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z573,Z4882,Z573,Z573⟩,⟨(R Z1569 u78 78),Z6118,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2499 49),Z7281,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z968 87),(R (R Z5094 u22 22) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1874,Z6518,Z1874,Z1874⟩,⟨Z2731,(R Z7445 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z272 u22 22),Z4513,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1185 87),Z5407,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2029,Z6788,Z2029,Z2029⟩,⟨(R u124 Z2975 124),(R Z7689 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4757 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1366 27),Z5726,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2229 107),Z7071,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R (R Z3234 u47 47) u64 64) u191 191)⟩,⟨⟨Z613,(R Z4920 u78 78),Z613,Z613⟩,⟨Z1625,Z6214,Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R Z7314 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3845,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4982,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1756,(R Z6310 u92 92),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z172,(R Z4167 u78 78),Z172,Z172⟩,⟨Z1005,(R Z5148 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z6606,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2792 56),Z7520,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z326 u15 15) u23 23),Z4554,(R (R Z326 u15 15) u23 23),(R (R Z326 u15 15) u23 23)⟩,⟨Z1254,(R Z5472 u22 22),Z1254,Z1254⟩,⟨(R u56 Z2059 56),(R Z6850 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7736 u30 30) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z473,(R Z4806 u22 22),Z473,Z473⟩,⟨Z1477,Z5816,Z1477,Z1477⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7196,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5015,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1802 43),Z6378,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),(R Z7388 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,(R Z4328 u22 22),Z188,Z188⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5182 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1972,(R Z6715 u16 16),Z1972,Z1972⟩,⟨(R u56 Z2850 56),(R Z7638 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z354,Z4600,Z354,Z354⟩,⟨Z1310,Z5606,Z1310,Z1310⟩,⟨(R (R Z2100 u112 112) u120 120),Z6906,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u45 Z3124 45),(R Z7772 u30 30),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z509,Z4857,Z509,Z509⟩,⟨Z1517,Z5998,Z1517,Z1517⟩,⟨(R u109 Z2327 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,(R Z5077 u78 78),Z924,Z924⟩,⟨Z1856,(R Z6450 u88 88),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z7429 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4430,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,Z5365,Z1130,Z1130⟩,⟨Z1991,(R (R Z6767 u16 16) u88 88),Z1991,Z1991⟩,⟨Z2942,(R (R Z7657 u30 30) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z383,(R Z4736 u22 22),Z383,Z383⟩,⟨Z1351,Z5642,Z1351,Z1351⟩,⟨Z2202,(R Z6978 u88 88),Z2202,Z2202⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190),Z7837,(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R (R Z588 u16 16) u140 140),Z4893,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨(R u27 Z1573 27),Z6138,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2505 49),Z7288,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3524⟩⟩,⟨⟨⟨Z139,(R (R Z4132 u22 22) u78 78),Z139,Z139⟩,⟨Z989,(R (R Z5101 u22 22) u78 78),Z989,Z989⟩,⟨Z1878,(R Z6538 u92 92),Z1878,Z1878⟩,⟨(R u56 Z2748 56),(R Z7450 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z283,Z4517,Z283,Z283⟩,⟨(R u87 Z1189 87),(R Z5436 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2038,Z6801,Z2038,Z2038⟩,⟨(R u124 Z2983 124),(R Z7695 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z429 u137 137),(R Z4761 u78 78),(R Z429 u137 137),(R Z429 u137 137)⟩,⟨(R u27 Z1373 27),Z5753,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u107 Z2234 107),Z7126,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z617 u92 92),Z4942,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1650 u16 16) u64 64) u160 160),(R Z6234 u16 16),(R (R (R Z1650 u16 16) u64 64) u160 160),(R (R (R Z1650 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2521 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z764 79),Z4989,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1771,Z6326,Z1771,Z1771⟩,⟨Z2574,(R (R Z7360 u16 16) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z176,(R Z4186 u78 78),Z176,Z176⟩,⟨Z1009,(R Z5155 u78 78),Z1009,Z1009⟩,⟨(R u109 Z1931 109),Z6638,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2828 87),(R Z7529 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z332 87),Z4564,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1279,(R Z5486 u22 22),Z1279,Z1279⟩,⟨(R u48 Z2064 48),Z6857,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7742 u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z478,Z4827,Z478,Z478⟩,⟨(R (R Z1491 u30 30) u157 157),Z5841,(R (R Z1491 u30 30) u157 157),(R (R Z1491 u30 30) u157 157)⟩,⟨(R u45 Z2310 45),Z7225,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5029,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z6394,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2638,Z7400,Z2638,Z2638⟩⟩,⟨⟨Z192,(R Z4332 u22 22),Z192,Z192⟩,⟨(R u87 Z1070 87),(R Z5317 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1979,Z6725,Z1979,Z1979⟩,⟨(R u56 Z2859 56),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,Z4628,Z360,Z360⟩,⟨Z1317,Z5610,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6922 u16 16) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3141 109),(R Z7778 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4861,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1550,Z6022,Z1550,Z1550⟩,⟨(R u109 Z2363 109),(R Z7255 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z930,(R Z5081 u78 78),Z930,Z930⟩,⟨(R Z1862 u164 164),(R Z6478 u88 88),(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨(R u113 Z2712 113),Z7436,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z244,Z4442,Z244,Z244⟩,⟨Z1140,Z5372,Z1140,Z1140⟩,⟨Z1995,(R Z6774 u16 16),Z1995,Z1995⟩,⟨Z2963,(R Z7668 u88 88),Z2963,Z2963⟩⟩,⟨⟨Z390,Z4743,Z390,Z390⟩,⟨(R Z1355 u92 92),Z5710,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2206,(R Z6999 u92 92),Z2206,Z2206⟩,(R u128 Z3195 128)⟩,⟨⟨Z592,(R Z4908 u78 78),Z592,Z592⟩,⟨(R u87 Z1600 87),Z6178,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2509 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3550⟩⟩,⟨⟨⟨Z150,(R Z4140 u78 78),Z150,Z150⟩,⟨Z993,(R Z5119 u78 78),Z993,Z993⟩,⟨Z1882,(R Z6550 u92 92),Z1882,Z1882⟩,⟨Z2770,(R Z7457 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z292,Z4524,Z292,Z292⟩,⟨(R u87 Z1193 87),(R Z5454 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2046 u111 111),(R Z6821 u88 88),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u124 Z2987 124),(R Z7702 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4784 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1414 27),Z5760,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7141 u30 30),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u45 Z628 45),Z4950,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 Z1661 128),(R Z6250 u16 16),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2527 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3992 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u79 Z775 79) u111 111),Z5004,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨Z1778,Z6342,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z180,Z4270,Z180,Z180⟩,⟨Z1031,(R Z5159 u78 78),Z1031,Z1031⟩,⟨Z1956,Z6662,Z1956,Z1956⟩,⟨(R u87 Z2832 87),(R Z7578 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4568,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1299,(R Z5497 u22 22),Z1299,Z1299⟩,⟨(R u56 Z2068 56),Z6871,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7755 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z495,Z4832,Z495,Z495⟩,⟨Z1498,(R Z5966 u16 16),Z1498,Z1498⟩,⟨(R u109 Z2315 109),(R Z7233 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4062 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z905 u22 22),Z5036,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1833,(R Z6414 u30 30),Z1833,Z1833⟩,⟨(R u124 Z2663 124),Z7409,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4346 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R Z5321 u22 22),Z1077,Z1077⟩,⟨Z1983,Z6740,Z1983,Z1983⟩,⟨(R (R (R u56 Z2865 56) u64 64) u184 184),(R (R Z7648 u88 88) u92 92),(R (R (R u56 Z2865 56) u64 64) u184 184),(R (R (R u56 Z2865 56) u64 64) u184 184)⟩⟩,⟨⟨Z369,Z4668,Z369,Z369⟩,⟨Z1327,Z5618,Z1327,Z1327⟩,⟨Z2155,(R Z6934 u88 88),Z2155,Z2155⟩,⟨(R u109 Z3150 109),(R Z7784 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z547 107),Z4868,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1558,(R Z6066 u30 30),Z1558,Z1558⟩,⟨(R u49 Z2492 49),Z7266,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R (R Z5089 u22 22) u78 78),Z934,Z934⟩,⟨Z1867,Z6502,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z7440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4447,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1144 u88 88),Z5381,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2020 u47 47) u167 167),Z6782,(R (R Z2020 u47 47) u167 167),(R (R Z2020 u47 47) u167 167)⟩,⟨(R Z2969 u60 60),(R Z7678 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z400 u88 88),Z4750,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1361 27),Z5718,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2223 43),Z7024,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3202⟩,⟨⟨Z604,(R Z4913 u78 78),Z604,Z604⟩,⟨(R u87 (R u79 Z1612 79) 87),(R Z6194 u92 92),(R u87 (R u79 Z1612 79) 87),(R u87 (R u79 Z1612 79) 87)⟩,⟨(R u113 Z2513 113),(R Z7305 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3559⟩⟩,⟨⟨⟨Z159,(R Z4150 u78 78),Z159,Z159⟩,⟨Z997,(R Z5126 u78 78),Z997,Z997⟩,⟨Z1886,(R Z6569 u30 30),Z1886,Z1886⟩,⟨Z2780,Z7477,Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),Z4531,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5458 u22 22),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2050,(R Z6829 u92 92),Z2050,Z2050⟩,⟨Z2991,Z7723,Z2991,Z2991⟩⟩,⟨⟨Z460,Z4793,Z460,Z460⟩,⟨(R u27 Z1419 27),Z5767,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R (R Z7176 u16 16) u88 88),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨(R u109 Z663 109),(R Z4956 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6269 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34825 ok34825)
