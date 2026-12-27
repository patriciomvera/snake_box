import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s39106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 130852622024760) (lf 57349)) (node (lf 8191075032088930599054) (lf 6346364587667236257808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35737953542169) (lf 109963377180726) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 1004407183125233724) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605869320014209030) (lf 3506487) (lf 855775192826708006) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 7527046284777389129752) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341855) (lf 950363984107126792) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 74770549178376) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723147) (lf 3178857) (lf 8707718984583891894322) (lf 5301723147)) (node (lf 846771849111306380) (lf 136347495383068) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532535098123534344) (lf 1004396185324437524) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 130307900154029) (lf 9003056020057410568204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080579607) (lf 1335324) (lf 2080579607) (lf 2080579607)) (node (lf 64324987412517) (lf 7527172394363048755240) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 1044951123167608870) (lf 1728659) (lf 1728659)) (node (lf 9372063017957968363702) (lf 6936723450620822208532) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597579) (lf 3424537) (lf 6567806592340562624548) (lf 1597579)) (node (lf 352291) (lf 7822176171160722800656) (lf 352291) (lf 352291)) (node (lf 94902964506261946789871642) (lf 109964048269376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 761941) (lf 1044951125180874820) (lf 761941) (lf 761941))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 1071950177184907306) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 10201022488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738222010417) (lf 950352989259120652) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 9002857859474782650376) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3342709) (lf 8707746011679214305340) (lf 26939175854093)) (node (lf 4228210727) (lf 92369580261406) (lf 4228210727) (lf 4228210727)) (node (lf 13758980235) (lf 122606687879206) (lf 13758980235) (lf 13758980235)) (node (lf 16040960233) (lf 6272640660667535507470) (lf 16040960233) (lf 16040960233))) (node (node (lf 31337759301641) (lf 954870333990141982) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996995733) (lf 7822230229749414133804) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 1004407181917274154) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708339416) (lf 846758097833099284) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 7010564478907416199204) (lf 10000343173)) (node (lf 125906229469349) (lf 9150503874056812068880) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575925) (lf 113263388508236) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 1099009165123027054) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3391821) (lf 9003074050948594499626) (lf 11476885643)) (node (lf 26941055131685) (lf 10603446300) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613893) (lf 950349690858405902) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 1044923083876270092) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715081) (lf 3408255) (lf 10805715081) (lf 10805715081)) (node (lf 4362477585) (lf 10603675678) (lf 4362477585) (lf 4362477585)) (node (lf 13758931085) (lf 1004393987374891044) (lf 13758931085) (lf 13758931085)) (node (lf 8121131093) (lf 6936777490517815869454) (lf 8121131093) (lf 8121131093))) (node (node (lf 720660063086346376) (lf 819754099167117364) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772796967) (lf 136350985551916) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 122608163455024) (lf 1728711) (lf 1728711)) (node (lf 14020074998952721350716) (lf 1044925284241702948) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 9003074047650059616292) (lf 11208302727)) (node (lf 1035927981128999074) (lf 6715326495137909162008) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823350956091) (lf 116009215262728) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990851) (lf 765699906710355976) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 3424599) (lf 1071960072789655600) (lf 112711552835723)) (node (lf 33538124849165) (lf 927836086473162780) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670170696942895236) (lf 950363984509779982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 9002776796880513089548) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 878301993096364056) (lf 46732801187861) (lf 46732801187861)) (node (lf 133602945179827) (lf 94569274638376) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 1071979317867429924) (lf 131405532684431) (lf 131405532684431)) (node (lf 9150688575524852891828) (lf 87970862727188) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478020865789331144716) (lf 13087801408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107989974220161190) (lf 9150503893848021368884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 1071972721737187378) (lf 8120901657) (lf 8120901657)) (node (lf 991297) (lf 1098971778305130538) (lf 991297) (lf 991297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 1044938478381236284) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 819734300642738192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953443865) (lf 116560447045686) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 1062965523153518652) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325703) (lf 3277113) (lf 7010609516003201613862) (lf 92919001325703)) (node (lf 57727112224777) (lf 6715425574329711493144) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551833759) (lf 1044957718224109576) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676901) (lf 1062924286098276360) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3342697) (lf 1044938474622779448) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 927853678659469340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 116008409301012) (lf 14564270277) (lf 14564270277)) (node (lf 130307497500845) (lf 747685508603494414) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893331) (lf 136352529055772) (lf 10268893331) (lf 10268893331)) (node (lf 64325524332597) (lf 112161460944936) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632900) (lf 1071972720931880998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131113) (lf 6936741465019331723284) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1089541) (lf 3375389) (lf 8707628904894762926116) (lf 1089541)) (node (lf 1400995) (lf 7527082309176361648144) (lf 1400995) (lf 1400995)) (node (lf 94905178115550791936065562) (lf 9150503900445091135552) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 761885) (lf 1071972722945146948) (lf 761885) (lf 761885))) (node (node (lf 1006739467) (lf 3178821) (lf 8707664936990316838954) (lf 1006739467)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 11806208975238779568176) (lf 122604942196748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 639588116658765836) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225005488064806924) (lf 3449251) (lf 8781713131959281877052) (lf 1225005488064806924)) (node (lf 7449600043) (lf 6715425577628246376478) (lf 7449600043) (lf 7449600043)) (node (lf 59928551710789) (lf 14966587440) (lf 59928551710789) (lf 59928551710789)) (node (lf 15973843176) (lf 7010510423617259749390) (lf 15973843176) (lf 15973843176))) (node (node (lf 10330573011789929414664) (lf 810740302842593320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322573461) (lf 9150404810258172526636) (lf 134702322573461) (lf 134702322573461)) (node (lf 974931) (lf 1044957720505810986) (lf 974931) (lf 974931)) (node (lf 1007675) (lf 8707709960891962720276) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 855774093315080228) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 136349106503696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 139651667968076) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 6936606350433440595976) (lf 942147) (lf 942147))) (node (node (lf 15944059559947) (lf 3440975) (lf 1062947375842476080) (lf 15944059559947)) (node (lf 33538124898341) (lf 92362869375004) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681079912863791333380) (lf 765690007548936206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016101) (lf 6272631652368769122316) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 105563719991326) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130305886822541) (lf 950357388916310052) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852433461) (lf 1071934784022183950) (lf 7852433461) (lf 7852433461))) (node (node (lf 972865490711134344) (lf 1116991674574110772) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 65425170178103) (lf 9150404814656219037748) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023647) (lf 127558314950704) (lf 2023647) (lf 2023647)) (node (lf 115457101795695841518534718) (lf 91270202916902) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 801731996492890150) (lf 11208417415)) (node (lf 1384489) (lf 9150296712871999160344) (lf 1384489) (lf 1384489)) (node (lf 4362592287) (lf 1004393985495842824) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1062937482117349384) (lf 7315726437) (lf 7315726437))) (node (node (lf 774698310208405636) (lf 3359067) (lf 1098982770468175920) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 819754091852234780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6912811079) (lf 1044951121556996110) (lf 6912811079) (lf 6912811079)) (node (lf 15906726059) (lf 1062926485121531916) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 13087473688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8929043885775664726162) (lf 9150395800859894513704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13893214353) (lf 116009617195046) (lf 13893214353) (lf 13893214353)) (node (lf 8523817079) (lf 1098966279941685268) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663780156267462668) (lf 13691543628) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 136351522422836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 116011227922488) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 107762877497392) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1071961175657136190) (lf 1335429)) (node (lf 106113677861009) (lf 9663905808) (lf 106113677861009) (lf 106113677861009)) (node (lf 94298575369917379513745432) (lf 12885426234) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1826971) (lf 1098994320172548156) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325701) (lf 3440955) (lf 8781496947082539794470) (lf 92919001325701)) (node (lf 57728185999369) (lf 9150395792063801491480) (lf 57728185999369) (lf 57728185999369)) (node (lf 139650863194270) (lf 1071979315988381704) (lf 139650863194270) (lf 139650863194270)) (node (lf 9003074085041038983332) (lf 846751500763332616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 711647915559436422) (lf 3309933) (lf 1098986069003108408) (lf 711647915559436422)) (node (lf 3288686607) (lf 1117005965339246620) (lf 3288686607) (lf 3288686607)) (node (lf 14564270217) (lf 950367283447365652) (lf 14564270217) (lf 14564270217)) (node (lf 8523735119) (lf 87970460139534) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546515) (lf 878300893987373086) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 9150512894450206359592) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 116009885630506) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121032761) (lf 81367618945044) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 846766893926055972) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 9664151568) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738222026781) (lf 9150539929242110165056) (lf 35738222026781) (lf 35738222026781)) (node (lf 1040479) (lf 1062977070374420584) (lf 1040479) (lf 1040479))) (node (node (lf 5033517067) (lf 3293509) (lf 1062942977796014122) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 116558433779736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115624304800) (lf 1004407179904008204) (lf 106115624304800) (lf 106115624304800)) (node (lf 1908841) (lf 6936642381429482881036) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992845) (lf 3375485) (lf 88520417992845) (lf 88520417992845)) (node (lf 7449600015) (lf 819741997492781086) (lf 7449600015) (lf 7449600015)) (node (lf 59928551661581) (lf 103364831207484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 6936741461720796839950) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560971784) (lf 900827139132686376) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702322458773) (lf 109962706092076) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 1071979318270083114) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 9002866873271107174420) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 7010609514903689986084) (lf 13221798021)) (node (lf 1368103) (lf 774702701744455704) (lf 1368103) (lf 1368103)) (node (lf 12886450356) (lf 136353669906516) (lf 12886450356) (lf 12886450356)) (node (lf 1990885) (lf 639585917098639368) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3375445) (lf 104457765847088) (lf 42334217707533)) (node (lf 59927477723179) (lf 927833887449874460) (lf 59927477723179) (lf 59927477723179)) (node (lf 125908377215173) (lf 116008006582286) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 8707601870102859120652) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (node (lf 63225878470707) (lf 9150503881753393463326) (lf 63225878470707) (lf 63225878470707)) (node (lf 12322920488879339946054) (lf 1004406082002976804) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 134706483601589) (lf 8707709957593427836942) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1946378251) (lf 13087719478) (lf 1946378251) (lf 1946378251)) (node (lf 93696104730989123407757334) (lf 1116991671687921716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 130856849883184) (lf 2023575) (lf 2023575)) (node (lf 140204310388927) (lf 93469226172458) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134925950983) (lf 3375413) (lf 1044926379994775590) (lf 40134925950983)) (node (lf 57727112241189) (lf 7379454317788934766616) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 116007603929096) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 747672308155727880) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891447050372) (lf 3539291) (lf 855781789896474674) (lf 918828891447050372)) (node (lf 130303739125925) (lf 12080021532) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486430125394151096454) (lf 1071972719321268238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1062926485121597452) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235077) (lf 92369915805724) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538930286643) (lf 7822239234749645635624) (lf 33538930286643) (lf 33538930286643)) (node (lf 1679505) (lf 122606687027238) (lf 1679505) (lf 1679505)) (node (lf 17114800375) (lf 738671706507608084) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524279136309) (lf 927841584031416374) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 127558314950712) (lf 1007709) (lf 1007709)) (node (lf 3318163) (lf 134151156957232) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 6936723459416915230756) (lf 1335431)) (node (lf 864779649745617040) (lf 86871082516496) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 94300641436780481642561560) (lf 13825065018) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2056395) (lf 1062972120357503038) (lf 2056395) (lf 2056395))) (node (node (lf 110512261243017) (lf 3309885) (lf 93462246850602) (lf 110512261243017)) (node (lf 128104447402121) (lf 9150404799263056248856) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356260921) (lf 87970326142988) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449927719) (lf 7231970428395444469768) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764486) (lf 3178869) (lf 8707718990081450033212) (lf 927828394321764486)) (node (lf 7449485351) (lf 17046683676) (lf 7449485351) (lf 7449485351)) (node (lf 5302231115) (lf 1071972719723921428) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 1098966279539032078) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 878307491057238046) (lf 12282159239) (lf 12282159239)) (node (lf 93091568025198314593337380) (lf 136350717116456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 122606955462698) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 801722101290909716) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 1071946878650023972) (lf 2483200005)) (node (lf 99517413531813) (lf 105562780467216) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064438813) (lf 113263120072776) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826975) (lf 1071986467847127148) (lf 1826975) (lf 1826975))) (node (node (lf 13624254603) (lf 3424585) (lf 8707709972986590625834) (lf 13624254603)) (node (lf 1053936882281627786) (lf 756691601501437980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 565315) (lf 1099000914021089292) (lf 565315) (lf 565315)) (node (lf 13282128667113555558440) (lf 801728703997820940) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805715087) (lf 3506557) (lf 10805715087) (lf 10805715087)) (node (lf 4362477613) (lf 9150404802561591132190) (lf 4362477613) (lf 4362477613)) (node (lf 12249124504285601103884) (lf 129757338665068) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846315699) (lf 846754799298150414) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 107213926907948) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098977826827436180) (lf 9371864818334892130348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827033) (lf 122607492284464) (lf 1827033) (lf 1827033)) (node (lf 958573) (lf 90170691289124) (lf 958573) (lf 958573)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 8781496945983028166692) (lf 2617368583)) (node (lf 100616656707719) (lf 864774695634042904) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 1004379691844468744) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 666607514862911496) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 855787287454646320) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 810742494416699420) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377182341) (lf 122605076414478) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835670185) (lf 765688905688498188) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46731190542357) (lf 756694357796782104) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031319406406334308386) (lf 116558836432926) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644899552838074382) (lf 1044957720103157796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 134705544077493) (lf 8781505941087655018510) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579283) (lf 918841539252813888) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322675) (lf 9371810779537410097204) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 1004407182454145074) (lf 8120901717) (lf 8120901717)) (node (lf 1148553160883421374) (lf 882798996190953514) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 801731996895559718) (lf 40134926082057)) (node (lf 31338833174537) (lf 9150341748868272947224) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216705567) (lf 122604673761288) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564517) (lf 765686706665242632) (lf 7852564517) (lf 7852564517))) (node (node (lf 43431850270727) (lf 3195235) (lf 8560136024794692288562) (lf 43431850270727)) (node (lf 103915460010125) (lf 12214255644) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 116009215361044) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 8560136003903971360780) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087250813074) (lf 10939219996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661834789) (lf 1144006672785031208) (lf 33538661834789) (lf 33538661834789)) (node (lf 696403) (lf 1004406082137194534) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 9002749779680795328532) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014166282395) (lf 16644595832) (lf 105014166282395) (lf 105014166282395)) (node (lf 31339772715033) (lf 7822284278442500816950) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007699) (lf 130856849883192) (lf 1007699) (lf 1007699)) (node (lf 3490055) (lf 1098976176351641650) (lf 3490055) (lf 3490055)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 134151156957240) (lf 90119)) (node (lf 8191210140627843104918) (lf 83572547584016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339638497305) (lf 112162400469046) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 950367286131720252) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869320014209028) (lf 3178809) (lf 1044926379994841126) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 7822194189957278826520) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691372703) (lf 1004407179635572744) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241445) (lf 846751500763267080) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794823) (lf 3211625) (lf 9002866889763781591090) (lf 43432789794823)) (node (lf 1062952877763674276) (lf 900825483422728220) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12101532535098123517960) (lf 116008409235476) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676941) (lf 720657313769357326) (lf 15906676941) (lf 15906676941))) (node (node (lf 3691192343) (lf 548892) (lf 3691192343) (lf 3691192343)) (node (lf 64324987412501) (lf 109962437656616) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1044957720237375526) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 765693303735009300) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3473689) (lf 765702100364902436) (lf 1335443)) (node (lf 417827) (lf 92368640737296) (lf 417827) (lf 417827)) (node (lf 94905178124558541550665770) (lf 9150485886046581620800) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 1044957722250641476) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454317793767399558) (lf 3506497) (lf 1098971775351783466) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 7379562404179991855128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362575929) (lf 1004396184787566604) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 8781505937789120135176) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 3252619) (lf 8781532987974186729532) (lf 26939175854089)) (node (lf 2886000655) (lf 9371702681051725103134) (lf 2886000655) (lf 2886000655)) (node (lf 15772278987) (lf 116009886548010) (lf 15772278987) (lf 15772278987)) (node (lf 1958125) (lf 747675606690611214) (lf 1958125) (lf 1958125))) (node (node (lf 31337759285257) (lf 10940039198) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460787) (lf 98967589650476) (lf 134702859460787) (lf 134702859460787)) (node (lf 974937) (lf 950367284923760682) (lf 974937) (lf 974937)) (node (lf 136905574121688) (lf 1098959680723943444) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 8707664933691781955620) (lf 11074084997)) (node (lf 99517413499013) (lf 113259361976336) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221912093) (lf 9150512914241415659596) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 5460866824533992112136) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3457357) (lf 97860293378096) (lf 13624500363)) (node (lf 33538393350187) (lf 1116979577059786780) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734412161093) (lf 1004392886386851854) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257833) (lf 1062937482385784844) (lf 15638257833) (lf 15638257833))) (node (node (lf 720655664502898824) (lf 3441023) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 26941055115281) (lf 1116979577060016158) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832738445) (lf 950352990869733412) (lf 14832738445) (lf 14832738445)) (node (lf 8121131061) (lf 8781451897892126474254) (lf 8121131061) (lf 8121131061))) (node (node (lf 7969714099905612644488) (lf 954862087988478004) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772796951) (lf 139649520484396) (lf 31339772796951) (lf 31339772796951)) (node (lf 2023635) (lf 122608297689136) (lf 2023635) (lf 2023635)) (node (lf 2089087) (lf 1062939682751217700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 765703199339659302) (lf 13355786375)) (node (lf 1035920284480454790) (lf 7600770210677578252312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592311) (lf 950349690455752712) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 87970057420808) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3473751) (lf 1098981670956531760) (lf 95117487743109)) (node (lf 59927477723173) (lf 954857684640038940) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670172895966150788) (lf 1004407180038225934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960491) (lf 76969572433932) (lf 7449960491) (lf 7449960491))) (node (node (lf 83417800140907063963435012) (lf 900827138058944536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 133602810945683) (lf 7600869298665473605672) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092016033906830) (lf 1098994318561935396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1103514964915290292) (lf 801728704534691860) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164980977407000588) (lf 1116998271643877440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1107989974220161174) (lf 113261777895476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368585) (lf 1098994319501459506) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 97867272699952) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 1062952876890751036) (lf 1106053)) (node (lf 88521357598865) (lf 79168729743376) (lf 88521357598865) (lf 88521357598865)) (node (lf 66524816023593) (lf 9150539923744552026166) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810587) (lf 1062972120223285308) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 3309881) (lf 7231970444888118886438) (lf 110512261111943)) (node (lf 31339370061833) (lf 7379508360984463310872) (lf 31339370061833) (lf 31339370061833)) (node (lf 105565935550622) (lf 1062965519663857672) (lf 105565935550622) (lf 105565935550622)) (node (lf 16443547845) (lf 1071931485487235080) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3178861) (lf 1062952873400696888) (lf 87420906365063)) (node (lf 1062952877763625100) (lf 13690830876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638012101) (lf 950362885400789012) (lf 15638012101) (lf 15638012101)) (node (lf 1067481769849749676) (lf 765699907113009166) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671562903) (lf 756694358199435294) (lf 10671562903) (lf 10671562903)) (node (lf 31339638464533) (lf 9150503887250951602216) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 1071979318001647654) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131065) (lf 7010528441314304147476) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 872488965) (lf 3391773) (lf 9002776810074652622884) (lf 872488965)) (node (lf 1466531) (lf 98965710602256) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 113262583201856) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1071979320014913604) (lf 14832804045) (lf 14832804045))) (node (node (lf 1812045835) (lf 3195205) (lf 846770192461004842) (lf 1812045835)) (node (lf 3959791659) (lf 7822338305145354944536) (lf 3959791659) (lf 3959791659)) (node (lf 106115691421857) (lf 950362884863918092) (lf 106115691421857) (lf 106115691421857)) (node (lf 16577781927) (lf 6936615359831718608908) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225005488064806920) (lf 3473785) (lf 9003074060844199149628) (lf 1225005488064806920)) (node (lf 7449436175) (lf 7822230222052832739358) (lf 7449436175) (lf 7449436175)) (node (lf 42336231399437) (lf 14161281080) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 8781397854696597929998) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988180) (lf 810740296400142376) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103915996881045) (lf 11543199788) (lf 103915996881045) (lf 103915996881045)) (node (lf 679959) (lf 1062965521945559082) (lf 679959) (lf 679959)) (node (lf 8523833403) (lf 9002857866071852417044) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 1044925280483213348) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 139647641436176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95507501207548606221221916) (lf 116562057658446) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 106994141370981130044981282) (lf 8559919828922833928200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 3457359) (lf 1071954575231434800) (lf 15944059559941)) (node (lf 24741897609229) (lf 864783491727163420) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 950352989393338382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 738667307924226060) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403094675) (lf 878288798419763216) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9371810767442782191646) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 116009483042852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 112434528969722038816768052) (lf 7010609502809062080526) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 972865490711117960) (lf 107214597996598) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 93694038668630720082395158) (lf 9371765743541136310324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826967) (lf 129756532932656) (lf 1826967) (lf 1826967)) (node (lf 140204578889967) (lf 91270202982438) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 91263223595046) (lf 13356032135)) (node (lf 26940786663461) (lf 6641584554839210524696) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523358271) (lf 950352988990685192) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 1098966279136378888) (lf 7852597349) (lf 7852597349))) (node (node (lf 918813498284261508) (lf 3391835) (lf 1099005860212703280) (lf 918813498284261508)) (node (lf 90673421238057828838834188) (lf 98959939239964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528711) (lf 1044957718626762766) (lf 4899528711) (lf 4899528711)) (node (lf 16846282987) (lf 1098955282677366796) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190675) (lf 1116999920173121560) (lf 99516071190675) (lf 99516071190675)) (node (lf 1089970077883973778) (lf 819747495050919976) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1695945) (lf 122606686961702) (lf 1695945) (lf 1695945)) (node (lf 8121147447) (lf 6272631656766815633428) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020038557708) (lf 13691805772) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35737953558581) (lf 139650057355316) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564270233) (lf 122608297689144) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 127554087092272) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1099005863165591656) (lf 1597573)) (node (lf 88521290481808) (lf 1116971880478375952) (lf 88521290481808) (lf 88521290481808)) (node (lf 94300641436780481776877608) (lf 1144019866924613690) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728715) (lf 1099000917242314812) (lf 1728715) (lf 1728715))) (node (node (lf 92919001391241) (lf 3473723) (lf 9002857875967457067046) (lf 92919001391241)) (node (lf 89464347826477860678582280) (lf 9371756720948718764056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1144019871287656606) (lf 1098994316682887176) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892455) (lf 1044909887320424456) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3342701) (lf 1062977062656868408) (lf 7600770206283894702214)) (node (lf 7449485355) (lf 14227767324) (lf 7449485355) (lf 7449485355)) (node (lf 15638012041) (lf 1044951121959649300) (lf 15638012041) (lf 15638012041)) (node (lf 17114718443) (lf 846764700405825550) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159251) (lf 819744752982736926) (lf 12282159251) (lf 12282159251)) (node (lf 64325524299813) (lf 9371873823335123632168) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 122606955397162) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643491687329514818043960) (lf 846758097833033748) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 855774093315014692) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1116971880478621712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575931) (lf 136352327729216) (lf 4362575931) (lf 4362575931)) (node (lf 778271) (lf 1071984268823871592) (lf 778271) (lf 778271))) (node (node (lf 9597722763) (lf 3342661) (lf 7010609518202224869418) (lf 9597722763)) (node (lf 129204227498123) (lf 9150539907251877609496) (lf 129204227498123) (lf 129204227498123)) (node (lf 106115624304800) (lf 1004410478438940684) (lf 106115624304800) (lf 106115624304800)) (node (lf 66527500509225) (lf 738678309214519308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 11142112670088564097038) (lf 7084369466302363254814) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 12249124504285601153092) (lf 122608164274236) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662515) (lf 7010528438015769264142) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954929301) (lf 11275624488) (lf 88520954929301) (lf 88520954929301)) (node (lf 846776247694688404) (lf 7822338316140471222316) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974871) (lf 1098994318964588586) (lf 974871) (lf 974871)) (node (lf 139654823035114) (lf 9003056024455457079316) (lf 139654823035114) (lf 139654823035114)))) (node (node (node (lf 1105927) (lf 3457321) (lf 7231970443788607258660) (lf 1105927)) (node (lf 3691323431) (lf 810731499300290584) (lf 3691323431) (lf 3691323431)) (node (lf 12886450348) (lf 139652204838996) (lf 12886450348) (lf 12886450348)) (node (lf 1876163) (lf 6936615357632695353352) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3391829) (lf 127550328602672) (lf 42334217805837)) (node (lf 59926403964941) (lf 954855485616750620) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377247941) (lf 122605076348942) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016073) (lf 747674507178983436) (lf 16712016073) (lf 16712016073))) (node (node (lf 46730922074131) (lf 13087408144) (lf 46730922074131) (lf 46730922074131)) (node (lf 63225610002451) (lf 113260301500446) (lf 63225610002451) (lf 63225610002451)) (node (lf 12322848423038629232654) (lf 1004407181514620964) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905641205973) (lf 8781496933888400261134) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959660571) (lf 105564055535674) (lf 3959660571) (lf 3959660571)) (node (lf 93696104730988573316399126) (lf 7822284277342989189172) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002143725928598) (lf 134155384815664) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1148555360443678942) (lf 801734202898137130) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 1062940778772693030) (lf 22541666230281)) (node (lf 31339370061863) (lf 7527028270378879615000) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705591) (lf 122604673695752) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693637) (lf 747672308692598792) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401540) (lf 3318163) (lf 1071954575231483954) (lf 918828891648401540)) (node (lf 103915460059277) (lf 1116991671687872540) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646665) (lf 1071979316391034894) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 1098955282677432332) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 98960543219740) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 100066832859176) (lf 31339638579237) (lf 31339638579237)) (node (lf 1646737) (lf 846767994981285926) (lf 1646737) (lf 1646737)) (node (lf 16712130791) (lf 6936714443421567451156) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399822) (lf 16643981347) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558569) (lf 12214288438) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 129756532932664) (lf 761883) (lf 761883)) (node (lf 3350935) (lf 97867272749106) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 7010510435711887654948) (lf 1597575)) (node (lf 105563922038928) (lf 9150296708473952649232) (lf 105563922038928) (lf 105563922038928)) (node (lf 34638710399019) (lf 14227767354) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056347) (lf 1071972722542493758) (lf 2056347) (lf 2056347))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 846770192460939306) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 9371765728147973521432) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356260913) (lf 122606285062156) (lf 35738356260913) (lf 35738356260913)) (node (lf 7986798631) (lf 8560136001704948105224) (lf 7986798631) (lf 7986798631))) (node (node (lf 927828394254614662) (lf 3195253) (lf 8781505966376422457404) (lf 927828394254614662)) (node (lf 4228259855) (lf 756691602709479454) (lf 4228259855) (lf 4228259855)) (node (lf 7181295691) (lf 1098994317488193556) (lf 7181295691) (lf 7181295691)) (node (lf 17114718415) (lf 738668407435853838) (lf 17114718415) (lf 17114718415))) (node (node (lf 6715326495144419672198) (lf 900827138461597726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 139649252048936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 950362886877184042) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708437736) (lf 6936777493816350752788) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 1098968476816900132) (lf 4630683653)) (node (lf 95119098552453) (lf 9150449830861283524624) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094124077) (lf 116561655005256) (lf 4094124077) (lf 4094124077)) (node (lf 843877) (lf 1071986468652433516) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 3457353) (lf 8781496949281563050026) (lf 10403045515)) (node (lf 1053936882281627786) (lf 810734797835190300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1614019) (lf 950340894765252622) (lf 1614019) (lf 1614019)) (node (lf 108807751456828358694338600) (lf 87970325921804) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 88520417976457) (lf 3539325) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288702993) (lf 9371765731446508404766) (lf 3288702993) (lf 3288702993)) (node (lf 13758980293) (lf 130856044986478) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056519836713138) (lf 855761998687109134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307817394325) (lf 11544059948) (lf 119307817394325) (lf 119307817394325)) (node (lf 1098981675319459988) (lf 113261241024556) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777863) (lf 14160429104) (lf 1777863) (lf 1777863)) (node (lf 958525) (lf 801730904363253796) (lf 958525) (lf 958525)))) (node (node (node (lf 79187223900077411688054791) (lf 3457325) (lf 9002857874867945439268) (lf 79187223900077411688054791)) (node (lf 127005875314855) (lf 954846689523630104) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 950337595827666952) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892547) (lf 666607515399782408) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136196747268) (lf 3539285) (lf 882808885621522480) (lf 81000834017453136196747268)) (node (lf 33538393350157) (lf 819749693805658140) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167502018) (lf 846754800841752590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150634525732254580904) (lf 6936741460621285212172) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46730922074117) (lf 756688304778575896) (lf 46730922074117) (lf 46730922074117)) (node (lf 92487031301390908245950482) (lf 9150539910550412492830) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040714443) (lf 1062965521542905892) (lf 16040714443) (lf 16040714443)) (node (lf 1117027414004498644) (lf 9002866869972572291086) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671579275) (lf 12885426211) (lf 10671579275) (lf 10671579275)) (node (lf 105015642742935) (lf 109963242962996) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 950367285460631602) (lf 5973385241) (lf 5973385241)) (node (lf 9408965512754617893054) (lf 1044928582776586282) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 6936777503711955402790) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 9371702677753190219800) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228309023) (lf 950362884595482632) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 6936741458422261956616) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080514063) (lf 3228003) (lf 8781496953679609561138) (lf 2080514063)) (node (lf 130304812884133) (lf 1116992771199516700) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 950349691261059092) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 8707709956493916209164) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087049461892) (lf 105564055535644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661834773) (lf 7822284270745919422504) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745107) (lf 950363986120392742) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 6272640663966070390804) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282391) (lf 17046986878) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279136297) (lf 105565330604086) (lf 66524279136297) (lf 66524279136297)) (node (lf 679963) (lf 134154579509304) (lf 679963) (lf 679963)) (node (lf 3178761) (lf 103364830920760) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 855787294031331388) (lf 155655)) (node (lf 8191210140627843104910) (lf 756683904920027152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 66524279119913) (lf 9150503894947532996662) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810643) (lf 1044951124644003900) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432583) (lf 3211577) (lf 1062940778772758566) (lf 84122371432583)) (node (lf 31338833158153) (lf 94568200896536) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200686117047) (lf 950367282642059272) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443613413) (lf 855758700152225800) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301723143) (lf 3228009) (lf 855787287454646328) (lf 5301723143)) (node (lf 1062944631225090188) (lf 12885426204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13490512009) (lf 122605479002132) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 666610813397794830) (lf 15906676909) (lf 15906676909))) (node (node (lf 3691241495) (lf 1597468) (lf 3691241495) (lf 3691241495)) (node (lf 33538930286629) (lf 9150485872852442087464) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045637) (lf 1062965521677123622) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393785) (lf 6567806583544469602324) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1597587) (lf 3490073) (lf 6936741473815424745508) (lf 1597587)) (node (lf 1351843) (lf 9150341744470226436112) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550665754) (lf 7822338327135587500096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761933) (lf 1062965523690389572) (lf 761933) (lf 761933))) (node (node (lf 7379454317793767399556) (lf 3522881) (lf 6936777505910978658346) (lf 7379454317793767399556)) (node (lf 127554691580040) (lf 105563317338136) (lf 127554691580040) (lf 127554691580040)) (node (lf 4362575921) (lf 122604942131212) (lf 4362575921) (lf 4362575921)) (node (lf 15638257831) (lf 720654015100207116) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175837705) (lf 3375481) (lf 8707908141265799938108) (lf 26939175837705)) (node (lf 7449436199) (lf 94568603549726) (lf 7449436199) (lf 7449436199)) (node (lf 8634004080183119200394) (lf 122606956314666) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958121) (lf 747675607227482126) (lf 1958121) (lf 1958121))) (node (node (lf 48932092846101) (lf 13087522846) (lf 48932092846101) (lf 48932092846101)) (node (lf 99517816152213) (lf 819749694074175532) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 1004410480452206634) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 7010609506107596963860) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 9002812838871671652388) (lf 13221568645)) (node (lf 125906229502117) (lf 9150512881256066826256) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 116561923440716) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 720652915320127496) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 846774590507466800) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 810740295393411100) (lf 26941055131661) (lf 26941055131661)) (node (lf 55530505183301) (lf 950350790370050062) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835915977) (lf 1071944681640542220) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 1144001175226892318) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906480269) (lf 1004396186398179364) (lf 15906480269) (lf 15906480269)) (node (lf 66528305913909) (lf 846754799298215950) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972865490711134356) (lf 12080930868) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 65424767508531) (lf 819754092120686644) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728663) (lf 116011630624816) (lf 1728663) (lf 1728663)) (node (lf 8523800687) (lf 1098968479770247204) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 6567806593440074252326) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 7822131139562495524888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356211743) (lf 1004392885984198664) (lf 35738356211743) (lf 35738356211743)) (node (lf 8929278100447367282850) (lf 87970057486344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 3490135) (lf 1062953972912341040) (lf 112711552868493)) (node (lf 59926403915789) (lf 11543085084) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 950367283044712462) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 846753699786522636) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 819754100241744018) (lf 7822230227550390878248) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 13893214409) (lf 950352991003951142) (lf 13893214409) (lf 13893214409)) (node (lf 1117027413064843444) (lf 87970862792724) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10478164998020038606868) (lf 13423108168) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107986125593821334) (lf 116560312827956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 116011093688376) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 10737877040) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 1071960076145508412) (lf 1138821)) (node (lf 106113677910169) (lf 864770297587531792) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023577) (lf 136351656640566) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827019) (lf 1071972722408276028) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432581) (lf 3359035) (lf 8560136018197622521894) (lf 84122371432581)) (node (lf 57728186064937) (lf 7822230218754297856024) (lf 57728186064937) (lf 57728186064937)) (node (lf 139650863194294) (lf 1062972116733624328) (lf 139650863194294) (lf 139650863194294)) (node (lf 16443547813) (lf 1098953083654111240) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 3195245) (lf 1071960072789655608) (lf 113810124972175)) (node (lf 3288686631) (lf 1117004865827602460) (lf 3288686631) (lf 3288686631)) (node (lf 13490495625) (lf 1004406080929234964) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 87970460073998) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 878294296917508126) (lf 10268893319) (lf 10268893319)) (node (lf 64325255864357) (lf 9371864816135868874792) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1098994318696153126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 8707628896098669903892) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 801730896981262372) (lf 1409359877)) (node (lf 1351717) (lf 100065222246416) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 9150512907644345892928) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832795852) (lf 1098994320709419076) (lf 14832795852) (lf 14832795852))) (node (node (lf 2885787659) (lf 3227973) (lf 855777391849963562) (lf 2885787659)) (node (lf 3959775243) (lf 112160387203096) (lf 3959775243) (lf 3959775243)) (node (lf 106115624304800) (lf 1004406080392364044) (lf 106115624304800) (lf 106115624304800)) (node (lf 15503777959) (lf 8781289767206029213708) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225005488064790536) (lf 3187075) (lf 9003083068043453907004) (lf 1225005488064790536)) (node (lf 7449600039) (lf 98966650126366) (lf 7449600039) (lf 7449600039)) (node (lf 59928551710733) (lf 14966587448) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 765690005200125966) (lf 7852679219) (lf 7852679219))) (node (node (lf 84628054252196339615170568) (lf 819747502097350696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702859460773) (lf 1116987273641410604) (lf 134702859460773) (lf 134702859460773)) (node (lf 778263) (lf 1062972119015325738) (lf 778263) (lf 778263)) (node (lf 8255332411) (lf 7231979442191768993812) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 1062939679261130788) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 711652306021744664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557138605) (lf 136353267253326) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892581) (lf 720654014831771656) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3490127) (lf 1098976173398310960) (lf 24740957921293)) (node (lf 59926403964965) (lf 900812289282998300) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 1004396184921784334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899593) (lf 6936714439023520940044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 756683904920084496) (lf 12013707411) (lf 12013707411)) (node (lf 32439284441139) (lf 109961766567966) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556295) (lf 122606552809508) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641320661) (lf 7231970431693979353102) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080612379) (lf 864791194952532022) (lf 2080612379) (lf 2080612379)) (node (lf 93696104730989123407855654) (lf 864790088797077556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023623) (lf 129757338239024) (lf 2023623) (lf 2023623)) (node (lf 140204578889919) (lf 846768000148668454) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1122313) (lf 3309875) (lf 846767993437683750) (lf 1122313)) (node (lf 31338833174565) (lf 6715371531134182948888) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956063) (lf 1004396184519131144) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258181) (lf 738665109437841416) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 1099008059235991600) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 864790088797028380) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503794375) (lf 1062965520066510862) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 846753699786588172) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 89620801110044) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089971177395601554) (lf 7084369471799921393704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1695889) (lf 950357389050527782) (lf 1695889) (lf 1695889)) (node (lf 8523800631) (lf 738671705970737172) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 13826023502) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 864791188308705334) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711884953) (lf 116011630624824) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 129753110380592) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 747687701318516772) (lf 1138823)) (node (lf 105563922088088) (lf 6198817656675055681552) (lf 105563922088088) (lf 105563922088088)) (node (lf 94300641405253634983526424) (lf 13422362682) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2056403) (lf 1004410481794383934) (lf 2056403) (lf 2056403))) (node (node (lf 110511187435657) (lf 3506491) (lf 8781505954281794551846) (lf 110511187435657)) (node (lf 92919941079177) (lf 7822239225953552613400) (lf 92919941079177) (lf 92919941079177)) (node (lf 139650796011678) (lf 1004380791624548364) (lf 139650796011678) (lf 139650796011678)) (node (lf 7449944167) (lf 1098953083654176776) (lf 7449944167) (lf 7449944167))) (node (node (lf 927820697673220230) (lf 3285391) (lf 1099005860212703288) (lf 927820697673220230)) (node (lf 4228259879) (lf 1117009263874179100) (lf 4228259879) (lf 4228259879)) (node (lf 8560262138234951729288) (lf 1062965520469164052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943823) (lf 855771899660582926) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 878301993499017246) (lf 10671546503) (lf 10671546503)) (node (lf 64325524299797) (lf 116559507521576) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 950357389318963242) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554793) (lf 855765297221992468) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1044925280483147812) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 7527136352371890192400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064504349) (lf 139650862661696) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1099005866588143720) (lf 1827023) (lf 1827023))) (node (node (lf 10403029131) (lf 3375433) (lf 7231970447087142141994) (lf 10403029131)) (node (lf 94569476931722) (lf 136349643374616) (lf 94569476931722) (lf 94569476931722)) (node (lf 12953567392) (lf 1044957718492545036) (lf 12953567392) (lf 12953567392)) (node (lf 13282196222757368004680) (lf 765699906978791436) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 88520417992841) (lf 3416479) (lf 88520417992841) (lf 88520417992841)) (node (lf 11142328850567661928462) (lf 7822239229252087496734) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12249052438445024641036) (lf 122608298491966) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846348531) (lf 8560054940210190172174) (lf 16846348531) (lf 16846348531))) (node (node (lf 84122774184073) (lf 13087604776) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098981675319574692) (lf 112161729380396) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038938879508502) (lf 1099000916034355242) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1007733) (lf 747687708834709540) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 8560136017098110894116) (lf 1006706695)) (node (lf 3691307015) (lf 819738698689249304) (lf 3691307015) (lf 3691307015)) (node (lf 12685050028) (lf 139654620758136) (lf 12685050028) (lf 12685050028)) (node (lf 1876131) (lf 7010402333927667777544) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 129749620293680) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 11274616860) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747289221) (lf 950357387439915022) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016041) (lf 6936723446222775697420) (lf 16712016041) (lf 16712016041))) (node (node (lf 46731190509587) (lf 734173610880778264) (lf 46731190509587) (lf 46731190509587)) (node (lf 63225878437907) (lf 9150512888952648220702) (lf 63225878437907) (lf 63225878437907)) (node (lf 12322920488879339945998) (lf 950367284521107492) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641205941) (lf 9002857862773317533710) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3959676955) (lf 1335354) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841255) (lf 105565196386356) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 116010422566962) (lf 1777753) (lf 1777753)) (node (lf 1148555360443547838) (lf 93469226237994) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 40133852274697) (lf 3424565) (lf 1071947978161651750) (lf 40133852274697)) (node (lf 26940786663433) (lf 7822176175558769311768) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228341791) (lf 950357387037261832) (lf 4228341791) (lf 4228341791)) (node (lf 7315693605) (lf 6936723444023752441864) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3514795) (lf 1098976173398360114) (lf 1171471)) (node (lf 130304812884139) (lf 100059450884124) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729259987013) (lf 1098994317085540366) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 7010609501709550452748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810731505810817156) (lf 100066497314844) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579221) (lf 864783491727310888) (lf 31339638579221) (lf 31339638579221)) (node (lf 113263389507728) (lf 950362886608748582) (lf 113263389507728) (lf 113263389507728)) (node (lf 16712130743) (lf 7010501419716539875348) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960982613777367054) (lf 16644333688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35737953558553) (lf 1144014369366425654) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 129757338239032) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 846774597218435122) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 8560036937906308562980) (lf 1204363)) (node (lf 303139) (lf 6641584550441164013584) (lf 303139) (lf 303139)) (node (lf 33539064487979) (lf 16643981370) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 1071979319612260414) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 855777391849898026) (lf 7379382255801213173892)) (node (lf 92919873962120) (lf 864774695634288664) (lf 92919873962120) (lf 92919873962120)) (node (lf 35738356228145) (lf 1004392886252634124) (lf 35738356228145) (lf 35738356228145)) (node (lf 6912794663) (lf 8707709954294892953608) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3277173) (lf 9002866895261339729980) (lf 1187857)) (node (lf 7449600049) (lf 7527028273677414498334) (lf 7449600049) (lf 7449600049)) (node (lf 99740291179273090748661770) (lf 122606553661476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 6936714440123032567822) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 7379508371979579588652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406036) (lf 1004406082405629994) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 7010564470111323176980) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 801730897383931940) (lf 4630814725)) (node (lf 125905692598437) (lf 109960827043856) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094124061) (lf 136352864600136) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 1099008065611399276) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3244363) (lf 8707718980185845383210) (lf 11476787339)) (node (lf 128654337392778) (lf 819741997224149020) (lf 128654337392778) (lf 128654337392778)) (node (lf 1630403) (lf 1004384090293698574) (lf 1630403) (lf 1630403)) (node (lf 13282196222757367775272) (lf 846764700271607820) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 864777994169171998) (lf 4362477609) (lf 4362477609)) (node (lf 13758980237) (lf 130856850292846) (lf 13758980237) (lf 13758980237)) (node (lf 2007157) (lf 1062927584633159694) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 13087637548) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 14965735472) (lf 2023641) (lf 2023641)) (node (lf 892989) (lf 90170691354660) (lf 892989) (lf 892989)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 8707718976887310499876) (lf 9597689991)) (node (lf 127005875298439) (lf 10200776728) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592315) (lf 1004380791356112904) (lf 4362592315) (lf 4362592315)) (node (lf 1990891) (lf 6936642379230459625480) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098436) (lf 3359063) (lf 1044938474622779440) (lf 81000834017453136398098436)) (node (lf 59927477755949) (lf 94561892663324) (lf 59927477755949) (lf 59927477755949)) (node (lf 7822338331541218279556) (lf 950362884998135822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 7010528436916257636364) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 810737553325326360) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031319405306755432466) (lf 136350046027806) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16040714383) (lf 1062972118612672548) (lf 16040714383) (lf 16040714383)) (node (lf 1117027414004498612) (lf 738678309751390228) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 86871821664394) (lf 12886237248) (lf 86871821664394) (lf 86871821664394)) (node (lf 135802505322663) (lf 7822338320538517733428) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 1044951123972915250) (lf 8120901705) (lf 8120901705)) (node (lf 1040505) (lf 1062942981286101034) (lf 1040505) (lf 1040505)))) (node (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 7010564480006927826982) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 6641602569237720039448) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341879) (lf 1004406080123928584) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 7010528434717234380808) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 3309923) (lf 9002857882564526833714) (lf 43432789811215)) (node (lf 130303739076749) (lf 116553870163996) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532535098123534404) (lf 950350790772703252) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726093) (lf 8781496932788888633356) (lf 15906726093) (lf 15906726093))) (node (node (lf 954862087250813060) (lf 116561319460892) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325524299827) (lf 105564391079976) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728707) (lf 1004407181648838694) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 6567788569145960087572) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014166282383) (lf 17047249022) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524279136281) (lf 9150449851752004452406) (lf 66524279136281) (lf 66524279136281)) (node (lf 614427) (lf 134155384815672) (lf 614427) (lf 614427)) (node (lf 3227913) (lf 104464342564920) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155659) (lf 3293453) (lf 882808891795603516) (lf 155659)) (node (lf 8191210140627843072142) (lf 810727101253779472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 66524279119897) (lf 113261912113206) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810635) (lf 1044957721713770556) (lf 1810635) (lf 1810635))) (node (node (lf 92918464454791) (lf 3227961) (lf 1098969576328593446) (lf 92918464454791)) (node (lf 57728185999397) (lf 9150359763266782461976) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200686117023) (lf 1044951121154342920) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676933) (lf 1044909887320358920) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 3309929) (lf 882808885621522488) (lf 5301854223)) (node (lf 1062952877763674252) (lf 13422362652) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 950357387842568212) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 6936642382528994508814) (lf 15906480301) (lf 15906480301))) (node (node (lf 3691175943) (lf 136350381572124) (lf 3691175943) (lf 3691175943)) (node (lf 33538930286613) (lf 7822338313941447966760) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 1062972118746890278) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 765693304271880212) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 94905178124558541550600218) (lf 112163071557696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 1062972120760156228) (lf 6241755165) (lf 6241755165))) (node (node (lf 1138699) (lf 3547567) (lf 7010564482205951082538) (lf 1138699)) (node (lf 127554691563656) (lf 9150449835259330035736) (lf 127554691563656) (lf 127554691563656)) (node (lf 4362543153) (lf 1004400582834143244) (lf 4362543153) (lf 4362543153)) (node (lf 16040911047) (lf 6124958620587021942796) (lf 16040911047) (lf 16040911047))) (node (node (lf 1224988445433233416) (lf 3424633) (lf 8781695117560772362300) (lf 1224988445433233416)) (node (lf 4228210703) (lf 9150359766565317345310) (lf 4228210703) (lf 4228210703)) (node (lf 1679437) (lf 10738196528) (lf 1679437) (lf 1679437)) (node (lf 1941737) (lf 6936723447322287325198) (lf 1941737) (lf 1941737))) (node (node (lf 10330428896601853558792) (lf 1144021518340046878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702322573477) (lf 100067101294636) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 1044951123436044330) (lf 680007) (lf 680007)) (node (lf 1040507) (lf 7231970434992514236436) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 846766893926121508) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 116557896908816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 136353133035596) (lf 4094074909) (lf 4094074909)) (node (lf 876611) (lf 630578718380752904) (lf 876611) (lf 876611))) (node (node (lf 1155085) (lf 3408207) (lf 855781789896425520) (lf 1155085)) (node (lf 59926672416811) (lf 819747494782369820) (lf 59926672416811) (lf 59926672416811)) (node (lf 55531042054213) (lf 1004393985898496014) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835915945) (lf 1098966279404814348) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 35737416572945) (lf 7600923336363444011038) (lf 35737416572945) (lf 35737416572945)) (node (lf 121509793800333) (lf 122606552743972) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852564565) (lf 855761998687174670) (lf 7852564565) (lf 7852564565))) (node (node (lf 972861642219094152) (lf 13087703092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638441930791) (lf 100067638165556) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 122608700391472) (lf 1827015) (lf 1827015)) (node (lf 8523735103) (lf 765703206855852070) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 6936741474914936373286) (lf 13355835527)) (node (lf 1035927981061849222) (lf 86871619387416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823350956087) (lf 950350789967396872) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 846764700003172360) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3539287) (lf 1071961172301299760) (lf 112711552835717)) (node (lf 59927477723149) (lf 1116987273641295900) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302198343) (lf 1004410478573158414) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 855760899175481356) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840616371454885892) (lf 10201096216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1089971177462849698) (lf 98967321215016) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1695949) (lf 1004396186532397094) (lf 1695949) (lf 1695949)) (node (lf 2023543) (lf 846764700808478740) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 13423370312) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1107989974220062870) (lf 9150539922645040398388) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 122608163455032) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 103364830920752) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1098981673909780540) (lf 1204357)) (node (lf 106113677910161) (lf 918813493921284112) (lf 106113677910161) (lf 106113677910161)) (node (lf 66524279021593) (lf 139650191573046) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056415) (lf 1071979319478042684) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454789) (lf 3391803) (lf 8707709970787567370278) (lf 92918464454789)) (node (lf 57727649128457) (lf 98966247473176) (lf 57727649128457) (lf 57727649128457)) (node (lf 1144019871287656606) (lf 1071972718918615048) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369543845) (lf 6936777487219280986120) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3244397) (lf 1098981670956531768) (lf 113810124955787)) (node (lf 4228259883) (lf 13825064988) (lf 4228259883) (lf 4228259883)) (node (lf 128106595131529) (lf 950363984912433172) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735147) (lf 801728704132038670) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282175639) (lf 810737553727979550) (lf 12282175639) (lf 12282175639)) (node (lf 64325255864341) (lf 113260972589096) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007239381) (lf 1099000915765919782) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528305946681) (lf 801722100888240148) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 90163711967268) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 9150404794865009737744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026797) (lf 116561118134336) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 1062977069569114216) (lf 778319) (lf 778319))) (node (node (lf 5033271307) (lf 3260741) (lf 1044928579018096682) (lf 5033271307)) (node (lf 7181131819) (lf 113259898847256) (lf 7181131819) (lf 7181131819)) (node (lf 12953567420) (lf 950363984375562252) (lf 12953567420) (lf 12953567420)) (node (lf 9076870068535266164902) (lf 720657313635139596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449403407) (lf 9150395795362336374814) (lf 7449403407) (lf 7449403407)) (node (lf 51132458639373) (lf 103364831109180) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 765690005736996878) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988168) (lf 878307491728326696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 134702859460757) (lf 105564659515436) (lf 134702859460757) (lf 134702859460757)) (node (lf 974919) (lf 1071972721200316458) (lf 974919) (lf 974919)) (node (lf 17114816755) (lf 8560145015501272629268) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 1098968476816965668) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 756688302966538264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105565801316524) (lf 139651802185806) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925349) (lf 6272532570977943535624) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3539279) (lf 103358120001584) (lf 42333143965709)) (node (lf 33538124898317) (lf 918826688060915740) (lf 33538124898317) (lf 33538124898317)) (node (lf 117111747322053) (lf 78070896001038) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899561) (lf 7010501415318493364236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 112160789856286) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028197556239) (lf 950362886474530852) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641320629) (lf 8560136005003482988558) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946378259) (lf 12215148598) (lf 1946378259) (lf 1946378259)) (node (lf 93696104730989123407855638) (lf 12080070708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 130856044576816) (lf 1630359) (lf 1630359)) (node (lf 140204578824383) (lf 1071947981517602854) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40133315338247) (lf 3326259) (lf 855775192826642470) (lf 40133315338247)) (node (lf 22542605918217) (lf 756688304174596120) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341815) (lf 74772361117704) (lf 4228341815) (lf 4228341815)) (node (lf 7047258149) (lf 6936714436824497684488) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401546) (lf 3490139) (lf 846774590507515954) (lf 918828891648401546)) (node (lf 95119232770189) (lf 927840484519739420) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503843527) (lf 1062972117136277518) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 1044912086343680012) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 107212987154460) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 7527091329569755938856) (lf 1482805) (lf 1482805)) (node (lf 1679561) (lf 116009617260582) (lf 1679561) (lf 1679561)) (node (lf 16712130803) (lf 6567779561946705330196) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960965571011592206) (lf 14228414548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 31339772813337) (lf 900819985864540214) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117012018828214424) (lf 127557509644344) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3293443) (lf 130852622024752) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 747687701855387684) (lf 1204359)) (node (lf 105563922088080) (lf 7084261372214724771856) (lf 105563922088080) (lf 105563922088080)) (node (lf 94300641436780481776779288) (lf 13690830906) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1728667) (lf 1044957721847988286) (lf 1728667) (lf 1728667))) (node (node (lf 110512261177481) (lf 3277117) (lf 801734195516145706) (lf 110512261177481)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 1004384090159480844) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 7010609499510527197192) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394321764490) (lf 3482023) (lf 8560145037491505184828) (lf 927828394321764490)) (node (lf 3288653839) (lf 16643981340) (lf 3288653839) (lf 3288653839)) (node (lf 1663051) (lf 1062972117538930708) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1071944681774759950) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282224791) (lf 864780749256523806) (lf 12282224791) (lf 12282224791)) (node (lf 64324987297813) (lf 9150539916047970631720) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 116009885696042) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238745) (lf 1062930883168043028) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 1062939679261065252) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 7600923328666862616592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094124085) (lf 112163608428616) (lf 4094124085) (lf 4094124085)) (node (lf 2089183) (lf 1099005867393450088) (lf 2089183) (lf 2089183))) (node (node (lf 11476770955) (lf 3408201) (lf 8560136020396645777450) (lf 11476770955)) (node (lf 128654404575394) (lf 139648178307096) (lf 128654404575394) (lf 128654404575394)) (node (lf 12953551008) (lf 1071979316256817164) (lf 12953551008) (lf 12953551008)) (node (lf 13282196222757368004648) (lf 87970325856268) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956873) (lf 3441021) (lf 9731956873) (lf 9731956873)) (node (lf 3288703017) (lf 100066161770526) (lf 3288703017) (lf 3288703017)) (node (lf 12249124504285601153036) (lf 127558315409512) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 8781415869095107444750) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929289) (lf 94568939208748) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675319574676) (lf 9150503889449974857772) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777875) (lf 116010422517808) (lf 1777875) (lf 1777875)) (node (lf 1007725) (lf 765702107344224292) (lf 1007725) (lf 1007725)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 8707709969688055742500) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 83566776254488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105565801316524) (lf 116009886015530) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925351) (lf 720657313366704136) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 134148203675696) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1116985074618007580) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840311429) (lf 116008006647822) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638012073) (lf 8781397853597086302220) (lf 15638012073) (lf 15638012073))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 29139004497941) (lf 29139004497941)) (node (lf 92484965266054652776169490) (lf 9371873817837565493278) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12322920488879339913230) (lf 1044951123033391140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641074869) (lf 8560145012202737745934) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3959644179) (lf 1597498) (lf 3959644179) (lf 3959644179)) (node (lf 105015642841239) (lf 9150449850652492824628) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 855781791305809970) (lf 5973385289) (lf 5973385289)) (node (lf 1148555359906676926) (lf 846770199171924010) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 40134926016521) (lf 3506485) (lf 1098969576328527910) (lf 40134926016521)) (node (lf 57727649128487) (lf 92369177608216) (lf 57727649128487) (lf 57727649128487)) (node (lf 8523341883) (lf 116007603994632) (lf 8523341883) (lf 8523341883)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973575) (lf 3162467) (lf 7010609522600271380530) (lf 1140973575)) (node (lf 130303739125901) (lf 954863182198259740) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 1099000914155307022) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7231970430594467725324) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 107214597963804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864371) (lf 11274764328) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 846767995786592294) (lf 1728595) (lf 1728595)) (node (lf 17114783987) (lf 8707601874500905631764) (lf 17114783987) (lf 17114783987))) (node (node (lf 86441664369572064459407374) (lf 16643981379) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524816023607) (lf 7379562420672666271798) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 130856044576824) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 1071954578587369522) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 765702099828031524) (lf 1335435)) (node (lf 319523) (lf 7527028265980833103888) (lf 319523) (lf 319523)) (node (lf 34638576115755) (lf 17046683706) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 1098982770468347966) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 1062942977795948586) (lf 7379454313395251101828)) (node (lf 127554691580068) (lf 900803493190123544) (lf 127554691580068) (lf 127554691580068)) (node (lf 4362592305) (lf 1004393985764278284) (lf 4362592305) (lf 4362592305)) (node (lf 16040927463) (lf 8781496930589865377800) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3309941) (lf 8560172059089269456956) (lf 9346855575561)) (node (lf 7449485327) (lf 7600815249972386922526) (lf 7449485327) (lf 7449485327)) (node (lf 15772262603) (lf 116009618112550) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983758) (lf 8781388847497343172622) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31337759301653) (lf 927828389891956766) (lf 31337759301653) (lf 31337759301653)) (node (lf 103915996995749) (lf 7527082324569524437036) (lf 103915996995749) (lf 103915996995749)) (node (lf 9002984002601856041108) (lf 950363986388828202) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 9002812830075578630164) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 6936777502612443775012) (lf 9463472261)) (node (lf 99517145063557) (lf 112159850332176) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738221977629) (lf 139651399532616) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 1099008066416705644) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3375437) (lf 8781505956480817807402) (lf 13624270987)) (node (lf 1417261) (lf 918821190502694940) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 122606285078542) (lf 1663171) (lf 1663171)) (node (lf 13282196222757233557544) (lf 882793497290637324) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 3288670225) (lf 954849988058759198) (lf 3288670225) (lf 3288670225)) (node (lf 15906480325) (lf 950350791846445092) (lf 15906480325) (lf 15906480325)) (node (lf 8121131123) (lf 1071934784022118414) (lf 8121131123) (lf 8121131123))) (node (node (lf 119307817394313) (lf 1116987273641484332) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638441930803) (lf 9150539918246993887276) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777815) (lf 116011093688368) (lf 1777815) (lf 1777815)) (node (lf 7852630077) (lf 846766900637040676) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 9003056033251550101540) (lf 10134560903)) (node (lf 819747502366670982) (lf 6641539518842936737816) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356244511) (lf 950340894362599432) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925315) (lf 8707529810309797806088) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3408215) (lf 1062952873400696880) (lf 95117487743115)) (node (lf 59926672416781) (lf 918828887084204060) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 1004406080526581774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 8707628891700623392780) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509573) (lf 819744752580083736) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617462112403) (lf 139648580960286) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717199) (lf 1071972720797663268) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117027414004367540) (lf 765699907515662356) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 33537050976269) (lf 12885450816) (lf 33537050976269) (lf 33537050976269)) (node (lf 855784546461073558) (lf 112162266251316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 1062965522482430002) (lf 5973286937) (lf 5973286937)) (node (lf 1040449) (lf 1071950180540858410) (lf 1040449) (lf 1040449)))) (node (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 846767993437749286) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 6715389545532692463640) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216672799) (lf 855758701561626632) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443580645) (lf 8781415865796572561416) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301739535) (lf 3342691) (lf 7231979458684443410482) (lf 5301739535)) (node (lf 130304812884109) (lf 475164) (lf 130304812884109) (lf 130304812884109)) (node (lf 12101460469257547055112) (lf 950352989795991572) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726061) (lf 9002857861673805905932) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 286748) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 9150449844055423057960) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 950367284655325222) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 747678905762365460) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014032031887) (lf 684626310076760080) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953542185) (lf 9371810780636921724982) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007643) (lf 950363987596787772) (lf 1007643) (lf 1007643)) (node (lf 3293449) (lf 127554087092280) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p39106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110486752858c52055c9259227035549e62bc815924f14a0e0e9843502ae0792940c16d004d0f860b086230e8a47da1efc3df0ba20f8293fc18f24fb179c0e2527b8af249e63a0858ca4ef18a42f08741243949d62ae8116a4e702548af5271811a021401351d98392071402091d8a4df0754935526d8f5249ae1e79269884a499e43e9265926a223a931c5790986162243dc93f10f549861a690f0a4bf139c46ec93f11ba16d292ec7770ef6199292dc34b079d49661bc8fbc914b229c4525257928a232e48b88caa4ab01d40d7525382b206aa89fc76b07e244fa928c74123f5493e1a681ca8b3b05cc2ce524d8eea1e72925c157088e0792924c5b10351491e3418248a3b318e424191d900ba081a8ecc639090648448ec81d9004d49161a583e2907f229c41f52439ff6403c1c68fbe90ff24a443f482192522082920c7730ede199291fc5b5103a24fc46e523d8c6e121c101861b0fa948ee3d887af0cc948e62bf87af0e7548de19590e0a46b15ec315859c8b3315ec2ce44cf899e1662919c8a323d207ca918c0c703cd48be2bd8598a45b05341b2522b83a610c40f2522983ca489e415881ea44b07340c091e303e1488e8a681aa814b060490140a38146002c05251ef8d9247ba910c48907c5487e3a787550cc948760ac91f78af247da90dc34d21ed486638992178e2e199290ac5ed0389484e1f783cea42318e42418197040547b62f691eca41f076c0848200a3f7176c2bc91faa41b23d4451520b8eea48262f486d30f41481e37482b8927b24fc49e41e3823e078a902c1d50f5218cc0c2834d08e210944478935106e07c2499c9351265480e319845f03aa07c2900c34d073547fe1d7845491a7234c45bc935116d47ce2f691f291ab24a446a51fd926a25028fdc58d035647e64698935103d47de2c691f591aa24a441681e4a3e708340c581c4a3e31a7c3e951ef8ee218dc36086650f621c4c3e951ed831e07128f5c57b0ea6458c33251e991ea20f2415c935105520d641a893f1139479e0c7877d07c547960e6914323c707948f0c835127e20a28efc77123bb1d5c8edc5e50f3947660ed8202846700f411951d78c56133c2cd51d58d5a1aac2e951d38efa1f528e8c66b0f121ada490c2270d5a24828e2c2292389473e02380f0a39b19d437d482591ea20928e5c8271081472634585970ec90aee11480b705e60aea8e3c5e90f39471637480b705ee0aea489c913108546ee35291baa3871e4435b51c1818218728d2c3a30f3503ce11591a481df03bc00680f2a37f17b40e351818d521bbc8c08266a37b1cdc3ce51bb80ca099a8dcc5310df546d611591b4a36f1a2c3ae4897922a225a8dac14d075245e28d9c21d0cde1e441188413108624bc44251b183fa122a8b6c22b07aa0db48b68659002a099a8d7c4b90a6213328d6c00b022122c647988b0a35712e42c384caa35308ac32b865d04ce005c1b651a783be46828d2c015003a099c32c836ca347087433c839304614686054812101a9467e027859702f5459637f8664924301ac13247f3809e45923d1c7f312411e6e3cd85bd0f4524164918904900724bc40147e38fc600228cec0650572195c133519b843e0f041ac51998de218728cbc923121d138e25d854909c5465625c86770b0e13328c9c225009a0eac12751918f1a1af2433c2bf09721c2c33b85870a4e1f942664827925a219a3fbc7f7104d463e25d84e2923b01ac2e948a9915e1fb648a891c8fcb051c3968223115222bc3f287ed10ce205c48e835b0e960ff40b2518d844a012417c8246a317019413151899006244e497886091ff097c13080150cae0af2428c7f312252136496884c8fd30894028868f04991a9e3f488508ac3192c3f988fe80cf12f403385610d4e13c28c3c19907cd46160a3835690d71fb443551838976014434784de903312ec028868f09c11fc63f8881890ab24b442a5167844609ec1e09167000a0d6a8c0c015057145fe488880791e6201a8bec80522f7248c45651798e660daa8bbc22500a21a3c12551758b0e2a0a8b9c90f108b248c42251718cea00e411b48fb8fd223ec3254ea38a6230a273fc93f106904662da88391252238208bc117002a046273ece7d1cfe3a141948e8a9cff0c4c1878ea29cfb39e473f831d1cf945be05e86e90579371e35486e50e3d22ee48b88ba9b8b371c6e285d2995f32bc65885d2a2db0db432e82bc8e6b174c30e87350cca1ec43c05145a28a08248b5c1db004d45a625083710821459e34b8256a2cb12ec2cb868b09c5298e07d8a62a2c71bb4375861ca2c317ac0e34a6381fe298a8afc5eb03911afe49a88d28d7b1afc31d86bca2bb076c062515b8c46162c0f1915991aa24a441645358a3214d2466c6370ba61f3430e47f58fea23328abc173038d45567418e75062a3a5a8a9c73906d539c67388e8104f63a1a8a8c6ef0579453e0d7914d906a24fc40e514b8efa12428a4c5ed0391251e41e88f5128d451e3bf86648397074c21a84248383072c2df81c0a28b06440ec8208a28718cc0e68bfca2830fac22d913f869a0f3a89ec5cd0b7a44ee04c8514a2730d34216839a97fb119489b4aa7954e44e45fe83ef17ad2a9e5538a9907d62a4289cc40107ea2f2289bc18503e144d63178c4c817302d405c861ca26705341b45131843a08ca897c04701d5) (ReplayFast.packedGroup 6 0x4cb600b8174a657232c41d53298a8a03b28d7d1af0a294c9e8fc81a6a64b1de41b0873a817302e407653238dbe19a435c86fb11de240a990c04101394c7e00e8174a63b19643ad531b8a06234e4698588829f064c0a751399072232489c455fa2c6157c292531983060ff40d7531789ce154a98ac6b711d2240a989c04509b94c460c081cd03dd495e92b8550a61f130c2c5853311af230c46b52d98c3e130c96c858aa61b0644013435f917a250c3e4414f86be053a985c2312613212c44d86b6a60f1cf4982c6f70f811d9627385568ebf1d94328875ea5e344c4489c91306914ba60c8814ea5c7211489848eb8fde23aa95ac77d0fa94a9634084dea49747e40d4518784b2461a912c7e31021487628c8550a3d70e9414b83e4a3671ac415351af8b9a1e828cec7570f3546163ba8266a30317a436c85150b9a1e7a8b8c7e71009456e03185d2a2af14cc2a888c5117d219e1bb8866a28b1d348f551398c5e4bc249fc5e725c524d62f692da925f188c95a492d8c664892494c62324391f961bb87e4924f0a1c8d949238c72451248dc57922b5245e3b692a4922b18a4925490d87d644e2484c39525d108ce33d823291ff08a447f48fd8452467247cc673235d23de114918091eb088c8c248f3843a45c2453c5e722ad07ce31981f286b7088c1ad435984460d621aec22306b90d5e11183568563088415844c989721322265c4b90995133625c84cc846308741184237843a08da2a9c62f0aa516362bc858c8b1315e42c441f78c6607da0f7c63303dd07d631981f48f9318c43e445598c5e15622abc62f0aad154631785508aab18bc2aa4235843a08d2117c21d045d21e6453887891cb23d447247f991ea1fe202dc8f500b520c647a88308fcf248c3f34815924620523fec9230ff9221e491888691d324bc47448f1925e246a455c92f1155204e4978812908724bc42148ef925e2432461c9171185216e48b885a901f245c4074853922e214a45ec929117923b6494892690eb24a443a48e1926a2382439c93510e5238e49f88e2911b24fc446485d927e217244dc89b121122ce44d88b28fff23cc3ff4889922a222240bc915102d192e496864a8fc724b43f1464b91ee192a475c8fd0c9523a647c864a8c0323c430048e791da1802472c8ef0c01238e474860091c323ac30045b591c616d246fc8e70b6922f647085b48ff323942da47eb91be16d228ec8bd0a39016e3fc805a80131fac00447e78fce0022981c69704af087c12b5301830a07c631981f0899f178c31584cea5ff062c1014bfd8c662ff28f8c63723e14b1e2f692c6a45b08ac9165195807646528ddc2272375462e113918aa2df08a48b75179845645e28a9c22b22a545461149150849f0894127424d844a093226dc4bb09b5138625d84e08e7715fc39d414f8b02053a124c2250491092e112824a848f08941234265844e0992133c22704cd0ad611482b484c7089c1314261844e098212fc22704bd16862bd85a08b3715ec2cd459f8af6167a292c4bf0a49137625d84dca5fb02d489744df8976137a278c4bd09e10af611482bc856f08a415b42b984520ae22b1c6350ac51f6e31b87da8fa718dc3e947d78c6e1f5a1b5c22b06d50db6115836c86d308ac1b4436584560d921b3c22b06cd44ce1159132a5f7063c8a442078c72081a100c6390401080e31c8202840b18e410247d58c6e1f523ecc6370fb148e63bb9238a5f31ec43d7871725ef47bc90f879a841318e410452f588b24b42979c4ed0ba54bc60f785fd0aa54bbe3698798a5db060c1e851f18ef647c2975c6a10db54ba61c78397208d4b9e3a691eea5cb499441b52e3838a07240b69270a41f18e490745078a0e174a970c19707c54b7e1fc818323f5465e3b887a0915b1bec8cb88aca5af18a40e9843d03c924e63a492d69183236449c48b78e7a1e6a29ac4e70a6a13fc45b88c0a5bb063c0e352db8ee21e743d0874f23dd4b6646984fc821304240858026a4f317843149278a5af18a422392b4a5ab48a40d352d382e649fa968c633030207c2967c62302b248aa923c225248d4a662ef8079229d22e649488b8a41b01e42049298907b20f490684a8a59b05441dc52cba57612a2919c33d0c5e48ca419c8a710654b2603c92998c4605640d39227245548ce0839232a3fb0fcc94c4869924621a2447d1fd111d4b1e3ba87a0a58b1eac239924ea5870cfc1298fc8a3a718e424491d2916b231445a52c182520a2c093458b8af2162a95fc0cf03cd4af603b812ca57720ac44f5233a46612a242fc91710be0cd28fbc62323ed4ae62f6879ca56f1e8435185d2a56b05848fb52b38ee21e72958c16103c94abe41c887f07a11fbe00488f30fdd4ab633e8664a55701cc0d751378c6611fc89b52a9812a0702953c63308f644da406c82b1019481e45d882291b323d446c48c5927e23120d8c229240d069e0d885a5034d4a9623e928ca5471e6491c91eea5432084450529f8af217640b087450c461632267c57b099d475e2bd91d6a53b1acc2ee80772537139c2805299867a118c25452978b7e17443ce52958ee61b043cc5293816e3b8a948c33f04a641aa929c5db24a505ae0c58639041608040e481c5021205aa738d071052239c2947c33f20dd05ae0b59270a51b094c1e8528b922e217a944c15903c916762bd859ca50f)) (q (ReplayFast.packedGroup 6 0x43241609042a1530b1c166902ca04342a484b82d9204141a6a2a830f064241a2a2ad0c7061a41f2a29d45328aa41141c78f6ea8ab0e341c58f9ea8a743d47cc839720790f862ec83e0a6c3189c06981e88be71aa49b041eb9756033451841e183c217cc0f554518fae1f643bd923aa89f121c084544d8096512e05980eaa89302dc07554478aba1ca2a22c04d0b41510e02680510b35198e32a80110cc605d43ae8598a88311240f345f79076232c41c863301fa139c45e85f70aa550fe2f081aaa86f48bca1b8598a87b489c96b543b86ce1ce439b87d4a8731d74345859aa86f013c0ba54358fba2faaa19d1d504cd48fe067812698ff18bc0c1876b0bc2139c03a940318fe48fa8ebc5e323ad50c6188831f1fbd495e23e916b8e22139c28c92570f9104260c88108832b449427d9120821304240c88207040a06548b5542fa4ba1f62043c08f010e009a9edc04927b550b60598114a85719441b354298d72226c42545cf8b7e173c28a542785b2409a902c437240950969728424832307640c88202a8470d345a15421a71a1322a0fc7dd16314ba60ec92e8a7fb11c40c293fd03aa507644091e903ed506e33792f091b34a7c0b08435069a2362a0cc6b900fa505e3ff8906a5c70d2433a92e310c5505601f80eaa82714642aa5401a7fa50049a554118c321f5aa07c18303022ca2986c195261950360ac85db039a488aa05c34d08e249a49fe54098b7a16fc91e533d8c161824243933d280f121c3ea525f8c5e497aa02c1cd25a1500e2f0807526314ff60c293fca3f705748fd5401a3d222029ffc107277f4efc0fb4fb18e923ec229cc61f098614e29fec471227d488e0c2922326014fee2c688d991b20e6a9fcc8d924014fde3a1874117c94fd63ee8c1ea7df4fbc9fb93f521360b8476c53f785820b5c16a8edaa7eb0b241658ee4a7df4fbc8188ecb059e407a9f7d3ef1d920b6c81253f385820b6416a90b8a7e30b2416690dea7df0b141618ecca7db05240cd53eb809a4fa6346824ea7cf11ec9f2c46f08fa2d129f1c18124464b429f0c04f231d0d7e273835e8d4717642f08ab08d431a8c35085d2a7bf176c2eb8aa8a7bb0d3451653db8d120bf412753d98c7218dc24a53d7830606aa9eac4c30b154f4e07d8f5aa7a31da43b58c0ea79f31443ee8c52a3f718848fd53cd927a21c246cc8d910ed15862b0884aa40310dc90053c383060d34239876d258a499c1e753c183a64ef6314843d03cd3a967528e4d024a3c32281c50317794ec61f79284a693055c9de52f99056079a97bc70d0e5146060f289b7906222520bec4071f4505e60be800f02f1140e5728baf136e2a149d88159271e46043ba920917622eac0e9843d25ae24a4416873d117220843cd86b10daa2d8403c8502a30305643118ba7175611cc21e9181125a289c1078b24a3f7060c3a491fa936f26dc54249b98ee21f5497c87d8936f2b945d789b7137205645e0927924a34f0446d49b9a71e1dd40ac89bd13762f0c24287d513722eaa4dbcae5136e05643118ba71782060c1fe9250936f2ebc572938f02b2188c4de89bb174e2f0c5d589b703a610f4592934923ed26e60e9843d0f5e47dc8f788b6936f1dc424387d90faa1c5c38987af095e060c0ac842b08aa26dc0e992d723ee20b439e88210f36494c36a93c2936f26e44db92f6a79747bc3cd53c98d4a099a97ad2f5095d4d263b8873d0f761e6c49686c10d924d229e3c00d0139078e0c081cd0bb60564311924b0b1a234446d8e7f1066078c0f7530f8bae4c3a9e2c04901d1147647d851c91fb02f447e53c387f22d829e0c83325ae2eaa8c0c18302b2188c21e81d325ae24a4416873d1042235492981a90b160fe4036807509822d848c08bb0a77f4cac2ab51fb87de47ea9dec3ef03554aae20792aaa77702dc15c53b990f620729dbd2190fa54ed625f861ca7672f0c9d8c7dd17814ebe22c84ae8d9f1b3c3cd53ad9cfe4d2a9d5c775256612143d087d50fb21d549d4c69f24754e9e3ea87d925661e843d887af274b1a7c33f8664a74711ec07d81f4a74348ec3e9539f83aa4e7623a81f2a737012412753998d0a4e5e3728664a72b1b643d0539381fa07ba9c8c48524761f529a0c1d526814e3e5de85db15094e36459884aa7171a1c26f53858fa61f543868459270a155a087c1db021e080289bc1cd226d4e260e681f091af13c42e945398b12235c29c53878f52238a9c2c8cf107e07ca9c1c4c10a9516c62d881eea70339fc0f9537f8cb21d729bec18d013d4dee05980e8a6f3483c49f5377811206348df53758e361f4a9b9c51911c54dc602584dca6df17b49b2936d8ba207129b5c68b09c14da607e81f2a6cf139c90e53658bda4d8e36a87a0a6c30194133535f812607029aec7710fa54d6e04981c8a6b316ec2e781c6a6af1b3c3325355813207029a9c68f231d4d4604c9160a69f17440e4534d831607222d8c5b10aa54d2e23881d526014d2691d84590fa94d1e030829ea68b17342b153438912080a9a0c47925a14cfe0c183ef035944e64109138a67b1744101533b8daa1e6a99cc4e701fa4ce489c524ba496163299cc8b90a0149260ae924b266d140e28185010b0e492299bc62102ba1d242c65221832e1df4910533584b61dfc35753338efa12243ed48658fde2192998c537118620ba997c05d0139) (q (ReplayFast.packedGroup 6 0x34062528e00992b18dc31c846b08d22c8a636c2bf1c4e152462c836f129a00bc117884310c2383ca1483488c070c0c18086350c72180c059811b022e01940988d21061a349262cc5491c4e040c31a863918b20c0c18086030166325408d8c6d00ca0c3463446038c6a18dc6808dc70c0633341868cc68c070c443014d019b620c446794cb38532325e289809e992b18d431c80b31b4931662a48e27192e0bdc65b8c590c6a18dc31c8dc7193e0c5c64a80bd1965325e2a48e27129a040c15f836f061602dc64b884310c234049f08c91234633cca1483171b1618d431c834901f603fc58f82990e5150a62508df8a7c302dc8a851cd8f7a361a8d1c6350c7232ca680c6350c72383c63e94a91af20c5c66f8cb380ba046a64bc231196619d47054549929a389c64b85491a0132ce10e8233045e08c48d180390cde19d4659449d9af212846b8449b893612746f3454985ee0dbc2a482bf0c6a18e418c831f239a33bc08b811d069133be67787bd19bd47368e68cdf094233628e6c6350c72045c098949f1a4136d636f91cc9a03389c6808c969b4b04bca574d538cde1a54a1482309a2f1a5435c4d018c6a18e41898319063e32e66b38ccd196b0194059811a8a93087415f8863108a08cc1178231005e00e4333866f0cf219d465982f7062636946808db50a92165c9f04cb39a2e38c264bce27129a0afc656836f192e52ca654c319063e327ca4f8c94992f325c117884310c212946544c978cf232e43378cb50cf632cc017803918b2354c64b4ca98c6a18e465454b3995a0dbc31a86390462210c43084a519530d2418f811d195152c66b3832b198d52b631b86390921389e08186350c72329471383031b261c8c6e8832b19a602cc08d8065064a35aaa55c061004d389e65282f71b9a1ef46e04ca7a9520a7a58dc6370c722c6c6538b789a2f323468b8e3f1c4e354e2cb850e9a3b12446a9494d820652b46a28c9d0c6a18e468e894d2956045c66183111a8d52ae2e585b9042204f40e44d1d8c7252ac68e494d8c72253468e54ad8206327417b8d5d05e61ef46a854a98c6a18dc51053bd9a820c5c6a34a218dde28826d4c6350c6e1bbc34f871e820708e408182ef0c722c8431a8b8f0c6e2e6c3888107196e325469ec0bd22a132a608b8c94994f11fc5b541038206329c6518d3d0c7232a41098135194a0c4464a4ca9847234f40818ca71b524ef41088307195218d42e487070e4e15d49048cb50f222e629dec6391b3136a66538d3d0c7211346ccc141042d329e69e85cb0c7216e4653844d07562dd2653c1030472329c65c87bb1959329e6568c591946172c2dc83a70762071c6548ca7192e068c20e8a6e96eb071c10a410384720bf417c810316ea37046cc8db9083a2dda6cccdcd1b820e9c3df8dd296eb2dd411c8d991b5207546d6847903e620dc41593bca94f529c3d053bda77a2b52a53c79d0d82487aa39c75728e536b631b8b9a9b5308e45bb4d99847236625c8cb911b3318e45904b918c6a03f45c74b758622040a510c6a90e3d28560918a22929b04fc10b4865959610f45ba410385f20bf469e94a7295a040c6ce8dad0b9616e4a5481c6820752b411c8243057e18d431c813b0372040c0708865295e3332432c56f013e0184301c3171acd040e09d80eb289600540538ccd013e18e410b84971a02172430185b9290e144c9048da50b3636a425c803b172203fc50a8a05129a0d24510810310c92e466cc86350f222e42432c15510c952be02e8112a95b18e4a55c13f042552a61d887bf1b69529e6c982ef194934f611c8c9b05de349469483131a7a34a4188830d197e3484a52c6a92315528e01a822ea93f18d431c949ea94318d431c830f063636c4679949f817a019408d549d89021c4470e4fb19f6237c46de82831a99526e2f687a0a9330e1c1c5905a9f633ec46e482871a8d3ec613f828d1ab10ca66e18d93065237421e6c1611f610f2e1e685b30795525e2f485ed0141525605e82b881af00dc264917d01ad524e0179130a92319d4a45948fa2e61beaa46c6950cde50a4a45c035226152268c184df008a0a9aa43c50d230518ee31d86410df552164598800a907520c7cc83912079520e1bd83791ee14f0e1f793c2a9031ea42388629039a4c0441b882b24ca24cc0f3842728ff0b4c3e0547d8ba21f4c3ea86a907b6099aa25c03f025e512aa3dc38b06ea40b2287c50f0d02011427054738bda05cc91a94730b3d14e62eb85388177052c05d8026a8f3065c241820f040d070e3b586b30f2505c62f3808d02e2070aa3bcee520620b9486f5475856e0af405b830aa3371cb48cd54738eea063ca38c79f038e488e02286810a1e137a853c2ef009203c284bc3fd244541a683483ed07de29e2834ca9107f22da2536c40507e2101c53650658452089c1159069214e419418a9096a8df004400f80e8a35b46b407553bb8dde4eeaa36c71b0ae951ae02080a0a8d3002c00b8176a8cf06e404d54658032006c92e54638d12092aa30c20d0405517e21a892ea8bb033c096545b8d1a0922864c7452191516615590b2a5f34be441b545785be42f294fc5d9125d432694f816110f3236c43c839ca0c30aac864502ba0564184163903aa8ab0aac5e754238dde0ada864c337203d42a659794231671410e5f48c1d069a3032810d0212152) (ReplayFast.packedGroup 6 0x2d144898ab9163e37046f3834915a2218c1d888871a1a2c8c3c18757083205645ca4ab98c6a18e455c4ad18b9216e45984ab99572041c5684b45876a0acc25b810305660d5424c899f144604d458f810305660ed41aa8499133e125c15f8dc118fa0d244318b57110e2d125abc35516452d166f3836f0b9216e43c1879d08320ec40d18d0c963f0d5458f8ad496631e74591cdad0fba2e6258fc355087a2dda4cfc6350c7204745c881171227337c48983b1163e32f2489ccdf0f7633da24cc2b30206031c185830122de0acc08180c706020c2c3748355076a125c15f836f0c6a18dc24c899f1646244c6d494a90e3e4ef434994a31096210c44d8861112e372433787dd0d6d244e24b8d611ba2528c090891296470afc063830b0932267c31a8711171d267e31a86370c722c8c0838b928933330ca51884b11361c9c675872319e6267c66c435589320ed41598103018e0afc1b7823906160c045988bf51946528c425889b06aa33cc66c899f0e4e33aa4cfc66f0d2a470a1aacca32946210c430849706aa225e09083488e1f015403e43559946528c4248807108e225c4208dd11b820cbc6b58b451ba202a401a821d092e18d431b863905323724653866f0d2a112c06a80fb01fe03dc9ec8b57133e0f5438787e31b720d543254ca78c72077c6948d05037205041094ca39a8e358418f8cc297eb527c05e91a305392d1639382a69677047c02a807a963f077c56a4b1b928e1f2224cc4990769152607f80fb163d0ca619083291b8e35aa24ec3c1158d126e3de8dcc89330acc25743b5856652b41da8caf0936370424c8dbc876b2df41da849d0566040c06386350c720c2c1808b3b163608542a48b310126006c0108025053a046c8b68492967734a431b8639092245bc69a831b197d1526374822b0c722c6c10a8093053a0a9c33e86a50cca0d8407982bc8927124c2a44b318e42329a249c493063a180a249c4931b8515266798e1d063637421dacb3116fa2cc424e82b30206031c31b830b06021ba41148b3b186a0ed43ee8c32876b18d46158637186a27841da921f0d8e0a7c12d86a90a92527259dcb310c722d22598c2b31946152465484678c722cec236846708c22cc259dc6370c722d145fa845f16752d1631b863908b611945a24caf856632a66808dc2994717242e594ad07c5325625184a51b792c6e31c82168a9318dc31c848e85e7379c2538dc08567172431b85cb0c72113417982b304720e7c1d58b7d295a0f8c2a48b1b08be118459145498c6a18dc2e586390b72124408b8d35042a04d40e342b38566113431b86391a3a0acc2a48d468b8f11fc2398b3c8a930c3c18e83151a8a3584a548d4085e70acc2a48cc3089a0bca2a4c44d093b08e45be8637077f1f7c5cd42f39a8e18dc31c831b1a390ace2e382b3057e040c116844d018e0c14179849d0a910bce036836f2946210441385cb0c7216e46c982f3077e2dd469445c785660dbc15f810329462104426844d0b8e325264fc4711825325631a86370c7212446e193e70c063744377871f29521a4c6908d6a8c070cc41968cd3293e35aa2e3c2b306de0afc08194a31086218422686370c720494248834908d6124c70e9151295202f46be831719c5124e18f831919c6527c6be42b3820608b422680c709261bdc2e383050c060acc05380a90c6e18e424891a322a2338c18e8cf28c07180ca568c83063a454464846038c6e18e405e8c5d09220c6c64142b38206031c11684930dee113401a836f057e528c4248807060a171c31b86390c0602f42488c950a4e14c464f831b1c2a143431c8637089a124418d8e1524460aca64fc0bd19ce488c28682b2992b18e406c811d0242085c65f460386de528c4248807006a18d431c860301b204740908217295e32fa301c36f2946210c43085310a4e180c27985130a1a388ca4691511c55180e31a86370c7215d408e8137092245441a4846b19c60c7c70e45c78206113401a836f057e528c4248807092618d42e385c90b9616e46398c950c06149c2988dc50a1a15d40a08d28856718d431b800d0566137c326871f0e51180e31c860301b1325605380a92346334a636c0c718b30aa4182494d80c21aa413144938926113431c8c731b3234a21dfc36f075e0e846de8dd31b72107c1df872d06b1180e08e82171a51124e081822d089a031c24e8549060a124c71d86370c721244a548e19062a361a249c6370c720c7424945498c6e18e417a85491b620c742488da08a9318d431b86390922371c6d083151acd1276081849d061e031c11682a9060a0c4c31a86371c3a0c346e38d7c893b1134a56449389223862179d4ad1b85040e2498ca50926040c22686350c720bcc6c994ad1b860c9c1908cd3196a35aa249c103089a124c24e86350c6e18e42488549061e0c6c18a8cb888d718dc31c846b08d211745a245498c6a18e46d08311061a338c65a8d7c893b171c2e486370b9618e42dc8ca3061e1244657449385e6124c6548cb6892718dc31c94a90922327c18a8cb08207040c2a4849306161c8c65b44938206389c2a48c590c0618d431c82f709260474091811719dd124e15f8e270a9231641b7894d005e08bc420884d10862184081860300da18d431b863918da1bbca54871f1b521a4c1508349092e32546808493077a1274690c05704ad)))) (q (q (ReplayFast.packedGroup 6 0x52626a6c2c127e1351e3518c509a8b06149d14d418bc24c62679c63719e5108e34584229a73062ca304d3780d251f269ac0b7214d34ce0cb93429a5b176c99b4233843a08ca47cc03711f134a61d893ea9a4b1dec3bb923b24321f5a2afc4e70aa102fe30e80bf0abd347628c91569a1b0eec1d987330eb534163b583fd0f253406105818b0392483c9384cf78a324c5a679c57d097a17b43b885d299df442c7768531220d33ae2ed89f099cf442c1bb912a99c7113425b4cd98ee2526a669c4bb0cc2194c2f3859b245e05cc3ae4ccd836a174a663d4531f460dcc7bc4cc38b9e457a65ec6d5054932e665b90b105b2426265bc2c1059a435265ad475060532c62f584bb097a1b5c89d4caf8c6e15f425e8c9d8efa3272656c47926d132a686d8ca79e9a0c4485a4ca583a6172a651c5e50b35327e2f6857d097a1dd464ec18f0ba532560c59214992310d40e981e4967b10fc59e4c8d832e0f9a634c48523cd2fb611c82a696af17a49ca4b3d82c2188c8f24b338bda4aca494c2d9219d108e2cb84e08843108c2ff842092274fb40a4800b02e91bae36393568b97176c49445c98d3e1bac33244e3817a1bbc15c441b82820a9a179c04b0d0e138a164c10305e62ebc20d8b570b9237046a382c905c6364c8e28dcc8b93040c1798baf08362d5c2e48d5105860b746a291c51ab9172608182f3175e106c5ab82d5058231a48e28d9c8837324464a841b167a2cca20dc3a51226040c1798baf0b92172c5f694ad07c6106c7008c8d1b41244e1d881031226326e37482b6992b040c1798baf1a5234cc64a82c305ba34948e28d3897db040c1798baf295a17242e583e30836370c5f68e009923040c1798baf1922092c024804d00862ccc64acd291a660b6c64d4c918d121a344894b7b96fe1d045bd4c8d859e32c2644c6f50cc9320e8e5835c98fb018404d4c798cae0ae2639c01101e131a67058dc105b23542632c04928c52fb616e82c317d9317605b82b497eb1a0c024824a97db38648e28da097270a745b04b918d4a09825bac72d06b92d5e5ab8ca5195a0b5464e4b5796ae351c16d8d5096af0b5c1708dc085e70bcc24b810308a52d2e33f86da968b07549684b3d8c72085c049821496631a0c5984b338b9618e42dc8b7496630a6c44cc0430495053e14c814e8c1b21243ff807a8c0700cc8d342f3992a0bca2e3c3f92819126e352826489271f843ef8c5488d7074c93b44678282071a20dc6370c72119c20d85c7193e2d2a20dc4670c6e18e45998bff08f22fb20a7c6a500c20992081c1030c6e18e40a7844d0922106c2e485cb133e18341cf83e2883718e4235841b090211dc59e441b8c6e18e45a5847518250ed6354826086ab201c44c42b384d233646618287050a33ac58f8c5c829f053c15981028653019412f414f829e040c1aa841b0652331c1398cd8865318e431a811706520ed420d8103029e0ca41aa8b570206053c1aa85c90c6e172c31c84af0f76124c1d383e50929124e6fe82731b1d106e081814f06520d546b5841b18e609e46de441b8c7218d40a78cd3022e0ed609a84b686ab09a431a863906aa334c08b918b0d4a37246de829118e604d4694435584d20d541da8ceb0d4a098c0308cd9051631721dac28d19b10d5613486350c72045c8c586a506aa04d469b828d1a590d5620d8b3119110ca60818269168a124ca568329076a126c1aa918b0d4a1aa409b8603063a5282301cc83051e385a24dc315061a368220dc28f051637c21aacd6706aa35f21dac3290926040ca4f80bd23460ed45ab4355883611ac31b8639167a12046094329a95a370c31a863709360d541948d9286ab040c1da860306aa37425abcb5704d609d46324b5798d20a046a04493829e52b42494b458206053c31c8635022e334c19e833f1471124e6698ce3168a0c5424994a9198d2d16671830f19992ae636f86fa829f053c55c8b4506360c446d04b459b860c9c6c94b31851a0a3c63c460d84d2370c6f5827305160a343068d7c95730ed455c4b238082027a55cc103133f3ec455c8b23133e36f255ccfb104d22cc46a3414f820609a40a78ab91f622c8c598cd4d04e60a2c6a08b1f18c92c8e134826b04fe0a046b88b1f18f12ae60a78dbd1a8e040c4cfc26d050a09a47d88d6b163e31ca308c06104c51836130825f0d4a0184644449980c2097a0a7c103029e0ace6f38dc1164609cc6bc414f876a0acc4cf82fd029e364c1958dd0829f053c18f8df8829f0ed430880f50c1a0314121810304d209cc145828d0932053ca588d8a829f01840a74499863e32420a7c2250c22097c131865b0d4a009c24c83b1029d267e08185c90b96244c1d393d9133e0f921dac10305e22ae41da8b23133f126c4cf826905160a34598806104c61a943de8e3096631ef46464b2384d237046f3828b051a31f47038b1f80c22b4635282629227244c70987b91c152ae655c8dc104e6379a55cc49b04e6267e3de8df492271ef43dd8e3e8933381c3dd8e36876b47346bc4355876a0c0c6d494a906a90ed631a86370e42371c1aac355076a35041418d82876b09dc1358d5886ab351c6e482711ad50ace08182b30f7a1c8c1348dcd1bea0a2c1468273191a38c46c380610d3e098a159c2691b82379c139828b1af2253463e4103857e0dbc08182b3076a125c1aa8499133e) (ReplayFast.packedGroup 6 0x3742aa1c03303be0352aa0c5312a7f02a406c553d80c20a54050553ba05e412c13b90169f833ee47de828d1f813dc67b88383209d51dea9d947705aa0b5c77d5477aa763ba41709476aa770b8c17282d91dc95426a9d95091d960b9ca3b550985ba5422a9dd0371da20b6c82b5539aa720a0c13f8ffeaa733fac1438fe4aa6f475446b55358de20adaa99c157125916c64628e7f0b614a362bd857f0ec51f6e3b583fb251915362d3854d11c117fe3be87da8bf31df415e86f10fa504662ff85f9023207daa98c00f001a0bb415c865d06d554be01586690a6254b627d84c8aa573e847d183931ee1517e0e9945e82d705ac0ec8d00aa531dc49b2552784223682a92c67f0b91548e8a987d4aa4306641f1551f82b224b2a8ec9cd2a37063c3ba8dc2aa33143c2a5551787d612a2366c6d3258d1b1636686c52475483e00a82bc838717740e14d938bae364a6d6c12f1b5946a6379920e81e70f5407991a90579219e01b88668cc7008c33154818892520292bc76d24ad4ec60c193b0a637175c98d53918efa4e42925c5db24954d169a287d8aa2b1d9c3e455138a7e1ca2a88c51f0de9543e1d3950d8e661d8aa85c6c90f3d542616f8ecca95b4fa4a56824eaa0f12fc25d854aaa0b1b5415355038b0215fc1b455018d82199248bc3f9122d53fe37582a6977301cc5dc54fd8bca48d25dcc3f9035d173e04c85eb0b9e071a5c6cbb904722e32a3ec239013251f29dac57d276953eea058308a9f306e415254b1831e52c2700c22b1c0153de40b88aea9eb01b40e344d589aa166aa79c8ab12054e760ea939ca9e3091418554ef8efa12143ec45b181fa16c29cec0fb273953b691c9218a69f16f49a754eb82b21632a74c011004605d2a73c439296553962cc85a10bc6460aa71cd250fa953860a881aca9bf00bc33a8234a9bb01340bd54db81be050a211c04f084553661728feca9af1a3c27054d582a237121f4c22b044e0fa2a69c14301ea154aa68c2d51aa5480e73f9202a99f110ca5954cd82a24b5a27fc4e709fd4a360c2847b2519532e3438685245d4abe0c2847b254e094c9575207835a481c94d54c9808e05daa63c48b0fa953160c281f6a98705449af54c1890a12d2a5fc181229e07baa5ed2e5084d52ee02e8026a9734aec0f354b781260724a5ac2a7053a06349e453718a824dc248cc64b123152ce31380d303cd45fe06c917f0df552c624883e2a95f15b458754ad89a6168239dc7510e75528647288948c7f0d7431f8236995b07546564a4f94a208e4527549f819a079aa4ec06502212a6e3108a9aa4ff054493f5499a8022be29c0d381113946de2cd91b70b31524606793311b0d520e26185d90c3e1622a3ec6d7054d4bce3bf92f2a8db0bbc0765467820e4e126b5c4e71ad5518e37985249be303f428c86250c66075422f87a903e637c441b85ab11c151862e187d29be318cc6f854578efa1f4a6f8c51901fa37c40f785a711c220da469c51911a511b62368465181d50a61a38b9aa8170eec3428d0ca7e336fc30e53ed85520c0290ec519118a238c2d3921ca7d74fac608846d183d4fae22f847918694f9e382868d06094f860248e26a6ff19349bf53d5a21e0e4482753bda906411c877837f1f414e8e32986610eb913be13384ef0d52158a3c0c65b0cc21e046e65387853a46ec153536d87f62f1a9b4c0b32691384e2728e12a6af5004604534980ba04429a3c3e707be1de41b55343822e3c3299bc50d0a160a9c98cc05126a54c5e37482bca5b3137426d9183008a1a0415352bf8e461f4a728c33f1ca1239e45e88e6a557013412652a590f60f4293dc0b3022149c632786510f6505360a6836a8117385c04582a6a493097c130806923a9483e06182bca39b08941148300a397472c23c8471181d472e60f847f17e5470e867837b2185469e11c830a9797142c9524a9b8bb249ea549ca9b15260ff45e54a9b880e0fc454d51a38d1209328cdc5bd0b7e0f8a8b6c7310f65455e327865d0eb944ee02e809aa257121495a50ed8c9e19743ad4b798f521e9c5bc50c187aa0db2858c3df07ce064c1b550a78d16012c8c743d983024e4a1ebc3d907ae174a815c77d0fb116e62dc861c9f631ccc7034e3f951e10dc5504da58c66369271dc5d90bba30ea71bd40116ed38c6344824e81db02dc0764e2b8c9a0932713c68d0499388e2408475183d096612c80269c2f385c1534e1d88ea2d1270cc485095d385e9a3809c9c2b51b439445378df2034429b4e1381ea158a707c061013d381e346875c9c0308941d94dfd81f607ca6fcc2ab084d37d6005800d022137c628c80fd03de4cac2a94deb8d861b2c91d4dd3a06e353484f4bd38e861d045e94dd18572193c1274dcd897a15f42e940df81be038c0134dc9a056372416c82c12181372687682cd2145371e32786570db537162de936c9b8708ac11383e49b7b170c2bf836b07c936e616294569b63436c87185871f2536b602e803f013d36a6932842491a715e430f88e089fb234c27e408382e64d7a040c0810002020a6d2c1d5270d36860c7935a9b330eec1d9873306d9364e30f93d49aa70a0c6a94d8f85ca52420e1c3fb0385362e0ea940a9b0f189c95f4d838bb649226bec183269135c62f092aa9ad7175c96c4d058bc234126b3c04128cd358622684ae9abb0ddc8cd4d59871e)) (q (ReplayFast.packedGroup 6 0x3fc432b8fe90b0e58cc52380cd01a2465445788172c6a2f741c78fe4ac6b0dbc1cf8167028e3f8ab19cff11fd219dc1658fb9059e3f9c15f868923263d842c380330b3e178c2f296331c620e7c7f18fe50fca465406880d30f16284ab19c6770d12464c7b085870086398c22a839f047e3f8c7f286db0fca3fac27d91aaac6319741d6945b2c52455c3b1826900a2010c3c186d50b063fa47318feb2c5f19b427d84cb29e753cc35e562d857e03bab15c2bf1fda03bcb125629875a4fa2b13d3531fb13fb67f682df05a63f427f6cfdd058a3fb2b12ceb71d860b1c75a514981264522b11d1770b3d37e695084a8885f10bc6fc55f988be0754afc51af8bd246ba9cac5e90eea4e529c6c67b09964e3411956219f923ee41378e62ac3f45ac5ef544580a25112b0ecd330c36474aa06c46507ea5032b0dc62302b2117c218892c824f01d409356198c2a4d7229bc5190a6d4a8e3b892a29ad336ec6db83c11ad157f619d95fc8b1705642c5561788ee5712b0ac4e70fd5584e0a8960eac23188ca7554118eae16629a2d4112689583e3ab94fc895b1134256560d802a03aab05c7110f91582673f9388ac0f17b40b552bd86864af2b02c091038d120607d848103e5580e19e84a8ac034e748f093c0a8830334a2055ff85be3a72afec0cd025957ee04981c69bfb11a46fe4835895220d405255f9880205749f1552b83021024a9555f7a5ca570aafac4770e221eac3e452f5839a4bd2824d049210209ac868544d8a825132955c68d255554b6115822707bd3cd6336952c9e43001c00183c106b6190c12b4e4f84d209b414382851e423cd458f8e4e89b30e8c1cf83a10b42134434084d91c2d54363ba85ed258e1e7433f950ca2bf02648af4335867e0cd2af9d3ef06022ebaaf8c77523b542b67a390ad06464202af7c0b501d557b600c801f022944462619110abd71dac0c284710bba03f40ea85f703ed2d6e3a1874916b557a675b811f1cc5327631b8c9ca2b706348ad40d78a62035a618cc311f71579e169901e98633f441658eb697a72f4c618874917ad1416282806309e157960c7818b0915578e38d935cabc31dd49b255df8eea477282bc83311bd4096a9a94230fa5353681293f31a9a426a812d03120ae0b1c8125479821a51e2a95c0730bb6453c5a253d581463992484d52b12124f52aeec3932079548e1be954aa07f548c1bb838d207d548e823838121dd4c6e242877d2a46479a368c4c326350a8e368824105454efe27380fd277d576ea4d867f166521e6220840102ba21e469655d9887e073449c92b1240716949018828a563188c95855d78e4a56e2aeac02d0cd613ec2c384cb29e61aeaae9c77507c557460c783e2ab9f1124a5953ed83a610f49e08427018e4fb2ae6c307260e0edaae5d3c1084e031c1548306ab930c341e853ff89ce4ffaae3c4751c3a4b94ae2556d890e08340c58d392ada081aab7d56f040d57160e984391bf1570e3d4843b1bf157063d4843d03a6109248cc9190e9556fe39e83b8ab7b0c1c1d58304ab7701ac13141f588c612a441a81f4ab7347bc3d7935c8357060c1fe81aaab6f0fac41e9300ab6b17142db81c6ab671c0c33255b18cfa1e6aad7c7710fb1320e31e8645190608da7b4c6a5231532262be857f0c2618546444395872a3d9c807838f1ff50e561ca8f6507123da21cac387072a400aad6c68109c156ae28584da9153161c8d588a90e9518fe42b884510d218faad4c18f0bd64bcaad3c6e105612486490826500d2174a82dc9e10fc227e2822c1cd255d3dbe07480b504010e5e00a800d013d0de67b783972b4e0e4c1bc8f9e9edf3dbc822905b070640fa822c37b072a41127b7cf6f1ee60df47bc55a7872e3e6c1c08faa872f0e5c1c8837f21f956965ae87dd16bd568e55b87dd156956863ee8a4aab3f0054006809aab3b00eca7b559b828e0592accc72d06b5565e33c8397007208d2acac01504c5564e3378234aaeb0f04aba559184da08d22ffc1970bfe563e30d8208a7af0fd49eb41f5820e06140fa558d8e3649749d0558b8d021b6a92ac5df24a9562618c83caab0f0174a164d0183160724680813703b30764100532782ba4c9c696537d838a4df40e0558585f22fd2a7bc16529ee13320b1c14702c54f7651893dd1455560e1d49132ab0319fc3ca875c8a47148c2b1557f802e007408a557d842212d2abdc225044e0a72abcc9d713a227e44e39401134955de05e82bca55308449545539854e0a7c03082669f8354e47e05575909a209c690864306b5521633684fb010252142645573a3460c1c12355718bb22f9291ec20d03161dc491e556da47a16f4ab6556f8bda55b60e481c500ba010405d556b808655a6341824caacf083425a556584a62d9aab1c0bd056955861fd955f84a60cdc835555d8b0215ec0bd555b9bde1e2c71a5559841a5552aabc73306cd555624184b4aaa707540c2847103ed4aae1d892aaaaa30154015811f00f9553e0928e66aa9b236c41981e0aa13017404e800d022951dea3b95088b3b179c2ce554baa96411487e838521e9552eaa5905b06e6443aaa5c37106f2413aaa4c34d07da41e2aa3c3ed04a60d3483c55458c421114a8f44b1890612c2a1cc5e70c5650e491a53a7890a1df42f293a6866b094c19a55318ec6328c3ae4dd1873e0bb4a98836b003a) (q (ReplayFast.packedGroup 6 0x3f947b08ff11fc6068c2c381470df253da35dc6b50a8e0b1c35d8e63057e2cc47f546bbac62151c1638fb88d6b2004260854705a60b1cb1882bf0d6a13cc27d86bb1f72013469483ab1d6e398c09e80ef01d2150c00a801d013a05ec0de922e8d77151c1638f610a8e0b1cb188fb90d6a13ec40086730a8e0b4c16386f70d763ad47f88eb71cc63f948c6813d0f1a09a414a962b1f92149c34b91951162241c35b46bb9002151c16383ad1fe2151c1638fe510020e7c35d470f8fca404c26646bb8b0e00ec35a84fb0ce6151c16982c70dee3adc73196331fc51ad6400854705a60b1cb1882bf0d763ee475b8049231a58a41b783ab1fe23d847f2878d0d691aee2a396310d7600c416982c71f72398c14a88b306463f2235dc8010a8e0b4c1639631057e1aec34b8fb91d6e3f2402482952c523f9473187a31fe11aee13488010ce6151c16982c72c620afc3878fb91d6e22cc0248e632c523f947f8878d2baa1aec7b089030756206a387c6730a8e0c8c4548903120e22ac3ff84c90a4e09a42a382c72c623ee47e488af052a04743878e62915309a445448b3857e3ee475b8f0d008658da454c6730d7120062a382c705a23f9a35ac03b0ce63afc45488b10c86241c35a47a38f1a19cc018829129e61be426445479faa29c47ec86730a8e13ccb188fb70dee0afc3d18a291fc222cc40082470492013402186831ebe39846618fdb071e0a440d18a6a94530afc75a868d1002092c0248a288f4722ccb188fb714e23f64339854709e6200413486f7057e3fb4b1280492c523f849cd86831fb61e3435e890311563afc7af87a31cc2025c04c962b099e05e275fc03b2355200640083ab00763d7a538c54709e658c47db82bf0d1e01448bb824f04d20dbc7ea8a711cc22cc414a8fdb1fa23f1c334869705ba1ae47eb89012c520e7c42688271fc23f4c396916694e33f54b188fb700a20afc5388fe12c5222ca538d6311f6e014415f868f22ee09a42a384f30dee29c47e382971fda3f447ed962505ba1e347eb86bd2326241c7af87ff005a068c7ef4a71ac623edc02882bf0d1e093c1b7917704d2151c279805714e23d7c01681a300fe1fec5ee8fd3073e22ca5eec1472ae929c6b188fb7057e1a3c8c988b39fae0b747e8481b91561e8a400c3ab075a3d7c7f091ab075a3f842c3839f1fa61f947ea4547ac6a3984b188fb70dee0afc7f68fd12c4a0b740248fd70a8e56148bb82471fb63f641d584fb051e3d7c7ea81c1034629c22a3c2bf2c623edc37b8fed2c4a01247e882dd1fae58a47f086712c6a3984134854723260eac341868f1fb63f6427d87a31162241c5ee86bc8f4700c427d84cb1e6a160c293817b003a473a2a3c269057e58c47db86f71fda58940248fd105ba3f5cb148fe10ce258d47308f5f005a20047ec918329ae151c2c194ad06de0e7c7e98fd5028e1cb40d181651022206caba87a31f8e1d2c14b8ebe900300b413482bf2c623edc37b8fed2c4a01247e882dd1fae58a47f086710b0e58e445988011faa068c3f28fdf1fa613ec1cf8fdb0d064e6ab1cc2bf2c623edc37b8fed2c4a01247e882dd1fae58a47f086f9232958d6b188fb70dee0afc0218b311fb619a47f68fd12c4a0b747eb9635052a3f1c18b8f0b2c6f04bc9bd5635857e010cb148fe11fda58948bb82471fb20e7c1d58fd31ebe3f5401d85872c671f948ca8527027a58aab18c2d9059a3f42b17c09d2c5b00540745627877a0db2809c52701dd2dd60a38b749fbf01fc0408055023a4dec7854eb5857e1a349cd8fed2c4928a65148ebd1d6a0b447614ec58b0e00dc3f288f89d7301149c54aab8a62161c5554eaf9d7203340688b0c97bb1e347ea4a2994523f74167900a94530b9c1698fd6923324648018791202524663c587891ffd23c615f962b2c5a22bc5ee8e310d1223c48c9802900a2010c48c82c51ebe3f6473081251d5e3f842c38a470b3e178c2f2870b0cae3ae4514823f0db63f5475fc78d1fb528a675f80d30e8628a275fc743140d3ae652080d314253abe34483ad28b61c2c134865d22ae1d8c3c186d50b0658bc7ed4919ac5a22bc7188bdd11e2010c02880292c561a2415f8ebf1c8a246476383ad28b61c2c134865d22ae1d8c3c186d50b0658bc7604919ac5a22bc7188bdd11e2014415f962b0e7a246422a4e319c623ad41608eb29c630b5c1628fb697bb2f7416d82c51fad2f7675e82c31d6923c615f962b0d12092c1348e3106de58b4b14839f17ba3aec7638eb90e5a24648c1935309e6160c36b8ec10cd61e3447886bc92333b1c1cf8eb90e5a088c34482bf23263aec3858ec71d7e19dc757858709721b9476286dd06de1c9c760878b0d2a24625eed62b057e38c434491932c52092c45782c51fc23d7cb1886e51fbe2f742c185872c4d58c615f86890e152f7645782c51faa0e7c7e9962b0d120afc8c98f5f1fc20dbc0a3872d044600cc34482bf0e161b745ee91831fb212e433b87e5232a034c0b388110e4e192c34a8fda97bb09a427986d71fb619ac34a878d11e21ae2457d62d2c560afc7e88eb7059e0b2c7f38fb90d12464c7b080330e161b947f796311fe222bc8c1917700a24d4c27986d704d238c42c18feb06de0e7c33586951fc63f9435c872d0f1a23c648188f10e9522be15f82cf1fce0b2c7dc868923263d84019870b2c62) (ReplayFast.packedGroup 6 0xfe4239926b06962d841fc81831722094c48b8e7311022cc441294e10771494639e8ae50c520a8c54293b329ae1d5c9c78bbd29d6056492854d795ca18a41518bc3150a2e8c223815729ae2c9449684791755535e5d182a311522ebc5938455295b120c257514190f645029d4c881104a350292ccff324b23fea9c0c6590efe4d6e1b583e2a59f083c25a52a588f254ca46cc211096d1d163a283f111b145ce8b982329fd3125c25a957d0a053cd628184b49a4b0fbc7f94d0587ea060c538d2cf244e494a48fc1f9119922ce0188f3489b308449ad444f8e261bd21e7c093042d0a8e5d5844f1782247c54289bd13760f3c59288b3175e121c25784b50a06083c26c8ba707fa060c3b58ae5144e10ac22a846f21a20cfc5388b61103e21f49d494031a820f446928bb100da09441514a7188de074c3d483fd03061dac41592651b0e4b5c5da815123ae2ec403a8d41103a109c18692a489b31df48e981972056136430d938107cd0f3e22788b3175e247c54289bb137a3fa40c08bab0f5211d40ea81f7106e20e4415926511da208443f83cf090a1df470c9391096a1f5421585030c1210941a583e30b7e11543ac8ae5299a16621e7cbab08ea2a140c081ed17822e9c538876b07fa1f6c5d183d1079e2d84128834b295a3504a1f806d02a20a941db86b10e7a3412a56c1d508ea10ac213830d21a24fe62558fe4a7231214815871727214ea624384af280e1f6422a87af1bd61c5c90c82412a7113663be91d3032e0f8c81584550c121ebc26c9218a7035294104533f8b361d5c0ba529b803600940cd8dcc97771d240ae8d2d07de4fe2362c48507cd113e227879b137a26ecaeb444f923e2a143b8844f144e1b14039807516c22d5c5d846c58d8a1c342278a27123e2a144de89bb0ee2482438b871b0e262ec490f8bbb0bbe2e8c27380ff0aae231c46486bf117234b494d8bbd0d6241162f287a08d8b113c513891f150a26f44dd95af26ba1b145d885df00ea4e049d4923b17461d4c5de815d1a5a236c3fb933f174e12142449045175d4e0648f8a85089e289cad78771175626ec4de935d0d8a2ec422c873d0d821e842dd85e5177a4e041a08433295a2c942448ba703060fd46fccdf924a952b624b845903da54ac245933516c14e065de8a85175e121c59281e315c91b163b885e90d8a1e82227c44f0cae1934360871710f31ca42b8870a889f26f44dd93a910f2113c5d78bab174611549c05417a1060a0c8355381895e38642438ba7240a2c92227cb61123e2a145d18403092e0cf4220844f219d21e648f8a85137a26ec9c08baf0daa465c2f28bbd10f20a9c03693a91746100499353a98eaa1d3c91d921926b921e639e89bd137608b4346887924762e8c9ae8713243d4e063b8891f092e1b543d085e50a0612d425b84852a720eb49f4800b011e099c15253558bae163248fc91f0ee24ae4a4d867f0bda26f44dd86372a5224d4934920923de2d845d1928d0e361ccc5d59353174e063c1f28c9d00d654da9a9c3bd04a60fb41a6907d20f13d5e19e906a923f2eac9a989bb137a22cc5d7956d164a3fa45e08475123e4d545d3818f0efa0f9c81587d50d521c6c91d81171e8e1e443c58f570cfe3d6a9aac91f137626f44598baf2ada2c940ea87a908ea4d4c5138fe91782554c41b883915ca20ac932887f278210f43ed80cf084e2d845da8567022e3cec7a3830d024a1e447948e5505323d5a48fc9bb137a22cc5d7956d164a11d49a98a271fd22f042428ba727fa554c5d188371056499448f84ab15ca4b5c9e0843d2b820544067834b176a0ecc2b381171e8a3ce43c881251e9e2cc4729491f91662ebc4dd89bd2ada2c945e08fe92aa620e443f87db16c220dc415876b030a4d4c5138ae52c024b5c0678151176a4d542b38bb1123e2eea9a9c9bb137a22cc5d7956d164a3fa45e082112afa12145d38bab27fa554c5d1883710721afc43f87db16c24d7c041815115362ef2942c211298149be3b895af27521f52934c7712b72526a8fcc47b1fe146ae836914f9e720c8c84d4535898614d283ec637076a58649244fe184a63f82822cba317562c94afc8bbc9743453c9a047a397421e8c56c501383062ee27f8c629088e54ca7f6d26907953fae13083b50d561f627f4c0fb020e289c2b68bba9fc7081c10285d10c36501a7f0c46f20f93f7e448887f07953f6e3b590449fb319fc3ad86590db53f4e21e892c9f93187c3684fc780e64b525d0c15717413ede9c084a89ebf47e40d64eb583aa52fa730c20f1a65330e311951e974305645d04bcb869a49ba5d6c1cd03024a12593cbc3150a2e9c57293c317552b8e0a8920094e329c45d48bad240a2c9a538cba7164a50045d54a29839a4f8a48fc5dd0bed22ce3f08bc0915f168c93548a98fbe2f0a40dc75310031d3490c47a382ba055c57146bb80aa13ec03e94170d79151e1bb959880a358c42a382c700a23ee235ac541179519c63c886bc80a31ad42a382c71fd220042a382d3058e0afc34780512326093cb14839f1d6e3f947f88f611fc619c43968051057e1a3c127836f22ee09a42a08bcb23064d4ca4388af1fd613cc2c18e63023a1e343a581a301021ffc48f46b58a8e0b1cb188fb90d6a151c1638feb0d7620042a382d3058e1bdcb1282bf0d06464c018867300924e6cb14836f073e))))) (q (q (q (ReplayFast.packedGroup 6 0x278410880130cbe198401280210cb6194c00d84b71be226d499f836d13a209944dd844d057226f412595bf075e32544d2811b020e0aac19b8f1b1c9e3cbaadfc9ed014a2784108865b1be24cfc012866106da274400d8265137612dc22689bd0cbe008415c89b5166627f41558711066e1c7c85049bb936a004c32989c7049a26ea99fc5ed0eea47b4a708d29249937c62f693650ba213626d2c629130932fe0ea81d312dd22fe3b894c6814b4cfc4d280a5092e27b425d857d097a25a42f68cbf0a321f7c4fe8771193a27442198df10c4a254c2b989e7298e182429989f1194626140a891e48a6718942bc84c30bae369445f88d10a661ee42c44cbf997e27aa78ac1512b7d32fe99f89a5130a10c4052896903aa117c24b89ed0042006c2b882170226254c07e81f31e2a32fc73f8c9f113a27442479529136a0fcc1a384a8a67f02944b48dcd0fbe27f264cc11d0c5e149c28c86271b0e033c07588291932238a8a4c20b229137360c58cf2814b029431c933f02fe060c4c2843103a627443ba8dcd13e2172c39e87df13fa474c244861b205608241f3933b29494cfe4c2933f0cc227b4052819d092e004c012843113e21f7c2f289fd1dce0db44e896330eae05d422889c702ae58d61a68f9aac67179431487a903a618bc25d922f0b3e1824315815126ba27ac96b870d243a20a299fc9850862074c2e58a710e7a10243cd86d5136902964d289ed014a20ec465883703aa1ea4b1a89eb267e58cc4f8533f833a12ec00980250bca18ac99f922eac6f0d0425456358c5e146431288e10b4e041c2a95633ac3626126e6c5e50eea3732b18c5e51dcd58ae3ab94d6a34f11348d354d78bce535a87ac34d21e9331ea298cc706ea0dfc827556b853655aab12c763252d586606681e92bf320a444695c2abe3083caaa4ee78eea18e40cb8dcc925f175c3a4892e8c1f185430785d29dbb3b7416b82cb21393b7677382c11db957563749494ab071d0451355758872527aaa4c45d183d54de22682b2a88701e496a50eba1d631525d6c5e1080e2eb2875c7e11869417ea2195689e0304fc0774ef39de61e243c590d320960b5c7774ef3a1d63c043c8904f05ae3bca780d05f05ae3c02875d0eb0f22435a8b2c70522c9091e02683ab048d543e346950ea28f1cccaab9179216200948a34f5f895e12dc09a851d83fa4d22274c4e709d21472735c5d71ebe364a722c1211c8922d62eb84e70986146427f88b50aa5246e0e985df0986033c0ac891a9cd339a43dc8e6aaa5705cc93e4ed39da63b8c1368ecaaa3f1e6c9838728a9ef083c25b542ba85609329e4c29d27920a9a8a4c18b22910fde1fa83f7150d14e60678538a9eb17dc9a5494784da434a05cc61d0a7a02e2240c947090153ae3d5916aa427060c1a69212a9af05cc2cf545d82e6583a9d9d4f528b94ce68b880d4a27301d42ee818126721e4489c52f98eea4d8a944c489205544e607e84e7030244e492a44fd8c4a13f28c0c227044a0a7a89ec6232511237e2bc88de97fb189c06781cd25f22ff281ec1fd022d2ec669b8ba7923a54da27ec5d70986139c27e4b258e4a4d72513c1cd0b9526ee1f6834d2a9240f413590c2915310d40e991812589223e3b687ab258a223c3e443d38f5611cc3b6924f24ca25043e4889523d2224443f834d030a554c19783d2904b0a6458f42b3904a0a8c9d988a9175e0acc4dd8ae5042208345138b2517622e9c0c7877507ca0f9c1a5845917564e74899d2e52b812ec641282a311522ebc4dd820d0422289c5d88b6105660cfc1298bc3164a11fc1de849520dd41e68439017070241e24ddc2a32766209489e92b90ede37142f6924d137644cc5d18ba717622d841599547175526ee41282a3276644f42f6924d174e2ec45b082b3137a26eca6b8b2502d64b0c51354d785464ecc412913d0bda22a45d7924d03da4e3a89ec2a3276620944548baf227a47b490a818b271f125425a513d854622a489e8baea6df18849aa4d29831e46d41f24bb58e66560a5d8c2b305464ecc412933b0daa2ec414f8d2926dd0ace15188a9175e4ecc41282b326762ec489e936e97630a8c5e189bd13764ecc36a933b104a17b492888a9175e4d943b785d109b2289c3ba8ba70e7a1d9c3d38ae5041a18a4592847f226e20dc41f893312921f2438687290dee1a143e08665088e1bf45d18bb50fe61d5c0678bb10a722ef2159c2a3276620942f69251271e535ca7086d3056553860c7861103910ace5d882a311522ebc41293b30bda535c3ba818f271e1b245b09251042208345138b2500ee098c5b0800b00ca0184035824b01f60acc62d85d2a9af0a8c9d9882528b717b49288260a71f0a8c9d988250bda49449638260a4a31dcc36087a0a3ff0eb4a2d513da3fe12da3f9c5d1227a02643f991609e6b1a34a9c4e6d81f607ba0d4d2270351245e0c18916964f3a04739826b1cd92a1618987c8904b0a8c54288a927662b94928879b26761b4c5b08bb10bbe20945d18403175a2c9479a8b26904b2a1415193b3178649443cd86d31762177c99d8b6100f22b944128b25271e207473f934117554e3e0c081a9035e05641fc8bbd2be22e9a412c2a327662f0c928879b0da64cec57287a711523cd45d581d3087a209279acbaf0eea120c8ed8f34904b2a145d885df16c201e45d381830eda) (ReplayFast.packedGroup 6 0x27f43d587690ab1169e10895550422169c2d8c4870969169e4e8846f0ed615cc4f389fd0f5615668b5857113d5044e47281130042006c4a9820d0b4e0454472820d031627b432f80210cb6006c10382bd0e3e120c07f82670b61044e4c2855913d6254c47280a513da008400d8113134a03f430546618fba27f2305c9a50cc2194c23a895713e21d6c21e87411eaa3c642558f5a8b633c2478583251e2d169e010801b0b4d15664f68021003632b4658855903da044c0ea80130042149c0758519130a254c4da80cf01fa16c440592c11d5115664a98cbf195a17ac00980210a4e03ac47280a50cc2194c4c289a5019e18e42ac860b19a61d6c4f887411d8d15662ac8cc7890e34e265fc8e5041a2692656c5270ae91e0638694ee8b4f121c08a8fe28ab348443c0411b83da27b4317865f0042006c15e811b020e07dc41b883b11c2232c2d38cc9199e0c4c2ac4c9984a60cdc8314bb98416062c93949b18bd632723c0c18b0f0126863139490931b146431394b301a64cc24abc62b19a52396052905a8f8b031c9e045ff891217fa2aac0ff0aa91f0e24491d3032e563a2a6c3a3267507be03a8073136102962a6877124121f0c08e854d0ee202944f089ed11ca07bc24394070c361f144e889690026008400d809d13ce01d408a80ff08de39523e2c0210036065c08a820883df25a43b88637023a004c32d801b134a075407e818103de20e441087c50e1a53bc4e8929b0baa17a41338bb9013a32f44da47c5934a25a40c081d501fa07bc41d88cb0f8a1d9490589e68f8b25a44d2818103aa274494d84710bd24efc4f3454d91ca25a44ab89ed0f8627f43d5811d002600846d2898503a610f43e282130a9a32642ef8ceb13d6279c3ab84ce8f8b029447287c312ae261421e898d0f8a3b9c4e8498d92d226144f0811d00260094010801b0bca17a44f88177013a279c0ac80751cba395c226850301d2033472147c58f8627f43308025077a0db408e89ed0cbe008432d801b01fe1c4438f811504ce26322a6c8e512d21f0c4f689a503aa11e40c08cad0a9a274490589e7277e1f142fb495793da23943e189fd12d2271c4c281d3278624544e88829105a39fc46a8cad1a5a2694b1889f08f871f0c4fe898511ca393c4d38661004a331c4ab836b197d255e72789ed11ca254c4d38cc7090a57c4009802502ee008400d811b095e10ac2268fe912ae268423a89a49343197c01082bd1bb226840ac82ab1f15376666189f092af197c01082bd12ae34a623a810705563cca4d3c013004a269c8ef8174998f239472789531b4a004c012817712d227c40ac8cc713a2197c010865b00360af4133846f1a52107449689a51baf121c9674d299ef60f047c34cc7804a19841b6865f0042196c00d82bd04ce3e3c7c2830d1ef932fe3b886610ca61214b1283e293770fbc1a68f98934f1dc431b84bb0bca166c30487d5280e121494d48df998e514c1bb83811ee11f0e05287c313c115363b6818108f207543d5862f2682481441b883f138e20ac4a487c90a9a269c67588df13e1269e25d85e50eae2614a66859e8f87254c3e1865b0cbe1c7c01082bd13da1c4423b801b134e046c65f89bb1a523d6479b84ab1ea63cfc20e830d1e860f547954d298cbe008415e810712de34a485f84ab087a42ea694c3230622439c83a84ab07aa438420e90ca997f197c01082bd0cb6006c13384951eb2425419190be93771c4432f8021057a3c5ca188fee934f1c4423b820f134e120c80849a7841e1c4433080250cb6006c1b6826713a240047fb83c11f9d23964dd89531c9e2394106923d004a198469483bd06da26ec4f6865f0042196c00d82bd04ce045438f80ff131a3c2c1928f08931b3d0c7a483c11e552396694898d11ca393c1de8991892a12ba4c6c9bb11ca006c010811313da3364a9486d31322252c4b7898d087a03fc19f8f389323004c00d809f12a626d44f380fd00ee3942472c9bb00263cbc4728cd91322269c22a83af0bda54a4369937c934f004c79789912c5226ec01080e911ca33cc7278cd90036044c69484ab036e56bc390865f00420ae40128661077a0db400d93c908de406a4c8c8e519e61dc47278f2f0bda12ec3308653089a1d8c4c884ab03661f54304859a9323393c00d89bb0042044c69489ed089a009433083bd06da269c4a58991069a03fc78749a7a40a271a472cf2f1b4a393c69483bd137627b4472938e933b1b4c04f48e58cc2197c3d987a9134e10ac010802503ba32fc1de836d0c5e194c2558ecf089a1d8c4e3834d1bb210946eb93b5112a239431591e90a324d2c4ce4ecf8026197c01082b901d258a41598edd2066409c1628ece9e5f393c94b879b137640842558f2ea043393c59987a91a52269c2158cbf1b4a009433083bd06da408422689c7069a10948789103112a0e3c41891e903ca4d2c4b7502196660084012879b1a52269c00d89bb022619841de836d0026197c15c80e90daa1c9c80dc3bd0cb6006c13280130ca6092c85682b32042004c329824b077a196c00d826507820acc76e901aab7f552cadf95dd207d56feaa58389207d269e2388473134d3cbe2f6801300361b54369809f0391393e05289e09a5334a4af089d09a5326ec4e885ed0026196c00d818f0eea482c926809f04c634a40e34c958f5257124ddc9ed014a)) (q (ReplayFast.packedGroup 6 0x209c4268d9f04da08740eb816905c236cc18483bd09461e2c20943099a46075c10e826d1b3e3fa44248841109a209c423881700fe368c01e8169085608b417085810afe14ac6ca8369077601042bd8f9885c308b41368d9f1fd221044268827109201fc6d1803d03ae0874423881702d214ac6ca857f0b02589c116826d1b3e3fa4420884d104e212403f8da3007a075c10e8847102e22240b482e10a563654063857b075233fc0ef83091a46128c215822d082610443c1819d29f6140a184c42b0afe181456c83090d0a54c21d4c57b0b0201041d4817a8a5709442bd85810b8617141a583c107ca14ac67f80410d3705dc2dac1b91a4514be020955c8a5710ac2c0815103be366457441699b3605a469144158f061052280c4cd0a5614bc3a587a90f0a1e3c473416980da12e44588c570afe15dc2c084ab04de33fc7908e5706da36cc1de91950b0e2e4c067816902ce067c0d2800504ae4c0c34e869b0b6a22ec2808eac9e4309442e185c507ca365479081470fde01648d88cca9caf15fc2c083a306d52e4e2bd85870282291a137c57b0b0201047cc41d79fd201fc6d1803d10921ffc4208827109a367c22c826d04a2315c2bb857b18d6015c65f826f00f601f467f819d0bbe068427b8b93085605e41d783a11b6636541e085471aba095c0eb869b0ff222543d484269727031c1168d9b05c20c045c940d58af6035406e80a9015e14c472b8ccb1fdf04e4523407f90921ffc03f8ca11fde212c44d826d0af63fdc635850f0a1a369c9b5869723a236ca7fbc03504da15ec2c08057197e09bc03d8cff033a05da7f7c045009e31ac67f805704de32fe0928d9080ff212c44d88490ffe09b42bd804b1fde369c28795ad18d613cc017805700fe32fc0ce8f8b19fd3fbe2bd804b0d2e1ae435b84f30f1a4dac6d94fe99fd209b42bd867b0cea368c6d582f31942528c16b8d909fd35644014802f007231ac67f8fe39f6a348a7f0c36f06e6540c6ca4d9f9b3e0c546c84fcf807e15f42c080b329753ed62bd85811f3306e40bb4f8b8af61604a644c819a1e068c6404f879a16068c63d4f7b98ce068c67e460d9a06068c63845b98b6e16e2137c26f005e0e2c0d1860d2b213de61618efa9da33b447bc8ed905a23b927bcc2e705a6426a768cee9213e0b3c86f4ec99d920b5c16f82c520513b267648ed105823b7a764c2c705b23b227b9c2d705be356a7b8c68525193d6eaad87911bf53d6600d802102213d263c187dd21d53d0e2eb92629e5f30cc3ef90ea9ab31f84613490992123cbc6ac8f73071a3eaa58ac74916293cde79b903f2a953cfe00b801d02213cdea9195be9e6719fc3b04f2f921235641c283891ef13cae2459457092138c68a5848a964f08cc5939120995b14c46564c319c6230c278dc74129053c6605981330aba019408a4f17841e513a787c031290932b601e8cac967700ac59d41ab8bc206aa29bc6250a6d223e239888e889f1ec42274ee7890e3f8a76ec03d2719162e2ed858a9daf1df48124dbd8ee2576a5bac5811b790e0e1c18b749d9f04cca264ebf825e4da2759c5db2c213ab633b8ebe9d53010ca9e472f8e5e5602632c2fd18c9030e06194629d4f15b40524e93a316195ca4a4da19b4252da743c5df240d39de317921c8117002c045492985c624a2738d33725b136f62e28dbc9caf187c9874e558e4a336248ed3d904ce01a448e4e5185321842727c7730d4a526a725c64d0cb21dcc3638e47a08a1d8a721c1d5273a376623a95f69b4b0734a2044438886527a69cc03f26f533ae15583371fa1334ea3b8ccf86160aca664c03f016e04f40744cbf834601fa658d1ff2c4532b633d942104652c9e33a91309637412c3c4904e94530b6416f8eb2928f58844f689471f6927b613a8273164d135631584d4928f09fc7e5427d84fa251c738828d051639da4a3c27d1ce641ac147908284fb251c13e827504ee3a4a13ec9471d0209f4869494784e609ec13c8e8684e3251c138953b04e609ec81a4947928e505c13f828720e1251e80b9015051a4072138c26b04e2251a0edd563056a076c10249bd8cea524a4abc54b0ae924fe49f8319062e3ab249fced7063e3a9a472d01520720cbc78d48dd832e4d1a45bcfcd1fce0c6480648af96b21d045ae480b8bda08349a645f182f6009c0c6893e886b10d41a6847103aa06141f79533145217c4457476984c23f82330c10708d207ca32fc76b03062372305d3a302ea16822d3c1cd03e5156623f876d163644da052c0a513ad025604a91608a671b54a8f42a38daa22da093c5d126c9044e22c9388814b029408989f882371464299411990624b5a089c113130a27b408c811b13d60a8c063895312d24f04417856f101e279c07f81268547254c0e989690026006c21e927713e218aca83856f0e0e1c9c04e89e7137a01d40668e4b0f22391a08dc11912a62614089896913da149c2ba80cf0c4e14640e9862f0f5210f49e09491105220b437b921d11c6208438685ab0e5235c436b89b4823326140e9811312d223944f687a90c5204644d2818108ea15c44f58519023504666eb866082272394089857313da279c27385dd0b4e15644e887dd13fa26940c284710ed62614472821113da18bc083955327fa046441b89c724ca338cae282a28ab327b447281130ae6279cabe8459090a) (q (ReplayFast.packedGroup 6 0x366c16a8da70cde08c4425889b10a2013c2868144809f00e46358d91000a366c16a8da7045a368c02783010565013e03f8d6500c2364413f81d7000a366c16a866f0462211c444803f02763ed467f804f09e602740ce86b4809f364413f81d7000a366c16a866f04622124458807f1aca089c2bf857d29a23ab46d78db30d524e6201ccda71b2209fc0028d9b05aa08b42bd806d054e2d84055830109f60bcc6d1400789f6308a002cd231b220014003813b00720afc16c80ef0a8a36aa01cc26f19fe00e409d807f1aca00fc030827f03ae08bc425889b009e036c6598da681b709fc338404f84de33fc01c81d704fe08bc423888900fe3594030803f027613cc04f809d053206743804007800a3644116857b18d6013c0038da7054e02ac06ac4f309f64dc46d140ab805e075c13f822f10921ffc03f8d651aa602ac6d794a51995013e16c804f1b5502ae02a812300f9001e07c800719fe0ebc6d9804f0f7236aa003cc6b00fe359435280f9044e17142db81510346071c003812319963c640278dab191219fc3dc8db2809f0bfc2a28f00800f04fc500844d043500166c8827f01f2075c03f8d650af6328401a82d7045e21044248827100e1ffc06d816918d604940cf84f3000a368c34095ad09b6013c2938cff01b2068c001807a800b00d40eb822f10921ffc4588807108e205c420882701f2001c0d1807b0006001406c84c302c9001e2158c570aee33fc06a83af074236cc6ca800711f21c9c6d5400789ee13e42c284c301b2000c00380ab00f656640f281a1078a415a0cfc1252aa2020403e8ccb0346001467f83af074236cc6ca9599077a46ea0b4c6a51b22328416b8227045a15fc2be829916c2459418240db994200d40eb8d9104fe0b5c11788471112369c06d86b4828b01142bd936b262613846d985270d0e1e346d5863b0d6d036e6d38d9104fe03e4116857b0b0217042e185b7033a036c63582a7034633fc1d781771b661e7c027878d1b46145427d8b8481b70674650807f1aca089c30b86130afa1604030826f19fe067c06d81451b46011401380c5026a1434997414584de33fc3378ca1006a075c13f82d7045e212c44d88491162211c3f6881701f2315c2bb857b1dba23e426684f51b56050452380cf02ce1c8c0a381451b5e365434a83a315fa1adc6d9873f0a01036e1378cff033e06940ce866f006a075c13f82d7045e212c44d8849100e210441380f9085601fc6b28c570aee05640a991a1199604d40b480451b46161c6d983a31b2a0b846d786951aa61adc27a84c307fa1e1c06d835706b61fe405587ad063a225421342e18b8617142f983e3043b07f46fa4169806a075c13f82d7045e212440391a1199601fc6b28061044e15f42c08027265e029c27980db1aa636bc28687231b4614c46d540f983ae01fc6b2857b0b8616dc1708cff02d231ac20a8d9104fe1d2c6d380f91b661e7c3c68be702b22bca07cc2e119fe00e420a8d231b2209fc0eb822d00fe35940b48c6b0e96369cac988491162210433784a3033a0184113821d0afa15ec2c08f711b560b643c2803f1f9e04ec0138e1719961e8c05384f301c203e485384cb1b4503e60ac8153140e15ac57780f912e61f8a3c2cf7107511d2e2bd829916ca0564562441582d231ac1708cff0072075c03f8d650afe15ec6c8827f0e960a64287814f16ca368c1de867b0b0e08d46d988470cfe222420a87608e970b846c8827f19fe00e40eb8da72b26211c4448d910e03369c35ac791094e1062251c2e119fe00e46c8827f03ae369cac9884100fe35940b48c6b00c2089c116821d0afa15ec2c089ab16ca1a747b88dab05b22d8418280df007e3f3c50e8027013e332c56280a70ad605542518b628d3b369c2e185b71b661e7c3c68b68894703e43f1416985c233fc0eb807f1aca089c2bf857d0af617142db806d050a068c0e38a6b151a05a46d995970b0e21246d187ff09461a943408d910a56199434e8ca1024a0b5c0408a7d09e61c0496c469d9b2208b46d582d9060a29f2295c04b0d69128e6d985c30b6e369c3cf878d152105a60eb85b705c2171403681c719fe068c1428a6b007201fc6b2822d1ee236aca6f88490ffe128c650852b199601540b4807a8a5701b411386150c263c6437a857f0afa15ec15394ff1e65128e7b88dab045a031c17283a9860a0aca170c57b0b020c240bd804f07523dc41708db28753368c0eb8ca1045a184c3028dab0a960b942988305173d0b860eb857b02f206742e285b70b0205ec02081c918d60a140278da30cf60c246508035046a211c44483a910921ffc40382e108ad0ea624b878b08310b8659d8ccb0af60afc6c8812500f6020400180d909863fba0ebc36f07160e341b98cff1b6636540eb8da7050e0c246508581233e0ea46d182e118d50c26023955c85c33dc46d581d71b4e13ec1728cac83af19fc946407f84a201fc1b78b751fc101fe136857b1fd221243ff807f0cf619d433c866f1b4636ac6d98da705e6143c6508c6b006a015c65f807d00f613cc0d1842319fd01fe03f83c11b2a15fc1de858106d905a60918d9080ff01fc6508fe9108221346cf826d05c231ac69086991b5e075c0b48cca83af04cc0eb927485c3364418b8ccb1d7e075e0fe8d2282d30c5c6c8407f9fd201fc6d1803d1092211c44488171082) (ReplayFast.packedGroup 6 0x365408e858700761c3a16ac0051a8600b4021800105f258a46d980d51b46369c2bd85c30b6e0c2467f8d970f3e161c0cfc38f0f1a2f9a0b2c0051a8600b4021800105f258a46d980d51b4615ec1d58cff0b0e04f452340d5800a350c016857b0a1a2062016c02d1b2d01fe2988f0e805b31ac00080051a8617142db816519fe071c0d1802d1b4e03540cf8ca100920be40b4807f2c522a2c1c78db2833f00146a1857b033e08c698c856f1031067e6c88c6b024a03540168da7000a350c000816519fe068c2db85c5038e0a2c2e08da30a2a3c3c27d8531151636ac1c78f711b6503560168da718d600146a1800102ca33fc0d185b70b8a071c6c8828b0af6170c1d68db30f3e1e345598a790b0e08e46d18a87263220640b48ca10a7e0b7c6d5402d98d600146a1800102ca33fc0d185b70b8a071c6c8828b0af600b465080d5052e29d40cf83ad1b66161c6d181a18a1620620cfcca1000200146a186130c0a491c3f482fb1b46152c6d5853114e505962bd8581009a0eac0bd40d59aca015c0158d91024a0a2c0d1807b0ff603540a28d9506ea2f720a2c57f0b020daa06acd91051600040028d4306de0e7c5ee8d94805b00146a1868318d6364414580010b8617142db804905f256141279193052e0dbc1cf8cff038e35941f28d95005a068c5ee805707821fec4418a7f00f60d142084001800a350c06a80010762059206dc3c1174900066cd8d91033e366c00080051a8603540d08239175e10ec67f85c50b6e365c06d8da7166231ac0e381a31539036e06d8d91000200146a181a1044a05143588d9719fe00146a185c50b6e31ac0e38169034601fc55141d78a4e4c62000c0051a86035400083a702cb36cc3dd8d9a800333fc0d080011b2e036c6c880051a8608940d18c6b028b3f3c14a8165199500060d08269028a33fc6ca81471b2e125c06a836f03ae35941e0841111062214426882710260d6c0b186430002095a0ebc1a104d205146ca8cff1b2e03541b78d91000a350c14a829718d6369c01681630fe2222c35a41a19b3600146a181a101b5051606d8d9b000a350c0a281a198ca06820a2c0051a86035411c8cff1b3636546cb80db0b8a16dc1598439028a0f046b28295052e31ac0e38da702d2068c03f8a9e828b00146a180d5047209a46cb849706de366c6c888f5104e220c20991690f22068c6d38b3118d5036e0eb80051a86036c6c88d9b19420b6c112857f0afa365c118830705aa0b84139814485c3036c2bd82d50a1e368c6cb81d7194203546cd80051a86170c2e282f319fe077c56985871b660e9c1708d9485e700146a180db00863f8a170c8251aca0f9424e42d5800a350c06d80430af6160434d8d911b2e369c14681d71942366c2e185b719fe077c3d0879115ad08c66c880051a862cc45b0828d1b4d075e06d8d911b36328416d80d5000a350c2e185b704720a5414d8d971b4e075c67f81df04620e9c6d9879f0f1a2b9a118cd651b2e170c2e28d9507ca0f0456d41d79b4e35946cb80051a86170c2e285b707620e946d9879f1b2a0f943c683c11751036e6c88d9b19420b6c06a80051a86036c07cc2390565036e6508c6b1b22049406d8d9b05b603540028d430af616042e185b703ae0c1c1218d97051608c41d88db301f2369c3cf878d1a4628941088176846331ac6c88d970516366c65082db01aa00146a185c50b6e33fc0e381df0346293a07ccd91000a350c112872101f236bc18c8d6481f315fc2be80f883af36445b0828b1b2d036e6c88d9b19420b6c06a80051a86036c1218baf033f12846cb40db8af6160406d8177033d069609a913a833f036c6c88d9b19420b6c06a80051a86089430b86130afa160467f81df1b2e12845d78a590472068c5658c6b1a4609cc6b28061004e026c09a80c481b7366c65080db19fe077c6c882db01aa00146a182250afe15f46cb84a1175e0c1c11c8acb051a09cc6d381459aca03e6352916481b732842da80051a8603546c88d9b05b6365c2508baf047231ac145886481ab15fc2c0836b01f203546cb8ca11b2a366c0028d430b8617141b883e501b631ac02182952ae503566ca8d9b000a350c2e185c5009203546cb83e506e2051414b9568828b00146a18049033e051207cc0f91942366c0028d4327b606863de8daa833f31ac6c880051a864f6c6d582dd1b4e01fc0b48b9d047a4a343df8db282d315ec2e085b70a2a150498c40d59b22366c0028d4300920894ab58fcf199603546cb8145052a059618b8d64828b36446d3828d000a350c713869c81f315fc2c0836b1b2a366c0028d43018e03e463580432ae60a546b28d9707820dc46cd852f19fe077c57440f98afe16041b58d951b36035406dc06d1b3600146a185c50b6e365c06d8cff038e077c0d18a5281b715ec2c094dc81ab0dc46cb40ab8d3e03e203fc57b01a9013e2c38531176500e67a48f2e800b365c116807f1aca089c0eb80051b36364416a827f00721a9402788471112036c665831f1b5e02ac07cc57f0afa19f49cb40db8d4a366c6c884a10af646ec8c583bd05321044635819d034633fc6918f8b0602140a027cd9104fe00146cd82d503ae08bc118804f0cea36aa01ccd91000a366c16a822d007202ae18182b2807300e4691404f8af600f401a8da305e6328201cc03918d6364413f81d7000a)))) (q (q (ReplayFast.packedGroup 6 0x347c137c4ab2361075e1378d4b044e067c162836f0afe15f42bd8313055e0c446848de51bee335c0a383ad0d5252942f98dfb04820a5c11c8295077a19946f795b518ee5664372866b10de37cc06d88510df6075c6f641a58c2a51820cfc19f034a09be1868d6e834b067c16280ad06de06946848d4b0066051c641863f056106960cf8d09045a067c1a582c5015a00cc0a381a506260b546fb41a5828e00cc16280ad04420dbc1c1835d11ea192432282b110ae1f9c0d28239047e3794b148dfa834b0ef4029825e833f0d2c16280ad04420dbc0cf81a5108200ec1378033028e0b541c1835d11ea192432283bd07820ac442b87e700a600b4170c6a904cd0b56110886d10d62164ad382b10dba191c18687ef00a60b3c6ba8d3f1b0a0bec15942cf8afe15f411386a904c6199412083b90d0a356a137c36f058a02b40cf81a5108200ec2bf857d1a1633ec11283ad04de21ac42c95a70562345436e830d0d1233f4354866484df346c396836f1aba0d6467e83bd0be60c4465d41a590aa209c15883110c8a0c341ac835d077a051c65d85f319f9067e18982c5015a0dbc68c8e0d028e067c6af803b1082215441382b10c8a0d720cfc2c5015a15fc2be8225075a39041c1886f10d6226c42c95a7056238e436e863d0c820c3434486651b121a947198071851a1e3435b403b806a09fc117402d9aea36341d68d3e800b1a0c00085c30b8a00b4002803b052e08e4038919323d60e946df8db71ad20b3c20e8ba480e336ec2bd85c30b8a16dc0e381a51a0618341cf85871ad20f9454a403b800a00b400080ad0d06088401d82bf049601342db85c5038e19dc01b84b906de15ec6388dbb034a340c0d1839f0b0e29d46db81470fca566c756881100e21f8a01dc005005a0004341819f0076092c02685b70b8a071c2bd8dbb1a0618348ba403b844a02ac33b84b9015a08842bf857d05f636fc6e786e3034a0e946db841d0e5a00ec15841a59b7636fc2bd85c50b6e071c681860d0b0e077c52d419f805a001406386050982184c2a5857b0b8a16dc0cf81c71a0636ec6e5860d1555067e0168005033e031cade419f8d0617142db824b009a071c0278d0301b7031c30284c10c26152c2bd858715062ecc0d185311be5013e06386050982184c2a5857b1916013c62f4005805a130406386830002184c2bd8605058a036c2a5819f034a322c298800504962ecc026858718bd00166458531018e181426086130a9600dc18395bd073e113462f800518e906960638001058a19dc2bd85c50b6e04940d283072b7a0e7c22681c704de0a2c16a8d150b0e068c53a42d5858a00dc05685310dc245fa137c0c70c0a1304309854b006e37cc6848dd50a6200162c38004834b031c30284c10c26152c2bd824b16c201341458d09009e37ca0cfc0010472059616282b281b70004162802d044a15ec2e285b70156059414b8239033e036c0a88587038e2a0c1868f7a81b70a5c00080db075634641928cfc81b70004162831304720a5c00085c30b8a34647068d8923d60e946f0841d01b5067e6fb83251add059611280ab000206940168001044a02ac0b2819f074a093e1898d18833f00b411280ab00020594162819f049e19dc25c80ad0d0608942bf857d0b8617141898e0d1bc21074396826f0dba199435283e51b120f045b5426f86260884158831110ae0c3467888fb1b121a4c8c5424f844a1a0c2bf857d051609cc62f8c67009a1a948b2824a833f0eac17d8d0918be0a2c5b04165858a1cf42bd85c50b6e05442c381c702ca0bec5418b61034a0a2c204850318c105962db85c502a2071c2bd83b702ca077c1878ad314b6067c0d2c3131bed067e2bd828b190209cc1fc8c6707aa2bda0b2c5b70b8a071c2bd8de518f63e1c1458a74828b06740d2402d8e4e00b206ac11d0242027c02e8cba8077215c47d869322c900b60168b31018e0c1a016c29b1662130406386130af618141d5839f05f611342a5802d007637546ef8d071ada36dc298858704e62e1a01dc5c30b8a00b41f280c70c0a1304309854b053600ec2c38d091a0634542988cfd04e60f045b7403b818e181426086130a960a6c01b857b00762e1c6128005067a340a01dc29b0af6170c2e285311b9637cc01683e51b0a09cc1e08b70805b0a6c58f40058cee15ec5c39195184a1f9419e8dba800315ec0028d43000200b401d8b312ad6143c17c82fb075a0eac1cf8da3194236ac6d98d9719fe365433b8ec4807700146a18001005a067c6d9816501aa368c01d8145075633fc5c98d22807700146a18001033e36cc6d38d970f1a364414685b70b861e7c01d8ca101aa368c30986050d1236ac2a582df0a622e2c11e8bb6828b00146a18001005a067c6d98da71b2e1e342db85c30f3e00ec65080d51b46010c3098605049e0bec6d5854b028a14c46ca837717c1067e2bf857b0b8616dc34683ad04dd05960028d430afe15ec2e185b702ca067c6d9868d04df1e843b0419f81aa368c0168d2304de33fc2c3873d02ca369c2bd85c30b6e365c3cf819e82cb00b40008d9100763284691826f19fe03546d180371b4e19b40028d430af6170c2db83ad073e36cc6cb879f1b2a161c146878d0fca2e5c8ca823901a22efa01dcda701aa368c33680051a8600b4021800105f258a46d982d507560e7c0b28d9719fe) (q (ReplayFast.packedGroup 6 0x8dcaca830f191e31dc1468c871ed20c7c62d430f8afa160402194aa856338bc3df8e34846f0884134828b051e08dc0ef82db00660e9c6ea8def0446051c7b481a119ae0ac46f64237846e37ea158c0a900aa468425c9170846f1efc6f941a18af60682110c2290afe15f437486890cc90596352816505160a3c6f741d78b0e38820b2c6a502ca321c1468c7682cb001400080430afa16041148061004e02f4352816519d20a3466b41658d4a00240b2831f1c650596004828d063e37da062c0c50d4a344c1468d08818b0dbc0028001018a01fc62f828b1a11031613482290afe15f42bd824f19f60b5c14182811a26317c7b486a50a1e32ec68880a9024219ec11b8849100e036412c80ab8dd24ab2004c0ab00123422055c005000234f40eb842b03be0ac41878165000a000406380ab06160312055c22901560eec11086a91a7e0a0c6c0430f85b60594127800906de335c8d08805108a528c6a542b180120ac2184c2db0565075e00481d705630c5c66b41d7818a0afc0b2824f00120014000836f0af6379417a8d4b19ae35bc6f980a902421aa4479915110920054403826301b2149c2988e711bd90596002800104521bbc0b280091bde34242bf857d0b02075c6f281df284608e412282430cca1aa46b78277062e335c05e802700ba31dc0928a05027234aa0ebc2ed284505962bf857d0d3e1a0c3324009800a000400482bf2845002600480050002059417682b282cb002400280010dde08a42bf857d02ca1aa4332824528450596004800500021bbc114857f0afa075c3328241048a1a0c0b28b6083af1a7c0b28009000a00042e185c51a7a508c11c81d706120c3c0ef831719d209bc1d383e505610c3e18b8cdc86130c5c65d42b1958e0f0418b8cd483af05946ba8cfd198a128401981df2342462444b416584e60a346c0403b9bfe343c3018ce08013001400082290dde00241dd8081018a031c18582210d520afc127836f0b0234f46cc83bd056200ec424880702ca0c5c8d08d7503be33f20b2ccdd19d212844934009801209a4139828b04fe34fc4a68c628013001400080c5089a00240b2857f0dde08a42be81d7053e1a7c18441d7818a001400082f5089a00241dc81650dde08a42bf857d0d52075c332830f0d2218542bd85c30faa1c7c2b38e70861f1bbc114857d0afe1aa4184c6cb0cc905960b282f38d520b5613182cf802a45420b2cd3d0af6170c2db879d059e170c2db879d0af6059467a42cf862e36340b2c4a716f500260028001018a34f422682f5057e093c377822906de0e8c0408009053e09c40b282b199820c5c69f41658b8617141f280011a7a00ec4248807056202a409080d902ca0b3c18b8d6c859f149c2bd83c11b0a14c46bf91510d1600348c742b18b8617141f28cd5198a0f040b2c4a716d90026002800104521bbc1d180c51a7a0bd415f824f06de15fc2be86a90cca4544333868b002a029c131826704d20ef40b2803b1082209c0048cd5197633b467281470a620d6c3228d8e84b334542988d108013048400086ef045215f42bf86650cce00220b2c24f19f633046ad8d491aaa04840a3853101b22014404886910a20d6c32286fa818b0014a118000810315fc2be93a4800b031c00280c5055209640b24005800a03141cf82c505520202137c5b70b861e7c1468ad70f1a3d6a12cc723060d093e01a803319f502b61468d4a8013129c97840058012341c0628005058a0aa40638723033d001615480ad058a0014040c0c70e460ea2002c57b0b8616dc1d68dd51bc602046ed80050b0e1e7c6ee828d0f1a2e5c11c8bbe810300cc2bd93191032149c279824f01b2201448287fd04b231d414581a301010966279857b0a1e37741469190849f04942868c74847f37ec2c38dec818b0314189830d1b11075e2bf8581218101c634a8070818b0024187857f0b020c4c6f090c11c350026004841d018a093c004841d018e10ac154834b018a38041db82c503ae1aa41868cfc83af08840cfc3070565031621582c5015a0aa4063836f03be2b74180823915920cfc19e954306aa112a004c19f083e0024116834b0766031418985c30b8a0c440eb83e305e5075e0cf841f001208b41a583b307720b14062822706260aa406381d7047e34ea0ebc311033e107c004822d06960ecc1dc82c5018a089c18982a9018e075c678823f8d520ea4110c57f0afa4e620ebc009045a0d2c1d984ab0c2a07f4795813903fa49d2062c34b0b8617141f2830d06220ac2004c009018a0c3469f40c580120d2c06283131abd031611382c50552031c06281d700c20ea437b86e5059d075e15394a506223302062c0ab075100260eb831300120b5203fc2950c210026112819f083e0d2c16280ad0552088406386170c2615f42c0831104de0ef403f83ad0612031465d8cf119ea00cc0a386a90a8e21ac004823f04b1002665d85c50b6e098c3088053038e316c004828b0346256a184c34b0b8617141f18615061234ec25581fd1e550c2616280f9294901fe112857f0afa15ec1db8e0d19ba1a3435494a50cca09a414b8239052a1b9470295b518f63e1c704812500fe28047018573103109be179826f1c1a17cc66e42f399c217cc70d426f85e617cc1378d3a85e733c407c83b485ab067c20f834b0b8617141f2830d062235d4158cd7b198a) (ReplayFast.packedGroup 6 0x1294706916f01a900ee1b780050002013c019802d049e01c4117884310c245bc44b802d049e0dbc027803300e208bc4248807001200140008cf1063a00ec11b8164815700cc0028001018a02ac00486150b861f4c01987290566113407cc6d5007102ae004803300e20dbc027802d049e08bc4258851000a00045b082f50e52210c4308229015638e418c8d851ed20c7c67640ab8afe15f42bd867501f202ac37d86dd0f72390433f95010eb502ae2bd85270a6202ac71440f98cea2d84226857b0dbe02b46c78527015637b42538acb019e0d22055c6812b5501c60198009000a000403882b301560bd439440ab806600b415980091abe001400080c706160c7c8b78cc080e300b401980710156013c6ad82b301f211342bf857b0cfe1d6c6a586d5094e2df207cc7b91ac502ae0638cce80e300b40048005000202ac3528d3f0632357a019c02d000a00047b982bf193500b60048005000200b4019823900e20b6c0b18e0d2baa035618f8cdc80e303e4019c009009e03540168071000a00040198b6105e21ca2019c5c10b860afc16d816322ee342c70286890442380c019824b0d5e010c7498c7b19ba049435d4071805a0014000814500e20afc0d0816280e3013c0a28b61048a001400082f10f0600b406a857f0af61d6c0388d131a361e3468440718f0615ec2bf875b00e2077c5698741056209bc6fd4145805a08e40a281630565059618c831f1989058e16d82df1c11051611c802d01aa002400280010b82170c2e285b704421abc99a8295038e05141848de4828b15ec0a282db0f2238120a2c78302c62ebc28184b680e338146f2878d1c2100b606a800500020bb41d6802d00e2326c0a28e2e80e300b42db80d5075a170c3cf800500020bb4027857b00e245dc5cb816503431a24125800d0361059668a8e3d0b0e3892038c02d075a15fc00280011ba20bb406a804f00120dbc0b28e2f1a2a38e46ef8e3d1be6051c396866b00e22404483884d104e1ffcacc9167077a361447e829519da322c0d18b3a82cb001400082ed1935058e20683f714fd051671e878d1be500b62bd823105be1bdc2db80d5075a170c3cf857f000a00046e882ed0856013c00480c70c2618142a58145005a14c47148e211bb638b46f686df0d2a19a4111872d0f1a26fc98a402d96c216dc2e1879f045a15ec5d98bb7047e058c7208e351c5a1a5499184fb19260a5418c802c82c71e340eb4145818e1814309854b0b6e170c3cf8d1304b2346c684878d176d03560278009000a0004063836f0c2615fc2e286050b6e1c9c0d0854b01aa0bb46e883ad1662071c0b182df16c20a5c0a28d1918be344412c86df04860d520a2c5c30b8a0f940b28c851bb637b40a28d7e82cb15ec2988bb31502161c11f81a31925058e2db85c5038e06842bd8d15191638946ef8e3d1be600cc2c381a32b3629d4408829717ba361206ac0c70c0a1c9c30981a10a96013c004857b02c60a6c59882bf01aa38246858e0d1c0619cc0568531121e05945c3888702b237941b786150b861f4c5c684a70fba106206ac16305361c9c0d0804f01aa09640ef83570af62b4c26185131599035659882bf0536010c06386050e4e184c0d0854b009e00240b281df1a3234546888cf90ce602b401b890f122245ec40384c909e6035450f80d9026a02a465d4163818e181439386130342152c027800902c60b6c1878c5f190a322c0ef853102c90c3e16d87270342013c092830f04b2077c1a283578f7a38921a2c57b056608e45698a05098615cc566430f85b6031c30287270c2606842a5804f001205940ef8d191a2a090c68886730159090e01581251222201c18c80d919fa02a414b86a5231632ea0b2cacf04722b7a0b1ce0918f6342c7068e0305be049401586730a6202b4487891122f61ff440388f901b20374001815900f505160d183c114fd031617a82b2809f013c1398009063237da027c04f04d20014000857f19fa03141168145057e0b6c16f91771aea00b46c28d7f1ba21ba43448d6d10ce35ba0a2c0c5009e15ec0a2881903423604286828f18cd051602781651b0a03141168cfd006600246c48269018e0dbc30986051afe152c3398531015a243c488917b102a201c8ca802d1b1a077c1d391a101ba2b7c6b68cc5024a090c0b18c67028a347a0b2c0c5000a000417882b2818b013c69f827f1add02b636f91b8809f09a4004800500020dbc2bd80c50066013c0568f690d4a02ac7b9816504fe0a0463b850f1be623cc187884919e238a440380a9024214c406c430f8af6143c1b7867511e61b7c42588510df614c46f641658d4a02ac7b982691ed215ec6af8cc1061e24446ad86df068a35542878164868b0d141aac6730df502ae114857f0afa02aa187c121015200cc114857f0afa201c458830f1aaa0d148ca80d91ac63dcc34286e90cc90d1629887271ab50c3e4038121015208a42bf857d0af61a0433286e91ee6036429395aa815b013c18780ad1aad0c3e13f82831bdd08de07983b282cb318c1458d4a81b7353c13f8de4809f059403f8237000a00040b2822104d20c3c06d8c7b1916324c17682df22ee013c64240db846e0c3c002800102ca088406282690b8a16dc1458de505da45dc6fd81c71be637b416f80da861f0eb463d828b1bc908de002800102ca031413480090452))) (q (ReplayFast.packedGroup 6 0x33646de85c8883b3cfc20cc47527a51056a65872908271a0433f922e86b30d343b5926a84b3186c30485e523b61e8434f9144836712ec67981b31945093e32686150c1250dc91780170292134446b4243880e50fa117c00f013d00ee3f0803b0486096412780ab092e11443d286150c6e2f3c5788bc717d254a40e985ed24922d9c12990890f9e122c8488253211247f47e6889d03fa22341178f26849f00ec3d78359179e1f845788a8f138e27145f491ef07ea060c3b88a71049d0d6601d8243178d096622e8463178908fe886823f219d090e121803b0fc22fa2121c243007611745e742438efa1ebc31b824304b256bc1ac951b193e4b1ca9292b886b3125c30d8359032e0e0e1c1820884b3090c24b87cf0912104c10a4243807602ac3be84970f5e186c69982430f9e104c54789c7138a2cb4578954523de093e8228be4848711448024145857e1bea062d1d5123900ee24b8451049e0514062803b0f5e09641b3824309120852121c4410486441212cc49708a2093c0a280c500761dc412c821509124b82206c2b10daa2562158c7af23dd096624b8451049e0514062803b0f5e182415882590ca6004c25d953106f24cec1264259892e11441278145018a00ec15887710f5e105412c822506f210347234415882a1e6c34693bd07d6100454b44158d0610321d2c67f0f41096624b8451049e0514062803b04b208543d787b10cca1dc430a86372b5e07ec95b85e50ec64f2a158c7710f5e1ec430a86090c6e05e4a7485e504de476c3a986650f421a8493781fb122500ee3b884410f5e185431b85ed074a1f3c2098367056206cc95c949b19e61a8433f923b139e00ec4ea42b18f5e1f3c20983670ee21ec43048b33293619fca9884bb081a0894158440da77a0fac1ff91ef0daa26b21ddcb73069a2dda1d2c3a51f4a0eec88e838f22090eee3d787b10c2a18dc2f6910507160dd482890f7044a1a341b39147193e063c8ea8664874b1ebc0a690f7220a0ddc1b9911d20a254a495540c5849e110424b84510f5e03141d2814d21ee44141bb8373223a381c82843a58fc20e9458b80c5049e110424b84510f5e18241878fa502c231421d2c0c50fc2093c220849708a20e947d28b1702ae2ad21d2c0c5092e1144220824f0fc20e940a28215032e1df43d78344874b2a9c882435da42e50ba062c7e1028a093c24b80c5042a307458b8ab50912055c8218356818b1f3c3f081450882125c22887af074a12241ae8367018a30721d2c1450fc22c5c1d287b90e7a0eec3e6824f0882125c22887af0c2a182431b89f9183a2d744fa8c51240a179c1878c0d02a205340d983e506ae40fc8ea8ce70d1248ea1d2c7af074a1d7433f868507ef1f3c39443a5892e114422083a48777110424b84510b061d243af83a5a21e129c871435d891230321abd2d7136e57020a2c7e1092e1144127814506ae0d743d7861b1a660d9c580803b15f50d763d7861b1a660d9c22087b10f4a1f841ae92ff0f9e3074606904307d6493c87d80d51fbd0d7624b8aa71ff50d5e3f0849708a2093c0a2835716ba110431487af0f4a18243f081cd1fe240143e7900d183a576455a8c51061e05440f288291cfe2234117939e86af0d6c0a2c24f092e11441ab814508822bfc3d290050f9e4034560920503aa2be42098a5d1c3a100441b8e7f24ca22741ae4145892e11440a2824f0882125c22883a508190d5e24b8451077607b41ab81448777125c2288441049e1ebc80287cf07760d5caec8ff1240a0fdc209896512d22ac48f785e5232d104e31b951b193e49a21fbd0050f9e0fda1ddc7710f5e27545a089d71fe247bca4d8aa0828b186c6998441028a2fca1abc24f092e11441ab83bb081b1ebc30d8d3306ce11048028ff50f9e0d341fbc9cf152e2744934435783a618a41278441092e11443d2900506ae1f3c2009283201a20a4415888d113e0d76213831309510d5e22090050f9e299c4d189a524d1093e24b84510c36093c1ab835d1a660fdc22e8b4087ef117c55083bb88820e962008ffa86bb1164127835d032e186c1048357092e0e0e09c821a86bb125c1ab821486b3125c10a4357849e1df422c8441092e11443d7860906aa0d5c1ac830f0ebe3eac1ae836b8fc231421aec16106b71f8458b43598f5e1164127877d06aa063c1f4849708a21ec430a86370bda327c85891e7038e475433283590ea654321acc3590f3d0d5e3d784590efa0d540c7873d06ae17b43cf81c706b355ac48443578e921d0c3d784590efa0d54304830f18a10d560c78345829a0f8a187c5e7236d0c2e3a1874918150c26748910f23921d74703867f0d0a441c8239109221613ec14489291db9093e22e824e85eb074c958928315290ac637587e884df009400984bb02ea328a12cc7af2431093e2318bf28487129c86c423f86260c7c85595771e8908de2f68231a3de465a117c32b084d088683681df865e43820ebc30127de0aca0d8c3031a9a0aca0b2c23d06020c0c38480ea82c735f42d19212818b0d3406290fa828b0fac7fd40d5865e0c947a095772149031622d834d21ee07f47a0831f0656545c210888d113902ae222843315d501c61ff9286809f17b4926403b87d610cc019c34d21dd00b63d481d32942109a004c1fd0272085a002c02d0066031c0558ccf0156002400280010076) (q (ReplayFast.packedGroup 6 0x1dc466c85ed26ca0f1c22091ef04564d4c4d941b58c12186c66387af134a268c5ac8237061d046606a861b198e069c0d987af023226944d182370c12186c663843d03a61ebc5ae81b5166e1df4242818f07c6053418783e116b106d63a187a507e24804438888d094104660d3920501aa06cc0d381190efa12140c783e3069611d41ab411981aa0f1c0d981a7087a074c3148c0d0e86107c08c84cb1812179c0da839d080a2dcc23a81e5105239fc9ce9389145a05fc26c41b5845a18241e387af0c2a18dc2f3830f08962dcc14f82a72a7206d48ea4119823221da225c2690bce185431b822d249209c220fc609078e30343a189cf0c36331cabc843d0f5e37ac5b98405083e132c60485e708261d7422544cb887a074c1f0444b9bd61ebc30a86090c6e179c187841324762e4435081b5210e27b486b441f981a2dcc202822d1c0e55a4864944518110f1e30d8cc70f5e186466c844123de0c26a8d89ce84b331449ab8b5881ab0c2420f803b01aa547412c8bfa81ab112c184841f0bda1dc422881b3034e10f43d787b10c2a18dc1de834d06ce132c0c583c70f9e43ec06280d520f50f1e0c587af077a0d9c1a6861b2b5e43dc10485f320f60f1c87744cb834e112c20f8309007648143d78771132e266426542598c6e327c12c44cba3de526a12cc25924d21f3c8f3441f80762f5401d8aa5061206cc0d381d30076245420f882d11aa34b43b88609040a30ba251c25b07cd107e0d981a703a6245441688d51a5a00ec21e84510946055c20f87af0f620c244f086650996179492844cb82f22fe47b392192512085220fc22b04522734a748f891ece3e6c20f821509123e92251c1a708961ebc1de836708a206cc21e803b00662a92225c03b17a90d56006931e861306cc01d830906aa2f540ab8aa486ab00ec1848bd5186606cc31481a7087a074c0f2882d104221d4228803b0c361d0c5528243175a101c0d5817f16920e745fd8d3309124a24104822d043634f409895f2861300ec0d981a706aa1ebc304830f0bce0534184435597a62f54617945f0bb230ca184c03b0366069c228830913c618243d78bd50f4a132c225875d0c121ebc187877d06aa1f3c20a43098c5210f40e986090f5e0c3c0a881e517aa20cc49d88290b061e9426587430f822774225875d1c0e165c20984d109460c2487c44d19cfe074c30d87a51a5e34c4699900711c62d24294939d1ab215c451c4309861e160c0dc84a306120dcc82a444b995e063c3be87af0c2a182431b922f0896475479b868f2475132e1b384cb087a2f4c3af90fd17aa0d345fd44cb887a074c314830f02a20794414888d17aa2fec250c46f249d112e0c7830f029a0f920d3c03b1822069c3b88bcf03661ebc30489d513ae47bca4d8aa108962fcc8fc8b41090e56bc90c91fb183608162f2820488971dc44eb87af13aa47bca4d8aa1088e4e9c24e8c1b16821d2451341a783662f3c2508c1d0bc22eb45a08dd7034e4ec424e8bf2834f128460e8bad02ae2d042438a31034e1c6c2b593452512305407a8bf300ea06ac2b38823182e203c91f41a78942111c0ab8c1d080e2eb45188b411832069c60a844b17e606ac40f882b03c2033c2b78c16834f17f42fd85f50bc201d427381a7103a231432f85510f022fca250cc1d15421d0c22386290c36331c5a081cd09424a7c60d44a18c36331c3048b410f5e0c3c0a8816d26362fcc0e681e5105239fc9534441897a02947538f590e36158a102c4130ea61e620d9caff09421ebc30d8af103660d9c1028cc709a2132c3b885ed088225d49b2935312e113464bb920512dd132e58b949915811066498951e8367128424284b515e2132c250920515f212143be82050942063c1f19153003a005c2659205036618243d78355061e1d7c108861b198e13443a18419142113465098b150833044420c44219bd6098a0d9c7af0c122ccc66c867f0ec606cc26884212a3625d2268c60909422ccc3d78cd90cfe1d8c0d984850f9e25d493444cb8c3612841028cc71581129611e9538840b081452e44a383721e4418444418f5e08da12cc7710f5e18dc1b3950d04b249a2102c03b160a2bc43d787a515fe10dc102836708821f3c24384a280670fbc01944a388b22be456083ef069a075487984251122430c43f95888883128cad7820509462bc457f87710c6e26144c08af904b22eec5894205890a128c3b894ef0f5e42c43548af115fe081424e8ac0840b0754242952d086e1dc40ce87a508ea387441b92650d7e1094696834b040a574c220923a840b269c4be40e38f5e12741b384872b5e48643d8861b041e3c5c1029409096655dc951845501c64f9a251caf10f5e12842518b1715fe1d0c20384a5093a0d9c87a8af8894b128425184870f5e186c9bf84a509961df40cb8209231642c2265cad515fe0d9c57c834d0ed112963d7875d0cce1a1433f868b1c0e12842518aff086e2c5c203848700761e9413487290e1a1c6c587844b06ce2be40c1834d0ed611bc89f910124d643fc82090c7110217f401e82d925e21fd42aa44a389422c5c5608aff0302500457c8aff03aa53bc386871b08ea2c3c08381f71076232c9ff9413160e15bc58544a180762c1224ed4ef0e36112e242877d0c3639840cb92e1041255fc8a943a5874a4932220c5bf074a4a5a210c7af2b5e) (ReplayFast.packedGroup 6 0x1cf406382a90f821bdc169819e847f186422087af12ba08c2019c0450292179430c844102ea04640d981a7087a074c1d28045029200ec3d7817506ce06cc0d3843d099600cc2f2861908821ebc4c98230829300ec3d7817506ce04640d981a7087a074c0bc8149047e055c7cd834d0996107211fc43d047e299453081612c6908fe21e81d30c52481454a82f5127211d40dac8290b4a58220c9ca9707ee29da0a4c119151e01140d981a7087a052423a8cc317c9052630c844103a61ebc4c78345165501160ba8119034e06cc02281790325011601d817501aa04640d981a703a61ebc0a481b5008a08fc48a88291cfe4bd211fcb37008a0d9c21e8032836b2cb45e3843d03a61e94238934b106e499421394551745052608c81b5151e035401d8175036a12bc3e781b3034e10f43d8814916522cbc1fe823e8293035401d811902ea182401281b5095e11640d981a7087a074c31487af0f4a24b4968826f02a220dc3ae81490b4220ac93283550bc64fb43839445271506d606a803b02ea04640d381b3008a093c9d78ff0807705d408c81a7036606d401d80450996093e59b843d03a61e941a6818307de2d743b5846f24d501165339205152d00ee3048119007606d40128045151d009601280130976182a022c1b502ea00ec22a81b3034e10f431487af0c12093c2dd85bd0bc62cb4137875d08ea24b41aa815105f61c1c2d084df00160044022921924764f2412f87270d5d0d560e987af0f4a18244968b4502a220dc2d0882b24ca079c21380c705520c1411294e50fd248646f5951284df10f4314826f0e0a11d40e987a50c1224b45a28151106e168441592650d1e079c636842684df19343d78e070cfe54e4130827116cd093e08c81b502ea00ec22a81a703661ebc3d887a50c1218dc8db815106aa0af40a484150f961c6c127873d1c0e4b5c206882d16522cbc41081aa829318243d791b70232198c3d8861b0c32185431b925d0eba486491d9437245e1f640078149119a1a84276951309bd06d601d84550f5e05d41b38119034e06cc3d2860904de17940da823100460894114895d286e1cf44c7840d887a074c3148475168a20dc415893303ce1f0406386f7060906d621e81d3036a132c1d241b58ee21ebc3d091ef0daa06d44c943a5881a465a01dc4550f5e05d41b381190366069c21e81d30c5200ec30c87a502f2064c22083a5082610845328a61081a05841a6846f249e3e7444687cf0831108621e81d302ae26ec20ecb350e92172a209c4cb087a074c2068475057e1ebc21e86290f361d8c33387050d161a3439487cf240a2a540b0841f1f2a3ebc7d68f75050600f4978440d8f5e1e948f7840d12be0fde1f683cd869a08da1d2c3a5151e11d430c84410f5e074c3d28b45198620dc4e1882b24ca47bc0f38427018e0aa43cd93e70ec50e9630c844103a61ebc4c78b2b14be0d168f7879b0e7a172a0c9c75f03260d145948b2b14be2cbc1fe874102b23e8a1a2c43d151e112c5e48be708e2330a185c5f72725064e21e87af06ce1d7c0c988df045a0d1418583a50e8650044b08a9502c2432453687911bd63eca185c43d03a6055c5d6843518160c2c2e543a595322acc1a681610e923e7a1a2c75f16b60d145348a650e8a29821a2c1571f3e3e8c20390a88327089446f819282eb0354242952d02e9064e4ae89c9131e560c4e1417581aa53bc38b8619088212143be87af0c1248641a285bf03320e940ba91b70ebe0f3406a94ef0f5e48642428119095e37ac25a84550e0a08f434882a71ce2135c0a0850d013905d606a94ef0f5e186422092190efa0d142df83a503261c6c08c86090c6e05e412781750826381c02082a701aa53bc3d7877d068a066438b8485079b098c858439b80164cb21a2c61908820fdc1cd81a708ea0354a77871b0c3211041fb839b083a0d1438683cd0ae210821e6c1b302323fc45578aad020e504c99585a6868b0354242877d023206cc0d387af0c120d140bc875f079a132e23a8ff0879b2ac423a83cc868b178c1a291b6889710f40e9927717c9107606a8119034e10740d9442181aa12143be87af26b61df406a84850f5e42c4a7792190e2e046400b800f04c610842578e17047a115220eca8f090a1df41f1834b08ea44cc70e439b87362cb21fbc0d529de1ebc90c8717090a1df408c87b10c12081490595d323de454c858879b002e003ca87826329fe385c0a084b48737035408c81b3034e10f40e98b5d090a1df4533874302ae101c48a882d10ea49141cd425982ae100c7e3423788de094c7f641b5a6a6262a08cc7af023227144e38237023203545f489c70c36331c59689c50366069c21e81d30c5211d40da815104b2179c0b6931b178e107c5158211083a554c41b883924ca21fcae187db17462d9c6f58da1096a12dc17d83f6883f074c8f1939c883b041c1e3c56d17c509665f4843d03a62f94ab893f723ed06d60d3861b01aa331c3048119165a11d45f481b30c521ebc30c830f17ca55c43af93f7036a0964515939d2c02390c41b80c7019e2e8c35f8bdf0b121c1c9c1425984222f1c9af81c116ce12641fd8253210d06d65968485250a4c6c5158f3f27a5046606a86090c36331c0d381b30f5e04640a88161036a0f1c187875f04b23144242928526361d0c20e8a46878f186c66387af0c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e421c3d1c306e30dc41c3837521890dc67c983711f1d14fe768853f0a8e0b147bc45478a7e42e416d8ede8a7f0b7416f82c71db5135e26b8f6c8a5f0c5c833451588ee14062378c0e886b055c21a44d98022008c0bd439189b20e4227cc1bd2aba3332250ce2316810426a969479014a04221c8c391205d0e561ca84a089ef01447ee42d798ba13dc5148fc305ae3b0a27bcfb929b23ada27ac03f1a723dba165cec9059513b615a956301820802172d0990f16428a166c47919850b2e16582cd05ca579a166cecb059a3b62250c4a12065138686a8cb905ca4a4c15a44d99972408c163904c89af0e241638f7689a31eac0ea8479284a4d02264c82b246112b635086da894b4754350827086e712941b98f9106fe430a1b9c38b06e63e3a252d02f28f63db2250d0e5059a427224ec18f2ba511ae0ea94bd26950dde1bb90d087bf0dd48634395872a417416090bc872b0b1ca134377a1d20ddc8634393859a3e5a1c8ccb721310e267c68f8305b23daa1c2c64d26390df6256842086f70f7c3548394849f0dec1278393236a0e42127c24f06f70dec1be8ff508d60e141c48fbb25563fe21bec37306ee0dc41ba900f1f7e4aac7b3437b9ff63fcc92c837b06fa3d94955900288d73fcc7fa83871ec5112e955956b0f350e461c88ffb1f7e0e2c7b3439188963ef41c88f6488970e141c38f5c8727490c225839307123ef2225d003070a3f121cac26104c61df4a90424f88960e548bc800f049d112e026814d0ca20932216c3f124c105d60ba92b4832306440cb820711ba4e048c544218ee200943ea408d842202340e0441d8c321f3c2b14419921e1bea20ac20d031655bc97f440d96422ddc5b9818503da10543d481d508e226cc4da8ad517321f8421e840d0ed62df43ee8b9b0842054420e8a77168a330c1fe8837172a49ac415926512660d2c9e08427018e0aa420c873d247210b45b0844d27da0c1c122870722ca4864a72877b0c121f4a216c43d0c520754a598da5171215c45114419887a18a43d48418883b1f845be843d0c5211c40ea87a9030a1072210c7e116fa10f4314847103aa1ea40c2892d14ee107620e93ad1262106220ec76b0f521cf43a0878b172a49ac0b9834b0bce107220cd305089510565b98b7703da2b5420a8419084210f423881cd0c5211ac9a58837105649940f295c102a20d2c216446b8bda49444da89b30e7a1d3ca40844b22ca2d82225c43d08e21ea40e6934b290220dc5b0882b24ca1134ae5442d8f364a5c1db83b90d9246fc2268898884348145b3441d876e0ee42268cb0883310f4238862914ee2d147f88cc3125a20dc5b38b9502a249942f287572c1e167cae0879b06961b4c8c183b8882b2dcc20a8ad50c5226cc4da8b7716fa10f48f281510fbe2e6c3b894c7126a182453b961b172a1794a08441596ce2dcc9028b768827009445f440d96ce2dcc71b8b2087c30d9caab873725710eee06692bc874b56e4a8f42cb9d9240dc84f82cb1dd10e3607d80ff16a50e065d383e486bb52e4254435586aa10fc2168b0086ab2bcc2188bd0868b0eec5b3432186420d14866837320750d161c6837720590c8686b902f0702430a17ac5e90ee24bba169d1591b2509be02e855d026e0452127c3a71c4d08fe33980370991045605e8114846319bc1449130840b10f423541b38eb216620d3cd470d46176c55a419f97762cda0ccc83706ea36a20bac7af0efa42c4a7786a904c6005c0cc935a8077402c3dc900e80673a843dc8e9c804b00ec06a8033090e04640d981a7087a1ebc24e836702ea067c012820512d62a640c9834d08de43dc1ab90f108aa41a41c5823d20810816012819f01aa00cc24e803b0366069c0ab9043181a11bc1ab4025833e1ebc06a8033093a0d9c24381190366069c21e81d307c208c42f093b11812067c0d381b301aa04640198487093a1ebc1b387a50462055c0ba803b0c1200946eb81930c9a0812118ca97069a11bc1f890f0840b1d0c21e81d30c524b5c414882d111a21d44768821040a128454b42058bc206ac2038243145a0e742d98259045a1e4c5b986b12a71067e06a8033093a00ec2438119034e06cc967819f02a24b5c416882117d22a3c0d58bc6833f2fa454787af0c36182422591b70b7a16fc2f187d904121c6ca848bc717c628ac5ed846f18fd064e3d787b106b905d63d780d5006612741b3803b02321954071c22529d21d7446f89c4807703540198487023206cc0d381d30f5e1e9424e83670076038ca748175122a20a444689cf02ae08a4113834d249e3df41908f8482eb257c1a6906481c718243b880d50066121cad787af0e36029490c820501c647bc01d8717093a04640d981a7087a074c31487a5032605d448a882d11aa34b452382591729064e79a933a82eb10f40e9819282934f7c49c403b82322a3c06a8033090e00ec2574045a6f6002ca16403b823218243b880d50066121cad787af0e36029401d9219040a038c8f7849d0e2e06cc0d3843d03a6115425283b524121e6c051873d04fa172c5b2403b81aa00cc24395af0e2e12740d38227044a270401d89a90daa54e201dc46f07f24122019c1190366069c3d7861902ea00ec022844102921794019823f281e067c4c78230833f10f40e986290f4a182423a9389125a20dc0a8882b24ca24cc2cc81e7084e) (ReplayFast.packedGroup 6 0x7a45ca81510b81132e1088ce287772d642388c088547002cb0641a7889a069a0e5c1cd03a62cfa0bdcb1318362ac40bd8119188a072c60482a316b20eec5f293c30c7e314a1ddcc0905462d6460489ef13e2190c629876d08e61ea421e81d30c4e0eec5238d87105220cc446893d1276109c3e482a90e1a3254159844d19c63584a8f81fd0daa2e4418991aa87771ea40e9820f19c60accae789b72b890a8e3d4843d03a6189c238846b240a4d2c49682a917ca20dc0a8882b24ca24cc9e095cf084a031c159834b0995072e60d87a9087a2ac44f889ef02323114313817b0d16314c1518be5254a072c5ac42a3a41630ec3d4843d03a6189c2998b5909064b3c6b08a470566361c37c882f1066203c49d83bb0f820a8c5ca45338f5210f40e98627268211e42688837125a0d2c4159265126605449e095cf084e031c15982a909971134ae644b1a0264ee448b41f3804a44aa0d3c20f096105f60e994e682f704646228b13156231440bd817917ca1d7c9fb815702f905ee62887dd18a6306c21e81d3156227c44f781a702f630240f98b59090e064c6eb8a471b0e20b44108d412806404c0368c3b172a1b5c12082a683e71f74629817b18121ea40e98471269620dc41c882b24ca21fcae782b3089a4fb411c87db172905ee21e87a903a653bc242871b1ac2312c15985190df2571c5ac8dd71342291a08cc4cb0232306c58986290f5210f40f986eb181217bc629864508e62d642b891f31016291c0a880410caa0acc671856f17ca05ec962888f002e22343868b23126214ca32ac43d0c52074cb0c46458dd6302460d86a319c60acc9a59481106e1cf441592b929aa4b5a2f7cc090bda306c4f889ef25b654a43c28be483e7132c60d8b13087a1ea4314811903a608341088b59148e1e342f78c5308f207cc41b882b24ca51049e095c1084e0acc063834b05521c1c18384ab089a2f94902849d181117be265820d16b204642f68c1b13e227bc32a92db0d46302208cc4cb13de27c460d8c510fba314c08c956d16b104663ee8c53023253046048b1303a618a42b88a4728024d2c5f288371056338ca2082b2823315bc2b38e3b1876132c1088a47041a2d643c687dd18a62c4c21e81d3189617bc604877d090a045c07e84751c863d2ca9b81188bdf06143b594f4899719145898c1b03a62ac44f889ef0bde18a43d484cb16b21b146298571148e072c5f28ce305665104414888d2c2d132e60d8b130c522ac42f784cb18a611e49a08ff1106e2f944158ce30566369434a44cb95622c4c60d87a90996571c5f282b30ae219aa362c7712812121ca0395af08421ec436246458f0e2c4c2f7856718a21f746298ab1183627c44f78c4b0c8a2d6477384870326193c38195770ae210f42798a472a1201d47338e6909ee54dc3af464598a244e434a40fd81fa139c9c245ef98362c4c55887a90c5217bc628873f18a61dec5ac81cb17ca19143c3c56f1875072e9e19283181220a40cb8483111a574c1a58477039519162ef820f148e10f43c78c0903061db432284ab03fa1e1c31895f501fe139c4a18cdb117919163b684730c521ea46b082b30dc620a44168833127a208449d87c920261c343228b948f1f18a40cb84831ac2574c159834b0dc620a444684772b811cfe4f889ef0ef61cfc5ac46c58ee24acc3d0869f243d1a8e9028be48bdf15bc3ee8c530d461e0c58986291836074c55889f113de30ec2f786c518124ec45f2877b16b2121c1078193148e1c0ca01881f10561b8c9e082b3018e1134a7846c58c6e1df424294ef0faa1c6c30a877b16b2065c5d386c48f1b03f43c3c56718951e161f0935317291e06155846a8327064ca71477b83da15c4109476983c21d86406812c8ebb54d49ae474b8dee31b239fc4870c191cde31c951b193e581a1c0d50d07011cb600682bc8e1f11441274709a3c24e72380c0cd2c0119562f6951b195e195227bc2ab09ed1bf64db86768dd74b1c36a85ed24a24cfa371c1d32ae91aee6b084208d6b12240c991d28d3b084c671469b88a23d9a34ac571148d1a2e242860c8d0f4894acd4681a4724f2a33bc46f2b8919c624384ae8cd735846718667890e084a331c02526b9197e244877d230e062c10489230c2e02440b793591939195624285ed27561082329c6fd2b65194619e95b68c93158c0524647830211a49c446458daa12bc215951e8c87121c4dc4641a482482231fc487084118f60ea8475284a3872306c9b90841182e1ed83dd174d17d62fa8979088a274a2fac433087a25ea055c0ab0be9180e135907e8bf70124ab44379845608941bc45f7888a294a2facbcd087a2bb22e4c7df16310efe1df8b7c8b8b0fcc2048a888b870c341888f248b8308449af45b5865212640a14597827e3efa2c2c00b002a03c22bec0570d2e50622bbc13b096d14fe85d831f1e610b8e01886ba85bb0c6483342d1827e12da161c2b31a9a0b8c16882c305ba40a2168d03705a2407a171cd4d27e60b8c6e944fd8a7e0aca173cab1155a2abc27e8aa885b715dc16d8ee305ba3bc216dc2e705b643522bbd0cf1dda0b7c885455da3964f9459b4555869a3492089c1811d6623442578e7f0225154630f8f428a97007c63944a18942388c23b8b5e8a8f2bfc5898b0f15822c640ea93410f5620dc58583878c5e234a1b8c38706e2)) (q (ReplayFast.packedGroup 6 0x8c00c801109b2071c90a820b013d008ea4d87210d92482495c85ed0102008c22885d303de0b3c2784249802e062446b42238bfa3fea0f7c30327c20c1a011c4570492088c15993bb28ed004e24b81ef002607b422089350bea07bc00981ed088224d44e78185092e1dc495c949b03de004c0f694c7088224d4114822500461e940e6873d0c460ac43ec8459271220dc415893303ca079c0a880c71b32114c9828304856307343e7872108d20e549c482b3106e1324182422386060b0a0f7c6372a36327c49a4013aa521dc490481e3081a004c4d189348027125c00d80131d4e252c4ca899b042e027c03b83f31cc9078e2f692510ee24824a4d8dcd126a006400f8011044a08a40f784f10ada159c075872703c507be0c58771293617b43078b2483c70b2c1d440b1892e160c111811d043602c40bc80d508424d7422c871b03c607b4aa28117151e05845318f0283c7125c08e821b03c658742e241e3823a125c10d858d0abd02c624b8223023a086c2c180b103da07bc22087f10e7a1d543a781e30fda1dc4904811d014607b45508aa914ee03ecb0080771c9a033c08b8567155907be24b80b103da1dc4a6387af044607bc15883790f961dc4904811d0146111424b821b1cca29dc3fc807712c50de63aa84970daa4604220848b03250ac62c189690f3107be0f68771092e160cb0d940d03c61cf4115879b298e272c15840b1888a125c111811d04360de40f7853912d21f3439e87550e9e1a6c058895f07e6256234dc3411fc914e624b8223023a086c1bc8771241207bc99d86d50e7a17dc2fe845303961c5c39486f70e0e2aa429c8aac8bfb129c7f345f78daa09a41b78ffb1ffe114c1d682bf1f7a072c337869326150de62c1961d0f4507be22287712412125c111811d04360de439e879b26761f3405181ef0e4e39a21bcc5db0fc9088e11183790b0605e42108459092e07b410a95450bee2a3c0b0869a86f3088c21083790912171624b821514ce16362c1817902b23d942538f6086f3088c05583790abf02ac24b84510abe2a3c1f58a968abf160c0bc8fa102c22a3a1bcc1590ee248249ef849701aa4d7438d870d0c460de439e858d23ee234446d85fd03a623143fb93d717e2157c5f743798ee248243cd933b092e03549ae871b014a160c0bc84510f5a1b141bc85c51351088e11184450b061efc0f684410fe21cf40e68a271542280c3d4856d0ae22abc34a8aac8fdb1dc436a87a1230216ec90c933509d51efe3fa873d088a1efc3a787550fda1cf451381ed092e08543fc87cb8f962a5a3fcc74f1ff60eb44b28a7723de3f023fac1ed0ee2125c2c194c70f7e1ebc3cc41f5867a07d23ccc22b2795088e2c182230f321e8e22087f10e7a11143d147f184561fba220c4bf08811fbe3cd86c10d9247bc91d93248f47299c2e581d316811e6624b848b13461efc4dc42238c1a1114111460d8ee2065c24483e92512183438d80a48d8b0bd436287a284071e642df838304051e8e54b8aa1140629dc0e987a923fa227c2b88aad070e1e3e2b68aae8d8b4f7c3628b7317e64b2460046c582b2060c3628a7116ed088e3df87cd0e7a1d543a787ed0ee248249ef87e50162089c4ac895f04a60fcc7ab40b18ee248249ef87e51372486496d91ef08b24d742dd87a30f4a186491d86930d5e097c19480530ac6088c9ef86230af229dc54b8aa11552259c557878f23fa0d441a781d30c5e057c44e889f111a238c35f84270162146c2c484c711d51fb63df86d5230248643b8920927be1f949ae87a50daa188c2bc8aa11406074c2b6951f155e15c4498862f26e62ab23f2c1590b963acc0e988db0fee4f5c5f947cd8ee248242c1879b267608ac3d647bf9d4e254a3d6c6c927be56e493794ed08b20d2c3d1c7bf0f461eb43e5c3f314ed1efe54b8bf302b20d5a3d6c7a3154229dc0e987a9046d1e8e0ac83570d8a2dda115c22b0022008c112817707711b169eb92a123f9185e0ac92de8c2b188c2c181e503ce05440639519237d1696a3a81b089d748ec9ae40f7831618dc07b83e684ab0fcc1f58b66830f074c22d86c481ef03dc99985ff0c2a47548c540f78912062c35494a504c608240358617193901be03693c880b7061c12a80f700de13ac02d40ab892e10fc05542018c2e08022d1c34d121a4fec43885a50b4645023c7d22b257647f23c6c1cd0c46079490191f68f0b55945e3477b87e6094c6f4924921011cfe1a592cc8d8b4ac495d95168d4711741ab46958cc20e1c41b45f7887e17da345c2390cd70c1498383b88c8b033c1ae436b86d60464617464381fe1d9231fc1d30862079a299c7df18a50eee19382e88233046458941cb8daa08e4a9c417b8472469ca2483028233046460d408d82de023208cc53302f6072c1dd8119188a18fc10691f302a21ea40e9862718a6302428a843d0c86291c067865503d20acc4148ce3111a4b145f24643841a062c939856d1876495c625463f82f6072c1dd93ce8bdf0cec76c453382f6072c1dd8532882b327c20a4533890654b44f88415279d0eee66384870c361f5c38d80a513de55b20e5cc1b0396291c08c8c45019e58045ac41cb82f608440e58c530fba3144375938e83972d640bd8119188a1ea421e92850396189c2f783bb181231446c58be509962ef406995c31122225443f88310fb6) (q (ReplayFast.packedGroup 6 0x177c03c8151035e167c41184c1117613fc2fbc56d189d078e2b881e323be183421084590156125c2288ea704064524105844f1ff5080e2f292b30ea618520f1c0130c1a18a46228c0903c6108422c844517ca306c1a683eb0f52074c1ab823702ae2e548a48ab083c71dc430681e30026125c60484451d4e27bc60d8ab10f52074c22d83f50b8a0acc10186c50b7617a461d86cd0f621ebc3e7856d23de312c394862f0a32459435785f7172a12648fe833d00f2227463788e28bef4cec11c94ff028217da366c9ef1d4e4d742b6870d0e2e1c4c625921f26ce4cec4678b95114a47f2362c9ef25b5080e3b887d50326186c3aa86c904051a8e601825317111a6e1fa840916e51a56222960f0eae517499d95df02a2133c55b841d07ea194e60f8b9b187e074c31494428c2b00949ae85e525661d3490c89c512ca27544e78605869a17f60ab83568beb307c1558bc28b8b57144db817c818b188c06245a38c5e4dca2c6c53114810f3e0e681d31685023e25391048027004c0478492829b1dd42f686d529621e7c399814d23da0f3c96e4333868e3f92047c7df0026023c199858d088a168c0c787750bda188c24b8c1f009e4b1c904873d0d6230fc3c6815123da071c10b806d0ae21b4462445a3892e188c607914323ca39fc0a8889d024e47f4206458d8026023c5af4539a482529a093c1270bda57ec10b92148a3f1dcc3b7916485a7033c16944d98daa15bc3f9444f84aa2dcc1ff8bc687af2e6c6078c1f08b60fcc22743558a62422a047c33300260f5c05583550fbe2fac60f81d3068224bc04786cd187d0d563ef858313fa292c1058354885f074c37189b7085d0f5e3ef84d906661cdc0c586390026111464f951b0eea17b460f8a4b2a92074c9b28b9b24a2013c96394a724121cf43a786b1187e175c03b91f71f92054462491bf0ca6147c30883e707ca0d2cae088951062185430283d70ace1412274c2532101136619985ed0c72004c24b8c0f183e116c24684d90ef62e6a26cc497091a27f44fd96071496307c607845b088a062c2f6839509b2248c92881cb08a62f0cab1945889b31b549bb808902a219545f68bc288af1f7c624444f83a60d72169c2d303c110fe21892cb19210cce00987df087e2adc2228c0f183e1dd40e985cb0e7a471c99d8332888715c4556443f8fbe2adc6828c1e883b1f7c60743c387ea0fcc53d438784a60e166dd924920d5023e60f8beb011e303a0ecc01504cd07261c183e4830f1d84371408f8862061a042c18d010a0722043c14322ba023c043930d03b10e0e2e991d52b750d560c585ed242a13646804333983e2adc61f920d173503168fa8d9280270314009862306660e141aa8be902c210fc5ae841f18390d56062802523a6004c0628be9087e05843118c0d07d61d242d18c1c86670314009833306aa2d745f495d918390d56062802523a50cce062801306662d745f48b3d18190cce1c18013092e031422883550416160c3af900f0e922fa20ddc1cd188e1c246c340c583760e0c06280130c46307424b845d0682074c222811d0f520ccc244821716ba37f4095c0fb083e20ec0a8880f038201b409543338efa063c8f383e720560d2c128870d0e361094626889301fe217a0ddc01303760e142b88c1d16ba074c00987a9188e15b4199438580262922199c695189906ee1c180c5002658741058a48818b004c60680c516ba450c60e84311cfe22744fc89f50376125c24591fd03262e6432682450a710ab62b68c4c837703140098c0d16ba004c31181cd0566450c41b882b08862924a678571188d031622283830026188c1d48c0d183a074c3d4841d08ae2f041c38a49018a2e641f991fd06ba227406380cf111a311c213870705520c1418390d5075a1ee486b40c58c46004c2228383092e107482d8c0d183a1ea41d4845717820e1c52481d313ea062c2c1857904720ccc414882d1056223446a889f2b82109c254834b06a20f0c1e283c105520abc156855f032603140a89351077230f41c290ed0bae563489a96151899031611c855f183a1ea44f989f7031615e40628d2722be238c61e85d71b264dbc3f5874709d103160c5857903fa03142b3856b188e364c61e40c593ea18dc89a8c4d11c603fc28b85191e0a3c8c6688c4703761c1c062844f24b9157e32685398d9654e2199c23903a618fc6c380c7188e1c1c2b38305189a0aa407f84271126203c945812b06661326036825105390e1e0098c1d03a60e0c3118579041615c4693856d188e31341c38519113e238c8fe88291732530c915445783a61114ae1889524ca20c444f922b0dc647f40a88a491732082c9af441d883a0ce4159441d867a0d045cc8a490ae2024c11c820b177215b462382a7038230f462686b102a235aa1d4cc0d08b630721cac16f2c090e0e0098ab50706004c60e961b16b90e0e0098ab500260e0c24483948707125c1d4819723a6587430d83828753004c1cacc1d1a0a30321c0c6a318390de67f2849f1ff90cd610d961c85870ae4006824a85631df42448c8c844310743e940d59e7248dc84d40b184423ce2040c08f2791004e00980b0804703fc19a4013892e004c06a935d0e261c6c3b886370b06008c904949b257217b40c7951b01020e02011c7712412125c06a935d0e2e1c4c38d84212a5217b431b94c72bca) (ReplayFast.packedGroup 6 0x2234462842706260c341e885af0aad08de01187a906720acc19e843103a6118c55a818307ea27d44fc89f313ee08dc41489312782093c44988cb0ae2311c2b9856d187a31349b384e70a320c7c2a942af80da025c0d785df1879093e06387a90c52074cae0842706960d4415482af06220c4c18286f70e0a1f0439e923929da459478f8693294619e42b0423790f62234462842706220c4c18683d10b5e15b42ab8c4c84070ce4159833d173208e44fa89f903261d6436587050ae215cc2b687290d22311c61e9135189a1c34260851926ce139c4638d1d11c21ee470f40f7897a12fc32440678efa063c24483e90af6179c64e8caf02e6071c07b809900ce197a0fad5fb0472024ca5a414d85562f02093c77107ae1d5c3a68771004a4eda055d2d1080220f2011c023002602ac09381f5092e085c10185e5049e08dc1628335029a1f7c5f58b9b07fe0cca0a6c49702990cd62f292f90c52073422287df17d62adc12c8b9a846f111424b82170cc61c6c2288117046e3c4c1c68a2a849f080c2f281f5092e085c5968237892e4be4387420383ea111424b8217148e2d643ef8c530cc61c6c228811701f63c4a0fac77503ea0734aef9209148e27c44f78533187624d496d87ef156217543a7875500ea1fb407d94bf08122e520fad5df16b1049e05580230026080c12781cd046e11140fa846d083a0b140e684970c521f7c8f28beb02a256dc0939428858b1f7c52541f5aa52198c210844f0e3611640fa82c5068203ec7db42c5945a1944511424f846e11145ac89a5049e54a4331842108b20cd211bc237068e0de420e89cf05890de60e68465228620dc41583a506f20b162f286370ee2198c959929b05890e964b2891513890d1e11b85e5049e268c4d287710cc64acc162c3d7100108de222834716b1080e01184970156085c0098203046e1f7c62989f113de24d2101c4450fbe0b141a391df156e303c2368a4b0c522ff4101892c868f291c6048ab1030a450c1fa8bfd1072185462242c596b21d5c2f28497049e268c4d2877107ae4a5416242378bda1d5c0b9945d2c5607046e286528157008c11b8347079a104c3ef83a5015611140c78775039a17942bd849717d611a41e58b9b07fe0cf47db8107189e18d41c1849107cd10fe0a0827c88271f7c0118237068e0f340558c0f17d6481460f43d78bca1d4ca8543cd80460f3411b43a581560e941e683cb0fbe11140e68beb156e2e6c0ab84010c524b5403c8573187d0f36055824e8797179497c43a5849e11b41bcc7df17d63fc455b4347846e577c11b834700e31d5c0384347804608dc055875726760d1c24b8215091e0de21a3c69b0f95093e3ef8b5e8157179475391df068e02aca8d804f25ce4b1a055c4210cc61c6c24b84510156085497c8459074a07341278a8f16ce2f8c2049232874b299c5968b211682055c200833d0c5210fa1a3c49723be104a0fac44f178e2d9c0fa8be2866b179459b8b211346113c8fe8253113a21ec1e5834b10364a8a162d23b298d01c694b8070846f008c0098237088a2d645f281cd0fbe314c33184210e3611646258ff10cc22ac473f9529113a2e541ff9602846f008c0098445046e2d644f88c1b13de0b1455889350a650b1622f87a90c5227bc4f89405106e24cc3ef8c530fde4b6c3a787550f2e4864a8f4237892e30242228b5913e2306c4f787df08ca450c31487a908d6314c41b8e7f05521dc449a882b12662274a638ab10c7e1ebc1fa80c709520b1415982370e2e48648b28255848a0c1211bc9f113de306c3d483a482c7487c99d40238fbe008a038c7570b3d008e1e680230bca058c24b8a4b04aa08dc607947308a22fac97c8b9b068e01c211bcc1f0f52292c22283bd08b608dc5f583eb249e0bd6932889f2c6d09561e680230c52307c0e98163149611142f28ab704aa303caef8beb04b24be45cd4255983e0ef422d82370c0a2faa11bc629088a1a543ab8c492676033c5cd834707ad080eb098c4880471dc40b18445046e008c101818b0c8a0094306952926ba2fcc5e3844f06821c3438d81d30c5211741ae84a9087e301c067889d02a203fc60188c523ae1d946004203892e095419a845d0405095619a8bf2804708dc222877105ea062ca94864504aa0d04012842126ba1164386871b0952227442e888d0d8a0ef43d495c1249e0d140118be28d8b2ddc0118c1885eb0ef417a845b0407477c10180252bc6029217ac3bd088a275c55083f503060d0423184a9040622843ab882105ea495460a46458bca1d5c0b986452c55194e911879e846f058c11b860d145908de0b18a310f52074c4a88953088a0ef43299529126a288c12a93dd046d194e518845b077a254c3b891dd04051916a2e9470879b004c6298013088a306c1e6860d18110f360098163148e0d0431481d308b60f34558865307ea19121e6c0130f52074c4f789f1126a54a45f28b9504aa0f32329c013188a2ac40c183f508b6004c0b18a47068212a44508615904249543c3459fa8ba05ccb1591bf24461e6a0f1c0791829058e3ef81e30026314c31489fd13f6058c27fc18b0787082c9bc4163983e179455b83c317d64a0c2008157105220b443d882102c6303c3ba9549087e0cf49b18b9a82c7116c0b143c3956e1114aef8757083a4cec1e181830bca15cc5cd8c3f0ca6)))) (q (q (ReplayFast.packedGroup 6 0x154e09980b703fa46b2267c06d053a1b5429584cf09ab135429dd03120b2140618f8f1c89ab0afc26b84d509ff047409f8f130a023f9a272c1230a01135e0179121220e436c7a68675094e135a26ac02f057e06c433d85a509aa125c25780f309fe135c6e090df1b7e1ee427290e289ff337c66e8f510f723d54272d0ed22ae0ecc97e8595072513560d886f1057e08cc42487ff0cf600bc05b84ff00aa135479584e500f6140486781a3225e3e4a280c67b005e0c7c97884a722191396036812321be3f9c0fd87b921c643b4272915689ab00bc26a44ff83621bc40368f391ea63d4418e87b91e963d547898f2b21da455c0fd84e5914e086a26bc12325e11356198831f0246446c24f92f08663438419890d8899f1b540d880b7026601948dd81110bf252b401c44a380ba128a25ec061053212f2260c8ad116512fe2859182897b00fc09e8c96895300dc16f8531047e45f406e44a3826e027a249cb09020e2afa247cbfb04a62df21e1c6d7078511b62368c3508fe2fea244c2ab14a1034607f8b0901a22b82231c07308c5088638d822088d31bc4abb44678a02307a232c46501f6041c51b4465942e03fc5a3446380ea2e0a22eca0300ee2aa2227d1c1057905360a68c1c87270c0c65a91a923310e2626b838905820e4a222c03f2c5d10c601f8e16885f0afc22a441d933e0e0a20ac20d03164762209cd87182d1006298911e87ff553c75e43f382a205641f5d4fd02310206005823b01010fa620183ef16e50b4e0ac82d2861f179c0c7830f0b321de439983e287af120ca96863908290f362468bd917fe304c237921a87971dfc25143c384720a821d4c23d0abd0e463418390874f08e43838304874b3a0c08f8f38871b0aac60b4381867202cc9e2829c86f31c943e9436f84720a7a1b5c73d03850d7667b832b26cd0d46382824519690d3e03a807714dd091e1238cb084ab0dd412a4347874248b2118c02f046108fe298823e867304bc69c4335874e3ec2199c6230b150bd638b87130e36029433242c588e22f2a157c0bd1ebd095613c8bdc837718a46d241b39d4a57a40918e4481eb475c1d784ce819717cc14f40138fc2004a055c0ff16a9019e03a812c80471c4432140138046125c01c802300ce0abc1998c1d086202ac0098c510bce03d44fc89f5092e032c5ae848b0376064c3ac9234819703d41a08023066630740e984310156004c62885e70316032c62382551b0d032e01180f5068202ac0c582c5187a019c1d48c1d0c521ea42178bc1181a0abc1b783330862004c62889f713e6067417a922b0c7e032c06481b3113a228c446805b2b820d3c34341b393f227d42f3862b0366064c91a87512432166c383818b181a18dc2bd91fd173254ac0e3808903f2159c39486a10a7613c439a42f58046307431480f50f52019c1d4842f17821c1c19980ab002631442f384d50316303415781d3086227e44fa88291056223444f95c1084e47f41a582a917324ba40e380890472009c0708304858b008c03383a9181a0ccc3148c1d03a610c407a801318a202ac8eb9351188e2e6406783f306b9019e157801300463144055849701ea0474969821700ce4a22157c023183a1ea421880f517d20abc60683a9058a0fac17a42af804a18dc1998023183a074c21880ab002631442f3857b01ea1df464e82af1b0e311c315923523ae50e42cd937f0e66159c29d824909e2574430e801509120772199c023092e00e40118c1d0f52004c62880ab02e62fa43148151245620a444682c5004a0aba162c023183a30341d4924e855f20a473f8023183a074c07a8dfd23a62d7212ac82f101e4eca127d27f083d03d60118a4904aa008c055801318a2307407a824f16ba074c2f3857b092e00e43be8c9d004a13942b694671899095601180ab0026314407a818f0bce05cc23392d2849f063c4fa89f9078503d60118c1d08ba10c40e9801318a202ac606824f16ba450c41b8e7f24ca22748fe8b99181a4814ae18be901ea2f02127c0ab0026008c62889f513f213fa11bc18b26f107d639e948081eb05cc2f381f4815702ac01184928157008c07a8b5d156a125c10a84450c8e39fc44e8837126649944158469039a08dc05584a917d210245cc8c1d1fce18a43d492d727825704229842702a2031c1a58239055219aa11bc023156a125c07a821516ba111460e84a700460ce45e0833d1732191c41b9265105611a40e68ff10f524f045f48427018e08e41548313060a1c8c8004203a4ba4afa07ac02301ea0d041018a4881eb008c07a8445092e12244fa89f900260dac60e845d21b2114422986b50e0a1d6487287b921d1080e01180f50c521224009836b093e474c60e87a5004a074c10140f580462ad4009836b181a0fd40c1846301ea29241a08c1d03a610c4254889f114220ac4108d8724aa311c61e94cd23ad03d60118ab501ea2fa48218157070103d60118ab5181a0fd460e843108c603d4254889d111a074c31487a9084e227446285710ae615b46238c3d189a39dc28c84e70656154a086c70504a903d6011833905660cf45cc823906de307421881d3181a118c55a818307ea004c1b586290f52080c11b80f5021a07f489a8c4d049e207441482af2782031c2b88573188e30f428c84e729a6231c464926511c221fc21385a92b91093e3d481d310f6) (q (ReplayFast.packedGroup 6 0xd5410985ed058a1e549558249004e06348ad91be858b00a4394804d0ace096c11280a52b720b6c25784b70daa2fd417783550ae2084c027849484b700a43948683009a15c42b7856704b612bc1a086db0d4a0b121aac1fd06390d0614b82c5893e121c08b84a884b701342b88a1106822c1211fc7b1247650bc12d848a809b01343944177830a0b1203ec02b00f9052e3d0879b0bca1a341d88762815b16ec2de86af2741026e05e949c80bf017c04d81b7096d0136014804d166255ac081829b00861a0c11280ad02960504671414b8a26128c07b809f014612dc031805f037e15d429185630c26456c92084ac815b00a42b2804d0536010c3418307044a02b40a080dd84462c12056c513094603dc04f80630b92144c97580f70aea1b4401c406b9daa0d54847404d80d6037401485650d0608fc1128ea7060e15cc8c186512b722c2c46c8a5d0ada030c08e80ad095e12dc1078615009a55a412581030d4218b40bb801d0b02052c30e86f105791a86aef84948cbf1a0caca82630016005cab4824b03ba0af408186f10c3a00160028caa8ca31a0c36d8dc70d4a55dc25440dd805201ac2b98ea7047e089406e85c9ab720b6e2e48b0481bb00a434186db0d4a2c143288646815b3bb416d8e91221a442c677910700560374339880910a202b230ac61503461b3230acfa91d6214c47d3423f80520a5c035823f0b5f12dc09c84a98c2a16bc848449fa83e2c5a11fc029052e08fc2538b04847f443418c907e80d701ac285806b09e6127c2b2823f0e1212a41458a0480d700a48c1849f0aca1a842ba8565060e127c38486c10cbe3da4131806b2352158a384c4fd1ed21a52350d1830d061b6c35286950cbf281432f828b0e111a5634a8e9f063239d211fce491d3a3a7c3508e99047e1b7c2988673115912a6776910b0952441a384d07f19de09d450f46d183261f4c2348220893f1b5424f46cd9c923a742988e988d8b129c677449f8052159424f83068d2b0494343cefd06323b5227ec6951c920484729449f8dae460c27e8297093e1b1411c8a112ac61a1a362d1572aee1a1c50846798b1e174a24fc6790f16127c50944fd9dda3a446778125141d0c1e18384fc8d4357fc724469bab42292234ac123024a3aaa343c93f0c2a19ee0928e9e8cf344b418c9092893f00cc3dc81251df5023e24f808e8cd71e6c9ae87710f5e391a330c09f014617b48ad45658aca00a469a813306391946328865f9cea194e1398e908ca309d4324c28b20fd08660fe82188c8f1f845cc446388c629da322ce7b061a39d2321c1231ccd18163f08a48851f0a3c74d828b22110a3e147828d1d211596014804928da03ac059831c8a7f39ec1888e52899f3d1418890aa863b14fc18983111ea50a0685b83111e9d00a601482812062133c18e906d04da433a267c4cf05021814669431d899e018418e8cd3007e0a046df8dc1005209a40d880b70452026c04f85eb0aca0294013818923aa184218ec4cf0502334c3028cd3063a133a301d0dd050e433a267c281206200a47418285219d0a060148cd30502190c26790190ac309cc82344cf84fe180a140c029050239bc1459046850300a4140827f1d2100a626780291d06158415f8cd3199206c2302c13b1fcd158666984cf00523a0c01f90df21c21b7c81881b1016e04f407585538cea149c2a086fb22e6436a18ec03f0ac107fe18e90888053133c66980290a4e15040ff912920b2181474f91230cea0acc119884b10a2226c31d81151ea6012c89386b70f22443208accd30362159c08a41ff99a6133c0d881ff057e154c6648e6e8aa70afc66981b105b2332474e41ff99a600a42a184cf036202dc15980e50aa635446a78e6f063a41440ff8f1d065e4064321c4bd0e5107fe0ff93488aa700a426780ec82cf36d4487884504660c6484540ed8a4e334c2a080ed056606c43948567097a185408ac0e500ba0452076ce9d1d3245cc6da4029899e06c466980b700523a7c01f813d01d5012e25e8317212100a62678cd3005204fc09e8e668053133c0d88cd3016e03b415f80eb0052011c01f804b1cde3a7472e8e99164e19d4423884b102e214444d8db5063a3a5c18c8e7501e63a3c1bf814702ce130c68b8e9b0b3e154c73340ed856603b401f863f9cde0b6474e4615863214ea2cfc4bd0a030c7c72944cf8362334c26785010a4e40c486f90e10dbe166415f8c5c8b3319d4a4789bc8a03166415986050c2a1404159831f0b3d1856ab181b08b33133c66985430a82149c0d880b7057e03941c9912920b219d44de884b10a21bec36e82bc89cb13947a943938362334c05b85991aa2353c18c831f063a406478e839320a1166615f81b119a602dc0178b271096214418c831f063a16646da8e091c16423c88c8393a93a07fe0ff8392899f1ca42678cd28c0b44a416c9058899f133c0d8859721c20cbc79c832d21b2154c7f345978b2e0c642d7c3171ea5165e0d88319062a446c2a9900c89af135c80c44cf899e16bc2cb80ee8b5f133c2d482b305b203bc09f900a8b533c047f3459f9e720b647a844d7a0da0b6484744cf899e155c26b858a8b333d347a98f510cf62ae22c5d06d212214ee18f8f2689af14ec15f84d689ff1ee487144d78d4a098c29584d709fe002c2b0d4490361155e0d88f6920da424418e90891f9a) (ReplayFast.packedGroup 6 0xed419345938e36029438b871324ba48ec9c89407076a045c8d54493a1ba09ec8674327a0da094c57c40d18052127c3c3878d00d636fc86f8dc102d20c9c77283070f46034406b823b8d1a13fa06bc71b014a1c5c389923b27220af48d49423003a030411c83650c3a53b4315875e81a31c6c69e8f390e4a437433480a90aea13cc11d868f047a436c06880d684771c6c05287170e2636fc6e0925d24764e44a03823b057a508c249862d003a08e4298836521b6164ca76432785a21c2484d871b014a1c5c39685430ade14f439a8f3923560c9c86c8e19090e1f3c3cf473580921c6c052927526f6121c11e81928e5b012407780eb047a0054059939104ce46aa1bfc37f1f250a86669813d054107be713872d03dd16961408791099d113e0df81b70ba505a611282290361037e69e870909f9037609f8ce280d7113c06e816900521e1c0358363021501ae3c380dd01be113c01485730ada15c48c1806b05a20c1a035cad50e12288403543638e4a00a2035c571161633bc139806a81bf113c06e816900520b6c2d280df0217089475387170e361c4c31b879b232e1cd490f81270b6e0c1c012874c81bf089475387170e361dc438986370d9247bc0c9923b0afe037c333874c81bf089475387170d9248ec8f78713060e1cd42fd8bf529da4c941b183b50916037c085852e8e9b15c4316823a8ccf1d348ed45a585b600a438985a4889f03740b4856d014a1b54014844f096e4cec8c0813f02821dfc1838cbd0d1a1bbc3548a212722483c13345cf860e04cc297444f81ba05a416d80290e2e15b405287130daa15cc2b885a5044a058c01291830c6e4cec093868d251a18b411d8307027e04cc09e82230a7e32a414084fb160508ee061844e81bb173c0b480dd095e12dc11d8643aa52199a11dc1690daa037425b87af005212bc3bf8a1106760acc11d82390ef61ecc18386ef0e3e159c2b594471616460c27e8737052a190a3d9c4b70daa1c243d9856f0ace150481e852f19520a54140853f09f62c1a3d9c0eb03b21e923d7d4ad0f5b4b1c10947a580921c24075843f816614ba06ec16905b654a410d80dc82d31e940b4878d0052127c56a84b71c320ed4392843e8f4b05a42e7cad5067e28420b4c78d0f0e00a40b483070b9e127c3d1c5730cf33a9c38b871b0c6e1bbc1128dd7095e12dc70c87d10f9e084415e91a92846005400e80c1047208f40cd84f106ca0bd4a76857f0ebe19e430e45cf8052127c38d80a50f0e05a418386ef0c6e1e341128e19095e12dc15e91a928461f3c2438213003a030411c823d06ca0bd4a76857f0ebe187431585950b261c942e7857482d31e3416887870f1a127c25b84af090e084c01487d11c321c5c39287a3013217ac152816912391e8e0148725096e12bc243871b207a1f3c70c87091c2a150c29e852f0f3f1c5c3848049044a099c00a8017278a05940ee85b90d3d1e6611286a1047a1a7a3c6c35b16091e1e014877f83621ce637785a48a3b0a94257851d096d0ede3d9916d24e21ce41db939a8ef7392c3cd47619f9a0c5c78946438c863d442988eaa8c2b1854677475b8bd249423a9cc21098630ba3a3cf4d062e422a387c68d24811b166699183060e1bbc2058575288e1c64112870f0f361a34332874d0d8a30846178a3909861cde77b81211e9911962328f128e6b089490f93e08e1f27f43ef89e08e130bbc9dd46d188624b1c26646af8f223a8a302c60514711a8676b88f68d3f1c6c05287170e2618dc17a925d247615fc5d846518d5201fa297c52f1e620c3479346479c160b1c6ce464382420c5c76a452f862214ba000ce09058e00022e4c28f099e0a04253879116fd16ee34f86830db5160678e8f4106fe3c1a266c29f0d5254e2256c6431e2510c621882a6894714c486d4341852209ec741906d058b010c63e404d8a6212fc86d4029809a438401482250e520d0425185670ae20294adc8a1105b612b477286d30daa36fc6e084b7095e40f479c811f1d06010cab580a3013e06fc0dc801722b61e5416244ad8d821b545fa82ef21360cac79c918b049241b2251c029009a437c39484bf21b61334014804d068243843948225009234d484d84572b720b6c25b813f095a03aa22bc0211d4e03aa205c457184d0d061a085710ade159c01487290d060134870840b096e12bc25186db0d4a41b42b2d03d06d909265fa82ef0491128e14b906d093e121c08b836c8817013486780290e5243842058683044a0a5c251906c868301340148729097e436c86f8341099b3b942988b0a86830d0425b804d005243840248d35027e03ac84d84ad81660cac79c434186820134867840b960a191c2058b16868300a43948683009a437c87086df04d21b5c14d8297219e460c741906d21b61a6433984ad1dca14c4586878b0682438a256cd350491128e16d8b0520b6064c111800906db0cbc79c4341806212e410f8335218a0f04690884f115623a4266872b0b061d6a12dc64716f90926192909a809b01342b88729005208942b380a504b656e43608a1105b61b542b784b7095e092481e84fd00862cc4ab580a300be027c28281b9037e040c00b82c50f2a00142e942c5a572013c1db876f06d909263948029044a01342b380a504b656e434186c105b612bc25b86d50ae215bc02485fb17ea040c07082ef1912))) (q (ReplayFast.packedGroup 6 0x11e3928046805f41b484784d7005e4062023c04720da03b42d78279008e41b40b3818d04f2011c73a816720da124c836908f04f241fc3dc9093066a4aac83d8f8106ea068c51192ab1f020cd483d8147024604947938ed501663b3c024908b01d619cc293856f2b3a160c7ec4167a122423c8368cd309ae4064295858b02ce149c2ab40ed84f205a40108013066209e412d40478e4a011a073c4870819011e073827902d2008402380ed1d4e15c4adc83bf11b229dc31485af0042437c74190e1065a433c25b83930346083c772892d009a2c72076c04701ce09e4076818d84f2008400981690662288c34a84af08b212dc063804917ea0db4177812306aa084c0c6815103c220a473f85a7164106368df818d031210fc01380eb0ace0292076c021002605a41988e8321c20cb486c8021096e09247728a23023e033c79c903d0ace2e22023c0e704f205a466980471d4e04fcadc84b7077d011e13c80e70042004c0b48331008e12dc25780ed046a285410e423599a610442cb421d86323d4a076ccd3036202dc31f80ed043a03aa023ccd31d06095486f90310cea06c466980210026433c11a804709fd0cc64d795b9077d039e07383310e4a124e13c85af04b5039e392833104f2039c34a8a2281cf0cc4073827900922fd4177825b095e12dc29780b301d610462b3903c86db2fd4177864486630db407390df04f215c41c983311dc90e4e0998d35229d0db607382790e4a438419690d904b612dc1248ee506da159c2b2436da1be0cc60268b888573334c2b8859684ff1f745cd4255a1c204cc1b640e784f2334c12d84b7027e039a017c02f25c5039e13f81b104aa1ce466981b1016e039c07782b90ade371a10ec317043a394a12ac27f04b6334c0d880b701d603a4198825507170afc29384b7095e334c29585430ace0e4c81e905909ca448a198ccd3036202dc07482bf01d609fc12a80ed9cde03b474f40e799a6039c2cb427f8362334c86f8e83219e096c25b84ff21be40c433a80210026011c09f823484ab1bbca3a4235816e03ac0748527057e166436f915121c1011e017800f008e3e4c0d1838b046a210442382551112431420887332c4d09ee3ca87970a0e198213cc27b04f209fc0a08fcc84ff09e483686491ce909e613c827b04fe09cc0a08ffa851b050425b427f82823f9a13dc27f04f60cc473a80431af235d4836908f20fe0a3484684930da619843ca850e892709fc13d83311cea41fc836828d09264232287c7b92125124e34180431af235d428980a3013e4bac7e68063089d0cc613d864920d909ee13f8331092609e413d827704e6010c25b8de51bce4424ab586d30146198403881b90f2a04642878fa1221e161c883427b9b7e370413c8043096e433c13d90dd2ad61b4c051866100e206e43ca81190a1e36c2249c33104fe09e4249873504e6158418347879dfe04847aa4561855e0c5c7a2449384fe158413b827322122fd4177830d21550cc613f802100261e1c13c87a3066209dc139910900861b4c04f805d1dda3d140908a3886630c1c13c8169092636fc6e080430d061b4c04f8661003601743ba877124823ce4377848d06611e8e3c3827f04f21e8c13b827322122fd436982ef1b5a14ba3d1c49317ea1b4c1778dad23551e1e13f82790f0e09dc139910900861a0c598956b0a26040c051809f25d6018c6f2844f1ff51e1e13c8735892636fc6e080430d06144c051809f25d6018c329c44f1fcd1586867827b21ba1c9412490e084f309e413a865284f33a0c13c90ce84ff1584836901904fe41fa2b0c7350ac240c239ac26d04d6433a03ec05700f91cc63b88cd909dd1cb62f285e910311c662988c26856b144c1cb41d98d56076415a44ef8f4217a405144dd89de308226dc4dd09b6002c32682628cdf449c1958f4e85131a5c1184287a21208c47484285850a41547378291208d0a161448285050e3a6a144d10905123a4212fc26104be1934005824a8a6714cc617446988d24d72328c25f04c2005463c4619aa6a1f4a306d5350fad148e2e685228ab7494413344ef8fbe30fa1b8c4ef04ce186435587d2846319bc144930904610d8e73d8e9f0656394a1a0c1a50c6e40ac3ec85bd24910c8e6d6856b2b0d03463a984c30a6501ae62487dd188d00a60248d3501d6426c05983231e710086068806b1b7e37040b4802906e200843bf84a306c60d02251c7170e261c6c05284b702c64cec2578025024e190c09f874d060d008603580290f0e008456a836321ba433c13d829120da194474140218f0e0dc4068806b21be05a401484b7267612bc34680211dca0c1c377868f0ab6460c2518b0a8ab715c42b3860c80431e1c068837126761a3425784b700d636fc6e081690052012409f860d0e321c542b3855b004203aa306ca11207a3ce407f8b0e8ab7490438f86650ace156c39886670c5a57bc30e437185b60d8c3c3860d068301ac86e80d100521c5c38981690e3602943b890cf0f36526c0858127243e4aaca87834106e22b12306c78700d60b6c06880290e2e1c4c0b4871b014a54a40b182150c1a54a4867933b024e543c0bc837115d2294c1fa8aec842b08547f346d18eb615ac38f468f96ae15ac0529240874b1b449ca84cc864f0e9477240d18f0e03443c6806b21be05a4014849f0e36029456a823b2722) (q (ReplayFast.packedGroup 6 0x13f434d863709520c5c66e80d6817305a4669868305360c1c6e08dbf1d063b9479c811f0d36035c0ef40b5816a00040148cd3053613f436b86c30d0605a4392857501ee1a6c6f5958d0a464dd205acf390e4a077a000c07d01da15dc076802901d20a7c00082ef1991000603e802901da03a414f80f10002038428e80e68003150c2b78029096e1ca401f82b306724f148d58015016a0004323809d0172458ca7c84af0e521f3c1db40e9807e01f40148269053606c405b82af282a03a415f87250952052e86f903121c21b7c2a940ed80520a940a5857101da092413fc0b705de4f12124c72504620c6411dc30d217508c684d832521c1052e03e84b7027e052a0cacbe907fa2a3a0a5c0ed1a6a012411880ea822b37ac3e940c18c3a03048a840f19a6a512c073407d804200a413480f1060e334c08a857302961e0c36a87290ae2460c03e8141026e1d847f3407d823a004c124823b04fe04e427182bf0692218c482917b0ffa0a8403e81950572447c34b86690d6d0ae6a97900885433a6c74c86970cda1ada0a5c11501e2334c01080130052052c14d8571028204dca4387610541052e014814b054909fe11d801304fe1d1c1a4803710c621843fe8803072601f427d91252a823d3a13fc2df062e3d4211dcef91df6392411d8ef6829704542b881150e4a052c09c88b6829703c408a857319a6460c39284a90042004c86f8ee50e32436a08ac0f119a60c1c0b480210052045439486ef04fe09bc15c933b0d1a052c2b380a524824d9410d8fe7062a0954196c1211e25052e66982b926761a34394830704de1bbc010801302d2521c1968315029649044a780cf13b1052e904814a865b008400990df1dca436c29889d924823f9c9b2821a85731ca4183826f0042004c15c8567065a181418a81211e9e3d143c88c32865b433c86e8f390f2228ec07f8c2c8573334c0108013290e0a8415c83150242033c7a78f450f2230a218ac3171d550ae651a8a3b19de1e4489284011df10a8686f90cf21ba3b9435790da84ff045415a4255802628e20a5c7291c2a1b1208ac0f100521b54669829b0e4a045434a8604822b4384196832f04fd03c608a80f102960bbc09980e68297045401482a1022a1c9415c825481e3052c08a80f105b315c469a40f18296012408a82310ae203c2118c0b301cd052e08a81b10ae24eec15c85a8822b045413c814b057e0bbc118828981ce511cac34231809208c407380b31d9e03ac29382c3062a0c3414442c3a1be426c86e90db0cd21b84260414b822a09e402480e926f6052a15ac2a5005109e614f8028822b05a401486cb0daa0454024818d05de08d405980eb20b600e46f5872504af1f4ca88925c846b00a4024818d05de039a118ce83061a39ea0c6c38101d2052e05b80e6822b06c405b80ed007e50540748725022a051c7a8831721bd051e01486d520b605a401c8deb057e1b2c13481150fa6497436e84a90aa623920a2d0c506fe40c2076c29d0051037e2568fe6808f13eca7988b2805300a41b6828d01be011c014873101be1ca4023802902d203b402181450dde1b44051809f2936006c387879a828b0c1c19180e681db1ca466981b1016e5054377856f0ace028c38f87732935037e39280de81cf14bc8d540df808e00a413c81690042004c198828d0da60ad405184b7041a4d24058c4a90161011e023827904b6039c25740578086389a023c279043900be6e08dbf0ca500a6076804704f2008400982350f0600a408e85730ae2037c0a280570b9e423c73a908d005e1c248c18ed5211613ec2988b80828b042c3bf405784f2011c07682350f0600a408e85730ae2037c1b688d90ada00840098a77061a0c5c0a29183028e015c2e786ef0e121c7c32686590d261dcc161814b057e0d2443186a704ae0ef430a86a2828f39ec69e8e52828b334c099813f1e25037e8368e8321ba092434b918305b100a61b68279008e03b411a878302d2051438d877f014a051c01480df211e39d4846908b09f61af448188ab116654bc29387a51da9037e186831501be288a014d06d005209220a3c7e90e5a4b6a0a2c36d04f2011c07682350f06288c01481451cea04940918ed51e4e511c08b942d10160a8c2b78462828b0c3418a8145046204941448709028e063477a42898a5e3f5c0b390b284630c5c18691551cf6394c0b38146828b0c5419d81b105121bbc0a3944702ce1c7c8aa9051222e1a4c11840298f06437c8368e8321ba1a5c33486b7120623bc16c80290e123b9408f8fe71e72059c2574029a1be4374334906d060e426c8d580290dc2511c022852702890b6666981b120624eec15f823085130e4c0918f1d1e9e3d4416c828887270c5c729436d84f200840098b7c86ab3f5c00490b284ff3f9c79c800921b108d602380ed04f2096c10e82350ae615c43bf918304fe422c73a908d09f62e0a13fc11d04920c5c18a80e7096604e47a540e7890a039a124d0df1d06437486d823b8cd213ec018857c846b03b413c821d0e36011c12d8a23046a41b473a908d024604947938ed51d9e50b484582a309f615bc5c142358efe08d4186831501bf037c85991550e12049477a40df890e49d406f852e846b05a486f823b0e3602940c98593090e34f42a48f38843b09fc5cc418d89fa059ea23903c828f34f425640ed8e52) (ReplayFast.packedGroup 6 0x1844131826105e6002c00a80170f8606c418380a90ae615c409f858501c2091408585c9042a17c40e040e18d52098c00a871b0e26149400b94a504c21f0c0ee877d00160294113824d0cca48ec34f83610b721cec31640a9842e1192026c001007652943548021002601341838a210c2215b4054404d800200ec354804d1442098c2b3856d05450136000803b294a1aa40d88049009a15b42b985712306098438f864f049a00e426e840b2bbe034465440d9a1b613ec86e404d800200eca5286a90042004c30882630546013404f40af8e4a00ee01080130002089c39486a50076334c14b8683017202bc2b985710db612fc19880bd15a22e4400595692bbe102c3a98cef0d9a0a2c86d40bd852e1a9434186db029e55ac0a08ea923da0ec402740af8002334c14b8f690042004c02c80a980a628e202cc2970a26010c707403b80021ca4113852b097a01640548ea70ae204cc69a80af2bae00ec1348deb28ae4f242c280b789aa01f201dc0a90e52000405780b90cfe04fc01d40af8e5203e439480af015204cc09f8573000212f435280210026089c36d833117224bec26e8aa500f23a0c2808e9e8153016405b80010e5212f413f80a9017a03642fc938681b3000439480bd00b209fc25e86cb0daa02a40d2822701ee37ac0c994571a6e1f4c2de85cd24ba4f2437982a31c6218142a1891f01bd02f605480010e5212f41138f6901ee575c30280df042e1f0c5c840b99ed203dc35282272476515c5c840a98e5203e439480010042004c054804d05462b42057c6c9007101362b783bf009a28e2054cf6900fb12f4741859f1d3d01660008729097a1a940108013044e06c414b80490d0655a464482c900b23a9c2b9813f02661b6cadc833109ba01f45528079013f14fc741407da5f617b49a7892080b31ca400081b1052e0124341805900fa02942b3845680fb1a94113923b04ae515c151849a80b31ca40d88001052e12f4352802100262b448c582a3147215bc1df84dd00ee0d8a026c07709b9012e96384ee807f010c03082c52b52027a01ed4970f4100a69638e4f04cd000e005962c800300a4134802100260004847906d00061e0c01f803d211a0a9414f804b060e3b5415782df1e4e013444b404b853e0a9402584b6807f000c3c18001211e41b40108013005209a401f830719a63b5416f803d211a013444b83491e4e049473a8fcd04de00240ff9090809b19a402c403f807e00f409e804d04f100fe15a803d80061b5401440038002423c8368021002600a4134803d007e0c1c6698ed505be000c846866900fa41fc15787911e4e225c02cc86310c2241447786bd0d6e13cc02c863a80fb0004014803f054a000e847906d1daa0b7c6698d731aee00840098269053639d483f81250692218c43087fd1006000c29880590a16422a001c02b01b2000c0e880af0c521edc03d8601034620cc0f2404b827609fc07380b30a3900fe01e8029007e012c09e829f009b09fc144404b800241b4014829b03620abc79387250a76012a01fc029054a00f4014829d096e04fc000906d04fe419c3928313212100f6000906d211e00840098029009a00f41838cd31daa0a6c846872920fe09bc3c88f27024228ec2b9857100b230a201ec04d0002423c8368021002600a401e908d027a09e403e907f20ce1e4416382b304723f345eb821b29f23e041c7837521260cd483d403d809a00fc000908f20da0084009802904d20a6c36586d72032135c33a82b30152047407292f109be00f484540a9800200a4026829b09ae0acc0d880b7007e423c0758725028d0136014804d054901f669a857104fd01360008e75211e41b40108013005201346698ed5024a1b5c02c8c270ae2181202cc5270a62460c845404d80521b2c0b4829d009201340598725026609fc075818d0ace08e40528039004a095a026c00120da3c9c11a831105b2419a000c00100fa0a3401482a500fa12dc00081390e4a12a40ef8f38800301f4014804d0002334c183816900b2010c14d879b0d1a12dc3d784af0c861ca4377868f092a0834167809c80b300a465e804d809a000418380290e5202e402680a90ace000418387290dde334c03e8169004200a405e84b7095e016418a80e10242033466f8f5119ba0acc11e91a701ae1c7c9bf87b90f0d038634d86370e2e121c3e883170a0a084c66e844e80b30c1c13490df219e437479c86970f2219a402c86b71202213498183bd078243148a8801d2846469c1b240bd809a0ad2054c001060e01343948029015202e613782a4815301340008cd300fa008401482a5290e12dc05483150172033c0908f4f1e8a1e4462340b9862e02d67a78f511e8a3d343c8858c8153087c13490df219e43747728f3921b61a5c3c8866900b202a425c80370a623abc35b8a41056603fc480890301f6469c62187e311562d445f0856b039e23e4106814880a713f4193404d80fa12bc25b80b5207a159c0008307016a02f403e8cd3005212dc25781fd0222014c79f86d7053600848c1804d01720c6439286872252448c2988a3e81731c9434a404d8dae334c8c1829b043e09a486f8e831dca436c026802b097219cc39290e10d321b7c51f80c9019a0acc37d91a7121621343f1864b1a421cac1a983bd06d2431205ac02900fa0004669868305360c1c0b480b50172))))) (q (q (q (ReplayFast.packedGroup 6 0xc201ac0d51d4e09a408e804d044e000415f87050dfe1c1c03f82950532025c75c813d028212dc111803501ca49743e9923b0d26309c6108035098a030c43183491fcd030e42289050182030ca4586b70f22411a072c7070072102c28f90450ea500d677b9053223e00d486d407f80020354026807f05ee00c203fc707057e09a408e87270ae60a9c8c182f101be01fc253910d062642aa03fc269023a075c14b85732306037c1a48863120a1ff403f836301ca039c33684fb1a2e55447a940e7a2460c4c85a40e58cde42da01ac0352835038602a84ea81bb083c70c840c816302c44c040db825e561a06bcaa507fa2fea026c04d01ab1c8c00040c3a0aa08cc88f40c19d9a08cc77b40bd841e2b543148b212622073441b882b03ca055c0ac8b67233a0462058c01313b90136026800122de02c2034c67d00d102e61a684d0816f0bc40d040b5802a4f1a057c00f06c902a61968fe6807b010c01e40a78daa267204fc2390049026e33d8efc80ff3bf476d832b1d550136026807f0476424203fc31305b9012602482fd01664ca2031c575013a4d140319465044101ee393800080d3497408a40598e16015634295b0809b08c4836400b8262002a023c1d90c3100ee0a2831f0b0100de1ff8fe680630c7406a402b8d4a1aac727802196ae10c2005c06503fa49ea003c28f21ba433c1488e828007180c81840018002089c003800b000600841838cd329520bcc2b9856d2846288411e869f0cf216dc2514021800e0b44001c00100161aa400382270076016425b84af00060c1ca5486ef284608f40108567014a288433286430afe035a010c03b00b20004003800b095e000c1839423047a01343548227004212eca448e710a1215ac2bd8a2127221f4448e40218002001c005803b00b212bc001830728460afc14a804d096e059c02982690042004c06f834910c2200c0158e491ca63a6436680372a7d00ae010801300b209a401d8001052a013400384af001612dc0b3800300a60c1ca1182bf01be0d2443187fd0d52039401584b7295a1ebc109819d00f6015405a8eaa805700c40158ef68007013400380010076016425784b702ce0a54134827f00063864a5687af00d2149c2a0869b006632a414085a5008e14fa034c007000200ec02c84b7000652b4109819d095e01343d78e19077a012413f80c702ce0a541348021002603bc07582bf014e18a434d8033099e169429f8417079e048c44181e71ea23cc442a88292b4e39fc9ce8b5c80673ce486e90cf01f61e445ae4003807609fc026800700020164257800b096e059c14a82690d52099c00182a3057e08e4293856f0ace14f42a085430066121c012879e806701a4140871f00661e0c29f8047194d01a61618e828067455c654803305860a042d2804680b3000400586a900b20b541834059809a000400586a904c60a8c2a185670006005c00a8261007601fc0248007096e3864a5687af0e3e0774327824d020608748b1828f1b7d013601d800100161aa414b82d5060e00ec000829717ea17ec081800b000e12dc25783b5104a121424183dd07b60f54109804d237e4aac95c404d8b76087434d85eb067e36fc0e4403b8efe002e00380010e521a9401d82970d060164026856d0ae615c405e86db11b201a418381430186083c00082970d061a94aca84af15a22e44005801707ba55a412581dd057a477408186f10c5a51a432f93f080d32fd406e85fa80b30a5c7b4404d80021ca401d80590d060a5c003804d017209fc0298683052e1a9425b8ad1172201a4a56821301361b6c02792ab237d026e369869a809b00ec3948001052e0c1c5fa85fb02061a0c11386a51912001c25b84af15a22e4403482a3295a0f741ea81c90ade084c2f686da8077001c66982d10362001c000803b096e12bc026807d83fa026a026ccd303623174134804d19a61ca415f807c809b1ca436a826919a614ac05b80ee80771ca40008f6919a6001c5688b9100d2000c15182bf0ade00ec25b8775295a084c2f6804d00fb01f41c5814a809b107406d8dbe807706c46e39474800f0004113803b0d52013407086370e361c4c05280a90ae615c400386a10186027c3cc823d0b6e48ec0c980f3018253b42c7874c813f02bc054804d19a604f41534007815e02a42b88573023a00ec070871b014a1c4c026826900021aa40108013044e06c418382950092460c78c80df05021694003816326764fa415f809f0692218c48286bd09f6329a003c0071951037e06f8e82800f0a042d280070a7d037e79c90cf21b643743c882e2815300ec070871b00021aa4010801301be34f405487c301cb0b3c13340df8076038438d80a5009a000435480210026089c0d88307052a012478c80a90f86099c00a8003054605942b7853d0a8648ec0c9869f0b7207e406f825481c3013405780010076008400980e10ada15cc2b88a2103620c1c14a91831e3204fc01c840b19521d4c2f292f90f4217449a7848d040e3c4c10a83111fad038602680af00760084009800101c234f401c8a3901ca0a5413f805281cb0e9466940e1809a02bc01d8021002600040d88307052a031c78c803914724cec06f821b258e00a4a4d9377054613640a883b1176a159c26e81e1105223141e6802318550136057800100761aa40108013044e5294026871b014a) (ReplayFast.packedGroup 6 0xee16f87c0806f0fd40c1845b1bf100d63d584268067168c4684031830600be2ed913d02b206a2015c0cd030d00a62ed815903524b5a00ec181039a188c0ac922924a500360ac862903a6002c96a818300ea2fda005c159287a494a004c76b25d9001e1d083e2800b187c29a400391821542000c04d000600040058007000a002409b8323006900268c586ab00ca2b4419494a5008600f48d182c90072069409b803e800b462c1948065096e04d46b3801d0d561ab43268c650086226416291a31c1e017c0df802f020600149794007809a000c00594a500ca089c006918b06522b44326865b000e0a1412d83bf08d21ad40eb813324f5001e0268003001652940328ad12316196c3268329001a089c000805300520d0435a8459000e096c9638009042a00dc1aa4029809a000c005806515a202f4006c4af009a000c00584b7294a01945688139065253bc03e903d000e15ac511821d258e118c018400b809a000c000800b052a45bc0eb80db0ace512a005c00d009a000c0328227000200a4019802b22de075c93d942d0072416c38d928904ce1934a28800b1fae3f9c01bc313201900ae0198029009a000c0328037005649ea01bc029000600d400040338052000c000916f0266075a015d4ad270d00a6001800100520bf40598133278900a60008689001a01340018065044e00a401586050072416c01b81930e4607f4050823f0cae00ea015c029000201340018053052e1a240068065096e12bc81e87230ad6159c8c1802b1c32099c32b86ab0e16027c95f402b8d3600c401990dd219e03643c88c3c805301340008689001a000c032802b0072416c06a857100521c2c32b86e70077515c1334029844e1a2437f823924ba009495f400d809a000c03286d5001a0a54014804b0bd200ec0978430807700040268003001a0a5401ad16f03ad003601a86d5009a000c0328001054e014c025872d001a035402380490075012e97c855a80771b54006804d000601940148035043200ea023d1af009a000c03280292b5e137473e80d9011e28e403a8aa4801b000402680030daa0a9c0298055006a019411380d51d4e15c42b981392912088c006804700961c2c2f2865725f2099a029c2f12ba9012e02a80470e16195c07087530815011e02a86d5047219ac072403b806e088c12a8a0c806b1b54026800300ca12dc01484af03fa00ac1094033813604941898eda80633a0c73d83131d3d00ae0018139096d007625782af096e002c0eb400d81ce436a001c053006a0134006861109321aa43568003003a00e401881a50bf2567c4d88396803b0134029800d0c221aac0308ad1093200d40254003809a014c00686110d5201845688499006a0004a77801d043a1a6c018833f016e000a00ec6110d560184568802909dd00360298035009a000406a80f70056003430280390062007476b85ff0185007600091c50dd2069431b829901ee0a541348061044e54e41b8855f0d261ab435581930142186415f87070aea13cc288850d0ba6025c0fd80a91dc9003606a800100b2014c02684b7095e0a6406a829500c200d400081d70dd200cc31b81a51c32121ca9c855f008e0af435686ab0e0e003400e844f257e01fc031403380a60134257829503ae03cc00084b7092e00ac14c80d5006a1a6c64d82bf01820ef4a56803301a2084c0dc80dd063e00ec78e89271e8903767a981211df903063838295053209a4a9c86930d5a030404c81b7037e15d431a85630c264752060c6e9057e037c279850d012e438486e9031291a3b9204bc0d10e6e19b435c89031086030411980dc8057035407b8053009a00d400082950532018404b81d700564614010409780c20a6401482270dd2025c06fc0b5057901fe0cd85110c1d01ee326807a80a703540268001006a014c06f8a2300621ba405b8285241e2b42029c00100fe00d4026800100a6035407886050d3653bc01880e9008e0bc415340f181aa000436a8031054e0bc464d40ed945e286c51987a90f0103a6352829704ce075c00a931681bf016402940dd82423c72068cef902423d3a061c7050dfe0286113823f0405025e02a864080434d940104035800200d403fc0d500b34714018403581aa00d402680010ae2016403f809703ae3b5c32840978d12097c38586e728ad01fe06a8035009a01641a081a50002089c07b86370e4e15b42b980970e0a1bfc92e87d3247601fc0eb88ff057a182c12e800d0186096c14280a10bce06f4a05802481870354000804d006a1c9c2b885730dfe016411380f70e0a497403f81d7057a00349c587d3247623fc12e8637068215b40d2860b0d260afc04b811d0f06525c14280df16fa129c143904680ff000406a82f1006101ee32b870a80b3025c01a800100fe01ec2b880c303ae1ba402c803881870004344824b008602f600383be80ff025c06a80f7006a013411380010e0e00e41df840b0a3e482426e807b2936001c3d08ea91d721794068807f21b5025e06a8035009a0004393809729de12642da800701b9025e01a8001096e1c9c10782110ada05040038a771642087405e8107171d01fe88f828320a500d601a813d00fd00d601a82b301aa0134000809700fe0a549f786e90ae21c2c02a80391dae157a03fc00101aa00d403f4097896e050403fc5710e4e0a9c344870b0dd2)) (q (ReplayFast.packedGroup 6 0x74c31480b30106025c50d8b390dfa510204bc42b1c8628bc23880ec81071214a778ed70e36045c0418a1b01560aac19d8f2c8107390c6948a4480cb00a40418aff13022614ab68ac103aa0194942957d15f21164ae1889523d2554c08394ae80cb26044c2956d158201945088af9011f11c40ea80fb013e570a041c029011e020c0598b408107023c01480971bae4a1410887a9089a18dc59b8677112223b446a80b7023215ec0b985e701063714924840d048e409405640b7966e08443a08a9b02a24aa49af8b4d0386103204bc029012e02ce2439566812f00a4032808f14322cdc3d486290dfa1b8a047c029011e025cabe845904224a145f98185016e05440b980b3023102de5f9935f03822ddc24c9560816707342158a9b11a2236c73f883303ee4d840838c170ace306204bc065039a28c45f981bb030a20a473f8e6c811f07b4014844d0c6e023c1089285012e15ec0b985e701064aa4924840d048e09c46e382b7015b0aac19b9061213209b483140978052023cabe845904224a143d481cd03da10ac08c8097015a05449af840d0cee499c3ed40ad8e821ea43148a9b11a2236c46a888d106624dc213947f03d1025e08c87410f5218a421595c5111a24c43e086f90ae2300a047c02900ca1ea4215808f08e21e02047ce4314590196226848518d254b489594ef1dae0e8c1cf83610c120bd42ce81190e823724381872101de3bca014c44d056600a452e808f005202b45618dd714260cec58082ab089a121c04b8989130e064c84e846f15f6488415887c325120e7c032871b285a0b2c76c87031d5d02b6014808f1582375c0148981130a023c560848703262bfc2268a11015a2c4c3ac809705560cec17240ad8e8200a45088981130a023c560848703262bfc22680ad012e0aac19d90a30d0a427a056c0291422023c560848715fe113437c8b0b0ace15bc5878b0700ea025c155833b01fe39e4a848f2c811f00a40478a5c815311d4ae1408f80522bfc01ec1d51bb23872014c44d056600f4014808f1bae299a047caa10f52074c753844d0856023c1558475084e22548f480a929822a5a054d553020e1e3a047caa10f52074c4b28629085612ac0c98097055611d421385c5213a225455688310e0636e40f340518b8a15c45a8403d8052014401e86f90856023c6eb8b40811f034c0e694b3105220bc73f885b280a4c4418d83ba807b0144014842b03a61ea401e808f105252ca047c88d2b8e19dc5ae8c0d041e587201ec051007a00a2022c22d1e2900f63d486f901a6149c7538629089a10ac0be883312761f0439e878b0f1200f425a84590b8900f625580450a96064c327803d057619f434490d3215e0b0458d4051805201442b88c1680a315c43d495c71bae2d3a01ec64f1de2444c15d839080531134159803d156a00f422680290a4e03bc0288aa0807b00a401e8a49183a05f43d48829105e22344618537189a1c6ca7780b6807b00a4226852701de00f40288a30807b034c226852701de10ac37c803d0232014422680ef011e3b0c054870b0dd223c2054c7590cfa3b1c3c48ec0811f27544eb84ab03261d6419d8eeb0f163b8a028c6f901a6189c293842b02fa1ea4419893b0f821e2c3c48ebb008b12ac7788eef0e4219f43eb87b10e1500a622682b30052280c0148aad156a01143148aa103a603349e088291066223449d805108b2570a028caa10f5225944b4844d085602a408c87410f82025c028404592ca25a455080cd089a12ac9e0856f0ace064c4168aa9155e1c0c45c929d14ee1b2c12087290862023a014c029147e01145248a3103a61ea44a88953085649dc08c80a9090e571c50c40a98c56064c3ac84d3245e16f43ec8725123101162558567014a10ac5248a3112a2074c0c992770e060464315875909a648bc2d085bd07561f643928690805303340548045015a30744fc89f50f524f04414882f111a203c2b78c3d00ea00a40599391016f19dc60640b38c5630f403a844d0e061d642698e690b42111403383ab14523b0a014c1d3085631442e5803f005222bc0c1961d181902b602280cd085600f408c80f5015a02cc4eb89d5016e4e445f983fd06763f9205bc62b0ace1d642698c19245e44e4a048b40816710ac066803d023203d405693c1105220b473f8821280612d422c8485090e2d1459b40ad819a279c4f28c1503a61ea49e088291cfe223405693910cee3002056c62b0ace1d642698c39245e0f64a048b4c808b03340228c1d278220bc2b7880f187a01d4afe404589560334226842b0c5200f408c80f50c56011403a80ad13ae27540c9875909a6168419d81510ed102b603a86e3105e203cafe4045982a159c04b8c3905560cec07f8f2d008a3b62054c0cd089a10ac3148c47182e00f40e986e3023220a44168e7f104202a40568c372806530460140ad93d627a460b85e30ad631041ec8b4f090e4cf40c981db299613da054c44d01de12ac1c680970bdd028691381aa80b3016478d409fa5ca554a04dc37b29dd025ea11860c811f1c8ca1182ca80ff2c047218a1280fb47840dd405f8f52017a031c89510621b8a02fc1d311c501668ac8d8680a711fc661404d80e6100c993404b8df22632024c4c302b20ccc8ac9360808f08fc0564043830201d46c1403f839a0604017403d82b2078441688d524f1) (q (ReplayFast.packedGroup 6 0x9c226805116661cf491e82b3088224d418489812902268a013c00d004e30cc4ee89e11269007683b87b920e50036017800d00520194220801d015212141d1809a803b0034014806523be0464017801d001a00a4032844d005e00f41594059820e2aba01ec03d00521134215840d0f5201642448a55149a020e238846a80b311048ef844d010601644dc84ab19d501664aa822b03ea257a01ec0290882477c08c844d010610ac20680b7137211642558059007a2af41fc82ab1fa90166652815900b102de115873d194a00f44b64065889a020c8ef8771280e121c6eb861b2b5e1c6c05289b9044a57b4a378ee70412140c2df82cb0e42465a00ec42b16ee2a845f98aff003a2d02006c02f004e10ac0068c3313ba278455287ef2bbe016c39e8065185d02a63be87ef252e370a01fc079007d016e02d82b0812f15ec2f2838280b74a24a5287c2801b30445fd8aa5005e2df41fc805b0ee210ac8ef9209185e025c51c800d1609025e5be8c2100f22fec1fc8183184230bc582857102b239ac6134083a8461d7200ec3f90039001645a8e6b000a0414080815b02a64ce202cc3570e7a0d2c340402f805e01640148083090a1df43cd87a10746466a041c08300b102560ea80a880b3016402d8095008f4cec8c091970e9e1d5422082f5008d025602d8059005e4694910405b804e30ca02cc0270daa30ca017c42b005e00a48ef811901061e6c39e83ad00b2016c4d18981144e2592019c42b0065016e01480830f360eb43aa874f089a0acc17a95390e5256bc3ae805a81071b5401440659692289c5824047808e4d72017c027186600bc3cd873d23be30bc6088aa508563294582402f804e30cc60886d91842477c6178bfb154a00bc582405b8cae12ac3858545186101663b887a10b7e501c243861b2b5e032c104403395fe2a845138b40805f074c0ac8183085600bc062803300ea309c6158569147100ce0e987a902b215e42ef818300164b5c414888d24be0f141e48424804f1e0c02880970f0601440328baf160a18a460889e113ba10ac05b80331472009c02d8b7d067e01645a4821702564e7202dcb051822074c3d489e113ba10ac11c8059169211d49ce9601106e031c0679265184e109c3838c5880b30ac494487c30d6a3c6469e810c804f1e0c0288065175e016401380c280b31e0c0288bfb0ed600cc51c8b051822123c5be833f07f6016461787410bb2016c61086b300ee020c0e1405b885611bc02d856f184d016e2bc81d30f5218a46c38829105a20cc43d88d512760f442c487c10b5a14a402f405987f61e0c028803314720cfc608846f016e1ea4582842b0bce05cc02c8c210d6601dc04a8293184e214c91a892b06d501663c18051182211bc3b5803314722c140e987a90c5210ac07a8c271b0e20a443d83d10b56168c2b58c2a804f02dc0c5878300a201945d78c1117f611bc0198a39160a074c3d489db13be10ac11c855f004e30bc3a085d923ee05440af815526a2308402c8c270e0e159c61580ff00b64f04414882f111a231440784270eca0c4c094405b8c5e15e423781d30f5218a406380c9060a0aa4213802d11222254446851b11aa016c49885890fce1f042638418804f27844ee819303163044582842b0af6179c0b9952b114e0e540fc806d0112025461385670c5648d42cd83a30ea24ba417a80272a2614843618505119902560e98d87019e20a4417888d101e109c0968311247d020e4958853052500ce05b878300a201945d78b051822074c31b842b00662d24061877d031e03445be80bd185e1d042ec91f702a2025461080c10236020a068c77d13c2277411c8093054e37ac1bc40c398222d2423a87a9160a27844ee842b17f6122c9a5846b032620dc154810d10561f12019c78300a22c1460881d30f5218a40558bb90ada30bc2b88c21185615e461380331e3502f60c7857b0bce05cc1c181c9012a0e8c1cf94d7094a562c13840b78f0601440328baf160a30440e987a908562a9405b8b4908ea38740c08837107220ac93288212782109c06382a9017a28e46c38d71184e0e9c5be40bd98221ea45a48475160a074c2158e1d106e499421382a910564f040638839104224cc31e834b0c5224b40a881810bc21a2c5be840f035e01e42b98c20816f1e0c0288aa500ca2ebc5828c1103a61ea421580b71472086cb0e8bfb01ae1dac2378183017a3084a01881d103e21ec446882b07a2109c9e08d87091e0aa406383a7184d02f65fd8183182211bc3b58b0503a610ac93b8c2f01ea309c6c38829105a21ec41083d11a820944247806d078502de2b680bd0f0601440328baf18222a943d48bfb01ae11bc2b98c21016e123c5be800900f24ea205bcc2118562c1460881d3047202dc060c571184d02de237842b016e2244464835d084d02de0c1876b104221fc05b40bdac3a04e43e140b787a213246a040ab841602860c5952a813f028496b40698dfe01a204bc0130f19020e2b68c2a80ff1be431287c080cb0afc2298051889a01441594015842211342e0809307564e1c9e48143002a15c48e7405180520194028898713122c04ab68ac303aa01fc942957d15f61164ae1889523d2554c083856d162101460328c1d00ca00a4226842b0106375c942957d08b2025c3d48050812f1ea43c087a90b8a15c460240838f52) (ReplayFast.packedGroup 6 0x41bc0e58260805f2fec0098af8805b17b475380b102d5002e00589d713aa001c0178bf315fe11345d58003005a28c419d8037168201f489b403795fe11340f580c9005e0834405818b017a053c27a86d51da62dda016c5ed2afa05ac24a400b889a0acc0038037005e1134016804915f2023c560820d23e60ebc0054049800e00dc0168071023218843d3803f80c6585a006c20d23e6062c0618151001a081a016c071023218842bc802f0f4e18c42158a11145a074cb0b847705561db4448889524ca00b441891e91282145cafa87c914861c342b58a3d0bae00fc50c81852aa6384c45e403f942210ac8f981510ace4d8451f40378bda494422680c9005e000c10880152afa0214132849505663a9c0c5960709da02b44d94031a7d611845a440078062001c00182da8063001c2268a5d006e28440248af9007e0eb4572833b15ca2bfc1558af900622b5436a9539099a1ca464d807b0ace42843888b0e807f284452e844d15ca4cec3cd803f15a901265088aff089a2b940248e431581012652e8a1124162c1c03a89851302113457281970906574c1d1836126761e6c56a80a30d821b241a18e8d0cca3a143dc87c71d121b947454037800e297457f844d15ca1e9c215803715820754024873d0eae04642bc86210ae22c2c03f89310b4652ba024c00700922be452e8037158215b43b6818115fe10ac23c87a703aa4cec56a83f924d60d2c3cd86d3160e01e42ef86b1089a2c3c02581190bca091c1dc81511d0d012e23c87a70c42016a024c00714ba00dc00195df007715b42b88546806f2bfc2268ae5041e555457c82ab00161d541d6803115aa1b54a9c84cd0cae21e2018c3f9066e40bc84c8c9b09c1002e5728aff05562be499d879b252e023456a40078026001c552803117f6000c215800b1692073423692d100a620e4617887f0eae4cec48b83be8017001c0098c110c72004c0038aa500622fec0c187a70006074c239803726760efc1fc800b185e15ec2f28bfb08e61db4215848d091e492448b906f10fa21fc9328943150a00d201bc45303a618a43d3800308561cf43ab83ad0a66056475988d111b623544468833126e00d40f4874b0f8100c60098007154a000c21595df241614cc6108031043628e41698075184e114c6088707194a1cf499d80a31cd100c60098aa50026482c6108c1103a60302003c44d056600c4003842b006e00ec5f981eb00921cf43ab811902b25534759404994624cec3cd8b77007f1b4c1fc834300e6028c740403b889a0acc0188007006e10ac00286290f4e585c23b88950b8a20c437192d707e628fa01bc6291542280c54b81d308e657e437140078062113415980030856577c08c8007094200dc0ac8cc31682195450c40379542280c7218a66800f00c4aef811924161dd422682b30c52065c24195d3000e0d2c1d1839f26761e6c051803b02b200fc60a8b7714620d3c01b403f82b21e9c21581d325ae20a4446842905521c9c1c4403ba416065c24195d307464cec22682b31542280c53b845d068600aa018c44d056610ac04d803b007e00c439e8757000a00cc08c4031a6761e6c20686d300622d045f98c15030244dc1fc929880631e6c369933b081a1134314842b03a600c408c85e5048e15b4024847909a21cfc496404988562d4c02580948063074c21582cd169a2cdc03c8030807f18a43d38aa114ce2a5c23c934b290220dc39e882b02fa4b5c06a8aad02a20faa01dc09b0856577c08c803b007e1cf40028032807f00ecaef81192416026c22682b308564cec0248b41182a00fc5bb40498856074c1668b4d009202562b88b4e8077482caef87750136113415987a71542299c06280d10e7a0eb401d84ab23361e84358856d0ae20b9a01dcaa10c5210ac04a82ab112a22340548831126200ec9e040c588f20d2cae08895106205f4221409b889a0acc31487a7041e4b3caaa80c508b2026c06b81190eae032a06bcbf303060564065873d075a4b7c9258b7700da5412065cbf326761e6c5bb8b91019503563cd86d327be2aa43c7805b830a1db42bc863100b60d7a068c7a71542113415996171126216c155842b267629dc19b8571155a1be406982e8818b2a84aaa8a972c2e1db493289412bea1e3a060c42b02b20314060402f805e1baa065c3f92abd03261d683ab0f364a5c59891be8187202c8f980bd00ba05bc05340bda9361e6c1d78dc4816f063c9a78007038102a615f8fd119360b5a04dc2bf0f5210acae280050b8a225499d9297106213b496b8ceb07e62e22046cb9100cb13b464c405b830a15e40ea85d709ce22f447388390a9e554a028caff00263042023c04f258e1dd41d783a3237e0f947278e50806f0d0c72c402f895600a602783a30939009e241808d0211003622c8654800b1cf43ab8ca50231000e006800300262bfa001c027001a004c24b842b1302261449a8a5d00062b04014845f15aa102419e88348007003400980271302261449a8a5d092e114c15f898312fe1ea43b8842b005e477c57c8b1303060fd42ed800315aa482419e8b07006e01e4508856d0ae22c3c0028b0a800718843b8842b2676072c36a92090e7a1c5c58387290dee1c1c3e08003161500f63aa86ce805f48842a6805a80531b540234027801a004c1ad400d801a009c028802913aa275c49a4029801a)))) (q (q (ReplayFast.packedGroup 6 0x2c2f692b3247a1dc483e80252aae03ac0a5814d145a4dd419f80fb2685052e0a58b36829b4b0c0a3d547145505162f680a10f361e74ab5934e81ef03dc00585ed096e000c5088af107c2494425a8261092a4f640c591f310160cfc020955d089609c413d832081ef002c66c84b700060094592400b81ee002c25a8485043903de005818f01ee12d42418485093e292460e8b5d0c5210f419f80fb083e05440e081c50bd63c340a0c397269103de00584b5090a03dc9fa84850d3610f424287dd0002000c19f8beb080a3f92005c00b081a26d44d9956d0439002e0a0800b13a2273c59b8c0d2ada02f2005c1450016307421e87a903a6000400183f717d1002e0a2814107f612d49ec81470296121c34d833f04a6002c1c285e70ebe4fdc801414b83a610f43d4800107ee000c5964147a7ea121c5a041458282127c0598ac0828307b42068141019b30340668a4882874e7457a414183da338c06a813f067e3f9209fc40526d904f63d48a971c7e0fdc547413b830235c48a681f082732a5c0c287db01f6507206ac0d5149104d60a8936e826304c4550413383a64f4405e834d0306039c936413194ce2a5ca008ab4825f2d0460e8bad154104b6606843516b904ae5f98b410b8e2a82057c0af285504463d58110825301e4091c5df08ee1c448b58e770b6620740d6412180b603c208fc05b183904760838c1c822b11bc23a8b36820f2fcc7ed8b4081832b0457c80c1110221ec8f489252aa6070c0838b070ad62c3a088c76d02ed043604f8c5481d728c49618bf281c324e40da92b0803f09a40704011803e00441128229239a03ac38383028217295c57a91fb15d5042650589ff14122eec5034105ab46034c080d43517d103fe547920514cd03e65018a4b14564f0c51640f7890a127a077c0ef067e28c45018a4b278628aa07ac26914222be406f80e1867e094c07040f3887a03c660f87dd183903be134825301ce0382076c9d513ae064a074c43d1461039e23e846681cb10f45f940e1a0de23fc1da8329213a439c1958f3a81bf2be42378afe81bb2bfc21b8af081b7035c00040d995822be457f8af128022c5a06bc447087a2f3a06aca3114562864a008a2c81a718a4223825881a30cfc07d8e631e1a567c9a440cd81f64b0c19f83291e19032e05e8c0c81931f7458b40c58002030e2238bea81832be43ed8ac0817b1f7460740b7888e000203ac77500e902c60018000815b46d48bc81c7002e08ba055c33f070d02a672a866281434aac02b81c080bb010431c8b230cc20174100409b88de13a204bc15124fa0462005cce30015023e36a918100f902360e987a907ed01fe3a2811880fb062c106915f23e612dc02886d526ca4cec01895390ede108c346851f05f219943b187290dda165438a89568017002c159404989060642005c049001501ee0cb84830c7217943ba92f900eb025c1f340718eda11f4b054067800653da032c0030c9e0d42031c3b517221ca202fc00300b710f400040538c52017a028c6c70ef5012e0018d9880130ff40044049800610ba023c0031c31011600184ae807f0a5416240398ede199a01bc003076500c60018454805f000c228402d80064632015c00302f500a602084f8804f12140ba401580063432006c0032959002e21c8000800f11dc01a400584221bac24a957c80070014003800300262c62002c003000e30d42268bc3000a2d7c0058a4b1c86307a005c007000630d460f844d17862c64314856d189e15c462480d30df205f428c9330800b001c0018c35000a3154005800d041a028462987410316083458c844d1786292c0668c1f13f627f42fa84ed06760054233802e802b062c106844d0906105405b919b09ea0e8c770400d800e000c61a8003000e11345e18b190c52307c0058a4b156e1b8c417885b000a31541028119019a10ac2fa833b05d21be462480f5187e01d4015400b800e000c0028c55183e1ea458c844d1786083c0058027177202ac6078015187e314c33b8b9b0e82224447681c28017000c22680070bea001462a8b19183e074c3d48bc308562adcaf88c0f27a2119c1fe81830cee49ac4498895111a0d2c42d8831126215c462480d30df201fc9b0804505d500160038003163218a460f844d178610ac0058a4b001a033455b86e3000a20bc99d879b101e2e6c369834300ce30fa005c6390006001c2268bc313f627f410795f12c0e17d46078ab7001604642bd87570bca4cec94b924900ca2e6a005c0070006307c58c8c0f0f5211345e18677112a20c40e9842b02b24d842b88c48800f001c0018039000e000c22687dd093e0acc60e802916ba002c380869a80171f7400380290006127c22682b30016001c3ee8c1d03a6113415987a708560534b0b8893112a216c4188571188e034c37c936105d2054419b85c11731002e60e87a7001500a600387dd183a1134001849f0f4e00b4014402f8caa05440e084f51db100a622682b30fba307431487a7005100b6159961724ca2504af88c0d0eda57d41564029807e2922005cab52b8e2d72003c00b00a2001c001800b005200b400580070006114c017848d05b6004c51c801308ee17b492881cb04c22df4247928e805f062c023402d800e000c005802d0053124401480310bda114c01782db0f4e10ac0098b4908d61564192831324a2) (q (ReplayFast.packedGroup 6 0x2d745a08b2d166e1d0c1f8876b0e8a074c3d4924f069a49ac08c889102fe179c43a8ae30389007e1f88c1c803b2f1c23d8b2c8023002c00e80030472007c36a933b096e00f45f6829f0e9e018400882e1001a1eb2008c6d5053e004439486ff0d1e26148b2851f1c9e008405a82bd06010076005802b003e1b5499d801d032e120c90583d700f6574c01fd1792a1e003c70b401d8016007c99d873d0daa4604028802b003a261458c8af115fe037457c807d069a11cc3b68a5d24260fbc43e8873073208b4a9c402b8016007c36a8ac114222bc407a92f924164b1c2f28b0714ba010c08c401f893e00760058637005a007c0018ce31ac208e400886710426190c2208a1128fa2c1c57c8ac115fe2c5caf5801d161e20dc2b3871b0d7e2c2c0d28f1b023205cc2f3804b002e003c0c49433005601a41b7401f805a007c24386bb28762be457f80df162e10b4578401f804a00b4005844101b254a436a87712676014410991812a724dd40939557096e0bb417c81170232042408581b3007e007c07d8f0d1e160c34784401f957a2aec2aa8a4c803b35140a1400b80aa0134016801d0016017431c801f0906065c10e84af1ac201d45bb842b16ce04643a48ca480bb0154026801d0016084c02e80ad00be2dda02ec01d009a00b410e4055803a2b52027d1db0231013600e800b15aa013400f8b7300ba2dcc2438b771ac211bc1a285fd16cd013600e840c803f083453b401d80aa002c00f8213003a013c241920b095e3584051842b00f604640bc8077009a074c0a48a8f17b601cc0ac8ca512361ee45ef87071cbd0136550804d179d01de5188a2b03a60522027c00b00aa007c109801d0c72013c04d8003000203a4072843d1542307c03b85d50961026e0058055003e084c00e804f01b612ac057809b03a604f406980ef178d026e0778bf2809f18a4243842101d6477c000811901ca10f43dd861715410076005801f0426013c2418055005a358400e404f80aa002c00f8213009e000c000867101e5013e02a801f0016084c31c80d7000212ac00e802528763fac3ea85bd009e01dc0e9813d01a6026c5e3407795422fcc1fc80aa809f28c40a38a2c803f0154005820d003e0ef406083090bda013c9059251015a000c081874f0002327c8b280e9087a1ef400d8c15067e01dc79e81411d1102b606d84ab015903060058055018203c421e80010956083434d86290f52000c08080f103a6128419f90d1080a2d7420f81992739007e02a80c10016083431484950032358406b80f90bda0f849288261003e28b459b8bc717e60cfc20f83df21a1007e00c801f01ed03e634d801f0195015e3cd827d00ae09c2060c00b041a01540168441018217b4075800100224b6c06b40c18182006405880cd0002000c25580251fd61f5c38d80fb022e3ca479d82731e8d03360e680e5087a4c0460e883910fe1f6a058c0e901620352060c14b1681015606680c10016284402a800309562bc407c80ad2416084c52e80a300f601cc201811902f2057472d40f981ea08345788a5d080628440398aff264e046401c836716322be4239926081eb2bc457f8ac1240a2be202ac0c1001600040088055295a1dd490582130bda261450887bd067e2b0406e8b0701f6040ca5380770dfe372c79e8e891bea198202ac0cd00160154109863914220cfc52e8b1915f212c412983f90baa0e1202ac0c10bda49440088001142209843de833f15f2094c07a805520e503d64c2906b20e60fb437f853915e1033600580c1019a03ae00184ab0841033600580cd0ce2084a04dc3f901350336060800b041a2ccc66c8011088247bcadc89350cba1c840f78cb48183127c005802d018212ac07a40c1805a000433887bb15fe030458b40ad8bda063c24e804f241602b200cc1151682045423d8bf28017002c00c80cd096a338c22c848316ce034653b8ad51fe22c82066c0190016033407584b7000612d422c848301a2007490580a301f201cc19f8e6281f328647f88a2a803b03c400e869a81a3280cad18a672416117406840eb819a006400584b70006284424f8a5d15e201cc201920b27a90336a608018805b011c0f94019801600640168a7716e62b5402ecb9b16ee10f49e180b116cd00b600c85b108190066005801915f22a5c5168ce3178e2fcc0e980d2803300b400c800b00ba338c05383f9015e01cc73280a30da63f0402b879a815f03e451840a79542074c09e405d805a00640058a5d15fe284458c83f9096e338c2158af11776044408c8ac10af6179431c9249252100b600c800b06fa121c0168a97145a2cdc03980d0805b002c00c837d090e1dc467184b72412009433180a326ea0ed44a38117005a02bc0d980f680832a8402f80fe8033002c00c849f01e21a6c671801d83a6041200cc5b10016338c25a845901b2035400c813f020e074c0a5813b027100660668b5c8017002c3758019001612dc001840d23e648f40a88ad516e62ddc5cd8b670c5222a200dca3101f62d0200cc00b0dd612dc001800b0bda03ac0a283e1003228b45e3833f24a20c8425a837304c21254138818b10161b4c3ca805c8033002c25b800301d60f840a285ed24a212d44cf8261092a09c4129818b23e6202c36980412aba029c02e827b0032006c28f80f7067e007207bc147146103ae07b84b70006) (ReplayFast.packedGroup 6 0x49448b282612109002e002800f0cc61dc400c83b50086018401380212aae012a002c00f000e0844375945b0ae205140028b67178e2f3c5ef80a904e21ea45f586d30ada2f6c92b8be2800b003c00382110dd6516c2b8957d27b211642f6800b010a49440a280051bae15b45dc91f3101613c40148767009201545cd8b8917062e3c5bc925680ab09c412983ed0f2a41e2024cbf31806303c60094eb180d0016007800701520012013cad515e22bfcaa38af88043100c1f68a54801f009c0078055000e0084024806382025694ad18e231fe1009e003800f00aa084425a84590ae60084aac80f12b4a15c40e987a9004e30f46238c55055a01768b587110b664ffa013c0070422003c25a80210ae2087408085730fba1d0c2028c49187e01741ee80270ebe046426d9110804f063c00382110af6179c0b894e11c561072010c00f00aa035c0788101043a0234065400f80aa001c6eb8027081a003c010811d03a6018c0078b2d178e4abc3b58be880c70064030c0d7007d00860038dd700aa009c206800f042215cc46c805f00ba006406b8025004207343da806117d230741fb8c0c80c31ee43c487430f0a420c84291f10e0a1b6a02fc06305fe16d202ec04b26fe02845a5827080ab2c5c02a802d283d016e58b80070bba15cc583405581b2013e0038dd7093d012e84390d704d609d413b904f1d2a55ac88a4049841e0122023d5f1000d010e39e8749009d00fe314803d03a6052ca99813c807b2a84a998b40806f12bc22c840d00b604aa011caf115fe29745dd8af880372adc60f8fd316bd00460e694c4801b08e4006400f827e2fa41f68c0c801b496c01b400b86ce555c8de4007800e003c005801b002200343ba819709060f8c9ca86d500f600fc99d401180360044003800f0eea002c1098ce301ae036c36a801e8037001c007877526ca002a007c0230016006c11c8007007a1b540e58bed01161d6c990809d001e012a01ec20d19c5008e00d80031322002c00d80030022001c3b88ce3007a2d5c1098cd916661b1c000877101d210f44ea89d71682305490f923b09d6073407e871d1831006e00880d7000e002c00d80430daa0ea499d8051230254e439e9557045a015402f80db05f612ac05787290e1a011c5e389c7179e2fac54780e70045011e314804717e6303c54b87a90a2a0172023c0e7008e0d3444790f107de2ada02fc4870d750156005800700a21b54a9c822d2676555c39e91810752010c00d801101ae12dc25a82fb08b2121c394870d015e01545e389c7179e2fac547802383a61ea4652876d02321f2401c8941128a199441588cb0e2a361c5f18bdf004615bc5ed40558c5201545f98c0f152e1ea402ecca52506046441485e5127a54543d04055808e15544478ab6808f307c55087a70eda055c1f787c9279a0e72021c01b0022035c003800b247a000402886d5011e54e44eb89fd13a2271c17d802ba5ee223a00dc01101ae001c00586d500a254e400d8213096e12d400f87710929006e36a801901ae54a49b280010ece0bec394870d0036010c0158bcf165a2fac3d485588087006459b8bf3181e07343d484810f9100ae0158b41111e2d7a015c1cd2602481441f8c1f12921e9c3e4401f8f361e8439e85d50bca04640198ca528be2a3a00dca2d143228c49028a2a802b1c3428f8728800f004400380030242005400380030ce100560088007000604840038047000e005434e401796822a840e685e1212d005600880070006047c003800b00ca000c257845928fa004411c80010162039421e87bb0ed62d0400d8c15039a06140f885dd106e20ec18586bf101e306400a856702e6305c025923f002e01ba00ac119026a0052003c0110c52002c00f802b01ae040407881d30086065c24184b507960834ad1928302ae20a4416888d127a21d4476882100aa27e462a952d0f52074c003847706ae0d2c1f187670ef21f248b2870d06261ca4397837680ab055c31487430bc2101c12192d5073a16cc036822d23661e4a021c1010d36035c31495a50086568c109953308b212d2021c0db2b4a03c40e9810101ae18a402184590956038412781188087569407881d30202035c31484a1083e58040708151019e0464187862b00d500ae0f9801f8022002c00f810101e2032c01592052b4a0834ad1815727860432015c0f10f52032c0808629096a11649278891112a499443a88d51062250401580432506568a021c7a90316457c02189f513f2315461e8071189a043c02681190bce4d340e2808901224a02026c62902c21d249aa40438e860fc43a28097240100ae06b92050042010a00fc011001600941d4801f0056084c24394070fae50ec3bb80e305e900ae06b84b508b2121c06a802b00862f1c5478b2d17d206542f080fb2c023f940928eb4808718a40989533025a055c04f8b36805704bc5e7401f81ae02ccabc80d5003e010c0268055240a27140154055939e00aa026c0d7134600ae0158192808703b4015c4ab0001007e01280b30032035c3148021003e2f1c5f48bcf083e05446e281c126ea02645f195eb17b5007e0e680b3003218a407081190bce007c3d4939d01f6107c41b815124ca37140e295c1084e4dd469b8375022e170c9a1401f839a00645f9801b003e4c047888837022e20ac2b38412803f007c5f9402181ae))) (q (ReplayFast.packedGroup 5 0x4be42f281190af21884696815d11a2236c46a8833126e00ac22380db144e1f0401981d300a607a42b8852d169d00ae73f8ac126822bfa005c55d0056111c314800b007900ae5608aff01ba02e457c401b800a009436a8023004e2c64062801b01861574014c775003d00960118011004e009403180c8804b2c645af8bad18a9008e0088027000a001c753802d0032009436a933b2302049c08c80230c46111c7f8819f0079009606c84471fe204bc5ae8b370f52074c203818306b100460138005000e259452e896914ce2a843d48011156e568c36a933b00a200942f2803925f245940158a96804b1cf455087a914ba07343198629088e2ac42bc8161004a4e54554804d11a2236c46a88e3106624dc0f487c10a5a110a012caa107a62a5a008ca5d1542299c016802500322a5c098935d249e1c6c44a805923d20042013c005000e0844049800f269e15c49b28573004e1f746238c3d16ba307425a802918a2179ca9384948053046c1564027800e00141088093269e4d942b98571001e315460f8b5f189230fca008c0f2a4e179c08c811b0bed0086a9c82ed05f60be4394871f0dda021c09b85f31979003e00280070422024c9a793652af615c42e086371bae11049428025096e1f4c1d48081068e5574a76875f0b2a16440b6808529b602ec05f400b9fe24f0c59b4005800e003c002800b005a482c3ba80470942008459689c515e2271c5478beb17b62f3c0e6940501ae036c16687a7003e20dc5f286c90d8220ac93285e500724f0401a91650cca031c154830520be15c4303860917be1bd402e871517c50086005802d008e128400280d1000a001c007800b005a1284010801b088e18a401e87a903a6482c013815708063fc45a680790ada2d340038b5302460252013c007001e002c0168021000a128400d84470c5200f43d481d3241615b45548a67000e2abc02e8442803718a455b815700350086007800b241600b40028a5d15fe2b0458c8b07080606042ef80791741002e002800700162a3c5b38bc700422fac3d3891710fe250c03883c68043002c5e38b67000a2a3c1fc8785001e2bc433180d7076a3f2c075800080170014003800b14ee2b545b991f91642375c5cd93c316ed002e0028007001e002c1078dd70ada12dc02f80570da615c40108629004e2fcc54b8c03181e300460381d30f520fa40ab8128804f003c02b86d304a60fb405381571efe0e6c916946b2a8e078c739402195fe2be458c8b0f160e2c2c3d492568017001400580270856128401f8aff15f2008456081111631009e002800f016e29744c2898115f20084000825323f61ef408c85e50072) (q (ReplayFast.packedGroup 4 0x3446c95df00762972006c00b005a127a005c005000e019c560800b000a000c00388d914ba003458385df15f206140078ad507f201e40d7881d1cfe4d2c57f400f800a000c003800f096d002e02d8b1715822be457f847103aa1dac0c28005000e132c52e934b07fa002a007c2390daa106a006c573000d002e41c93e3255e002643f8151001a1032002c007001600141078dd70ada2fac25a8be30f4e11642418bc70eda15cc5ed85712c3d00160058af1000a002401680d701b6040436a8011005100260058b2d138e2bc44e28005178e00245f587a701ae036c08086d50022007c00a85588013002c5e38b2d138e2bc44e28005001e2f3c06b801d07522a3c3d4934b0326330c041883917ca21fc0048127267500265478be9032a0024000830d27f100466f8800680170014003800b041e375c2b680a500221b5402884b7008e460401040118016001c10795550022067400580071bae013c0118447183e315454981328023002c003856d1bae00140089149008e297454b8ab7155e006c5504011800e002c6eb801100465564ad140238016001c2b68dd7009e03c43ee80cb189a006e388888e8023001c005820f0ada02946eb8b19183e2adc4fd8c552ab208dc03f80bc8017001400380270022008c012933b0e7a006c31887a70016) (ReplayFast.packedGroup 3 0x80070011000600280030001002600280008007000c224843b15fd0016002802e800f001c582843315fd001e009843d1821000e00182b2800b00c4001c0050006001c0058009034e003446c95df0232000421e87bb1542044c5a0400d800a0024016800b00060482004c005000e01140338495000e001400480670006236400591df001e00dc08c4009800a000c00394f7003200340ce800b000a000c00080e5087a060c60e8b4127121dac1fe8017019a002441c400d800a000c00394f70016001400384cb00822a5a005c0050006001c005802d034e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39106 : (runProg 6 (evenMask 217) (s39106,get4 s39106 0) p39106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [30, 57] [40] 0 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h48 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z7359 u16 16) u92 92),(R u1 Z3 1)⟩,⟨Z772,Z4736,Z772,Z772⟩,⟨Z1425,(R (R Z5675 u48 48) u112 112),Z1425,Z1425⟩,⟨(R u45 Z2312 45),Z6572,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z166,Z3578,(R Z7523 u92 92),Z166⟩,⟨Z1001,Z4958,Z1001,Z1001⟩,⟨(R u23 Z1592 23),Z5998,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2551 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z316 23),Z3793,Z7708,(R u23 Z316 23)⟩,⟨(R Z1142 u88 88),(R (R Z5145 u78 78) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1862 u40 40),Z6184,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2770,Z7029,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1316,Z5382,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6382,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3047,Z7206,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z7412,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4793,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1487,(R (R Z5756 u48 48) u112 112),Z1487,Z1487⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6634,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z191,Z3616,(R Z7575 u88 88),Z191⟩,⟨(R Z1038 u88 88),(R (R (R Z5007 u48 48) u93 93) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1636,Z6050,Z1636,Z1636⟩,⟨(R u113 Z2603 113),Z6854,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3849,Z7778,Z356⟩,⟨(R u23 Z1159 23),(R (R Z5203 u48 48) u112 112),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1925 109),(R Z6240 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2867 120),Z7082,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z573,Z4232,Z573,Z573⟩,⟨Z1339,Z5437,Z1339,Z1339⟩,⟨Z2206,Z6420,Z2206,Z2206⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7248 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7436,(R u65 Z63 65)⟩,⟨Z924,Z4880,Z924,Z924⟩,⟨(R u62 Z1532 62),(R (R Z5818 u48 48) u112 112),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u49 Z2495 49),Z6702,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3672,Z7628,(R u65 Z237 65)⟩,⟨Z1096,(R (R (R Z5068 u48 48) u78 78) u112 112),Z1096,Z1096⟩,⟨Z1731,Z6110,Z1731,Z1731⟩,⟨(R u120 Z2659 120),(R Z6927 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u104 Z397 104),Z3882,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u23 Z1209 23),(R (R (R Z5263 u48 48) u93 93) u112 112),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u104 Z1982 104),Z6296,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u62 Z2958 62),Z7119,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z612 u92 92),Z4422,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1362,(R (R Z5500 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u107 Z2232 107),(R Z6460 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3183 62),(R Z7302 u16 16),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,Z7484,(R u65 Z117 65)⟩,⟨(R Z984 u87 87),Z4925,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1576,(R Z5966 u16 16),Z1576,Z1576⟩,⟨(R u113 Z2518 113),(R Z6766 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3719,(R Z7657 u88 88),Z283⟩,⟨Z1112,(R Z5095 u78 78),Z1112,Z1112⟩,⟨Z1781,Z6138,Z1781,Z1781⟩,⟨(R u49 Z2688 49),Z6969,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,Z4076,Z478,Z478⟩,⟨Z1284,(R (R Z5322 u48 48) u112 112),Z1284,Z1284⟩,⟨Z2041,Z6340,Z2041,Z2041⟩,⟨Z2996,(R (R Z7176 u16 16) u88 88),Z2996,Z2996⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4572 u48 48) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1408 u92 92),Z5629,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2252 43),Z6522,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7330 u16 16),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R Z7365 u16 16),(R u1 Z18 1)⟩,⟨Z776,(R Z4756 u78 78),Z776,Z776⟩,⟨Z1430,(R (R Z5693 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z175,Z3585,Z7531,Z175⟩,⟨Z1005,Z4979,Z1005,Z1005⟩,⟨Z1617,Z6012,Z1617,Z1617⟩,⟨(R u113 Z2555 113),(R Z6825 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3800,(R Z7736 u92 92),Z328⟩,⟨Z1146,(R Z5165 u78 78),Z1146,Z1146⟩,⟨(R u104 Z1874 104),(R Z6194 u92 92),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2779,(R Z7054 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z542 107),(R Z4180 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1320,(R (R Z5392 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2176,Z6390,Z2176,Z2176⟩,⟨(R u64 Z3063 64),Z7218,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7419,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4830,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1491,Z5765,Z1491,Z1491⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6642,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,Z7584,(R u1 Z195 1)⟩,⟨Z1042,(R (R Z5024 u48 48) u112 112),Z1042,Z1042⟩,⟨(R Z1646 u16 16),(R Z6064 u92 92),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2614 113),(R Z6891 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3861,Z7791,(R (R Z377 u16 16) u40 40)⟩,⟨(R u23 Z1163 23),Z5235,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1949,(R (R Z6248 u16 16) u88 88),Z1949,Z1949⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7087,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4262,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1343,Z5451,Z1343,Z1343⟩,⟨(R u43 Z2217 43),Z6432,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7261,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7445 u92 92),(R u65 Z67 65)⟩,⟨Z931,(R (R Z4895 u48 48) u112 112),Z931,Z931⟩,⟨(R u62 Z1539 62),(R (R Z5831 u48 48) u112 112),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u49 Z2502 49),Z6722,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z249,Z3683,(R Z7639 u88 88),Z249⟩,⟨Z1100,(R (R Z5077 u78 78) u93 93),Z1100,Z1100⟩,⟨Z1754,Z6117,Z1754,Z1754⟩,⟨(R u120 Z2665 120),Z6933,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1227 u56 56),(R (R Z5272 u48 48) u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1988,Z6306,Z1988,Z1988⟩,⟨(R u62 Z2965 62),(R Z7134 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z616 u92 92),Z4458,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1367,Z5595,Z1367,Z1367⟩,⟨(R u107 Z2236 107),(R Z6476 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3237,(R (R Z7308 u16 16) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R Z7501 u88 88),(R u65 Z128 65)⟩,⟨Z989,Z4934,Z989,Z989⟩,⟨(R u23 Z1580 23),Z5976,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2523 49),(R Z6775 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3733,(R Z7665 u88 88),(R Z294 u78 78)⟩,⟨Z1119,(R Z5115 u78 78),Z1119,Z1119⟩,⟨(R u43 Z1792 43),Z6150,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2714 113),(R Z6978 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,(R (R Z4104 u48 48) u112 112),Z485,Z485⟩,⟨Z1304,Z5349,Z1304,Z1304⟩,⟨(R u104 Z2079 104),(R Z6354 u88 88),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u43 Z3005 43),(R Z7186 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z696,(R (R Z4630 u48 48) u112 112),Z696,Z696⟩,⟨Z1412,(R (R Z5644 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u107 Z2276 107),(R Z6538 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3322,(R (R Z7336 u16 16) u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7374 u16 16),(R u65 Z22 65)⟩,⟨Z820,(R (R (R Z4763 u48 48) u78 78) u112 112),Z820,Z820⟩,⟨Z1434,(R (R (R Z5712 u48 48) u93 93) u112 112),Z1434,Z1434⟩,⟨(R u109 Z2321 109),Z6594,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z181,Z3593,Z7536,Z181⟩,⟨Z1009,Z4988,Z1009,Z1009⟩,⟨(R (R Z1622 u87 87) u93 93),Z6020,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2574,(R Z6839 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R Z347 u87 87),Z3816,(R Z7752 u92 92),(R Z347 u87 87)⟩,⟨(R u23 Z1151 23),(R Z5175 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u104 Z1881 104),Z6206,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u23 Z2807 23),(R (R Z7058 u16 16) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u107 Z551 107),Z4204,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1324,Z5400,Z1324,Z1324⟩,⟨Z2197,(R Z6402 u88 88),Z2197,Z2197⟩,⟨(R u64 Z3070 64),(R (R Z7228 u88 88) u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z7425 u88 88),(R u1 Z39 1)⟩,⟨Z905,(R (R (R Z4854 u48 48) u93 93) u112 112),Z905,Z905⟩,⟨Z1522,Z5776,Z1522,Z1522⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6676,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,(R Z7593 u92 92),(R u1 Z213 1)⟩,⟨Z1067,(R (R Z5042 u48 48) u112 112),Z1067,Z1067⟩,⟨(R (R Z1674 u92 92) u128 128),Z6072,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2628,Z6908,Z2628,Z2628⟩⟩,⟨⟨Z381,Z3873,Z381,Z381⟩,⟨(R u23 Z1168 23),(R Z5247 u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1962,(R Z6259 u16 16),Z1962,Z1962⟩,⟨(R u113 Z2924 113),Z7098,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4280,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1353,(R (R Z5476 u48 48) u112 112),Z1353,Z1353⟩,⟨(R u43 Z2223 43),Z6440,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),Z7270,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,Z7453,(R u65 Z71 65)⟩,⟨Z936,(R Z4906 u78 78),Z936,Z936⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R Z5854 u48 48) u112 112),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2508 113),(R Z6736 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3707,(R (R Z7644 u88 88) u92 92),Z263⟩,⟨Z1104,(R Z5081 u78 78),Z1104,Z1104⟩,⟨Z1771,(R Z6122 u88 88),Z1771,Z1771⟩,⟨Z2670,Z6942,Z2670,Z2670⟩⟩,⟨⟨Z459,(R (R Z4030 u48 48) u112 112),Z459,Z459⟩,⟨Z1267,Z5289,Z1267,Z1267⟩,⟨(R Z2017 u40 40),Z6316,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2982,Z7141,Z2982,Z2982⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4496 u48 48) u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1385,(R Z5605 u93 93),Z1385,Z1385⟩,⟨(R u107 Z2240 107),(R Z6484 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3255,(R (R Z7320 u16 16) u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z151,Z3563,(R Z7507 u88 88),Z151⟩,⟨Z993,Z4943,Z993,Z993⟩,⟨Z1584,(R Z5982 u88 88),Z1584,Z1584⟩,⟨(R u49 Z2527 49),(R Z6794 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3741,(R Z7689 u92 92),(R Z298 u78 78)⟩,⟨Z1128,(R (R (R Z5122 u48 48) u78 78) u112 112),Z1128,Z1128⟩,⟨Z1833,Z6158,Z1833,Z1833⟩,⟨(R u113 Z2725 113),(R Z6997 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z500,(R Z4126 u78 78),Z500,Z500⟩,⟨Z1308,Z5357,Z1308,Z1308⟩,⟨(R u120 (R u104 Z2091 104) 120),(R Z6364 u92 92),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u107 Z3031 107),(R Z7192 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4676 u48 48) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1417,(R Z5656 u93 93),Z1417,Z1417⟩,⟨(R u45 Z2300 45),(R Z6552 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3326,(R (R Z7341 u16 16) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,Z7402,(R u65 Z26 65)⟩,⟨(R Z828 u112 112),(R (R Z4779 u48 48) u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1439,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1439,Z1439⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z187,Z3603,(R (R Z7568 u88 88) u92 92),Z187⟩,⟨Z1025,Z4999,Z1025,Z1025⟩,⟨Z1626,(R Z6037 u16 16),Z1626,Z1626⟩,⟨(R u49 Z2588 49),Z6849,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3842,Z7772,(R Z351 u87 87)⟩,⟨(R u23 Z1155 23),(R (R (R Z5186 u48 48) u78 78) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 Z1892 45),Z6222,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2819 120),(R Z7066 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4216,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1329,(R (R Z5409 u48 48) u112 112),Z1329,Z1329⟩,⟨Z2202,(R Z6412 u92 92),Z2202,Z2202⟩,⟨(R Z3099 u128 128),(R Z7238 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7431 u88 88),(R u1 Z43 1)⟩,⟨Z920,(R (R Z4863 u48 48) u112 112),Z920,Z920⟩,⟨Z1527,(R (R Z5797 u48 48) u112 112),Z1527,Z1527⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6690,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3654,Z7601,(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),(R Z5057 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6096,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2651 u56 56),(R Z6921 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u104 Z388 104),Z3878,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u23 Z1203 23),Z5255,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z1969 u40 40),(R Z6280 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2937 113),(R Z7109 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z602,(R Z4328 u93 93),Z602,Z602⟩,⟨(R Z1357 u92 92),Z5487,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2227 107),(R Z6452 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7295 u16 16) u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,Z7458,(R u1 Z100 1)⟩,⟨Z970,(R Z4911 u78 78),Z970,Z970⟩,⟨Z1572,Z5956,Z1572,Z1572⟩,⟨(R u113 Z2512 113),(R Z6752 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3713,(R Z7652 u88 88),Z270⟩,⟨Z1108,(R Z5089 u78 78),Z1108,Z1108⟩,⟨Z1777,(R Z6132 u92 92),Z1777,Z1777⟩,⟨Z2674,(R Z6959 u88 88),Z2674,Z2674⟩⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,⟨Z1276,(R (R Z5298 u48 48) u112 112),Z1276,Z1276⟩,⟨Z2022,Z6332,Z2022,Z2022⟩,⟨Z2992,Z7149,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z657 109),Z4560,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1399,Z5616,Z1399,Z1399⟩,⟨(R u43 Z2245 43),Z6504,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3262 u128 128),(R Z7325 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3570,(R Z7512 u92 92),Z161⟩,⟨Z997,Z4949,Z997,Z997⟩,⟨Z1588,(R Z5992 u92 92),Z1588,Z1588⟩,⟨(R u49 Z2531 49),(R Z6806 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z307,Z3767,Z7700,Z307⟩,⟨Z1138,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1138,Z1138⟩,⟨Z1852,(R Z6170 u16 16),Z1852,Z1852⟩,⟨(R u62 Z2754 62),Z7004,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4146 u78 78) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1312,(R Z5372 u93 93),Z1312,Z1312⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6368,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),Z7200,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z753,(R (R Z4700 u48 48) u112 112),Z753,Z753⟩,⟨Z1421,Z5666,Z1421,Z1421⟩,⟨(R u45 Z2307 45),(R Z6560 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3347,(R Z7351 u16 16),Z3347,Z3347⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R (R Z7360 u16 16) u92 92),(R u1 Z8 1)⟩,⟨Z773,(R (R Z4746 u48 48) u112 112),Z773,Z773⟩,⟨Z1427,(R (R Z5682 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u109 Z2313 109),Z6574,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z167,Z3581,(R Z7526 u92 92),Z167⟩,⟨Z1002,Z4960,Z1002,Z1002⟩,⟨Z1604,Z6000,Z1604,Z1604⟩,⟨(R u113 Z2552 113),(R Z6820 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z318,Z3794,Z7710,Z318⟩,⟨(R Z1143 u88 88),(R Z5148 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1863 u40 40),(R Z6186 u88 88),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u120 Z2772 120),(R Z7037 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4171 u48 48) u78 78) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1317,(R (R Z5385 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2155,Z6384,Z2155,Z2155⟩,⟨Z3052,(R Z7215 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,(R Z7413 u92 92),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4794 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1488,Z5758,Z1488,Z1488⟩,⟨(R u45 Z2336 45),Z6636,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z192,Z3618,(R Z7576 u88 88),Z192⟩,⟨(R Z1039 u92 92),Z5012,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u64 Z1638 64),Z6052,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2604 113),Z6860,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z3854,Z7779,Z359⟩,⟨(R u23 Z1160 23),Z5207,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1930 109),(R Z6242 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7083 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z579,(R (R Z4234 u48 48) u112 112),Z579,Z579⟩,⟨Z1340,(R (R Z5438 u48 48) u112 112),Z1340,Z1340⟩,⟨(R u43 Z2213 43),Z6422,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7255 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7440,(R u65 Z64 65)⟩,⟨Z926,(R (R Z4884 u48 48) u112 112),Z926,Z926⟩,⟨Z1533,Z5820,Z1533,Z1533⟩,⟨(R u49 Z2496 49),Z6714,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R (R Z7633 u88 88) u92 92),(R u65 Z239 65)⟩,⟨Z1097,(R Z5070 u78 78),Z1097,Z1097⟩,⟨Z1742,Z6112,Z1742,Z1742⟩,⟨(R u120 Z2661 120),(R Z6928 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z400 u88 88),Z3883,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1213,(R Z5265 u93 93),Z1213,Z1213⟩,⟨(R u104 Z1984 104),Z6298,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u62 Z2959 62),Z7125,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z613,Z4446,Z613,Z613⟩,⟨Z1363,(R (R Z5502 u48 48) u112 112),Z1363,Z1363⟩,⟨(R u107 Z2233 107),(R Z6464 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,(R Z7303 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R Z7489 u88 88),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),Z4930,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1577 23),Z5970,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2519 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3721,(R Z7658 u88 88),Z285⟩,⟨Z1113,(R Z5096 u78 78),Z1113,Z1113⟩,⟨Z1782,Z6140,Z1782,Z1782⟩,⟨(R u49 Z2694 49),(R (R Z6972 u88 88) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,⟨Z1290,Z5345,Z1290,Z1290⟩,⟨Z2048,Z6342,Z2048,Z2048⟩,⟨(R Z2997 u126 126),(R Z7177 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4578,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5633 u48 48) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2270 107),Z6526,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,(R (R Z7332 u16 16) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R Z7366 u16 16),(R u65 Z19 65)⟩,⟨Z808,(R (R Z4757 u78 78) u93 93),Z808,Z808⟩,⟨Z1431,Z5695,Z1431,Z1431⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3586,Z7532,Z177⟩,⟨Z1006,Z4982,Z1006,Z1006⟩,⟨(R (R Z1619 u87 87) u93 93),Z6014,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2556 113),(R Z6826 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3810,(R Z7737 u92 92),Z331⟩,⟨(R Z1147 u88 88),(R (R (R Z5167 u48 48) u78 78) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1875 104),Z6198,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R Z2785 u126 126),(R Z7055 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4190,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1321,Z5394,Z1321,Z1321⟩,⟨Z2177,Z6392,Z2177,Z2177⟩,⟨(R u64 Z3065 64),Z7219,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z7421,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4833 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1519,(R (R Z5769 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u109 Z2360 109),Z6644,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3633,(R Z7588 u92 92),(R u1 Z199 1)⟩,⟨(R u23 Z1044 23),Z5030,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1654,Z6066,Z1654,Z1654⟩,⟨(R u113 Z2616 113),Z6892,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3862,Z7792,(R (R Z378 u16 16) u40 40)⟩,⟨(R u23 Z1164 23),Z5241,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1950,(R (R Z6254 u16 16) u92 92),Z1950,Z1950⟩,⟨Z2893,Z7092,Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),Z4263,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1350,(R (R (R Z5459 u48 48) u93 93) u112 112),Z1350,Z1350⟩,⟨(R u43 Z2218 43),Z6434,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3121 45),Z7263,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7448 u92 92),(R u65 Z68 65)⟩,⟨Z932,(R (R Z4897 u48 48) u112 112),Z932,Z932⟩,⟨Z1540,(R (R Z5838 u48 48) u112 112),Z1540,Z1540⟩,⟨(R u49 Z2505 49),Z6726,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z258,Z3684,(R Z7640 u88 88),Z258⟩,⟨Z1101,(R Z5078 u78 78),Z1101,Z1101⟩,⟨Z1755,Z6118,Z1755,Z1755⟩,⟨(R u120 Z2667 120),(R Z6934 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3984,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,Z5276,Z1254,Z1254⟩,⟨Z1994,(R Z6310 u92 92),Z1994,Z1994⟩,⟨Z2970,Z7137,Z2970,Z2970⟩⟩,⟨⟨(R Z617 u92 92),(R Z4472 u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1381,Z5597,Z1381,Z1381⟩,⟨(R u107 Z2237 107),(R Z6478 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3248,(R (R Z7310 u16 16) u92 92),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R (R Z7502 u88 88) u92 92),(R u65 Z130 65)⟩,⟨Z990,Z4939,Z990,Z990⟩,⟨(R u23 Z1581 23),Z5978,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2524 49),(R Z6777 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3735,(R Z7680 u88 88),(R Z295 u78 78)⟩,⟨Z1120,(R (R Z5116 u78 78) u93 93),Z1120,Z1120⟩,⟨(R u43 Z1793 43),Z6152,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2718 113),(R Z6980 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,⟨(R Z1305 u93 93),(R Z5352 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z6356 u88 88),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u43 Z3009 43),Z7189,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4632 u48 48) u112 112),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1414,(R (R Z5646 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u107 Z2277 107),(R Z6540 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3323,(R (R Z7338 u16 16) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R Z7390 u16 16),(R u65 Z23 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4765 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1435,(R Z5716 u93 93),Z1435,Z1435⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z184,Z3594,Z7537,Z184⟩,⟨Z1014,Z4990,Z1014,Z1014⟩,⟨(R Z1623 u87 87),Z6022,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2575,(R Z6843 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z348,Z3817,(R Z7759 u92 92),Z348⟩,⟨(R u23 Z1152 23),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u104 Z1882 104),Z6214,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u120 Z2815 120),(R Z7059 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4206,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1325,Z5402,Z1325,Z1325⟩,⟨Z2198,(R Z6404 u88 88),Z2198,Z2198⟩,⟨Z3076,(R Z7229 u88 88),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7426 u88 88),(R u1 Z40 1)⟩,⟨Z906,(R Z4856 u93 93),Z906,Z906⟩,⟨(R u62 Z1523 62),(R (R Z5780 u48 48) u112 112),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6678,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7597,(R u65 Z221 65)⟩,⟨Z1078,Z5044,Z1078,Z1078⟩,⟨(R (R Z1675 u88 88) u128 128),Z6076,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨Z2648,(R Z6917 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u104 Z383 104),Z3874,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u23 Z1169 23),Z5248,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R Z1964 u40 40),(R Z6260 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2928 113),Z7099,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z592,(R (R Z4294 u48 48) u112 112),Z592,Z592⟩,⟨(R Z1354 u92 92),Z5482,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2224 43),Z6442,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7285,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3512,Z7454,Z88⟩,⟨(R u23 Z941 23),(R Z4908 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R Z5856 u48 48) u112 112),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2509 113),Z6739,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3708,(R (R Z7647 u88 88) u92 92),Z267⟩,⟨Z1105,(R Z5082 u78 78),Z1105,Z1105⟩,⟨Z1774,(R Z6124 u88 88),Z1774,Z1774⟩,⟨(R u120 Z2671 120),(R Z6947 u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z463,(R (R Z4032 u48 48) u112 112),Z463,Z463⟩,⟨Z1270,(R (R Z5293 u48 48) u112 112),Z1270,Z1270⟩,⟨(R Z2018 u40 40),Z6320,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2986,Z7142,Z2986,Z2986⟩⟩,⟨⟨(R u45 Z628 45),(R Z4514 u93 93),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1386,Z5611,Z1386,Z1386⟩,⟨(R u107 Z2241 107),(R Z6488 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3258 u128 128),(R Z7321 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3564,(R Z7508 u88 88),Z158⟩,⟨Z994,Z4944,Z994,Z994⟩,⟨Z1585,(R Z5984 u88 88),Z1585,Z1585⟩,⟨(R u49 Z2528 49),(R Z6796 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3756,(R Z7694 u92 92),(R Z299 u78 78)⟩,⟨Z1129,(R Z5124 u78 78),Z1129,Z1129⟩,⟨Z1837,Z6160,Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R Z6999 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,(R Z4139 u78 78),Z501,Z501⟩,⟨Z1309,(R (R Z5358 u48 48) u112 112),Z1309,Z1309⟩,⟨(R u120 (R u104 Z2094 104) 120),Z6365,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R u107 Z3033 107),Z7193,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4697 u48 48) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1418,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1418,Z1418⟩,⟨(R u45 Z2301 45),(R Z6554 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3328,(R (R Z7343 u16 16) u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,Z7403,(R u65 Z27 65)⟩,⟨(R (R Z829 u78 78) u112 112),Z4781,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1468,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1468,Z1468⟩,⟨(R u109 Z2327 109),Z6618,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z188,Z3613,(R Z7569 u88 88),Z188⟩,⟨Z1031,Z5001,Z1031,Z1031⟩,⟨Z1627,(R Z6040 u16 16),Z1627,Z1627⟩,⟨(R u49 Z2590 49),Z6851,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3843,Z7773,(R Z352 u87 87)⟩,⟨(R u23 Z1156 23),(R Z5197 u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u45 Z1904 45),Z6226,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2821 120),(R Z7070 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z559,Z4220,Z559,Z559⟩,⟨Z1330,(R (R Z5411 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2203,Z6414,Z2203,Z2203⟩,⟨(R (R Z3100 u92 92) u128 128),Z7239,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R Z7432 u88 88),(R u1 Z44 1)⟩,⟨Z921,Z4865,Z921,Z921⟩,⟨(R u62 Z1528 62),(R (R Z5802 u48 48) u112 112),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2490 49),Z6692,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3656,Z7602,(R u65 Z231 65)⟩,⟨(R Z1093 u93 93),(R Z5060 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6102,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2652,(R (R Z6922 u16 16) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z390,Z3879,Z390,Z390⟩,⟨(R u23 Z1204 23),Z5257,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u104 Z1970 104),(R Z6282 u16 16),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2942,(R Z7110 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z604,(R (R Z4350 u48 48) u112 112),Z604,Z604⟩,⟨(R Z1359 u92 92),(R (R Z5489 u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z6454 u88 88) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z7296 u16 16),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨Z113,Z3531,Z7459,Z113⟩,⟨Z971,(R Z4915 u78 78),Z971,Z971⟩,⟨Z1573,Z5958,Z1573,Z1573⟩,⟨(R u113 Z2513 113),(R Z6754 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z272,Z3715,(R Z7653 u88 88),Z272⟩,⟨Z1109,(R Z5090 u78 78),Z1109,Z1109⟩,⟨Z1778,Z6133,Z1778,Z1778⟩,⟨Z2678,Z6962,Z2678,Z2678⟩⟩,⟨⟨Z474,Z4059,Z474,Z474⟩,⟨Z1278,Z5300,Z1278,Z1278⟩,⟨(R u104 Z2025 104),Z6334,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R Z2993 u126 126),Z7150,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4569 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1403,(R (R Z5620 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u43 Z2246 43),Z6506,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3263,(R Z7327 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z162,Z3572,Z7513,Z162⟩,⟨Z998,Z4951,Z998,Z998⟩,⟨(R u23 Z1589 23),Z5994,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2532 49),Z6809,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3769,Z7702,(R u23 Z308 23)⟩,⟨Z1139,(R Z5135 u78 78),Z1139,Z1139⟩,⟨Z1853,Z6174,Z1853,Z1853⟩,⟨(R Z2757 u56 56),Z7005,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4150 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1313,Z5376,Z1313,Z1313⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6370,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),Z7202,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z756,(R (R Z4706 u48 48) u112 112),Z756,Z756⟩,⟨Z1422,(R (R Z5667 u48 48) u112 112),Z1422,Z1422⟩,⟨(R u45 Z2308 45),(R Z6562 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3351,(R (R Z7353 u16 16) u92 92),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7362 u16 16),(R u1 Z9 1)⟩,⟨Z774,(R Z4752 u78 78),Z774,Z774⟩,⟨Z1428,Z5684,Z1428,Z1428⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z172,Z3582,(R Z7527 u92 92),Z172⟩,⟨Z1003,(R (R Z4961 u48 48) u112 112),Z1003,Z1003⟩,⟨Z1605,Z6002,Z1605,Z1605⟩,⟨(R u113 Z2553 113),(R Z6821 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u23 Z319 23),Z3795,(R Z7733 u92 92),(R u23 Z319 23)⟩,⟨(R Z1144 u88 88),(R (R (R Z5152 u48 48) u78 78) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1870 104),(R Z6188 u88 88),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u120 Z2773 120),(R Z7041 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1318,Z5387,Z1318,Z1318⟩,⟨Z2172,Z6386,Z2172,Z2172⟩,⟨Z3056,Z7216,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,Z7414,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4796,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1489,Z5762,Z1489,Z1489⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6638,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z193,Z3619,Z7579,Z193⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5016 u48 48) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u64 Z1640 64),(R Z6056 u88 88),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2605 113),(R Z6885 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z365,Z3858,Z7787,Z365⟩,⟨(R u23 Z1161 23),(R (R Z5217 u48 48) u112 112),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1939,(R Z6244 u16 16),Z1939,Z1939⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z7085 u92 92),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z581,(R (R Z4236 u48 48) u112 112),Z581,Z581⟩,⟨Z1341,(R Z5443 u93 93),Z1341,Z1341⟩,⟨(R u43 Z2214 43),Z6424,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,Z7257,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7442,(R u65 Z65 65)⟩,⟨Z927,Z4886,Z927,Z927⟩,⟨(R u62 Z1535 62),(R (R Z5823 u48 48) u112 112),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u49 Z2499 49),(R Z6715 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z244,Z3680,(R Z7634 u88 88),Z244⟩,⟨Z1098,(R Z5075 u78 78),Z1098,Z1098⟩,⟨Z1743,Z6114,Z1743,Z1743⟩,⟨Z2662,(R Z6929 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1215,(R Z5267 u93 93),Z1215,Z1215⟩,⟨(R u104 Z1985 104),Z6300,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2962,(R Z7128 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4450 u48 48) u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1364,(R Z5587 u93 93),Z1364,Z1364⟩,⟨(R u107 Z2234 107),(R Z6466 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3216 64),(R Z7305 u16 16),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,Z7490,(R u65 Z126 65)⟩,⟨Z986,Z4931,Z986,Z986⟩,⟨Z1578,Z5972,Z1578,Z1578⟩,⟨(R u113 Z2521 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,Z3722,(R Z7663 u88 88),Z289⟩,⟨Z1114,(R (R (R Z5097 u48 48) u78 78) u112 112),Z1114,Z1114⟩,⟨Z1784,Z6142,Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R Z6973 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z483,(R (R Z4102 u48 48) u112 112),Z483,Z483⟩,⟨(R Z1301 u93 93),Z5346,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u104 Z2076 104),Z6350,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2998 u126 126),(R (R Z7178 u16 16) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4602 u48 48) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5638 u48 48) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6534 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3318,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R Z7367 u16 16),(R u65 Z20 65)⟩,⟨Z809,(R Z4758 u78 78),Z809,Z809⟩,⟨Z1432,(R (R Z5699 u48 48) u112 112),Z1432,Z1432⟩,⟨(R u109 Z2319 109),Z6590,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z178,Z3589,Z7534,Z178⟩,⟨Z1007,Z4985,Z1007,Z1007⟩,⟨(R (R Z1620 u87 87) u93 93),Z6016,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2557 113),(R Z6827 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z3811,(R Z7738 u92 92),Z335⟩,⟨(R u23 Z1149 23),(R Z5169 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u104 Z1876 104),Z6200,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2787,(R (R Z7056 u16 16) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),Z4192,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1322,Z5396,Z1322,Z1322⟩,⟨Z2178,Z6394,Z2178,Z2178⟩,⟨Z3067,Z7223,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R Z7423 u88 88),(R u1 Z37 1)⟩,⟨Z883,(R (R Z4844 u48 48) u112 112),Z883,Z883⟩,⟨Z1520,Z5771,Z1520,Z1520⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6646,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R Z7589 u92 92),(R u1 Z200 1)⟩,⟨(R u23 Z1056 23),(R (R Z5031 u48 48) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R (R Z1672 u88 88) u92 92),Z6068,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2617 113),Z6898,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3866,Z7794,(R (R Z379 u16 16) u40 40)⟩,⟨(R u23 Z1166 23),(R (R Z5242 u48 48) u112 112),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1953,(R (R Z6256 u16 16) u92 92),Z1953,Z1953⟩,⟨(R u49 Z2902 49),(R Z7095 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z589,Z4266,Z589,Z589⟩,⟨Z1351,(R Z5461 u93 93),Z1351,Z1351⟩,⟨(R u43 Z2221 43),Z6436,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3124 45),Z7265,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z7449 u92 92),(R u65 Z69 65)⟩,⟨Z933,(R Z4904 u78 78),Z933,Z933⟩,⟨Z1556,(R (R Z5844 u48 48) u112 112),Z1556,Z1556⟩,⟨(R u113 Z2506 113),(R Z6732 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3686,(R Z7641 u88 88),Z261⟩,⟨Z1102,(R Z5079 u78 78),Z1102,Z1102⟩,⟨Z1756,Z6120,Z1756,Z1756⟩,⟨Z2668,Z6937,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z440 65),Z3985,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1255,(R (R Z5280 u48 48) u112 112),Z1255,Z1255⟩,⟨Z2008,(R Z6312 u92 92),Z2008,Z2008⟩,⟨Z2975,Z7138,Z2975,Z2975⟩⟩,⟨⟨(R u45 Z622 45),Z4474,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1382,(R Z5598 u93 93),Z1382,Z1382⟩,⟨(R u107 Z2238 107),(R Z6480 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3250,(R Z7311 u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z141,Z3560,(R Z7503 u88 88),Z141⟩,⟨Z991,Z4940,Z991,Z991⟩,⟨Z1582,Z5980,Z1582,Z1582⟩,⟨(R u49 Z2525 49),(R Z6783 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z296,Z3737,(R Z7683 u88 88),Z296⟩,⟨Z1126,(R Z5117 u78 78),Z1126,Z1126⟩,⟨(R u107 Z1818 107),Z6154,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R Z6992 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,(R Z4122 u78 78),Z489,Z489⟩,⟨(R Z1306 u93 93),Z5353,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u120 (R u104 Z2085 104) 120),Z6358,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u43 Z3018 43),(R Z7190 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z724,(R (R Z4656 u48 48) u112 112),Z724,Z724⟩,⟨Z1415,(R Z5653 u93 93),Z1415,Z1415⟩,⟨(R u107 Z2278 107),(R Z6542 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3324,(R (R Z7339 u16 16) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7399 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z826 u78 78) u112 112),Z4768,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1437,(R (R (R Z5720 u48 48) u93 93) u112 112),Z1437,Z1437⟩,⟨(R u109 Z2323 109),Z6604,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z185,Z3595,Z7543,Z185⟩,⟨Z1018,Z4996,Z1018,Z1018⟩,⟨(R (R Z1624 u87 87) u93 93),Z6032,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2576 49),(R Z6846 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3823,(R Z7761 u92 92),(R Z349 u87 87)⟩,⟨(R u23 Z1153 23),(R Z5180 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1887,Z6218,Z1887,Z1887⟩,⟨(R u120 Z2816 120),(R Z7060 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4208,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1326,(R (R Z5403 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2200,Z6406,Z2200,Z2200⟩,⟨Z3080,(R Z7230 u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7429 u88 88),(R u1 Z41 1)⟩,⟨Z907,Z4860,Z907,Z907⟩,⟨Z1525,(R (R Z5782 u48 48) u112 112),Z1525,Z1525⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6682,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3652,Z7598,(R u65 Z225 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5048 u48 48) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6084,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2649 u56 56),(R Z6919 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z384,Z3875,Z384,Z384⟩,⟨(R u23 Z1173 23),Z5252,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R Z1965 u40 40),(R Z6264 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2930 113),Z7102,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z593,(R (R Z4296 u48 48) u112 112),Z593,Z593⟩,⟨(R Z1355 u92 92),(R (R Z5483 u48 48) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2225 43),Z6444,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u62 Z3159 62) 64),(R Z7293 u16 16),(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7456,(R u1 Z89 1)⟩,⟨(R u23 Z953 23),(R Z4909 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R Z5867 u48 48) u112 112),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2510 113),Z6740,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,Z3710,(R (R Z7648 u88 88) u92 92),Z268⟩,⟨Z1106,(R (R (R Z5083 u48 48) u78 78) u112 112),Z1106,Z1106⟩,⟨Z1775,Z6126,Z1775,Z1775⟩,⟨(R u120 Z2672 120),Z6950,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z466,Z4054,Z466,Z466⟩,⟨Z1273,Z5295,Z1273,Z1273⟩,⟨(R Z2020 u40 40),Z6322,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2987,Z7143,Z2987,Z2987⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4534 u48 48) u93 93) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1397,(R (R Z5612 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2242,(R Z6494 u92 92),Z2242,Z2242⟩,⟨(R Z3260 u128 128),(R (R Z7322 u16 16) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3566,(R Z7509 u88 88),Z159⟩,⟨Z995,Z4946,Z995,Z995⟩,⟨(R u23 Z1586 23),Z5986,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2529 49),Z6797,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3763,(R Z7695 u92 92),Z300⟩,⟨Z1130,(R (R Z5127 u78 78) u93 93),Z1130,Z1130⟩,⟨Z1840,Z6162,Z1840,Z1840⟩,⟨Z2731,Z7001,Z2731,Z2731⟩⟩,⟨⟨(R Z506 u78 78),(R Z4142 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1310,(R Z5363 u93 93),Z1310,Z1310⟩,⟨(R (R u104 Z2097 104) u112 112),Z6366,(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,⟨(R u107 Z3035 107),Z7194,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4698 u48 48) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1419,(R Z5662 u93 93),Z1419,Z1419⟩,⟨(R u45 Z2305 45),(R Z6556 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,(R Z7344 u16 16),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,Z7406,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4786,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1471,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1471,Z1471⟩,⟨(R u109 Z2328 109),Z6620,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z189,Z3614,(R Z7570 u88 88),Z189⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5002 u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1630,Z6044,Z1630,Z1630⟩,⟨(R u49 Z2591 49),Z6852,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3847,Z7774,Z353⟩,⟨(R u23 Z1157 23),Z5200,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1913,(R Z6236 u16 16),Z1913,Z1913⟩,⟨Z2827,Z7073,Z2827,Z2827⟩⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨Z1333,Z5434,Z1333,Z1333⟩,⟨Z2204,Z6416,Z2204,Z2204⟩,⟨(R (R Z3101 u92 92) u128 128),Z7240,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7434 u92 92),(R u1 Z45 1)⟩,⟨Z922,(R (R Z4871 u48 48) u112 112),Z922,Z922⟩,⟨(R u62 Z1529 62),(R (R Z5808 u48 48) u112 112),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u49 Z2491 49),Z6694,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,Z7608,(R u65 Z232 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5061 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6104,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2653 u56 56),(R Z6923 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u23 Z1206 23),(R Z5258 u93 93),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u104 Z1973 104),(R Z6284 u16 16),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2946,(R Z7114 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z606,(R (R Z4352 u48 48) u112 112),Z606,Z606⟩,⟨Z1360,(R (R Z5494 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R (R Z7297 u16 16) u92 92),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7464,(R u65 Z115 65)⟩,⟨Z982,(R (R (R Z4916 u48 48) u78 78) u112 112),Z982,Z982⟩,⟨(R u23 Z1574 23),Z5960,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2515 113),Z6755,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z273,Z3716,(R Z7655 u88 88),Z273⟩,⟨Z1110,(R (R Z5091 u78 78) u93 93),Z1110,Z1110⟩,⟨Z1779,Z6134,Z1779,Z1779⟩,⟨Z2681,Z6963,Z2681,Z2681⟩⟩,⟨⟨Z475,Z4070,Z475,Z475⟩,⟨Z1279,(R (R Z5304 u48 48) u112 112),Z1279,Z1279⟩,⟨(R u104 Z2032 104),Z6336,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z2994 u126 126),(R Z7173 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4570 u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1404,Z5626,Z1404,Z1404⟩,⟨(R u43 Z2250 43),Z6514,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7328 u16 16),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨Z164,Z3574,Z7514,Z164⟩,⟨Z999,Z4953,Z999,Z999⟩,⟨(R u23 Z1590 23),Z5996,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2549 113),Z6810,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3773,Z7703,Z309⟩,⟨Z1140,(R (R Z5142 u78 78) u93 93),Z1140,Z1140⟩,⟨(R Z1858 u40 40),Z6178,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 Z2763 120),Z7006,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4168 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1314,(R (R Z5377 u48 48) u112 112),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6372,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),Z7204,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z758,(R (R Z4708 u48 48) u112 112),Z758,Z758⟩,⟨Z1423,Z5669,Z1423,Z1423⟩,⟨(R u45 Z2310 45),(R Z6564 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3353,(R (R Z7354 u16 16) u92 92),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z7363 u16 16),(R u1 Z12 1)⟩,⟨Z775,(R Z4755 u78 78),Z775,Z775⟩,⟨Z1429,(R (R Z5688 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z173,Z3583,(R Z7529 u92 92),Z173⟩,⟨Z1004,Z4963,Z1004,Z1004⟩,⟨Z1608,Z6010,Z1608,Z1608⟩,⟨(R u113 Z2554 113),(R Z6824 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3799,(R Z7734 u92 92),(R u23 Z320 23)⟩,⟨(R Z1145 u88 88),(R (R (R Z5160 u48 48) u78 78) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1873,Z6190,Z1873,Z1873⟩,⟨(R u120 Z2776 120),Z7044,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4178 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1319,Z5391,Z1319,Z1319⟩,⟨Z2175,Z6388,Z2175,Z2175⟩,⟨Z3061,(R Z7217 u92 92),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,Z7415,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4808 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1490,(R (R Z5763 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u45 Z2338 45),Z6640,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z194,Z3620,Z7580,Z194⟩,⟨(R (R Z1041 u88 88) u92 92),Z5018,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u64 Z1643 64),Z6060,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2613 113),Z6887,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3860,Z7788,(R (R Z375 u16 16) u40 40)⟩,⟨(R u23 Z1162 23),Z5219,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1943,(R (R Z6247 u16 16) u88 88),Z1943,Z1943⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7086,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4252,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1342,(R (R Z5449 u48 48) u112 112),Z1342,Z1342⟩,⟨(R u43 Z2216 43),Z6430,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7258,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R Z7444 u92 92),(R u65 Z66 65)⟩,⟨Z930,(R (R Z4889 u48 48) u112 112),Z930,Z930⟩,⟨(R u62 Z1538 62),(R (R Z5829 u48 48) u112 112),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u49 Z2500 49),(R Z6721 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z247,Z3682,(R Z7635 u88 88),Z247⟩,⟨Z1099,(R Z5076 u78 78),Z1099,Z1099⟩,⟨Z1745,Z6116,Z1745,Z1745⟩,⟨Z2663,(R Z6930 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1218,Z5270,Z1218,Z1218⟩,⟨Z1987,(R Z6304 u88 88),Z1987,Z1987⟩,⟨(R u62 Z2963 62),(R Z7129 u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4452 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1365,(R (R Z5593 u48 48) u112 112),Z1365,Z1365⟩,⟨(R u107 Z2235 107),(R Z6468 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3220 64),(R Z7307 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,Z7492,(R u65 Z127 65)⟩,⟨(R Z988 u87 87),(R (R Z4932 u48 48) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1579,Z5974,Z1579,Z1579⟩,⟨Z2522,(R Z6770 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z292,Z3724,(R Z7664 u88 88),Z292⟩,⟨Z1115,(R Z5099 u78 78),Z1115,Z1115⟩,⟨(R u43 Z1789 43),Z6144,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),(R Z6974 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z484,(R (R Z4103 u48 48) u112 112),Z484,Z484⟩,⟨(R Z1302 u93 93),(R (R Z5347 u48 48) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z6352,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨Z2999,(R Z7179 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4604 u48 48) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1411 u92 92),Z5640,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6536 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3321,(R (R Z7334 u16 16) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R Z7368 u16 16),(R u65 Z21 65)⟩,⟨Z811,(R Z4760 u78 78),Z811,Z811⟩,⟨Z1433,(R (R Z5701 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z179,Z3591,Z7535,Z179⟩,⟨Z1008,(R (R Z4986 u48 48) u112 112),Z1008,Z1008⟩,⟨(R Z1621 u93 93),Z6018,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2558 113),Z6830,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3813,(R Z7739 u92 92),Z341⟩,⟨(R u23 Z1150 23),(R (R (R Z5173 u48 48) u78 78) u112 112),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1879,Z6202,Z1879,Z1879⟩,⟨(R u23 Z2802 23),(R Z7057 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u107 Z548 107),Z4202,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1323,(R (R Z5398 u48 48) u112 112),Z1323,Z1323⟩,⟨Z2193,Z6396,Z2193,Z2193⟩,⟨Z3068,(R Z7227 u88 88),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R (R Z7424 u88 88) u92 92),(R u1 Z38 1)⟩,⟨Z904,Z4846,Z904,Z904⟩,⟨Z1521,(R (R Z5774 u48 48) u112 112),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6674,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3637,(R Z7592 u92 92),(R u1 Z201 1)⟩,⟨(R u23 Z1057 23),(R (R Z5037 u48 48) u112 112),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6070,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2626,(R Z6901 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨(R u23 Z1167 23),Z5244,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1961,(R Z6257 u16 16),Z1961,Z1961⟩,⟨(R u113 Z2921 113),(R Z7097 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4276,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1352,(R (R Z5468 u48 48) u112 112),Z1352,Z1352⟩,⟨(R u43 Z2222 43),Z6438,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3143 109),Z7267,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R Z7451 u92 92),(R u65 Z70 65)⟩,⟨Z934,(R Z4905 u78 78),Z934,Z934⟩,⟨(R (R Z1567 u93 93) u126 126),(R (R Z5846 u48 48) u112 112),(R (R Z1567 u93 93) u126 126),(R (R Z1567 u93 93) u126 126)⟩,⟨(R u113 Z2507 113),Z6735,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3688,(R (R Z7643 u88 88) u92 92),Z262⟩,⟨Z1103,(R Z5080 u78 78),Z1103,Z1103⟩,⟨Z1768,(R Z6121 u88 88),Z1768,Z1768⟩,⟨Z2669,Z6938,Z2669,Z2669⟩⟩,⟨⟨Z455,Z4012,Z455,Z455⟩,⟨Z1266,(R (R Z5287 u48 48) u112 112),Z1266,Z1266⟩,⟨Z2012,Z6314,Z2012,Z2012⟩,⟨Z2976,Z7140,Z2976,Z2976⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4494 u48 48) u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1383,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1383,Z1383⟩,⟨(R u107 Z2239 107),(R Z6482 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3252,(R Z7317 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z148,Z3561,(R Z7504 u88 88),Z148⟩,⟨Z992,(R Z4941 u93 93),Z992,Z992⟩,⟨(R u23 Z1583 23),(R Z5981 u88 88),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2526 49),Z6784,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3739,(R Z7688 u92 92),(R Z297 u78 78)⟩,⟨Z1127,(R Z5120 u78 78),Z1127,Z1127⟩,⟨(R u107 Z1827 107),Z6156,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2720 113),(R Z6996 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,(R Z4124 u78 78),Z499,Z499⟩,⟨Z1307,Z5355,Z1307,Z1307⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z6362 u92 92),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u107 Z3028 107),Z7191,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4674 u48 48) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1416,(R Z5654 u93 93),Z1416,Z1416⟩,⟨(R Z2294 u112 112),(R Z6550 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3325,(R (R Z7340 u16 16) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7401 u92 92),(R u65 Z25 65)⟩,⟨(R (R Z827 u78 78) u112 112),Z4774,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1438,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1438,Z1438⟩,⟨(R u109 Z2324 109),Z6612,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z186,Z3602,(R Z7567 u88 88),Z186⟩,⟨Z1019,(R (R Z4997 u48 48) u112 112),Z1019,Z1019⟩,⟨Z1625,Z6036,Z1625,Z1625⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3830,Z7771,(R Z350 u87 87)⟩,⟨(R u23 Z1154 23),(R (R (R Z5184 u48 48) u78 78) u112 112),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1890,Z6220,Z1890,Z1890⟩,⟨(R u120 Z2818 120),(R Z7065 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4214,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1327,Z5405,Z1327,Z1327⟩,⟨Z2201,(R Z6410 u92 92),Z2201,Z2201⟩,⟨Z3092,(R Z7234 u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z7430 u88 88),(R u1 Z42 1)⟩,⟨Z908,Z4861,Z908,Z908⟩,⟨(R u62 Z1526 62),(R (R Z5791 u48 48) u112 112),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6684,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3653,Z7600,(R u65 Z226 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5050 u48 48) u112 112),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6092,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2650 u56 56),(R (R Z6920 u16 16) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u104 Z386 104),Z3876,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u23 Z1202 23),(R (R Z5253 u48 48) u112 112),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z1967 u40 40),(R Z6276 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2934 113),Z7104,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z596,(R Z4326 u93 93),Z596,Z596⟩,⟨(R Z1356 u92 92),Z5485,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2226 107),(R Z6450 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u62 Z3160 62) 64),(R Z7294 u16 16),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z7457,(R u1 Z91 1)⟩,⟨Z960,(R (R Z4910 u78 78) u93 93),Z960,Z960⟩,⟨(R (R Z1571 u78 78) u126 126),Z5903,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2511 113),(R Z6748 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3712,(R (R Z7650 u88 88) u92 92),Z269⟩,⟨Z1107,(R Z5085 u78 78),Z1107,Z1107⟩,⟨Z1776,(R Z6130 u92 92),Z1776,Z1776⟩,⟨(R u120 Z2673 120),Z6956,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,⟨Z1275,Z5297,Z1275,Z1275⟩,⟨(R Z2021 u40 40),Z6330,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2988,Z7147,Z2988,Z2988⟩⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1398,Z5614,Z1398,Z1398⟩,⟨(R u43 Z2244 43),Z6501,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3261 u128 128),(R Z7323 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3569,(R Z7510 u88 88),Z160⟩,⟨Z996,(R (R Z4947 u48 48) u112 112),Z996,Z996⟩,⟨(R u23 Z1587 23),(R Z5990 u92 92),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u23 Z306 23),Z3765,Z7697,(R u23 Z306 23)⟩,⟨Z1131,(R Z5132 u78 78),Z1131,Z1131⟩,⟨Z1841,Z6164,Z1841,Z1841⟩,⟨Z2734,Z7002,Z2734,Z2734⟩⟩,⟨⟨(R Z507 u78 78),(R Z4144 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1311,(R (R (R Z5368 u48 48) u93 93) u112 112),Z1311,Z1311⟩,⟨Z2102,Z6367,Z2102,Z2102⟩,⟨(R u107 Z3037 107),Z7198,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z750,(R (R Z4699 u48 48) u112 112),Z750,Z750⟩,⟨Z1420,Z5663,Z1420,Z1420⟩,⟨(R u45 Z2306 45),(R Z6558 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R Z7350 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R Z7411 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4791,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1477,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z6621,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z190,Z3615,(R Z7574 u88 88),Z190⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5003 u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u64 Z1634 64),Z6048,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2602 113),Z6853,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3848,Z7777,Z354⟩,⟨(R u23 Z1158 23),Z5201,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1924 109),(R Z6238 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2839 u87 87),Z7079,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z568,Z4227,Z568,Z568⟩,⟨Z1338,Z5435,Z1338,Z1338⟩,⟨Z2205,Z6418,Z2205,Z2205⟩,⟨(R Z3102 u92 92),Z7246,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,Z7435,(R u65 Z62 65)⟩,⟨Z923,(R (R Z4878 u48 48) u112 112),Z923,Z923⟩,⟨Z1531,(R (R Z5810 u48 48) u112 112),Z1531,Z1531⟩,⟨(R u49 Z2492 49),Z6696,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,Z7609,(R u65 Z233 65)⟩,⟨Z1095,(R Z5065 u78 78),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6108 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2654 u56 56),(R Z6925 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u104 Z394 104),Z3881,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u23 Z1207 23),(R Z5262 u93 93),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u104 Z1981 104),Z6294,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u62 Z2947 62),(R Z7115 u88 88),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z609,Z4359,Z609,Z609⟩,⟨Z1361,Z5496,Z1361,Z1361⟩,⟨(R u107 Z2230 107),(R Z6458 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3176 62),(R Z7298 u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7481,(R u65 Z116 65)⟩,⟨(R Z983 u87 87),Z4924,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1575,Z5962,Z1575,Z1575⟩,⟨(R u113 Z2516 113),Z6760,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3718,(R Z7656 u88 88),Z276⟩,⟨Z1111,(R Z5094 u78 78),Z1111,Z1111⟩,⟨Z1780,Z6136,Z1780,Z1780⟩,⟨(R u49 Z2682 49),Z6967,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z477,Z4074,Z477,Z477⟩,⟨Z1283,(R (R Z5306 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2038,Z6338,Z2038,Z2038⟩,⟨(R Z2995 u126 126),(R Z7175 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z688,(R (R Z4571 u48 48) u112 112),Z688,Z688⟩,⟨(R Z1407 u92 92),(R (R Z5627 u48 48) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2251 43),Z6518,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7329 u16 16),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨Z165,Z3575,(R Z7522 u92 92),Z165⟩,⟨Z1000,Z4954,Z1000,Z1000⟩,⟨Z1591,Z5997,Z1591,Z1591⟩,⟨(R u113 Z2550 113),Z6815,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3774,Z7705,(R u23 Z310 23)⟩,⟨Z1141,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z1141,Z1141⟩,⟨(R Z1859 u40 40),Z6182,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u120 Z2764 120),Z7007,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z512,(R (R (R Z4169 u48 48) u78 78) u112 112),Z512,Z512⟩,⟨Z1315,Z5379,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6374,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7205 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z764,(R Z4733 u78 78),Z764,Z764⟩,⟨Z1424,Z5671,Z1424,Z1424⟩,⟨(R u45 Z2311 45),Z6570,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3357,(R (R Z7357 u16 16) u92 92),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39106 ok39106)
