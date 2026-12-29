import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34813 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215325) (lf 8316590553594916) (lf 3589)) (node (lf 30781295237) (lf 27681922064) (lf 30781295237) (lf 30781295237)) (node (lf 8471737907) (lf 14183076237376) (lf 8471737907) (lf 8471737907)) (node (lf 114331) (lf 5850795049756684) (lf 114331) (lf 114331))) (node (node (lf 27017941639) (lf 209223) (lf 6697973597108272) (lf 27017941639)) (node (lf 5372023466279846922) (lf 23118501916) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25684438174) (lf 15346760174604) (lf 25684438174) (lf 25684438174)) (node (lf 27577927) (lf 6626912825795596) (lf 27577927) (lf 27577927))) (node (node (lf 10876100109) (lf 201607) (lf 10876100109) (lf 10876100109)) (node (lf 8468586027) (lf 21239463966) (lf 8468586027) (lf 8468586027)) (node (lf 104011) (lf 16247770109988) (lf 104011) (lf 104011)) (node (lf 17074804303) (lf 5992633124538388) (lf 17074804303) (lf 17074804303))) (node (node (lf 42283671) (lf 51167308) (lf 42283671) (lf 42283671)) (node (lf 46489261) (lf 23118518316) (lf 46489261) (lf 46489261)) (node (lf 29181184661) (lf 14315161690120) (lf 29181184661) (lf 29181184661)) (node (lf 65399513) (lf 16791216646192) (lf 65399513) (lf 65399513)))) (node (node (node (lf 99987) (lf 202023) (lf 8385997494050854) (lf 99987)) (node (lf 31050257063) (lf 11565298372632) (lf 31050257063) (lf 31050257063)) (node (lf 25684698795) (lf 28487231552) (lf 25684698795) (lf 25684698795)) (node (lf 49759) (lf 12253578421260) (lf 49759) (lf 49759))) (node (node (lf 40704651) (lf 218453) (lf 6909217538604082) (lf 40704651)) (node (lf 8200149547) (lf 27669331996) (lf 8200149547) (lf 8200149547)) (node (lf 11428727301) (lf 16246153205772) (lf 11428727301) (lf 11428727301)) (node (lf 12674634408839240) (lf 7331837223405580) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 40708755) (lf 26213891100) (lf 40708755) (lf 40708755)) (node (lf 14914706983) (lf 11979770584104) (lf 14914706983) (lf 14914706983)) (node (lf 106063) (lf 16383600024618) (lf 106063) (lf 106063)) (node (lf 62771889) (lf 6697145205284884) (lf 62771889) (lf 62771889))) (node (node (lf 15482395) (lf 22559078416) (lf 15482395) (lf 15482395)) (node (lf 25012299410) (lf 23379083310) (lf 25012299410) (lf 25012299410)) (node (lf 111315) (lf 6626087655197704) (lf 111315) (lf 111315)) (node (lf 64338621) (lf 13494560786494) (lf 64338621) (lf 64338621)))) (node (node (node (lf 39131781) (lf 203057) (lf 8389845784776742) (lf 39131781)) (node (lf 6587435529) (lf 20426293272) (lf 6587435529) (lf 6587435529)) (node (lf 17070637) (lf 33079372) (lf 17070637) (lf 17070637)) (node (lf 124645) (lf 8174063136557068) (lf 124645) (lf 124645))) (node (node (lf 10346576397) (lf 220075) (lf 8389848737566780) (lf 10346576397)) (node (lf 14645746213) (lf 28479367196) (lf 14645746213) (lf 14645746213)) (node (lf 60658375) (lf 14523739169812) (lf 60658375) (lf 60658375)) (node (lf 33481396905) (lf 13078212672526) (lf 33481396905) (lf 33481396905))) (node (node (lf 14588969297028) (lf 26213940254) (lf 14588969297028) (lf 14588969297028)) (node (lf 23533014671) (lf 13766476992552) (lf 23533014671) (lf 23533014671)) (node (lf 8389164252632206) (lf 16247776401468) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65922739) (lf 13491071125540) (lf 65922739) (lf 65922739))) (node (node (lf 81439) (lf 14178781253648) (lf 81439) (lf 81439)) (node (lf 21181183838228) (lf 24447582262) (lf 21181183838228) (lf 21181183838228)) (node (lf 25473621) (lf 6697281033626632) (lf 25473621) (lf 25473621)) (node (lf 199555) (lf 8385310030842916) (lf 199555) (lf 199555)))) (node (node (node (lf 52236935) (lf 198973) (lf 8316453919946794) (lf 52236935)) (node (lf 23800924809) (lf 21223193628) (lf 23800924809) (lf 23800924809)) (node (lf 17062723119) (lf 15346759126024) (lf 17062723119) (lf 17062723119)) (node (lf 30722629) (lf 6696731814679564) (lf 30722629) (lf 30722629))) (node (node (lf 10615537167) (lf 207213) (lf 10615537167) (lf 10615537167)) (node (lf 23801973389) (lf 11978428406814) (lf 23801973389) (lf 23801973389)) (node (lf 31325523593) (lf 28371402820) (lf 31325523593) (lf 31325523593)) (node (lf 8812479994762410) (lf 8316450161850382) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 48050839) (lf 26221248570) (lf 48050839) (lf 48050839)) (node (lf 6589012521) (lf 12530063273004) (lf 6589012521) (lf 6589012521)) (node (lf 54894281) (lf 6202225919532040) (lf 54894281) (lf 54894281)) (node (lf 33354359) (lf 12117486886954) (lf 33354359) (lf 33354359))) (node (node (lf 82584) (lf 24989692944) (lf 82584) (lf 82584)) (node (lf 64843431) (lf 14181197185082) (lf 64843431) (lf 64843431)) (node (lf 47691) (lf 8177086256685064) (lf 47691) (lf 47691)) (node (lf 208141) (lf 8315628480913444) (lf 208141) (lf 208141))))) (node (node (node (node (lf 34311) (lf 210207) (lf 8388196248887332) (lf 34311)) (node (lf 30645766788) (lf 33079312) (lf 30645766788) (lf 30645766788)) (node (lf 5658706694147429402) (lf 26876612672) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 128715) (lf 6624851241478156) (lf 128715) (lf 128715))) (node (node (lf 27022144137) (lf 216397) (lf 8316454725253168) (lf 27022144137)) (node (lf 31587130027) (lf 23379074076) (lf 31587130027) (lf 31587130027)) (node (lf 17071677) (lf 15348102357004) (lf 17071677) (lf 17071677)) (node (lf 62771943) (lf 6697968765270028) (lf 62771943) (lf 62771943))) (node (node (lf 6581131785) (lf 213375) (lf 6581131785) (lf 6581131785)) (node (lf 6589009423) (lf 21239470110) (lf 6589009423) (lf 6589009423)) (node (lf 54367883) (lf 15349988228134) (lf 54367883) (lf 54367883)) (node (lf 12886153764576302) (lf 8314801699702804) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 40184457) (lf 28505325652) (lf 40184457) (lf 40184457)) (node (lf 91699) (lf 14591647590444) (lf 91699) (lf 91699)) (node (lf 8600134121530564) (lf 5851894024521736) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33355323) (lf 14317583900722) (lf 33355323) (lf 33355323)))) (node (node (node (lf 5509637) (lf 197931) (lf 8386134933005350) (lf 5509637)) (node (lf 12530342776454) (lf 11840184145944) (lf 12530342776454) (lf 12530342776454)) (node (lf 8809175004832938) (lf 14595394672712) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114383) (lf 14315162738700) (lf 114383) (lf 114383))) (node (node (lf 53288587) (lf 217431) (lf 7331431348993084) (lf 53288587)) (node (lf 6051088909) (lf 33062940) (lf 6051088909) (lf 6051088909)) (node (lf 30791799493) (lf 14522663851022) (lf 30791799493) (lf 30791799493)) (node (lf 12674634408824872) (lf 8388193027661836) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 7400970914441363) (lf 28505319452) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5444222897855679502) (lf 12804388058152) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 6020121941324106766) (lf 14525357128752) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62235313) (lf 8597101312237588) (lf 62235313) (lf 62235313))) (node (node (lf 41760395) (lf 16791568) (lf 41760395) (lf 41760395)) (node (lf 16016933) (lf 23379089454) (lf 16016933) (lf 16016933)) (node (lf 111255) (lf 8385306272746504) (lf 111255) (lf 111255)) (node (lf 33618507964) (lf 16793095694398) (lf 33618507964) (lf 33618507964)))) (node (node (node (lf 51718789) (lf 212277) (lf 6697148158074922) (lf 51718789)) (node (lf 10421727417093128) (lf 13764329508888) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 11122667829090332) (lf 17070110589006) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 118467) (lf 5992769489751052) (lf 118467) (lf 118467))) (node (node (lf 4830535840239196676) (lf 202083) (lf 8317006360119358) (lf 4830535840239196676)) (node (lf 5408123594653059084) (lf 33319088156) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 60657287) (lf 29973626916) (lf 60657287) (lf 60657287)) (node (lf 28628523) (lf 8174063404992526) (lf 28628523) (lf 28628523))) (node (node (lf 28494080644) (lf 23105406508) (lf 28494080644) (lf 28494080644)) (node (lf 32123999887) (lf 14178785991720) (lf 32123999887) (lf 32123999887)) (node (lf 13040393805) (lf 5216926054750216) (lf 13040393805) (lf 13040393805)) (node (lf 31779413) (lf 16377289169956) (lf 31779413) (lf 31779413))) (node (node (lf 10069198377856014) (lf 23105394704) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 10915272581735462) (lf 24460689462) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 25473609) (lf 6909074462504968) (lf 25473609) (lf 25473609)) (node (lf 206083) (lf 6626366291203108) (lf 206083) (lf 206083)))) (node (node (node (lf 43855495) (lf 213313) (lf 8316591358901290) (lf 43855495)) (node (lf 31317117577) (lf 21231582236) (lf 31317117577) (lf 31317117577)) (node (lf 8471207455) (lf 14525078206472) (lf 8471207455) (lf 8471207455)) (node (lf 64344805) (lf 8315212942824460) (lf 64344805) (lf 64344805))) (node (node (lf 27824823947) (lf 203119) (lf 27824823947) (lf 27824823947)) (node (lf 31856089741) (lf 8738252460682270) (lf 31856089741) (lf 31856089741)) (node (lf 31329718981) (lf 15346766466084) (lf 31329718981) (lf 31329718981)) (node (lf 25028547102764) (lf 11703824700436) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 48053911) (lf 51157056) (lf 48053911) (lf 48053911)) (node (lf 6589010449) (lf 13766999703596) (lf 6589010449) (lf 6589010449)) (node (lf 58963) (lf 5780425768183816) (lf 58963) (lf 58963)) (node (lf 65400563) (lf 13491876431914) (lf 65400563) (lf 65400563))) (node (node (lf 26147) (lf 27669331984) (lf 26147) (lf 26147)) (node (lf 8668436843023510) (lf 24997560378) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42523) (lf 8389841758244872) (lf 42523) (lf 42523)) (node (lf 211217) (lf 8315765919867940) (lf 211217) (lf 211217))))) (node (node (node (node (lf 71301) (lf 218399) (lf 6204154091426854) (lf 71301)) (node (lf 7392742919) (lf 13764315330584) (lf 7392742919) (lf 7392742919)) (node (lf 25685227187) (lf 33317492800) (lf 25685227187) (lf 25685227187)) (node (lf 113245) (lf 8172963624921100) (lf 113245) (lf 113245))) (node (node (lf 13766483841670) (lf 216399) (lf 7331429738380336) (lf 13766483841670)) (node (lf 31590276779) (lf 24452819996) (lf 31590276779) (lf 31590276779)) (node (lf 35395) (lf 14525347691532) (lf 35395) (lf 35395)) (node (lf 64872167) (lf 8316449893414924) (lf 64872167) (lf 64872167))) (node (node (lf 9573450028423176) (lf 25200144) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 14911036943) (lf 21239480350) (lf 14911036943) (lf 14911036943)) (node (lf 10354461197) (lf 14523744937002) (lf 10354461197) (lf 10354461197)) (node (lf 62770895) (lf 8314939138657300) (lf 62770895) (lf 62770895))) (node (node (lf 56967833) (lf 33337176160) (lf 56967833) (lf 56967833)) (node (lf 30176819) (lf 12530323844142) (lf 30176819) (lf 30176819)) (node (lf 45651) (lf 6625950216243208) (lf 45651) (lf 45651)) (node (lf 128699) (lf 16791485081650) (lf 128699) (lf 128699)))) (node (node (node (lf 18094597) (lf 208171) (lf 7331290957248550) (lf 18094597)) (node (lf 15829952974470) (lf 12527371054104) (lf 15829952974470) (lf 15829952974470)) (node (lf 8809174868251802) (lf 14595405686856) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 52837) (lf 16789063919628) (lf 52837) (lf 52837))) (node (node (lf 72205) (lf 212315) (lf 7331843665856572) (lf 72205)) (node (lf 14641550861) (lf 26876612636) (lf 14641550861) (lf 14641550861)) (node (lf 14595424355460) (lf 21513676308) (lf 14595424355460) (lf 14595424355460)) (node (lf 61197993) (lf 8390117173024780) (lf 61197993) (lf 61197993))) (node (node (lf 7614997) (lf 13423693290526) (lf 7614997) (lf 7614997)) (node (lf 32124526251) (lf 22568534056) (lf 32124526251) (lf 32124526251)) (node (lf 32132931275) (lf 15971284734000) (lf 32132931275) (lf 32132931275)) (node (lf 16386971771056) (lf 8598063384919060) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 12803069781130) (lf 33317468176) (lf 12803069781130) (lf 12803069781130)) (node (lf 30696997) (lf 17065815621678) (lf 30696997) (lf 30696997)) (node (lf 114375) (lf 7330049980126216) (lf 114375) (lf 114375)) (node (lf 33349183) (lf 5992772710976548) (lf 33349183) (lf 33349183)))) (node (node (node (lf 3936775) (lf 210231) (lf 8315629286219818) (lf 3936775)) (node (lf 31317118629) (lf 14176646372376) (lf 31317118629) (lf 31317118629)) (node (lf 8740697655) (lf 28487237716) (lf 8740697655) (lf 8740697655)) (node (lf 117349) (lf 6696456936770572) (lf 117349) (lf 117349))) (node (node (lf 45161098) (lf 201065) (lf 8319480261300286) (lf 45161098)) (node (lf 31856089771) (lf 11566111543326) (lf 31856089771) (lf 31856089771)) (node (lf 14114132549) (lf 29975199786) (lf 14114132549) (lf 14114132549)) (node (lf 65919723) (lf 7330050785432590) (lf 65919723) (lf 65919723))) (node (node (lf 14430743) (lf 26217594924) (lf 14430743) (lf 14430743)) (node (lf 32128196239) (lf 22581657640) (lf 32128196239) (lf 32128196239)) (node (lf 13040393745) (lf 6202088480577544) (lf 13040393745) (lf 13040393745)) (node (lf 33484564181) (lf 12254388970534) (lf 33484564181) (lf 33484564181))) (node (node (lf 7821947101064334) (lf 23370685456) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50163379) (lf 14180665039926) (lf 50163379) (lf 50163379)) (node (lf 31765017) (lf 8386818101245960) (lf 31765017) (lf 31765017)) (node (lf 220075) (lf 8315216164049956) (lf 220075) (lf 220075)))) (node (node (node (lf 9804456457) (lf 220481) (lf 8319477576945706) (lf 9804456457)) (node (lf 61166217) (lf 12529507520540) (lf 61166217) (lf 61166217)) (node (lf 17062194735) (lf 15972884860936) (lf 17062194735) (lf 17062194735)) (node (lf 62245573) (lf 6626775386841100) (lf 62245573) (lf 62245573))) (node (node (lf 11978432910470) (lf 199029) (lf 11978432910470) (lf 11978432910470)) (node (lf 6626779844921484) (lf 8738527338591262) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31327621769) (lf 15348108648484) (lf 31327621769) (lf 31327621769)) (node (lf 121579) (lf 13078214245396) (lf 121579) (lf 121579))) (node (node (lf 19244814706696) (lf 33337176128) (lf 19244814706696) (lf 19244814706696)) (node (lf 8737020433) (lf 23110647852) (lf 8737020433) (lf 8737020433)) (node (lf 124627) (lf 7328538151626760) (lf 124627) (lf 124627)) (node (lf 64868023) (lf 16790411339818) (lf 64868023) (lf 64868023))) (node (node (lf 13567808037) (lf 33062928) (lf 13567808037) (lf 13567808037)) (node (lf 65360537) (lf 24997566522) (lf 65360537) (lf 65360537)) (node (lf 6237280849675981850) (lf 5991120222297100) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 210195) (lf 7331290688813092) (lf 210195) (lf 210195))))) (node (node (node (node (lf 75399) (lf 207141) (lf 6626778876502054) (lf 75399)) (node (lf 5299825134215644166) (lf 10878095211544) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25416263323) (lf 17070110579776) (lf 25416263323) (lf 25416263323)) (node (lf 24422989) (lf 11291505739788) (lf 24422989) (lf 24422989))) (node (node (lf 11278859) (lf 211285) (lf 8317004481071152) (lf 11278859)) (node (lf 16105367230090) (lf 17067426214940) (lf 16105367230090) (lf 16105367230090)) (node (lf 102083) (lf 14527763619852) (lf 102083) (lf 102083)) (node (lf 60657319) (lf 7331424906542092) (lf 60657319) (lf 60657319))) (node (node (lf 9575653213214728) (lf 26212335640) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8468059663) (lf 11842331629608) (lf 8468059663) (lf 8468059663)) (node (lf 14649952781) (lf 14526160865322) (lf 14649952781) (lf 14649952781)) (node (lf 62773993) (lf 8315214016566292) (lf 62773993) (lf 62773993))) (node (node (lf 8141339) (lf 20417884176) (lf 8141339) (lf 8141339)) (node (lf 25146779283) (lf 13767268139054) (lf 25146779283) (lf 25146779283)) (node (lf 42519) (lf 8314800089090056) (lf 42519) (lf 42519)) (node (lf 65923773) (lf 15968193531964) (lf 65923773) (lf 65923773)))) (node (node (node (lf 37032581) (lf 215343) (lf 8175853332626470) (lf 37032581)) (node (lf 14103629349) (lf 12802256827416) (lf 14103629349) (lf 14103629349)) (node (lf 8740173341) (lf 27681922124) (lf 8740173341) (lf 8740173341)) (node (lf 58983) (lf 6274107029604364) (lf 58983) (lf 58983))) (node (node (lf 3896777221) (lf 213345) (lf 8177093236006972) (lf 3896777221)) (node (lf 8200149517) (lf 33069084) (lf 8200149517) (lf 8200149517)) (node (lf 101959) (lf 14521860114452) (lf 101959) (lf 101959)) (node (lf 61196969) (lf 11291506264078) (lf 61196969) (lf 61196969))) (node (node (lf 22297109) (lf 26213914654) (lf 22297109) (lf 22297109)) (node (lf 25682075279) (lf 17065010298920) (lf 25682075279) (lf 25682075279)) (node (lf 27836386959) (lf 16383601597488) (lf 27836386959) (lf 27836386959)) (node (lf 124531) (lf 12116681580580) (lf 124531) (lf 124531))) (node (node (lf 9998691925767188) (lf 21231582224) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 30702101) (lf 12806275494966) (lf 30702101) (lf 30702101)) (node (lf 102039) (lf 7330462296989704) (lf 102039) (lf 102039)) (node (lf 33342017) (lf 6696460157996068) (lf 33342017) (lf 33342017)))) (node (node (node (lf 18632199) (lf 210235) (lf 6697972791801898) (lf 18632199)) (node (lf 44387977) (lf 20434173976) (lf 44387977) (lf 44387977)) (node (lf 8740695599) (lf 14518635730952) (lf 8740695599) (lf 8740695599)) (node (lf 27576869) (lf 8596413043723276) (lf 27576869) (lf 27576869))) (node (node (lf 6312697351) (lf 209257) (lf 6312697351) (lf 6312697351)) (node (lf 25412589197) (lf 6556271619103774) (lf 25412589197) (lf 25412589197)) (node (lf 5912387943877871624) (lf 29977296946) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772939) (lf 6697969033705486) (lf 62772939) (lf 62772939))) (node (node (lf 14429703) (lf 26218134574) (lf 14429703) (lf 14429703)) (node (lf 8386960926004366) (lf 11980299590700) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 13040390673) (lf 8172413332232200) (lf 13040390673) (lf 13040390673)) (node (lf 33484557013) (lf 14315973287974) (lf 33484557013) (lf 33484557013))) (node (node (lf 7824008685366414) (lf 24444431376) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50163367) (lf 24460705846) (lf 50163367) (lf 50163367)) (node (lf 65385161) (lf 8316586795498504) (lf 65385161) (lf 65385161)) (node (lf 208137) (lf 6626778608066596) (lf 208137) (lf 208137)))) (node (node (node (lf 4758337232222555140) (lf 202053) (lf 6697286402335792) (lf 4758337232222555140)) (node (lf 6320051723) (lf 22573764636) (lf 6320051723) (lf 6320051723)) (node (lf 25684700831) (lf 29972568076) (lf 25684700831) (lf 25684700831)) (node (lf 60132005) (lf 8174887770284044) (lf 60132005) (lf 60132005))) (node (node (lf 14179607584390) (lf 214393) (lf 14179607584390) (lf 14179607584390)) (node (lf 8316454338906252) (lf 14177439088670) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8177095005538440) (lf 15349987703844) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62245549) (lf 16239310198804) (lf 62245549) (lf 62245549))) (node (node (lf 19253271211016) (lf 26894712904) (lf 19253271211016) (lf 19253271211016)) (node (lf 10699422554935312) (lf 7472853885685804) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 6128983214411523140) (lf 12116138418184) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13237654830239832) (lf 13492681738288) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 5263725831013024772) (lf 25204752) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33333792920) (lf 17067426234426) (lf 33333792920) (lf 33333792920)) (node (lf 128733) (lf 7328126371634188) (lf 128733) (lf 128733)) (node (lf 218393) (lf 8597928093448228) (lf 218393) (lf 218393)))))) (node (node (node (node (node (lf 5637) (lf 217373) (lf 8598065532402724) (lf 5637)) (node (lf 23129574020) (lf 28479367184) (lf 23129574020) (lf 23129574020)) (node (lf 8471737899) (lf 14595394670656) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 5991532539160588) (lf 108235) (lf 108235))) (node (node (lf 27022135943) (lf 213321) (lf 6909079831214128) (lf 27022135943)) (node (lf 5372024290913567754) (lf 12805191785500) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25684434078) (lf 14522663326732) (lf 25684434078) (lf 25684434078)) (node (lf 27577895) (lf 6697281570497548) (lf 27577895) (lf 27577895))) (node (node (lf 6581132809) (lf 213919) (lf 6581132809) (lf 6581132809)) (node (lf 6589011471) (lf 13765126950942) (lf 6589011471) (lf 6589011471)) (node (lf 20748875) (lf 16385209064484) (lf 20748875) (lf 20748875)) (node (lf 17074789935) (lf 6203739358644244) (lf 17074789935) (lf 17074789935))) (node (node (lf 40185481) (lf 51182668) (lf 40185481) (lf 40185481)) (node (lf 46489257) (lf 14179322862636) (lf 46489257) (lf 46489257)) (node (lf 29718055573) (lf 15964429144072) (lf 29718055573) (lf 29718055573)) (node (lf 65393369) (lf 12943194355762) (lf 65393369) (lf 65393369)))) (node (node (node (lf 13351210519684) (lf 207143) (lf 8597103728156710) (lf 13351210519684)) (node (lf 31052354215) (lf 11840167893016) (lf 31052354215) (lf 31052354215)) (node (lf 25145726619) (lf 33317503040) (lf 25145726619) (lf 25145726619)) (node (lf 48719) (lf 12940773193740) (lf 48719) (lf 48719))) (node (node (lf 44898955) (lf 221525) (lf 8175854943239218) (lf 44898955)) (node (lf 6588487181) (lf 28476211228) (lf 6588487181) (lf 6588487181)) (node (lf 5840188786643076100) (lf 16247763818508) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674634408839208) (lf 8316999649232908) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 47000211) (lf 26217568284) (lf 47000211) (lf 47000211)) (node (lf 14910508559) (lf 12529510149160) (lf 14910508559) (lf 14910508559)) (node (lf 10892383759) (lf 16795916888106) (lf 10892383759) (lf 10892383759)) (node (lf 62759601) (lf 6908251439390740) (lf 62759601) (lf 62759601))) (node (node (lf 15480339) (lf 23365957648) (lf 15480339) (lf 15480339)) (node (lf 32529542323) (lf 17065815605294) (lf 32529542323) (lf 32529542323)) (node (lf 114393) (lf 6696456399899656) (lf 114393) (lf 114393)) (node (lf 62241469) (lf 15968461967422) (lf 62241469) (lf 62241469)))) (node (node (node (lf 43326085) (lf 199987) (lf 8601364335746086) (lf 43326085)) (node (lf 14105727525) (lf 17062862815256) (lf 14105727525) (lf 14105727525)) (node (lf 17070621) (lf 33319088204) (lf 17070621) (lf 17070621)) (node (lf 117443) (lf 8314800625960972) (lf 117443) (lf 117443))) (node (node (lf 4830534739116168196) (lf 221537) (lf 8390123615475772) (lf 4830534739116168196)) (node (lf 14641547789) (lf 28487231516) (lf 14641547789) (lf 14641547789)) (node (lf 52792967) (lf 14525081352212) (lf 52792967) (lf 52792967)) (node (lf 8741766846058664) (lf 14315163262990) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 28494080658) (lf 26216546344) (lf 28494080658) (lf 28494080658)) (node (lf 32123999911) (lf 14591099705384) (lf 32123999911) (lf 32123999911)) (node (lf 8389164252630158) (lf 15972899016766) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8813030826419378) (lf 14315704852516) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10069194215795726) (lf 22573764624) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 93751) (lf 14592978747446) (lf 93751) (lf 93751)) (node (lf 23374409) (lf 7330599735944200) (lf 23374409) (lf 23374409)) (node (lf 199939) (lf 8596416264948772) (lf 199939) (lf 199939)))) (node (node (node (lf 39657095) (lf 199997) (lf 8386822664648746) (lf 39657095)) (node (lf 31319216805) (lf 13765120637980) (lf 31319216805) (lf 31319216805)) (node (lf 17062723103) (lf 14522662278152) (lf 17062723103) (lf 17062723103)) (node (lf 30722597) (lf 6907838048785420) (lf 30722597) (lf 30722597))) (node (node (lf 4866634042318787590) (lf 209261) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 31856089765) (lf 6556821374921758) (lf 31856089765) (lf 31856089765)) (node (lf 29180138181) (lf 31193907304) (lf 29180138181) (lf 29180138181)) (node (lf 121453) (lf 8386818906552334) (lf 121453) (lf 121453))) (node (node (lf 41758355) (lf 26221264954) (lf 41758355) (lf 41758355)) (node (lf 8737021485) (lf 12804924929068) (lf 8737021485) (lf 8737021485)) (node (lf 54893768) (lf 6624438387743752) (lf 54893768) (lf 54893768)) (node (lf 31780407) (lf 12254925841450) (lf 31780407) (lf 31780407))) (node (node (lf 18979) (lf 24997557264) (lf 18979) (lf 18979)) (node (lf 25683650215) (lf 14593515618362) (lf 25683650215) (lf 25683650215)) (node (lf 63069) (lf 8317823746088968) (lf 63069) (lf 63069)) (node (lf 197903) (lf 8597103459721252) (lf 197903) (lf 197903))))) (node (node (node (node (lf 34315) (lf 213279) (lf 8319476771639332) (lf 34315)) (node (lf 30646815364) (lf 33319088144) (lf 30646815364) (lf 30646815364)) (node (lf 5660817894048293930) (lf 27669338176) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 104091) (lf 6695219986180108) (lf 104091) (lf 104091))) (node (node (lf 11565309168772) (lf 218445) (lf 8386823469955120) (lf 11565309168772)) (node (lf 25144153739) (lf 23386938396) (lf 25144153739) (lf 25144153739)) (node (lf 17071665) (lf 14523737072652) (lf 17071665) (lf 17071665)) (node (lf 64869095) (lf 6909074999375884) (lf 64869095) (lf 64869095))) (node (node (lf 10876099081) (lf 205185) (lf 10876099081) (lf 10876099081)) (node (lf 14911036967) (lf 14589760677918) (lf 14911036967) (lf 14911036967)) (node (lf 61707915) (lf 15972892725286) (lf 61707915) (lf 61707915)) (node (lf 12886153763527726) (lf 6203876797598740) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 56963733) (lf 28487231523) (lf 56963733) (lf 56963733)) (node (lf 15494707) (lf 17065547186220) (lf 15494707) (lf 15494707)) (node (lf 7755433910044820) (lf 5992631513925640) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32298555) (lf 15966851354674) (lf 32298555) (lf 32298555)))) (node (node (node (lf 9703941) (lf 199979) (lf 8597241167111206) (lf 9703941)) (node (lf 15829952975015) (lf 11977606847512) (lf 15829952975015) (lf 15829952975015)) (node (lf 8809175004832922) (lf 26868750408) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114335) (lf 15964430192652) (lf 114335) (lf 114335))) (node (node (lf 44906123) (lf 218455) (lf 8175856285416508) (lf 44906123)) (node (lf 14641550885) (lf 14595394670620) (lf 14641550885) (lf 14641550885)) (node (lf 28641168005) (lf 14523469160462) (lf 28641168005) (lf 28641168005)) (node (lf 12674634408300584) (lf 8599299261767692) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 76309) (lf 51167260) (lf 76309) (lf 76309)) (node (lf 23802500775) (lf 12804396446760) (lf 23802500775) (lf 23802500775)) (node (lf 6020685853485732878) (lf 15349990849584) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 61186737) (lf 6697282644239380) (lf 61186737) (lf 61186737))) (node (node (lf 49102491) (lf 19937296) (lf 49102491) (lf 49102491)) (node (lf 16016917) (lf 23386953774) (lf 16016917) (lf 16016917)) (node (lf 108231) (lf 6204150064894984) (lf 108231) (lf 108231)) (node (lf 33616410812) (lf 16244145182788) (lf 33616410812) (lf 33616410812)))) (node (node (node (lf 51726981) (lf 214325) (lf 6908254392180778) (lf 51726981)) (node (lf 23800925861) (lf 14588952221720) (lf 23800925861) (lf 23800925861)) (node (lf 49641133) (lf 27681931342) (lf 49641133) (lf 49641133)) (node (lf 124651) (lf 6203875723856908) (lf 124651) (lf 124651))) (node (node (lf 23122482308) (lf 207203) (lf 8598481338927166) (lf 23122482308)) (node (lf 23801976485) (lf 6555859302240286) (lf 23801976485) (lf 23801976485)) (node (lf 8106588688450694) (lf 28363538470) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29152843) (lf 6203875992292366) (lf 29152843) (lf 29152843))) (node (node (lf 77335) (lf 26217584684) (lf 77335) (lf 77335)) (node (lf 25681546895) (lf 14591102855208) (lf 25681546895) (lf 25681546895)) (node (lf 10892384785) (lf 11013942417416) (lf 10892384785) (lf 10892384785)) (node (lf 30722645) (lf 16789606033444) (lf 30722645) (lf 30722645))) (node (node (lf 21650812559) (lf 23110637584) (lf 21650812559) (lf 21650812559)) (node (lf 10915272581735446) (lf 13768348176438) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 31769177) (lf 7331286930716680) (lf 31769177) (lf 31769177)) (node (lf 207763) (lf 6696735035905060) (lf 207763) (lf 207763)))) (node (node (node (lf 52252295) (lf 215361) (lf 8317003675764778) (lf 52252295)) (node (lf 46486153) (lf 17063668104220) (lf 46486153) (lf 46486153)) (node (lf 17062196783) (lf 15349711927304) (lf 17062196783) (lf 17062196783)) (node (lf 61196997) (lf 8385581687526412) (lf 61196997) (lf 61196997))) (node (node (lf 23529856647) (lf 205711) (lf 23529856647) (lf 23529856647)) (node (lf 25412586125) (lf 12528184224798) (lf 25412586125) (lf 25412586125)) (node (lf 31325522569) (lf 14522669618212) (lf 31325522569) (lf 31325522569)) (node (lf 12814616116631596) (lf 12116141563924) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 48049799) (lf 27700010048) (lf 48049799) (lf 48049799)) (node (lf 8737021457) (lf 23105404972) (lf 8737021457) (lf 8737021457)) (node (lf 42515) (lf 6202638236395528) (lf 42515) (lf 42515)) (node (lf 65400551) (lf 14316510158890) (lf 65400551) (lf 65400551))) (node (node (lf 84517) (lf 28476211216) (lf 84517) (lf 84517)) (node (lf 48059033) (lf 13768885047354) (lf 48059033) (lf 48059033)) (node (lf 63051) (lf 5217064030575628) (lf 63051) (lf 63051)) (node (lf 213265) (lf 8386134664569892) (lf 213265) (lf 213265))))) (node (node (node (node (lf 75397) (lf 198949) (lf 6626366559638566) (lf 75397)) (node (lf 13838864935) (lf 14588952197144) (lf 13838864935) (lf 13838864935)) (node (lf 25685227179) (lf 33069120) (lf 25685227179) (lf 25685227179)) (node (lf 25475669) (lf 8313701114325004) (lf 25475669) (lf 25475669))) (node (node (lf 13766483841668) (lf 218447) (lf 8175854674803760) (lf 13766483841668)) (node (lf 12805221734026) (lf 24460684316) (lf 12805221734026) (lf 12805221734026)) (node (lf 36419) (lf 15349981412364) (lf 36419) (lf 36419)) (node (lf 62770887) (lf 8386818638116876) (lf 62770887) (lf 62770887))) (node (node (lf 9575649051678728) (lf 51167248) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8468059687) (lf 17063669723166) (lf 8468059687) (lf 8468059687)) (node (lf 14651005509) (lf 14525087119402) (lf 14651005509) (lf 14651005509)) (node (lf 62770863) (lf 8596414117465108) (lf 62770863) (lf 62770863))) (node (node (lf 56963721) (lf 51182688) (lf 56963721) (lf 56963721)) (node (lf 7933290003) (lf 12805193364526) (lf 7933290003) (lf 7933290003)) (node (lf 45639) (lf 6696318960945160) (lf 45639) (lf 45639)) (node (lf 65922747) (lf 13081975487548) (lf 65922747) (lf 65922747)))) (node (node (node (lf 9710085) (lf 212269) (lf 8175715893671974) (lf 9710085)) (node (lf 86569) (lf 12527378918424) (lf 86569) (lf 86569)) (node (lf 96829) (lf 17069305282632) (lf 96829) (lf 96829)) (node (lf 54885) (lf 5851894561392652) (lf 54885) (lf 54885))) (node (node (lf 3896777227) (lf 218459) (lf 8176268602279996) (lf 3896777227)) (node (lf 8200149541) (lf 28476217372) (lf 8200149541) (lf 8200149541)) (node (lf 15694935983236) (lf 28361959444) (lf 15694935983236) (lf 15694935983236)) (node (lf 33481412297) (lf 8601223407130636) (lf 33481412297) (lf 33481412297))) (node (node (lf 11416121877) (lf 13425303909406) (lf 11416121877) (lf 11416121877)) (node (lf 25682075303) (lf 14178781265960) (lf 25682075303) (lf 25682075303)) (node (lf 32132931271) (lf 15972895346736) (lf 32132931271) (lf 32132931271)) (node (lf 32005791920) (lf 8319474624155668) (lf 32005791920) (lf 32005791920))) (node (node (lf 8194894349) (lf 33044496) (lf 8194894349) (lf 8194894349)) (node (lf 30696981) (lf 23386964014) (lf 30696981) (lf 30696981)) (node (lf 126687) (lf 8315212405953544) (lf 126687) (lf 126687)) (node (lf 6885977045520137278) (lf 6203878945082404) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 10228231) (lf 213303) (lf 8597104265027626) (lf 10228231)) (node (lf 46486183) (lf 14588955371544) (lf 46486183) (lf 46486183)) (node (lf 8740697647) (lf 17070917480532) (lf 8740697647) (lf 8740697647)) (node (lf 28627557) (lf 7329775639088140) (lf 28627557) (lf 28627557))) (node (node (lf 23122482308) (lf 202089) (lf 8390126299830352) (lf 23122482308)) (node (lf 25412589221) (lf 11840973199390) (lf 25412589221) (lf 25412589221)) (node (lf 10890807817) (lf 28366159920) (lf 10890807817) (lf 10890807817)) (node (lf 62248651) (lf 6626775655276558) (lf 62248651) (lf 62248651))) (node (node (lf 14429715) (lf 26217610284) (lf 14429715) (lf 14429715)) (node (lf 6697148857535630) (lf 17065011900456) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 13040392777) (lf 6624300948789256) (lf 13040392777) (lf 13040392777)) (node (lf 64349909) (lf 12941583743014) (lf 64349909) (lf 64349909))) (node (node (lf 7824008820896918) (lf 23379074064) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 48064167) (lf 14592981903414) (lf 48064167) (lf 48064167)) (node (lf 56994505) (lf 6909211901459464) (lf 56994505) (lf 56994505)) (node (lf 222127) (lf 8385584908751908) (lf 222127) (lf 222127)))) (node (node (node (lf 9808650761) (lf 222127) (lf 8390121199556650) (lf 9808650761)) (node (lf 8174891678910600) (lf 22565376028) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17062194719) (lf 14519710525452) (lf 17062194719) (lf 17062194719)) (node (lf 62245541) (lf 6697144131543052) (lf 62245541) (lf 62245541))) (node (node (lf 14177456166022) (lf 203659) (lf 14177456166022) (lf 14177456166022)) (node (lf 8316454742348964) (lf 12803062133790) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 31329718921) (lf 14523743364132) (lf 31329718921) (lf 31329718921)) (node (lf 62248621) (lf 13490531108884) (lf 62248621) (lf 62248621))) (node (node (lf 9857674860046344) (lf 51182656) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8737018385) (lf 17065547169836) (lf 8737018385) (lf 8737018385)) (node (lf 108179) (lf 8313700577454088) (lf 108179) (lf 108179)) (node (lf 17075645566134) (lf 12255731147824) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 10766853) (lf 26863505424) (lf 10766853) (lf 10766853)) (node (lf 47796376) (lf 14181209775162) (lf 47796376) (lf 47796376)) (node (lf 114397) (lf 6202226456402956) (lf 114397) (lf 114397)) (node (lf 211225) (lf 8175715625236516) (lf 211225) (lf 211225))))) (node (node (node (node (lf 99975) (lf 208165) (lf 6697147621204006) (lf 99975)) (node (lf 5299825683971458054) (lf 10878103600152) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33738290867) (lf 27681922112) (lf 33738290867) (lf 33738290867)) (node (lf 24422941) (lf 11428944694284) (lf 24422941) (lf 24422941))) (node (node (lf 19667467) (lf 212309) (lf 8319478382252080) (lf 19667467)) (node (lf 16105367754378) (lf 24997557276) (lf 16105367754378) (lf 16105367754378)) (node (lf 104131) (lf 15352397340684) (lf 104131) (lf 104131)) (node (lf 8671741968485542) (lf 8175849842965516) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13380115) (lf 14594741413912) (lf 13380115) (lf 13380115)) (node (lf 14914706987) (lf 11979754331176) (lf 14914706987) (lf 14914706987)) (node (lf 5984022775292528652) (lf 14527771484202) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62773969) (lf 8596688995374100) (lf 62773969) (lf 62773969))) (node (node (lf 7616019) (lf 20426272784) (lf 7616019) (lf 7616019)) (node (lf 32664022707) (lf 23373840430) (lf 32664022707) (lf 32664022707)) (node (lf 36375) (lf 8385168833792008) (lf 36375) (lf 36375)) (node (lf 65919677) (lf 16243071440956) (lf 65919677) (lf 65919677)))) (node (node (node (lf 39129733) (lf 219439) (lf 8316590822030374) (lf 39129733)) (node (lf 6587436553) (lf 13764315349016) (lf 6587436553) (lf 6587436553)) (node (lf 16021037) (lf 28479367244) (lf 16021037) (lf 16021037)) (node (lf 6381115388755739682) (lf 6625950753114124) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6047408653) (lf 215393) (lf 8317830725410876) (lf 6047408653)) (node (lf 14645748269) (lf 27674057756) (lf 14645748269) (lf 14645748269)) (node (lf 20746823) (lf 14522665423892) (lf 20746823) (lf 20746823)) (node (lf 65393353) (lf 12116139991054) (lf 65393353) (lf 65393353))) (node (node (lf 28628560531) (lf 14594742986782) (lf 28628560531) (lf 28628560531)) (node (lf 32128197295) (lf 22581641256) (lf 32128197295) (lf 32128197295)) (node (lf 32132402831) (lf 14525089216562) (lf 32132402831) (lf 32132402831)) (node (lf 30729779) (lf 12254120535076) (lf 30729779) (lf 30729779))) (node (node (lf 9998691925767180) (lf 21239446544) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 30689813) (lf 8738530559816758) (lf 30689813) (lf 30689813)) (node (lf 126615) (lf 8174887233413128) (lf 126615) (lf 126615)) (node (lf 31769153) (lf 7329778860313636) (lf 31769153) (lf 31769153)))) (node (node (node (lf 37556871) (lf 212283) (lf 6909079025907754) (lf 37556871)) (node (lf 61166247) (lf 17062864416792) (lf 61166247) (lf 61166247)) (node (lf 8740695583) (lf 15343269451784) (lf 8740695583) (lf 8740695583)) (node (lf 30726757) (lf 6204150601765900) (lf 30726757) (lf 30726757))) (node (node (lf 6316368399) (lf 199021) (lf 6316368399) (lf 6316368399)) (node (lf 31859235499) (lf 11978412153886) (lf 31859235499) (lf 31859235499)) (node (lf 31325523653) (lf 25543353918) (lf 31325523653) (lf 31325523653)) (node (lf 62772907) (lf 6909075267811342) (lf 62772907) (lf 62772907))) (node (node (lf 40185491) (lf 26220199990) (lf 40185491) (lf 40185491)) (node (lf 8386960926002318) (lf 11980307455020) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 11827525788405776) (lf 8313150821636104) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 64342741) (lf 16240118650918) (lf 64342741) (lf 64342741))) (node (node (lf 42286232) (lf 24452819984) (lf 42286232) (lf 42286232)) (node (lf 50163351) (lf 17066890948662) (lf 50163351) (lf 50163351)) (node (lf 56988313) (lf 8386955540200456) (lf 56988313) (lf 56988313)) (node (lf 198925) (lf 6697147352768548) (lf 198925) (lf 198925)))) (node (node (node (lf 4758337233296296964) (lf 206149) (lf 8315767530480688) (lf 4758337233296296964)) (node (lf 14373640747) (lf 22581628956) (lf 14373640747) (lf 14373640747)) (node (lf 25684696735) (lf 14521858017292) (lf 25684696735) (lf 25684696735)) (node (lf 118375) (lf 8315625259687948) (lf 118375) (lf 118375))) (node (node (lf 7259959083209862) (lf 215971) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8316454742345868) (lf 14589757521950) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8177644761352328) (lf 14527769911332) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 121517) (lf 16376749153300) (lf 121517) (lf 121517))) (node (node (lf 19253271209992) (lf 26894728264) (lf 19253271209992) (lf 19253271209992)) (node (lf 10700453750265872) (lf 13767005999148) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 6128138514200037396) (lf 12253577372680) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400565) (lf 14317315465264) (lf 65400565) (lf 65400565))) (node (node (lf 23264053893) (lf 33317492752) (lf 23264053893) (lf 23264053893)) (node (lf 33333792920) (lf 24997576762) (lf 33333792920) (lf 33333792920)) (node (lf 113307) (lf 8313288797461516) (lf 113307) (lf 113307)) (node (lf 220441) (lf 6909215659555876) (lf 220441) (lf 220441)))))) (node (node (node (node (node (lf 9733) (lf 218397) (lf 8177090014781476) (lf 9733)) (node (lf 30646816933) (lf 28487231504) (lf 30646816933) (lf 30646816933)) (node (lf 8202774059) (lf 26868748352) (lf 8202774059) (lf 8202774059)) (node (lf 128723) (lf 6202638773266444) (lf 128723) (lf 128723))) (node (node (lf 27017941637) (lf 209227) (lf 7331292299425840) (lf 27017941637)) (node (lf 5372024291182003210) (lf 23370685468) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25683385502) (lf 15347297047564) (lf 25683385502) (lf 25683385502)) (node (lf 29150759) (lf 8175025209238540) (lf 29150759) (lf 29150759))) (node (node (lf 10876100105) (lf 210303) (lf 10876100105) (lf 10876100105)) (node (lf 14911036971) (lf 13765134815262) (lf 14911036971) (lf 14911036971)) (node (lf 5948486421909898250) (lf 14522670142502) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 12886153764588590) (lf 6625951826855956) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 21649238665) (lf 27700019278) (lf 21649238665) (lf 21649238665)) (node (lf 46488233) (lf 14179330726956) (lf 46488233) (lf 46488233)) (node (lf 32941386389) (lf 16239307053064) (lf 32941386389) (lf 32941386389)) (node (lf 17144231350488) (lf 13080633310258) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 68101) (lf 208167) (lf 6697285060158502) (lf 68101)) (node (lf 31052357287) (lf 7470927055968280) (lf 31052357287) (lf 31052357287)) (node (lf 33737762475) (lf 33079360) (lf 33737762475) (lf 33737762475)) (node (lf 65119) (lf 13078212148236) (lf 65119) (lf 65119))) (node (node (lf 53287563) (lf 210263) (lf 8316592432643122) (lf 53287563)) (node (lf 14642600491) (lf 25198620) (lf 14642600491) (lf 14642600491)) (node (lf 5840189336398889988) (lf 16385202773004) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12673603213496360) (lf 8177086793555980) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 47001235) (lf 51150876) (lf 47001235) (lf 47001235)) (node (lf 14914706959) (lf 12529518537768) (lf 14914706959) (lf 14914706959)) (node (lf 14919441935) (lf 14525088692272) (lf 14919441935) (lf 14919441935)) (node (lf 62247633) (lf 8174888844025876) (lf 62247633) (lf 62247633))) (node (node (lf 15480331) (lf 24441796624) (lf 15480331) (lf 15480331)) (node (lf 32528492178) (lf 23386947630) (lf 32528492178) (lf 32528492178)) (node (lf 111303) (lf 7329775102217224) (lf 111303) (lf 111303)) (node (lf 33618516188) (lf 16243339876414) (lf 33618516188) (lf 33618516188)))) (node (node (node (lf 51714693) (lf 202035) (lf 6274935689863210) (lf 51714693)) (node (lf 14103628297) (lf 20434157592) (lf 14103628297) (lf 14103628297)) (node (lf 8740166173) (lf 14596203128910) (lf 8740166173) (lf 8740166173)) (node (lf 120551) (lf 8385169370662924) (lf 120551) (lf 120551))) (node (node (lf 4830535838627795972) (lf 197987) (lf 7331843934292030) (lf 4830535838627795972)) (node (lf 14645746189) (lf 33317503004) (lf 14645746189) (lf 14645746189)) (node (lf 60661447) (lf 16246155302932) (lf 60661447) (lf 60661447)) (node (lf 120427) (lf 5851894829828110) (lf 120427) (lf 120427))) (node (node (lf 14588969297028) (lf 26217578540) (lf 14588969297028) (lf 14588969297028)) (node (lf 25681548943) (lf 22573783080) (lf 25681548943) (lf 25681548943)) (node (lf 8389164117101710) (lf 16386969361516) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125557) (lf 15964972306468) (lf 125557) (lf 125557))) (node (node (lf 10069198377858070) (lf 22581628944) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8470160935) (lf 24452825142) (lf 8470160935) (lf 8470160935)) (node (lf 31765077) (lf 8175024672367624) (lf 31765077) (lf 31765077)) (node (lf 201607) (lf 6204153822991396) (lf 201607) (lf 201607)))) (node (node (node (lf 43851399) (lf 209815) (lf 6909216464862250) (lf 43851399)) (node (lf 44386953) (lf 21226339356) (lf 44386953) (lf 44386953)) (node (lf 8471211551) (lf 14523467587592) (lf 8471211551) (lf 8471211551)) (node (lf 26511909) (lf 7330050516997132) (lf 26511909) (lf 26511909))) (node (node (lf 4866635141830415366) (lf 197999) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25413638797) (lf 12528167971870) (lf 25413638797) (lf 25413638797)) (node (lf 31327621829) (lf 31733923948) (lf 31327621829) (lf 31327621829)) (node (lf 14657821229) (lf 11291507836948) (lf 14657821229) (lf 14657821229))) (node (node (lf 48049811) (lf 26221280314) (lf 48049811) (lf 48049811)) (node (lf 6589012497) (lf 12804933317676) (lf 6589012497) (lf 6589012497)) (node (lf 108115) (lf 7328125834763272) (lf 108115) (lf 108115)) (node (lf 31254071) (lf 12942120613930) (lf 31254071) (lf 31254071))) (node (node (lf 20003) (lf 26862452752) (lf 20003) (lf 20003)) (node (lf 25683644055) (lf 24989696058) (lf 25683644055) (lf 25683644055)) (node (lf 47643) (lf 8388192490790920) (lf 47643) (lf 47643)) (node (lf 206095) (lf 6626916047021092) (lf 206095) (lf 206095))))) (node (node (node (node (lf 4650039322884967428) (lf 215327) (lf 8389845516341284) (lf 4650039322884967428)) (node (lf 85543) (lf 11565283686424) (lf 85543) (lf 85543)) (node (lf 5660817894048293914) (lf 28476217408) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128667) (lf 6906326220285964) (lf 128667) (lf 128667))) (node (node (lf 13764332424324) (lf 210255) (lf 8597929704060976) (lf 13764332424324)) (node (lf 31590275755) (lf 12806265531420) (lf 31590275755) (lf 31590275755)) (node (lf 17070641) (lf 14525079255052) (lf 17070641) (lf 17070641)) (node (lf 61198023) (lf 7331287467587596) (lf 61198023) (lf 61198023))) (node (node (lf 10884489741) (lf 51150864) (lf 10884489741) (lf 10884489741)) (node (lf 8468585999) (lf 14589768542238) (lf 8468585999) (lf 8468585999)) (node (lf 16108059722890) (lf 14523476500522) (lf 16108059722890) (lf 16108059722890)) (node (lf 62772943) (lf 6274245542300692) (lf 62772943) (lf 62772943))) (node (node (lf 42283657) (lf 28487231555) (lf 42283657) (lf 42283657)) (node (lf 30174771) (lf 23118528556) (lf 30174771) (lf 30174771)) (node (lf 8600134121530516) (lf 6203737748031496) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128755) (lf 16241729263666) (lf 128755) (lf 128755)))) (node (node (node (lf 18092549) (lf 203051) (lf 6697972254930982) (lf 18092549)) (node (lf 15828877659782) (lf 11977623100440) (lf 15828877659782) (lf 15828877659782)) (node (lf 8809175004828826) (lf 26876614728) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 25473617) (lf 16239308101644) (lf 25473617) (lf 25473617))) (node (node (lf 53302923) (lf 221527) (lf 8316593774820412) (lf 53302923)) (node (lf 8199099917) (lf 26868748316) (lf 8199099917) (lf 8199099917)) (node (lf 30791797381) (lf 15348102881294) (lf 30791797381) (lf 30791797381)) (node (lf 65393383) (lf 8319473550413836) (lf 65393383) (lf 65393383))) (node (node (lf 11415071251) (lf 51182620) (lf 11415071251) (lf 11415071251)) (node (lf 25682075307) (lf 12804404311080) (lf 25682075307) (lf 25682075307)) (node (lf 6020685853485730830) (lf 14526162438192) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32005804240) (lf 6697969839011860) (lf 32005804240) (lf 32005804240))) (node (node (lf 49100435) (lf 27669313552) (lf 49100435) (lf 49100435)) (node (lf 30702131) (lf 14591908161582) (lf 30702131) (lf 30702131)) (node (lf 126675) (lf 6626362533106696) (lf 126675) (lf 126675)) (node (lf 17212680288444) (lf 16248977021032) (lf 17212680288444) (lf 17212680288444)))) (node (node (node (lf 6907426824589445) (lf 219445) (lf 7330466860392490) (lf 6907426824589445)) (node (lf 44388005) (lf 20426299416) (lf 44388005) (lf 44388005)) (node (lf 49640620) (lf 17070112174158) (lf 49640620) (lf 49640620)) (node (lf 124611) (lf 6274244468558860) (lf 124611) (lf 124611))) (node (node (lf 37033092) (lf 209251) (lf 8177093504442430) (lf 37033092)) (node (lf 25413638827) (lf 11566095290398) (lf 25413638827) (lf 25413638827)) (node (lf 102985) (lf 29974151206) (lf 102985) (lf 102985)) (node (lf 29152811) (lf 6626088460504078) (lf 29152811) (lf 29152811))) (node (node (lf 8139287) (lf 23110637603) (lf 8139287) (lf 8139287)) (node (lf 32128196263) (lf 14591110719528) (lf 32128196263) (lf 32128196263)) (node (lf 13040393801) (lf 5779876012365832) (lf 13040393801) (lf 13040393801)) (node (lf 13096848487663700) (lf 11704633152550) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 25677872783) (lf 17065547159568) (lf 25677872783) (lf 25677872783)) (node (lf 10915271640894486) (lf 24452831286) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 25473561) (lf 8175711867140104) (lf 25473561) (lf 25473561)) (node (lf 208131) (lf 7330053738222628) (lf 208131) (lf 208131)))) (node (node (node (lf 70153) (lf 217409) (lf 8317828309491754) (lf 70153)) (node (lf 61170345) (lf 21239446556) (lf 61170345) (lf 61170345)) (node (lf 17062196767) (lf 14527762571272) (lf 17062196767) (lf 17062196767)) (node (lf 61196965) (lf 8596687921632268) (lf 61196965) (lf 61196965))) (node (node (lf 27824823943) (lf 209263) (lf 27824823943) (lf 27824823943)) (node (lf 31859235493) (lf 12803045880862) (lf 31859235493) (lf 31859235493)) (node (lf 31329723081) (lf 15347303339044) (lf 31329723081) (lf 31329723081)) (node (lf 12814616116631596) (lf 12253580518420) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 6414433838244998) (lf 28505319488) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8737020457) (lf 14179318136876) (lf 8737020457) (lf 8737020457)) (node (lf 109267) (lf 6624850704607240) (lf 109267) (lf 109267)) (node (lf 65400503) (lf 15965777612842) (lf 65400503) (lf 65400503))) (node (node (lf 11817509) (lf 25198608) (lf 11817509) (lf 11817509)) (node (lf 65367721) (lf 13768892911674) (lf 65367721) (lf 65367721)) (node (lf 38427) (lf 11014211902476) (lf 38427) (lf 38427)) (node (lf 216337) (lf 6697971986495524) (lf 216337) (lf 216337))))) (node (node (node (node (lf 99973) (lf 199973) (lf 8315216432485414) (lf 99973)) (node (lf 5298136284355380230) (lf 20426274840) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 33738816187) (lf 14596199980096) (lf 33738816187) (lf 33738816187)) (node (lf 25475661) (lf 8384069859026956) (lf 25475661) (lf 25475661))) (node (node (lf 71179) (lf 203089) (lf 8316592164207664) (lf 71179)) (node (lf 16105367754923) (lf 24981304348) (lf 16105367754923) (lf 16105367754923)) (node (lf 38467) (lf 14526153000972) (lf 38467) (lf 38467)) (node (lf 62770855) (lf 8597924872222732) (lf 62770855) (lf 62770855))) (node (node (lf 9575653213215756) (lf 51182608) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 6319525391) (lf 11842315376680) (lf 6319525391) (lf 6319525391)) (node (lf 10891856397) (lf 15349720840234) (lf 10891856397) (lf 10891856397)) (node (lf 62758575) (lf 6204151675507732) (lf 62758575) (lf 62758575))) (node (node (lf 7610840062175368) (lf 33337179256) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 15449482771) (lf 12805201753134) (lf 15449482771) (lf 15449482771)) (node (lf 61017) (lf 7329637663262728) (lf 61017) (lf 61017)) (node (lf 65918651) (lf 13494292351036) (lf 65918651) (lf 65918651)))) (node (node (node (lf 18098693) (lf 216365) (lf 8316453383075878) (lf 18098693)) (node (lf 6587436581) (lf 12802240574488) (lf 6587436581) (lf 6587436581)) (node (lf 17070651) (lf 26876624968) (lf 17070651) (lf 17070651)) (node (lf 51779) (lf 5992632050796556) (lf 51779) (lf 51779))) (node (node (lf 10339228171) (lf 207763) (lf 8317006091683900) (lf 10339228171)) (node (lf 6588484109) (lf 25204764) (lf 6588484109) (lf 6588484109)) (node (lf 8036632260609156) (lf 21513682452) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65393381) (lf 11015017736206) (lf 65393381) (lf 65393381))) (node (node (lf 22295061) (lf 26213908510) (lf 22295061) (lf 22295061)) (node (lf 23802498703) (lf 14591099699240) (lf 23802498703) (lf 23802498703)) (node (lf 28105870991) (lf 16246162642992) (lf 28105870991) (lf 28105870991)) (node (lf 32004743344) (lf 11429486808100) (lf 32004743344) (lf 32004743344))) (node (node (lf 9996488740972556) (lf 11840967949328) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16009749) (lf 17065817206830) (lf 16009749) (lf 16009749)) (node (lf 114327) (lf 6626774849970184) (lf 114327) (lf 114327)) (node (lf 33354337) (lf 6274247689784356) (lf 33354337) (lf 33354337)))) (node (node (node (lf 18616839) (lf 214327) (lf 6626916852327466) (lf 18616839)) (node (lf 23800925833) (lf 14588963235864) (lf 23800925833) (lf 23800925833)) (node (lf 8740697631) (lf 33319088224) (lf 8740697631) (lf 8740697631)) (node (lf 30724709) (lf 8314938064915468) (lf 30724709) (lf 30724709))) (node (node (lf 45161092) (lf 204137) (lf 45161092) (lf 45161092)) (node (lf 23264578189) (lf 11840981587998) (lf 23264578189) (lf 23264578189)) (node (lf 14112033289) (lf 29976772656) (lf 14112033289) (lf 14112033289)) (node (lf 62248619) (lf 6697144399978510) (lf 62248619) (lf 62248619))) (node (node (lf 8138247) (lf 26218102830) (lf 8138247) (lf 8138247)) (node (lf 8386960926004390) (lf 11980291202092) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 10891858449) (lf 6694669693491208) (lf 10891858449) (lf 10891858449)) (node (lf 65399525) (lf 13079022697510) (lf 65399525) (lf 65399525))) (node (node (lf 7824008820896910) (lf 23386938384) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 48064151) (lf 14592989767734) (lf 48064151) (lf 48064151)) (node (lf 65385173) (lf 7331424369671176) (lf 65385173) (lf 65385173)) (node (lf 198921) (lf 8596691142857764) (lf 198921) (lf 198921)))) (node (node (node (lf 9808654857) (lf 198981) (lf 8601227433662506) (lf 9808654857)) (node (lf 87595) (lf 13766462820380) (lf 87595) (lf 87595)) (node (lf 17062190623) (lf 15344344246284) (lf 17062190623) (lf 17062190623)) (node (lf 64342725) (lf 6908250365648908) (lf 64342725) (lf 64342725))) (node (node (lf 14179603649670) (lf 211321) (lf 14179603649670) (lf 14179603649670)) (node (lf 8315629705185420) (lf 13765120655390) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8177645701663940) (lf 14525085546532) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248621) (lf 14315164835860) (lf 62248621) (lf 62248621))) (node (node (lf 19253271211028) (lf 26894702664) (lf 19253271211028) (lf 19253271211028)) (node (lf 5478632320136138768) (lf 23118512172) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 109141) (lf 11291504691208) (lf 109141) (lf 109141)) (node (lf 127609) (lf 12942925920304) (lf 127609) (lf 127609))) (node (node (lf 26497573) (lf 26868748304) (lf 26497573) (lf 26497573)) (node (lf 65105064) (lf 14593518774330) (lf 65105064) (lf 65105064)) (node (lf 113363) (lf 6272595201104908) (lf 113363) (lf 113363)) (node (lf 213273) (lf 8316453114640420) (lf 213273) (lf 213273))))) (node (node (node (node (lf 75403) (lf 197927) (lf 8174891259944998) (lf 75403)) (node (lf 5299825684776764422) (lf 10878111464472) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25416259227) (lf 28479367232) (lf 25416259227) (lf 25416259227)) (node (lf 24418845) (lf 11703822603276) (lf 24418845) (lf 24418845))) (node (node (lf 11279883) (lf 214357) (lf 8601228238968880) (lf 11279883)) (node (lf 88621) (lf 26862452764) (lf 88621) (lf 88621)) (node (lf 100933) (lf 15971275296780) (lf 100933) (lf 100933)) (node (lf 119401) (lf 8316587332369420) (lf 119401) (lf 119401))) (node (node (lf 4938833749578622995) (lf 26212352024) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 14910510607) (lf 11979757476904) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283113484) (lf 15971283161130) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62773937) (lf 6274932737073172) (lf 62773937) (lf 62773937))) (node (node (lf 7616011) (lf 20434137104) (lf 7616011) (lf 7616011)) (node (lf 32662972051) (lf 14179586572334) (lf 32662972051) (lf 32662972051)) (node (lf 60951) (lf 6203875186985992) (lf 60951) (lf 60951)) (node (lf 64346845) (lf 16380510395452) (lf 64346845) (lf 64346845)))) (node (node (node (lf 43324037) (lf 198961) (lf 8598065800838182) (lf 43324037)) (node (lf 14105727527) (lf 20421050392) (lf 14105727527) (lf 14105727527)) (node (lf 16021021) (lf 28487231564) (lf 16021021) (lf 16021021)) (node (lf 118501) (lf 6696319497816076) (lf 118501) (lf 118501))) (node (node (lf 10342375949) (lf 217441) (lf 8388199470112828) (lf 10342375949)) (node (lf 14642600461) (lf 17070110579740) (lf 14642600461) (lf 14642600461)) (node (lf 5876288089845695494) (lf 14523470733332) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 65393321) (lf 12253578945550) (lf 65393321) (lf 65393321))) (node (node (lf 28628560517) (lf 21231584798) (lf 28628560517) (lf 28628560517)) (node (lf 32124526223) (lf 7472853348814888) (lf 32124526223) (lf 32124526223)) (node (lf 8389164252632262) (lf 15349993995324) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64349875) (lf 12941315307556) (lf 64349875) (lf 64349875))) (node (node (lf 5119330265992800268) (lf 11842310131728) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 21173665024020) (lf 12806283359286) (lf 21173665024020) (lf 21173665024020)) (node (lf 8670640303869078) (lf 8315624722817032) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 51571114048) (lf 8174203796737060) (lf 51571114048) (lf 51571114048)))) (node (node (node (lf 39654023) (lf 215355) (lf 7331291494119466) (lf 39654023)) (node (lf 31317118601) (lf 11566088993820) (lf 31317118601) (lf 31317118601)) (node (lf 17062723127) (lf 28361953288) (lf 17062723127) (lf 17062723127)) (node (lf 28625477) (lf 6274519346467852) (lf 28625477) (lf 28625477))) (node (node (lf 10611335695) (lf 200045) (lf 10611335695) (lf 10611335695)) (node (lf 31855040141) (lf 7048852832017438) (lf 31855040141) (lf 31855040141)) (node (lf 31327621831) (lf 28369829950) (lf 31327621831) (lf 31327621831)) (node (lf 65918635) (lf 7331287736023054) (lf 65918635) (lf 65918635))) (node (node (lf 41759383) (lf 26220216374) (lf 41759383) (lf 41759383)) (node (lf 8386960790473870) (lf 12530047020076) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 11828556983734288) (lf 8383519566338056) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 17075377129684) (lf 16377557605414) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 82590) (lf 24460684304) (lf 82590) (lf 82590)) (node (lf 64847543) (lf 13768878751802) (lf 64847543) (lf 64847543)) (node (lf 65385113) (lf 8598061774306312) (lf 65385113) (lf 65385113)) (node (lf 203021) (lf 7330466055086116) (lf 203021) (lf 203021)))) (node (node (node (lf 4758337233298133510) (lf 209221) (lf 8386136275182640) (lf 4758337233298133510)) (node (lf 5370334616419582986) (lf 23102248988) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25683648159) (lf 15346491738124) (lf 25683648159) (lf 25683648159)) (node (lf 29151847) (lf 8385994004389900) (lf 29151847) (lf 29151847))) (node (node (lf 2285640201) (lf 217465) (lf 2285640201) (lf 2285640201)) (node (lf 89647) (lf 21231599646) (lf 89647) (lf 89647)) (node (lf 8177645701663880) (lf 15972892200996) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62245549) (lf 16789066016788) (lf 62245549) (lf 62245549))) (node (node (lf 40185493) (lf 27700010060) (lf 40185493) (lf 40185493)) (node (lf 10700453750263824) (lf 13767013863468) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 6128983214411523092) (lf 12940772145160) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65400553) (lf 15966582919216) (lf 65400553) (lf 65400553))) (node (node (lf 30781297317) (lf 33069072) (lf 30781297317) (lf 30781297317)) (node (lf 65097880) (lf 17067427819578) (lf 65097880) (lf 65097880)) (node (lf 114379) (lf 11015017211916) (lf 114379) (lf 114379)) (node (lf 211229) (lf 7331428127767588) (lf 211229) (lf 211229)))))) (node (node (node (node (node (lf 5639) (lf 220445) (lf 8317827504185380) (lf 5639)) (node (lf 15691170269828) (lf 33317502992) (lf 15691170269828) (lf 15691170269828)) (node (lf 8471209515) (lf 17069305270336) (lf 8471209515) (lf 8471209515)) (node (lf 108187) (lf 6273007517968396) (lf 108187) (lf 108187))) (node (node (lf 27022135941) (lf 212301) (lf 8175717235849264) (lf 27022135941)) (node (lf 25144679083) (lf 23373831196) (lf 25144679083) (lf 25144679083)) (node (lf 8740698673) (lf 14523468636172) (lf 8740698673) (lf 8740698673)) (node (lf 27037223) (lf 8315762698642444) (lf 27037223) (lf 27037223))) (node (node (lf 10884489743) (lf 211867) (lf 10884489743) (lf 10884489743)) (node (lf 8468586023) (lf 21231605790) (lf 8468586023) (lf 8468586023)) (node (lf 61710027) (lf 15348109172774) (lf 61710027) (lf 61710027)) (node (lf 12885122300288046) (lf 6696320571557908) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 42283669) (lf 27700034638) (lf 42283669) (lf 42283669)) (node (lf 23802239144) (lf 14591639726124) (lf 23802239144) (lf 23802239144)) (node (lf 32939281045) (lf 16789062871048) (lf 32939281045) (lf 32939281045)) (node (lf 128635) (lf 13492950173746) (lf 128635) (lf 128635)))) (node (node (node (lf 3412485) (lf 216361) (lf 8175028698899494) (lf 3412485)) (node (lf 31052353159) (lf 11840176281624) (lf 31052353159) (lf 31052353159)) (node (lf 6697975103968410) (lf 33319088192) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 48671) (lf 13490529011724) (lf 48671) (lf 48671))) (node (node (lf 44899979) (lf 214359) (lf 8598067411450930) (lf 44899979)) (node (lf 8199099941) (lf 33317486620) (lf 8199099941) (lf 8199099941)) (node (lf 5840189336935760900) (lf 29972569102) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 6489412817325690920) (lf 8317824282959884) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 47003283) (lf 51157020) (lf 47003283) (lf 47003283)) (node (lf 5442533085787212814) (lf 12529526402088) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 14918915599) (lf 15349722413104) (lf 14918915599) (lf 14918915599)) (node (lf 62247601) (lf 8315626333429780) (lf 62247601) (lf 62247601))) (node (node (lf 41760403) (lf 24979716112) (lf 41760403) (lf 41760403)) (node (lf 32529540754) (lf 13767282298926) (lf 32529540754) (lf 32529540754)) (node (lf 126681) (lf 8174200038640648) (lf 126681) (lf 126681)) (node (lf 33618516156) (lf 16380778830910) (lf 33618516156) (lf 33618516156)))) (node (node (node (lf 43330181) (lf 211253) (lf 6626779413372970) (lf 43330181)) (node (lf 14105727497) (lf 13764321644568) (lf 14105727497) (lf 14105727497)) (node (lf 16013853) (lf 14596210993230) (lf 16013853) (lf 16013853)) (node (lf 124647) (lf 8596275604768780) (lf 124647) (lf 124647))) (node (node (lf 4830535840238408708) (lf 200035) (lf 8176268870715454) (lf 4830535840238408708)) (node (lf 5406433919755634700) (lf 33079324) (lf 5406433919755634700) (lf 5406433919755634700)) (node (lf 54365831) (lf 28363014180) (lf 54365831) (lf 54365831)) (node (lf 29153899) (lf 6625951021549582) (lf 29153899) (lf 29153899))) (node (node (lf 28493292676) (lf 23105394723) (lf 28493292676) (lf 28493292676)) (node (lf 32128196267) (lf 22581647400) (lf 32128196267) (lf 32128196267)) (node (lf 107089) (lf 5005819820644360) (lf 107089) (lf 107089)) (node (lf 30729813) (lf 16239850215460) (lf 30729813) (lf 30729813))) (node (node (lf 10069198377858062) (lf 23102248976) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 10911423350197270) (lf 17066889347126) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 23374361) (lf 6697968228399112) (lf 23374361) (lf 23374361)) (node (lf 203659) (lf 6274522567693348) (lf 203659) (lf 203659)))) (node (node (node (lf 52240007) (lf 211265) (lf 8175853869497386) (lf 52240007)) (node (lf 61166245) (lf 14589757504540) (lf 61166245) (lf 61166245)) (node (lf 17062196791) (lf 15348101308424) (lf 17062196791) (lf 17062196791)) (node (lf 62247653) (lf 8174475453420556) (lf 62247653) (lf 62247653))) (node (node (lf 23529856651) (lf 201071) (lf 23529856651) (lf 23529856651)) (node (lf 31859237549) (lf 12528176360478) (lf 31859237549) (lf 31859237549)) (node (lf 28104297097) (lf 32807665780) (lf 28104297097) (lf 28104297097)) (node (lf 25028547102796) (lf 11428946791444) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 41758343) (lf 26894700608) (lf 41758343) (lf 41758343)) (node (lf 8737021481) (lf 12804941181996) (lf 8737021481) (lf 8737021481)) (node (lf 43603) (lf 11015016163336) (lf 43603) (lf 43603)) (node (lf 33353271) (lf 13079559568426) (lf 33353271) (lf 33353271))) (node (node (lf 22051) (lf 19955728) (lf 22051) (lf 22051)) (node (lf 33201942183) (lf 17067426218042) (lf 33201942183) (lf 33201942183)) (node (lf 48667) (lf 8599298724896776) (lf 48667) (lf 48667)) (node (lf 208143) (lf 6697284791723044) (lf 208143) (lf 208143))))) (node (node (node (node (lf 69253) (lf 217375) (lf 8390120394250276) (lf 69253)) (node (lf 7394316839) (lf 20417886232) (lf 7394316839) (lf 7394316839)) (node (lf 5660817894048289818) (lf 25204800) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8811378329097370) (lf 7328538688497676) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 13766479907972) (lf 215375) (lf 6909217270168624) (lf 13766479907972)) (node (lf 25144678027) (lf 24444431388) (lf 25144678027) (lf 25144678027)) (node (lf 21998972991536) (lf 15349712975884) (lf 21998972991536) (lf 21998972991536)) (node (lf 61197991) (lf 8175712404011020) (lf 61197991) (lf 61197991))) (node (node (lf 10884489737) (lf 25183760) (lf 10884489737) (lf 10884489737)) (node (lf 14914708015) (lf 17063668138014) (lf 14914708015) (lf 14914708015)) (node (lf 14649955909) (lf 15348110221354) (lf 14649955909) (lf 14649955909)) (node (lf 62772911) (lf 6626089265810452) (lf 62772911) (lf 62772911))) (node (node (lf 29167530633) (lf 28505341012) (lf 29167530633) (lf 29167530633)) (node (lf 15492627) (lf 17065548771372) (lf 15492627) (lf 15492627)) (node (lf 8600133718083732) (lf 6274106492733448) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128747) (lf 16379168218162) (lf 128747) (lf 128747)))) (node (node (node (lf 9705989) (lf 207147) (lf 6909078489036838) (lf 9705989)) (node (lf 15829951401606) (lf 12527362665496) (lf 15829951401606) (lf 15829951401606)) (node (lf 8809037429298330) (lf 14595397822536) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 12391577405141072) (lf 16376747056140) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 7118946179815563) (lf 210267) (lf 8386962519522364) (lf 7118946179815563)) (node (lf 14645746219) (lf 17069305270300) (lf 14645746219) (lf 14645746219)) (node (lf 15696547384002) (lf 15349981936654) (lf 15696547384002) (lf 15696547384002)) (node (lf 61198025) (lf 8600948529221644) (lf 61198025) (lf 61198025))) (node (node (lf 7612947) (lf 13423424854046) (lf 7612947) (lf 7612947)) (node (lf 23802500751) (lf 13766462832680) (lf 23802500751) (lf 23802500751)) (node (lf 6020685853350202382) (lf 15350796159024) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32005804208) (lf 7331425980283924) (lf 32005804208) (lf 32005804208))) (node (node (lf 49100427) (lf 25180176) (lf 49100427) (lf 49100427)) (node (lf 13388309) (lf 14591916025902) (lf 13388309) (lf 13388309)) (node (lf 108183) (lf 6696731277808648) (lf 108183) (lf 108183)) (node (lf 32811104444) (lf 16799269709932) (lf 32811104444) (lf 32811104444)))) (node (node (node (lf 69127) (lf 220469) (lf 8174891796815914) (lf 69127)) (node (lf 22726658697) (lf 20434163736) (lf 22726658697) (lf 22726658697)) (node (lf 97855) (lf 17070915895380) (lf 97855) (lf 97855)) (node (lf 16661580728514) (lf 6626088192068620) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 23122482308) (lf 199017) (lf 8599305972654142) (lf 23122482308)) (node (lf 23801976461) (lf 11566103679006) (lf 23801976461) (lf 23801976461)) (node (lf 11966648901) (lf 28364587050) (lf 11966648901) (lf 11966648901)) (node (lf 62773995) (lf 6626363338413070) (lf 62773995) (lf 62773995))) (node (node (lf 6565383) (lf 23110649388) (lf 6565383) (lf 6565383)) (node (lf 32123997839) (lf 17065010315304) (lf 32123997839) (lf 32123997839)) (node (lf 10892382737) (lf 5990982246471688) (lf 10892382737) (lf 10892382737)) (node (lf 65399539) (lf 12116950016038) (lf 65399539) (lf 65399539))) (node (node (lf 25677346447) (lf 23118501904) (lf 25677346447) (lf 25677346447)) (node (lf 10915272581729302) (lf 24460695606) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 23368217) (lf 8316449356544008) (lf 23368217) (lf 23368217)) (node (lf 209815) (lf 8174478674646052) (lf 209815) (lf 209815)))) (node (node (node (lf 5509489161) (lf 219457) (lf 8388197054193706) (lf 5509489161)) (node (lf 31319216777) (lf 11979749609500) (lf 31319216777) (lf 31319216777)) (node (lf 8470158879) (lf 15352396292104) (lf 8470158879) (lf 8470158879)) (node (lf 64346853) (lf 6274931663331340) (lf 64346853) (lf 64346853))) (node (node (lf 27829026447) (lf 218023) (lf 27829026447) (lf 27829026447)) (node (lf 31855037069) (lf 12803054269470) (lf 31855037069) (lf 31855037069)) (node (lf 29180138121) (lf 14523474927652) (lf 29180138121) (lf 29180138121)) (node (lf 25028545517612) (lf 12940775290900) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 78361) (lf 51167296) (lf 78361) (lf 78361)) (node (lf 6588486161) (lf 14591636570156) (lf 6588486161) (lf 6588486161)) (node (lf 108227) (lf 6695219449309192) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 16240655521834) (lf 64874167) (lf 64874167))) (node (node (lf 6050564613) (lf 33317486608) (lf 6050564613) (lf 6050564613)) (node (lf 65367705) (lf 24989702202) (lf 65367705) (lf 65367705)) (node (lf 63003) (lf 5780013988191244) (lf 63003) (lf 63003)) (node (lf 220433) (lf 6909078220601380) (lf 220433) (lf 220433))))) (node (node (node (node (lf 71303) (lf 202021) (lf 6274935152992294) (lf 71303)) (node (lf 5299825684777029154) (lf 20434139160) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25416263339) (lf 27674057792) (lf 25416263339) (lf 25416263339)) (node (lf 25475613) (lf 8595176093132812) (lf 25475613) (lf 25475613))) (node (node (lf 3938827) (lf 206161) (lf 8598067143015472) (lf 3938827)) (node (lf 16103756617354) (lf 24989692956) (lf 16103756617354) (lf 16103756617354)) (node (lf 101059) (lf 15350786721804) (lf 101059) (lf 101059)) (node (lf 64868007) (lf 6909212438330380) (lf 64868007) (lf 64868007))) (node (node (lf 9575653213215752) (lf 26212317208) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 14910510631) (lf 11842323765288) (lf 14910510631) (lf 14910510631)) (node (lf 14651005453) (lf 14525355555882) (lf 14651005453) (lf 14651005453)) (node (lf 16455422287022) (lf 6274520420209684) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 79387) (lf 20408446992) (lf 79387) (lf 79387)) (node (lf 5516420955310408722) (lf 12805209617454) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 45591) (lf 8174062599686152) (lf 45591) (lf 45591)) (node (lf 65923821) (lf 14318926078012) (lf 65923821) (lf 65923821)))) (node (node (node (lf 18106885) (lf 210223) (lf 8386822127777830) (lf 18106885)) (node (lf 5513169417) (lf 12802248963096) (lf 5513169417) (lf 5513169417)) (node (lf 8740173357) (lf 17069306867784) (lf 8740173357) (lf 8740173357)) (node (lf 54887) (lf 6203738284902412) (lf 54887) (lf 54887))) (node (node (lf 10342373899) (lf 211297) (lf 8387374836385852) (lf 10342373899)) (node (lf 14642600485) (lf 33317492764) (lf 14642600485) (lf 14642600485)) (node (lf 15696546595972) (lf 29972572180) (lf 15696546595972) (lf 15696546595972)) (node (lf 61197001) (lf 8384070127462414) (lf 61197001) (lf 61197001))) (node (node (lf 7612933) (lf 13770109259806) (lf 7612933) (lf 7612933)) (node (lf 32124526247) (lf 22573776936) (lf 32124526247) (lf 32124526247)) (node (lf 32132931215) (lf 16247773255728) (lf 32132931215) (lf 32132931215)) (node (lf 31736307888) (lf 11704364717092) (lf 31736307888) (lf 31736307888))) (node (node (lf 9998687764228108) (lf 21223193616) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 30702117) (lf 12806267106358) (lf 30702117) (lf 30702117)) (node (lf 126663) (lf 6697143594672136) (lf 126663) (lf 126663)) (node (lf 33354305) (lf 6626091413294116) (lf 33354305) (lf 33354305)))) (node (node (node (lf 10231303) (lf 219447) (lf 8315766725174314) (lf 10231303)) (node (lf 31319216807) (lf 17062862831640) (lf 31319216807) (lf 31319216807)) (node (lf 17062723131) (lf 28364553770) (lf 17062723131) (lf 17062723131)) (node (lf 27576901) (lf 8385306809617420) (lf 27576901) (lf 27576901))) (node (node (lf 73231) (lf 207209) (lf 73231) (lf 73231)) (node (lf 31855040165) (lf 11840989452318) (lf 31855040165) (lf 31855040165)) (node (lf 14114132489) (lf 28366684210) (lf 14114132489) (lf 14114132489)) (node (lf 65920747) (lf 7330463102296078) (lf 65920747) (lf 65920747))) (node (node (lf 14433815) (lf 26218119214) (lf 14433815) (lf 14433815)) (node (lf 8385998717799566) (lf 11980294347820) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 13040392721) (lf 7327988395808776) (lf 13040392721) (lf 13040392721)) (node (lf 65399509) (lf 13491339560998) (lf 65399509) (lf 65399509))) (node (node (lf 7824008820894862) (lf 12806265531408) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 64843443) (lf 17066889363510) (lf 64843443) (lf 64843443)) (node (lf 56994457) (lf 8175849306094600) (lf 56994457) (lf 56994457)) (node (lf 206089) (lf 6274934884556836) (lf 206089) (lf 206089)))) (node (node (node (lf 4757210232804084740) (lf 200005) (lf 6626917657633840) (lf 4757210232804084740)) (node (lf 7931189803) (lf 14591099686940) (lf 7931189803) (lf 7931189803)) (node (lf 25684700847) (lf 28361955340) (lf 25684700847) (lf 25684700847)) (node (lf 64342693) (lf 7330462833860620) (lf 64342693) (lf 64342693))) (node (node (lf 14179607584394) (lf 213369) (lf 14179607584394) (lf 14179607584394)) (node (lf 8316454742348940) (lf 21226356766) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 7614145052117128) (lf 15349719267364) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 121573) (lf 15964432289812) (lf 121573) (lf 121573))) (node (node (lf 9857674860046344) (lf 14183106911304) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10700453750265896) (lf 13767000756268) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 15725791765) (lf 11703821554696) (lf 15725791765) (lf 15725791765)) (node (lf 31779433) (lf 13080364874800) (lf 31779433) (lf 31779433))) (node (node (lf 26499621) (lf 26876612624) (lf 26499621) (lf 26499621)) (node (lf 65105048) (lf 14593526638650) (lf 65105048) (lf 65105048)) (node (lf 113355) (lf 6624438924614668) (lf 113355) (lf 113355)) (node (lf 214297) (lf 8386821859342372) (lf 214297) (lf 214297))))) (node (node (node (node (lf 99979) (lf 200999) (lf 8315628749348902) (lf 99979)) (node (lf 24607806119) (lf 11565289984024) (lf 24607806119) (lf 24607806119)) (node (lf 33738290859) (lf 17070915889216) (lf 33738290859) (lf 33738290859)) (node (lf 113365) (lf 12116139466764) (lf 113365) (lf 113365))) (node (node (lf 37558923) (lf 217429) (lf 6697973865543730) (lf 37558923)) (node (lf 6588487205) (lf 19955740) (lf 6588487205) (lf 6588487205)) (node (lf 11428729413) (lf 15972885909516) (lf 11428729413) (lf 11428729413)) (node (lf 16267907625) (lf 8598062311177228) (lf 16267907625) (lf 16267907625))) (node (node (lf 39660179) (lf 26212367384) (lf 39660179) (lf 39660179)) (node (lf 8468057615) (lf 11979762719784) (lf 8468057615) (lf 8468057615)) (node (lf 5984586549879670796) (lf 16246161070122) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 62771921) (lf 6626776460582932) (lf 62771921) (lf 62771921))) (node (node (lf 15481371) (lf 21214279696) (lf 15481371) (lf 15481371)) (node (lf 32664020627) (lf 14591905005614) (lf 32664020627) (lf 32664020627)) (node (lf 6165082517612825622) (lf 6274243931687944) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64346813) (lf 16792827258940) (lf 64346813) (lf 64346813)))) (node (node (node (lf 51712645) (lf 201009) (lf 8177090283216934) (lf 51712645)) (node (lf 14103629321) (lf 14588952215576) (lf 14103629321) (lf 14103629321)) (node (lf 8202770973) (lf 33317503052) (lf 8202770973) (lf 8202770973)) (node (lf 120549) (lf 7329638200133644) (lf 120549) (lf 120549))) (node (node (lf 10346570253) (lf 218465) (lf 8319479992864828) (lf 10346570253)) (node (lf 8199096845) (lf 27681922076) (lf 8199096845) (lf 8199096845)) (node (lf 54366919) (lf 15348104454164) (lf 54366919) (lf 54366919)) (node (lf 61182633) (lf 12940773718030) (lf 61182633) (lf 61182633))) (node (node (lf 20440228996) (lf 26213924894) (lf 20440228996) (lf 20440228996)) (node (lf 25681548967) (lf 13766469128232) (lf 25681548967) (lf 25681548967)) (node (lf 7825252091006094) (lf 16246165788732) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64874163) (lf 13078754262052) (lf 64874163) (lf 64874163))) (node (node (lf 9998691925764108) (lf 22565376016) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 21181183845396) (lf 13768341880886) (lf 21181183845396) (lf 21181183845396)) (node (lf 111193) (lf 6626912288924680) (lf 111193) (lf 111193)) (node (lf 197891) (lf 8314941286140964) (lf 197891) (lf 197891)))) (node (node (node (lf 43848327) (lf 219451) (lf 8175716430542890) (lf 43848327)) (node (lf 46486181) (lf 11978407427100) (lf 46486181) (lf 46486181)) (node (lf 8740691487) (lf 15346490689544) (lf 8740691487) (lf 8740691487)) (node (lf 28625445) (lf 6626363069977612) (lf 28625445) (lf 28625445))) (node (node (lf 10615529999) (lf 203117) (lf 10615529999) (lf 10615529999)) (node (lf 25413638821) (lf 11978420542494) (lf 25413638821) (lf 25413638821)) (node (lf 28104298121) (lf 29980442686) (lf 28104298121) (lf 28104298121)) (node (lf 61707947) (lf 8175712672446478) (lf 61707947) (lf 61707947))) (node (node (lf 40185479) (lf 26220231734) (lf 40185479) (lf 40185479)) (node (lf 90673) (lf 12530055408684) (lf 90673) (lf 90673)) (node (lf 11828556983210000) (lf 11014210853896) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 126583) (lf 16789874468902) (lf 126583) (lf 126583))) (node (node (lf 42286232) (lf 24981304336) (lf 42286232) (lf 42286232)) (node (lf 48058007) (lf 24984453178) (lf 48058007) (lf 48058007)) (node (lf 17071611154584) (lf 7331836686534664) (lf 17071611154584) (lf 17071611154584)) (node (lf 206093) (lf 8174890991509540) (lf 206093) (lf 206093)))) (node (node (node (lf 4758337233298133508) (lf 206151) (lf 8597242509288496) (lf 4758337233298133508)) (node (lf 5372024291182269986) (lf 23110637596) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25684438190) (lf 14522126453772) (lf 25684438190) (lf 25684438190)) (node (lf 31248999) (lf 8597100238495756) (lf 31248999) (lf 31248999))) (node (node (lf 6581132813) (lf 199555) (lf 6581132813) (lf 6581132813)) (node (lf 6589011495) (lf 17063668121630) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701662856) (lf 16246159497252) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 122479) (lf 5851895635134484) (lf 122479) (lf 122479))) (node (node (lf 21649239689) (lf 28505319500) (lf 21649239689) (lf 21649239689)) (node (lf 10700453749739536) (lf 23110653996) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 6128983214008076308) (lf 13078211099656) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 65399529) (lf 16241460828208) (lf 65399529) (lf 65399529))) (node (node (lf 30780246661) (lf 27674057744) (lf 30780246661) (lf 30780246661)) (node (lf 95803) (lf 26863505472) (lf 95803) (lf 95803)) (node (lf 128735) (lf 5780426305054732) (lf 128735) (lf 128735)) (node (lf 212253) (lf 8175853064191012) (lf 212253) (lf 212253)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1339bc21269b4a34188926e184663288ce633c8cee6f19bbe6f3892239d8d4631d872e3a48dca002894d8ccc53a8a29b7200881461059aae339857a6f150c78a290c6126a2498cbe2366ef50c717ea28a6dc849a1339b4a18586126f29aca36d814e14b85ae39b4da70c39b0129dc9320338a763498995224c8926b8808e369841632090c686c62978a59b61431c246431631736484fd369c8926b884668a2a3166d8849a133a2fe6d2a24a6f087868be8d0686c905239e8f826f3919e32a8d463ba9b020c387ed368cda23698c1d8bec53a8a2a2fa6dc632b6d89b7289286021f19ba98bfdb6214e84668a2a2fe6dc63172249ae2091808e8c590c61d063171699b9614e824602384668a29b7221085166ea890e8c58c9a011809e12684ce6d29bc21838d0610ca3271bba32340e91fe41e6317091808e86c90c71f5827d3a6c9920114893119a28a6dc8e9a6d8a31614e85a616a9b966ab83661dc9bce1269b4a8c888426ea860e24386ee41f8f8a43188918c8ce7a6e5a28a6dc87461e89baa24395298c5e31631f8c8233b9bce1dc9b9620b874e8c7c03a14c63171058022009a3168c6c74e32585318c5c4168c180866aba28a6dc884220b9baa6e5836624394f98c1c0866ab80228a29b7215c857a6e59bc68bdc82e8b84e9b8a29b728c18e9a8adc5461529aae6f1808689ccce61054e9b8bd87868c184ce6f084ea8a2849a8928e9a3208ce633c83fe89c874a6f19bbe00e8a32478c19e6ab4e9b8c49bce32aa28a6dc84160098086025874a6ab9bbe39ca2b62bb90523e091e23bb8e998c4ccee39e841600987498c1c4ea119a28a14e849a133a24a6f0a3066f18d9232984fe8c3d0523e0a30b46da1f58c1c53a8a29b7217685de6e59aae8ad90523e0907a24686ed8c0c91a22462f713a84668a29b728bd853a8bfc49a1339b4a8929bc2341842e40f8f8a415a2fb8ad84fe6ab8d921779bc58bdc4ea119a28a6dc849a1339b4a8929bc2341842e40f8f8a415a2b66ab80861058ce66f18d9215284fd8adc13215184f98a2e2b68a262f340fa2ef48090558b6c496195a2ee1038c7a31fa2d98bbc01e008845a322852d89ec6266d885fa190863e89e4fb78b78fb58bac92e0258cf225962e724b809633c89698b8cdaa14c62df47f90518b6c45a8aec02e14b62b717185be17085966f19b966ab9b628ada2ba6ef8cf28b5c4be10462d300c89860a2a2cf2ed89f98b2d1c245a8fbd8b1e26e14162c33eea2bf47990f18aec5c26ab80621719bc628c8cba24885be6e585966d8a2b604c8d920f3853a12f84123208cee6f38dda46d91be3e08f8e41490f2141894e1ff880a2bb9b8689f9ae18adc13236483ce14e802601280960239bbe6b8892232e8a320d9818e3ed8fba3e08f8e41490f2141894e1ff880a2bb9b866f3a2b339e874d8a2c4be8ab9bbe8a2840a0239ae20219aae0128026008892231f8c823288cda3398cee6f09bc66f38a322bb894e43a90f23e08f8e40e918a46fa2b26d88d921588dd98acc52e17e866219786566f29aca6d28d8e33e80ae0f28c7610e8e761e1874a6e162af0258cf210362ab46fa2a7479902d8a6c75e6caa29a105840a6dc84ce126928e6f062a336f815a14c629f0918e7a20b874d8a6e28e6b884be102840631f8cee0089bce14c87661dc9b868a5c82e6e5629333b8e7a1d38026105628f023a28b12f840589fc2461d3529305386be34e841631f8ce614b8692398528f89f9b4a34e86be11e8d0617e928e4a480260128086025808e6ab93926ef9ae232ba2866d8869239a628704ca2823e0903a414842e13e87861c587fe1d09b858a0cfb643a818e09c894d89fdb4a1af96ae8928612185a27b6b29bca053a27736d852d89ccca23399bc636484fe89bcdd641491fe46d626b1d087460098c8210553936ab9aca07f9391899c3ce02b862a10c6263483901107ccce23d241ef07b802e07c625f39e8eb9896db2a6e5876a6b862570298d0610c62530568c1d893ce22327624b6d29b7217f9b61891c47a11a9b2d890cc5288349d3051859e06549b727489b62de623f3ca8f26327623b0d4804527fc982261846127cc9fe2d289f188dc92e2c38cea25b4daf36c8dae307623345c8d574819135354cd563188d5188bcc362bd836e88ad13a47d9001889cc2e0db8c5e888cffe4819171887c886247621b2818a35885de8212f9ef1449dc3212f9c3d3e8cfa244962133c8850e2258859883c97e2a1620b6da9b421839b8d881cdb614d6203404920e3f961ff0cf887a20661fb36f8c1d214c83a0558531213c852306884d87dcd9237461f333e8d9a38361ef0b1834e0ec61eb1a78461879e1e654b886e53f61e721c888a5b24dfb31383328734deb37a8dfa32761e30d583a5877c8a2876c7161e561d72db8b4e04489f5874c71621a877d873c8b6872c2ae0e261c730a8aae28d61c3050814a30761bf31fa1bb023841586dc3ce18d880613f61b3091874986bc3c60fc61ab0208199) (ReplayFast.packedGroup 6 0x49b2a6e5a25a1d4876e6e19bce1e9a34339ea1b1005c5020058c758cfd1e646963330d7835a011632b2269b958c3d05a8cda2658c1cf2221763033669bc93dfcf7e00662ff1a080ca14b8c8a11862fb18786ed8bccf8600662c739e9bcd8a6c3ca17e842e10c878a02b9baa1a29ac98a2cdba307628747991bd89bc086105563b3d18f3687052938c886f93fdc9223308aee2534fa73e98ff5471cce6104518f1a69ba93d7cda61fe4f4f3d38bf23d750c30338b793efc92e25b4f8f0358b793e0cdd21bb872246e4dcb02185d610143ff36483ce04c8a320ff4d8b03284591c8d20241f46eb114845600b8c8a14d440333b84090ffe26e14040133ef80121ff86ea1c8853a10084120098d8a6f383fe8ac85ae1769b866d8880a6e54d8b1ba8402104808e6b880866ab804a009872214e8f966ef89223ef80121ffa28a33087661dc9b866e5874216985da8ca9b626f18d8a04c8a32140a2de8a044031c8853a1ba8fbe0048ce63729b621009aae1759b96202963a6e144031c8853a1ba8ce63729b628a29bc633b9bce36284023288c7a3e59bbe2488fbe018813228c8dd646d91be3e08f8e41490f2140894e17ea24a2ba8aee1169ae2398c0320a347231baa28a6dc840a1018ce60219bc64308e611bac6ea1198fbe00487fe8a29b7212684ce6d29bc2341872233b8416009804a0218096023a2b26ab9bbe6b89b862488cae1d59b964639b6289285468a1518f3ef80121ff8cee10580268ac9b860239ae20219aae02580228a29b7214c8daa6f1857a8a647231339bc21ba8fbe0049bce1c89b864719b9658e87726d892926b847231339bc232a849a6d28d061ba84663ef80128a287221c587666b8808e1058ce633c9bc66ef89224a49b628928d9210b8c7640f9202463529386f808e3ef80121ff8532051a3324a451c71ba8fbe00487fe22646eb3ef80128a2853a1ba9b624719b8612684ce8929bc258e9b9617585da6ab9bc604c8d92329a2b78c3850158ec7fe2019baa1e887461d08e7a0919bce1dc9ae1471c6ea6d8853a3ef80121c5880a6e585d61769aae6f1813236491c54e4c99a25a51c76d884668a2849a1339b4a8929bc2341842e8bc85013e7cf9e471528f47f90393efc3ca6d2849a0f39b623ef8dca431cce616b84093efc3d26e183ce6d8853a8c18405372c3fe3988dca6f340138a29b720048fbe14e840a1018ce60219bc6430c57a6ab4fbf004a28a6dc8fbe339840a10485da17785ae009808e6e59aae6d89ae21dc87560d99bce6e18e7a1d2a32a8be90523e090c28c04fbf0048f966ef89226f183fe6f38cb63628e623729b623ef841201280860239aae6b8813228ca2828b785053efc0120ff9bce3988dca6d88d8a6f18cb63e59bbe8a28c823ef9aae1759b961d687726e19ae287da1b246da32a3e090528be4fbf04c8a328b14f970258cf21044e630ff9bce6f1a28a6dca2ae10284066ef8c7a336801e021808e6f09aae6b88a324e487664a38e626e187a687a4d8b0ff9bce6f1a28a6dc8d8a3638d926f29b62372a2ae1019bbe008808614b9aae1a48a324e44dcb6f1a28a6dc85a616a9b966ab875a1dc9b866b8808e09184123208cda33ca1b21d39bc26ef87a61e8850e28c9b4a3729ba90ffdbc68a29b7233b840a104802600a804a02180960239aae6ef9ae228c83fe3628d8e3649bca6d885a66e587566e18e7a8ac874a327884214387a63449baa6d29bc2372c47a18396390ffdbc632e8a322488cee8a28dd646f91c23e38f9643c8fbe2538aea09c818e04c9b621699b961d59b868978efe39b40130ff80121bac5ae1ba489340e8f8246d8dd11bac4ce8a28e6d004c3fe37284ce6f0849a6d28d0643188926e184666d8a2fe8be871a4158f8a40f843200486ea6f18ca68ad46eb1269b4a1339bc2341846643183fe6d8a2fa4158f8a40f843200480024148f822249b860fd8dca8a29b7217685de6e59aae1d5875a6b89bce8cb90ea32b86ea2538aea6c0830e0a446eb430907a8c0888605e86e90ffcdca1339bc21269b4a34190c62249b86119a33e009804a02180960ff808e6ab9bbe6b8892232b87561d99b966f3a3426d8a2878a18a328d1cf3e6f163433cfa29b6ef9aae6f18a328a6633f37284ce6f0849a6d28d0643188926e184163288ce633c8cee6f19bbe6f3892239da2b66d892928cec14606563373e390414a4c41633c9bbe3399bc68a29b726ab8a324a493918ade316364906231d8f9e4664dcb8a29b7214e8dca8ad9b61372c53a1339bc21269b4a34190c62249b86119a28a6dca3323729bca8cd841631f8ca23398cf233b85326f19bbe6f38576363892239d9b9631d88264639baa3e2878a40f842d8cdc8926e1a28a6dc80860239aae6b8857a15c87666f19b96421cf3e6f34dcb8cc853a1269b4a43188926e1846636d852e1a4868e6b29baa02b878a10a903a40f8f823e290ea4678f86421918e37284160128086025808e6ab9bbe6b8812e24882360064dcb)) (q (ReplayFast.packedGroup 6 0x141905a479902e8d2c3f28d2a3918e6cde61ff80160049b2a0f188226ea8e4e38e9bc26f281a63d88cfa36686366ab8e0a15491da13f90ca418635b37980126ca803a009a35a14ea39a6e5882e6d88552478639b14e80126ca857e47863970049b2a32ca3658d6c012091a25a0049b2a0919ae20198de600c87fe00583c663698de8db882e2089b626eaa38e1dd9bce3cf9bc68c5905a479902e0fc84661fa8efe3c09bc28d6a39311c9b498e3c5fa189a1eb6d284a61144de70049b2a379a1e98e2c4a61174de737980160049b2a0f187a21e99baa6d2a38a22685ca16685ce6ab9b626f186263648132319a2de140638b004a38a6f3a2b2091a2598cac4da3bf87fa3ae8c3e8ca638b6e580121db9b298dfc30e1fe636b020827d8cacbae8da8b158c2ce423939bca6f18d0a36386428bdcf623824de70049b2a0058de66d8854e6e5a24b14e8899379c53a8ca80126ca857e1609aae6f1814636a8de5463c62620184fe13e8c6e003843939fc042009896d39ccd163274de71678531243c986011473f2488aee25240176dc80126ca801611a9b4a11987a61219bc2347845e03480d600c98da637874a3208e7e2de8f061fc8bb636140176dc80126ca83c637987a68bd87fe24385fa8929b6214fa30a8df918e1179b9612da36e20d9bc28e28c9a39c873e39e9bce8e3902647f9052462a376005813a6f2869e6b2638f0049b2a0f198da63783f21dd804a01b805e6b880466ef9aae8708b060a3638b0049b2a14f85fa0f1a1b28e39ae26f280661a783f26b2902604e91fe41484f98dfc0126ca8c8e34a8d1e6f29bc232ca38d8c2d8da637801e00c80d6034a38a39f8e7a2dea30a6f3624b6dc8de68bd890e17e80126ca867e20ba24a6ea490f1ff87a60049b2a8dfa38a114846212d8d2a6f09bca32ca38e6d8882e2109b966ea8566187890d8e3c0126ca83c614f860a36684fe41691e640b83f2019a1b26b8638b1e980321d2637f1e998da6378c8e1cf8e7e39e84626f3801e03580d22dea30b0049b2a1dd9ae20c5827d8bdcde61e980126caa1eb1d1874239e82466f387766b840173668cfa005518f0049b2a14f87a68c2902647f9052463813a6b2a1ea1a59bca6eaa1b7366a1b5892db96159890f8c2890e8df518f0049b2a15983c6140a37636688064639bc9379db726d28de617e861289286161839aca6f29baa0538db62108535379db4a6dc80126ca83c663698de37991fe409a30a6e5a2f68db83f20128002001806e019805e6ef9ae26ab892e091827e0a383160be8b068e28c823a08e7e8708b7a0118986259638b09180126ca83c686c874e1e187fe20b842a6d8903e8bb84f98dbc0126ca8cc68db9bcd8bdc0126ca853a15a853e15b9aae6d89bc6051a2f58dbc0126ca8cbe8d1630b0049b2a0f18866159876e6f3a30a6f18cbe0fca25a012806e091a36e6ef630b39e8dea0049b2a0f198da6378cde8c283f28968cca32ca1b26ef9bc21eb892e0248b0e26d89698c2ccde0049b2a012806e0199bbe6b8892e2c3896d379db4a6dc8de68c263833638dd1379d05240e80126ca83c61e18de61e8842a3188c6e3429baa000800e02b9bca6b2a3820fc850240a9b624808db61a4814e41f853620b9b9624386ed8e0c0126ca853a15a856614f9aae6e59b62051882e1a485258c2db4a6dc80126caa30a1d0874a39e9bce8e080126ca87fe0f1a37a6d8882e1db9b958ded05240e84fe13e8c6e00384318c2d0526dc82466b8a30a8de874639e9bce00487766ca63870049b2a14e853e14c9b618dec0126caa37a8e0c56614fa2958dec7fe0049b2a0f184fe8de637f40a920241f86ed8c2c0126ca8246414903a6d29b720f18c6e10c800e8c287fe8dda37b6d8882e89663770f1853e13e630b0049b2a0919ae21d18e7a3e2c7766f34de70049b2a0f187861e99b4a11a842d319c1320049b2a0179baa0f19026379850213e8c6636487fe201880e86b9bc66e59b8611985ce6dc848611a9bc26d28d1e1e9845e00c874137ac7aa0928749379cde66d290563e2903e40980126ca805e6ea8dea8c29bc58dcccd61fa87fa1ea87ae0c5a36b26d8b7a3468d858c2c0126ca8cbe8c24deb0049b2a0f18dea6f3a36a86b8c6210b87861e29b8639ea1b21d18896896636b0049b2a11a84726dca3673939bc18d8cba62de4deb0049b2a331876e86b9b9611a85ce6dc4de740984ea0049b2a01781628d89bc2347a3666e18de686b846637a9bbe0ff8df66f14deb0048dea8da85e98dbcb0e0a3636b34787a61c0845537acd1e0049b2a37a9bce1db9b961e985ce115845e0328e321ac4de70048de66ca4deb39e892e37a4de73288cbe3318cca6f19bce6ef8e7a24b8de632763670049b2a1d487626e59bce8d480126ca8cca0ffa3458d8d1b640980126ca805e32ca1ae1219b728d285ce87d9bc58d4e3526ef635f035845d8d6c7a639e8ef61d28032092845e8d5cd322de63530049b2a1d787626b89bce8d3c09288d634b) (ReplayFast.packedGroup 6 0x32f8d92155875e1d89ae26f38fba1c59086479905a140800600383f28e38429421c3c640b90420fc800210a4fbb0049b2a1558cbe0f1a37a47f90263e2c3f2012806e8cb4ddb3798dda6e54de70059b8600487526ca4ddb0059b860049b2a1d89085369c0166e180126ca865a1a39b726f28d0a8a6903a47f9026369856a159856e6ab9b966f1882625b4da70059b860049b2a319c3c61d887526f39b963cf9bc632f83f201ba35125bcdaa05185ba14c47231c8902906ac6768c080126ca83c617e8672140813a6b241a3068802206a484b34a8db68ae8461211dbca6b287ab366863a04e850118fc66a34784ae36245cf04e862a14044ff035845904ac14e8e6401704a8016004a259005c12a6e584fe1e99b4a1e89baa1e180160049b2a0f185ce18f853a16885d26d89aae1898da647f8c6518fc5ce04a9b9637980126ca863e6ef884a6d8854e63798da0058de604a85ce18f9bbe2129b6213f87a66d287a26ea9b961e180126ca83c636991fe40987aa376a34a3319bc26f384da21147ab0049b2a01787a9212c092338892e212896e88d8c3e3d44ddb04a9b960049b2a0f198da63783f28d2876e1199bc26f388473bfa37118fc5ce04a9b9613f87a66d287a26ea878600580126ca83c601b863e6d8854e211902647f8da740e905246348478d2a36513ec0126ca854e0f1a1b613e9bca04e867a6b2463f13f87a66d287a2173812a3798016211884a18f47ab58e9aad18fcdaa6e580126ca98da637863e14b815a1db8c1e3ce9bcd18fdb96198a1e9173c12a6e584fe1e99b4a1e89baa37987321e180160049b2a0f19bc632f8582173902640b91fe479903a41491be369918e6ab9b62212863e89e87aa6ef8a325ab86626f28b073638dd91eacb068ca463f0049b2a37984fe1ea87a21cc87a66d2812a6f185ce40991fe40e8da66ab805e0f187866e585824149baa4639b6240c916a43d8cbe1eb98da63785168c2863e6b28f8a2baa2c66ef892e0248b0243080453e2c0126ca83c613f878604a9b9616085ce40991fe41487a66d287a26ea903a4639b62379851600587323699aae40b91e63ee91be472a3963e28a326ef892e024896e2588046335a2d13e2c0126ca805e0f1818e003a36e3e284358dbc0126ca8cbe8d6cc6e375630b0049b2a0f184fe1e1812a6e59bc616085ce40991fe41487a66d287a26ea903a4639b62379884a1cc8da66ab805e40c916a43d902e4798fba46f8cbe8c2a3968ca9bbe28c818e0038dda31b84398cac0920a3630b0049b2a0179bc632f8aea8b19bbe2c1cb0e2c18f59173c0126ca84fe3798732173805e3699aad173e30a47991d204a9b960049b2a16084fe1e99b4a1e89baa005a34a173630b04a9b960049b2a1608cbe13f8de61cc87360f198da63790f23699aae01783f28d2876e1199bc26f38efe334a3723ae9bbe2baa2c72488a322534da70208da609f563b02081a904ac4fe1e99b4a1e89baa37987321cd87ae1ea87fe00580126ca83c663698de8db882e20d9b62189963a04a9bc68c5905a479902e8b19aae172a3b60049b2a0f198da6379ae201987760fc9bce11c9bc2334a3298b1c0126ca83c66ea9b4a189a3164159202473905a479902e01783f23e2c472173e30a6f0412b0049b2a0f198da63785ce3e2a2c66ab805e04a84fa41691e640b83f211ca3653e2c0126ca9ae23cf8f8958ecde620b9b620049b2a63698de14ea39e1559aae6f1963a06862c7020a29758e81a513fcde60049b2a13f9bc68b18582155a2958b1c4fe6f180126caa35a8ea9bce3318de61ff83c68ec9aae017a2c66e5882e6d88d9204c850641687764799ae240b83f21198da61f962c78d6a2c58ece35a005a3ba172a3b18eee35a8ea9bce0049b2a63698de1dd874a6b88e828edc0820a38c3e8e9e1c206944ff8d68de68e984fe20ca3b38b19b958ebc01e07863ab39e87498e9cf2237963a345a90f58e7c0126ca855215fa29504ac12a04c812e6d89aca1688daa8e6c65e14b63970d99ae26c0830e0a144ff37987fe005a39613f62c70049b2a1dba2c61d263971689b621749aae04c80126ca805e173853a8e544ff37980160049b2a13f882e2108daa6e59baa8e6852e051814e6ab9aca15f8e3a6f2864a3d896b58e6cde620b9b962108016195866287a9b498e3d28e40961eb6f29baa0049b2a39387066f0847224491e33d8967513fc0126ca9b62478802213f85520689aad13fd1e2012801e6d88de61ff80168e380126ca83c63938e3a6f09bca8d28d9a40991fe41484fe17e862e87a638f8d68de600580126ca88221d29baa323a38e8e29b4a3938e3a6f09bca3d884725ad870658c51e36d8a35a37980160049b2a63698de478802e8e688221d29baa323a38e8e28f4658e8e3a3079aae6f281523d885521ae96b58d2c0126ca8cb20f1a3498e6c0163799b621ff81aa8e79aad478db62478a39a37987fe005a39f04c80126ca805e6e5854e8e5c3c63938e3a6f09bca8e58d9a))) (q (q (ReplayFast.packedGroup 6 0x327508b58a908a58c61b70a888ca6f3562f58b90116f3cb9a310834246383896f2c08209f803a0695bc718ea1156efcada2c65b732b68b116d8d18245f5b4b09187416b2c33e21c83716abc2ea637c372636cfba3fa56af0cc829a3d78389463e2020ba41270a6918d048c122007812558ec266410cace410562f483916d416cb8e2b390594e4d17e4ded182437536b36a852d482d20e48251e71488c9d469c8f20b4a1e1466c44a1f4519325f89f9463cc4e22a83420e2510705e80e26a549b326c9136481910543dd1f644e508b3dc962d421d206484505b2be82ea415d1364818fe9414d1364819015410cafa44e91f6400837140ece9e3aa8c9d40bd1824084ff388883713eed2063ff4f8b404920e4334f870cc8dfa3d7c372379d0124838ff9376c2ba8784da72e68c5d31cc3520e943f301b83f131ac1461a1a275319c0f240e91fe3ea4b0f34c8d2e2de472f32a8eee351472734ca35d1c7c43a1f084ff2de8d3213f443b11587ea3b5a3550f8cc8a06ac0be11640070059b860049b2a06a9b72001853a14f856a6d89aae05183de1d79ae10f7c082069400f0518199002d1823fc40070059b860049b2a1d89bce10e9b4a002878600184b631940070059b860049b2a1d49b960f781aa6dc800e6ea85fa0f19bc21218cb213e908241e91e647f902e41483f20128006017a3766ab9b6216ca339002c0166e180126ca87526e587626f38f3e10e9b4a0059b860049b2a1d89bce00284b63bf83e26c0400b0049b2a6f18cbe0059b861d89bce1d79ae20f781aa6dc83c66f084861c791e640b908a46983f2012800a01b872e6ef8c7224b8cea2c39392352471f06a9b726f080126ca84860039baa17e908213ec9161bb443b0059b860039baa1e280126ca87526e587626f381aa6dc85fa245a34611a8cbe42186ee47990810f8c0166e180126ca875e1fe830e6b843df0039baa0059b862039b620f786866f2868206a83e26dc80126ca9aae15a9aca07f843a11984866f08d1e13e9bc63638cbe17e871e1bdc6f641f920246e8dd11c7c00e6ea81aa2459b71142ccd626d8d8513edbaa0059b862039b622009b961ff98de36a85b6214853200b845e1ef83b24da88aa4e3443b06a9b720039baa0059b862039b620f786826b283e26ab81fe0049b2a017856a2009b960f1843a0fc8cbe32c9bc66f085b612d937910ec1aa6dc800e6ea80166e1880e6d883de1a09aca0f89aae07f80126ca856a17e902a480907e1bc442b40b91e646f8dd10f8c1aa0039baa0059b862039b621ff896e0f7868639943df0039baa0059b862039b622009b961ff81aa6dc85fa0049b2a0f19b4a1e2846a0f79aca1a49bca342842e40e91fe40983e26ab896e6f18cbe15b8da50f8c0126ca846a0059b860f1856a01783f21d88cbe8d19bcd0f7c1aa6dc80126ca9b4a11a80166e1800e6ea878a2009b962039b621ff85fa0f181ae02b86b610a8db640e903e47f92024098f860f7871e0f89aae017812e0fc8c6a00643e305185b214c43df0049b2a15aa3860519aad06ac0166e180126ca8f8a06a800e6ea85fa0059b860049b2a0f18c6e0f89b4a1e2850a6f2866219e87266d89aca6f1880e02b843a40f920241584fa0f7450b0049b2a0059b863639bc61d483dd0f8c65619ba3026d841ab0039baa0059b8606a83e21e1878a6d2866e1299bca33e8c666f043e30f89bca19b9b4a3418e426f043e331c800e6ea85fa0059b860049b2a0f18d0a33e9b4a6f0865619a84ae6d89aca203813a142905a479908a1cb82366b88efe3d741ab0f89bc61c981aa6f247270039baa17e80166e180126ca83c6198866e19e9b626d29aca211878a02b905a8cd843906ac3e26f1800e6ea85fa0059b860049b2a0f1872648090562119b6219786566b29b4a02b878a06a8439211c3c620385568c547270039baa17e91ce8bd43e337983df3cf9b9506ad0423d891e64748e09003c5fa0049b2a0f1800e11988466d881aa14e853e155854e15483e26dc9bc66e59aae199867219d9b4a6b29bca11c80ae04e8d9a3429bc20f7850a41691e6410919210e878631980166e180126ca83c66f38dda39d8c750f7c0126ca88466d881aa1559bc614f9b7200386666d286766f28d0a36686726b2813a02b85526ab854e6e583e20f7853a17e80166e183c63cf9bce39d8dda31d919a432904a3e6843a1c98019376d8da63789226ef808a8a5484700380126ca865a19f9b7211a9b4906ac00e0049b2a0f18dda479905a06a9b7211a9b4a1a686962114ddb003846617e80166e180126ca83c64108dda199867219d9b4a6b29bca11c80ae3429bc210e87861d88c666f34ddb00384660049b2a6dc846a1219b4a6f080166e180126ca8dda3e2c7626f34ddb1ec8c673bf87e9003c0166e180126ca83c60039b4a199867e1a686966dc9b626f29aca14f87aa41691e640b8c65369c0166e180126ca87626f3875e6b883c63e2400f17e80166e180126ca83c63699b623769bc6) (ReplayFast.packedGroup 6 0xa682e98cacada30fa3292c6cc3e3d48b1a21982560dc60fb31388e68725b535b581a205e8aae7145b375c196e15c2c32a0b087e95c1e3ba5b955a72dc8329450d1824504fdf4398fdd4a2dbd26cd84726d4511b48391190bdc2f62cb82e1428c8e28f0443b10e95aa5698f7256b443b10ea0fa428a3f21f950a3428928a0d58c5621982ba5c297060ec63e32f78bc60dc6277095827241c970d5c1c7de5c6908a4e586e606b96be22e891e43691de3f6a27607797067f596fd89dd6be8f3a2755c2c2ba428908a4a28c5623c88f65af96b21b3841e8f850a38f6928a42887e545fe1ea43550a321990a141ccada41c50a30ae8c2e42283563158f7242883b219381ae4e7917e077970a5c0a3d32a88c2e3108a067f58fd23f6920e477911a45e8a522c98c5d45fd6c28f3a3e5428cf72310908a22788f65b0864e5ad891e10790ce437920e46090a245f939e8f48c5e8f7cb2e2ca879d8f4caae5c060fb10e928a81ed95669cda725c560532b38b8a09c8e9230d8af97f5c17a2a582296aec6ce22c891d69ccf6e5c659573dd8f725c7528b5b896ea4a291a60f08f6a1f796e54a2d6ea5b899561f98c564e383560ae83b269c81de5b68aa25ae81ce0758f6a5b9a0422ee928a3c89fd681e9aba821a0521d2a1b20098ae6065a3ca30fa0fa5b596de3d8817a09c9c298f2cc1e8a68a1983ecc3e5b596de05e827270560873b58d5a3c2604330b8c423ab96de2b38b828dba2323175abb3c88862148865e8bf9aba80b840a8218f6283e878a810608784b9fb61d8a0f181ecc560d583b207581ce077938e4a28f22389867a1a48e1e40e8862814874a86c8c9e0098dee0658f4a30f96d65b7817a09c9c097f5cbba31583560ae83b23769a7207581ce07796ba4a28f2242286be7f5882e81e86aa1178c8a3b58d1e6ae8f0981ecbba4e3928a389869e387903a814874a86c8c9e0098dee0658f4a0c68c3e5b596de05e82726a4847670060532b88ed27655fd71af8f2221885228bf86926aea02e1029fd681e8f628149f821d8a08581ee04a81e87627dc5fd711d846a8f28f621e29fd58f2c31a6c9602f35a8dee3975d972de8f0a35d89956aecf3e40e8d5a3975a735aea3ce6ae595742296ba5ba8ece0d5889e209882223d96aa10799568f29445655e3de8ee96e62ee82ba42296ba5aa841e315a3d20e6938e1c3a02e76584562c3995669c863a6865d978089d9618ea04180bd08a5ae96aa107a02e811cd2a115602f4a2a02e765830e06f9e165b687663868e2240ea0458f4c2ba42296ba5aa841e1c3a3d18f7d08a5aa86d24e3636f3a28eae8db96dd8eecf6a5ba4b132548b1189dd08a4e586e68f796b110ee3ba10e971e56ba2768fba3f30f091a58fbc7e689dc7de89d63e75ba908a5ada3df1c388b28fc627742296ea19382ba0d58c563c8970289d88f60ec885a197939e068817a738891273962775c0908a5b08bba0ae8c565ad841e4e7870e8f7464f1b9939d10ee3ba10e864e3dc95a941cceae89d464f193a3da3dc9715193cf220d5a3ee21684ea2158712315908a3dc96be5c588ba3b3a3e651382a21e590aa47d907219396b20f093960ea86e61979eed193c8ba31586ce107864e06b83c20ea63e75af88ba4228f220d5885a31582ba8f983b219793961b9888684063f3107a0358fbd08a22788f223d8f725af96b25c58ece1b3841e8f9944e0a8879e428920e433a21d8facb8e8c263e742296be5ac841e1b38c560aea3e34e5870e2ee96fe8f7c1a205e990e1c79c9572be06a28b9c9d10ee3ba569843a5b95abb4e3908a5aa870e2389cad10ed6e210e9aba8f6d1a68f5c7de0f05abb0d5908a5b88c5630b8c4a5ae9aba51182a22e6a3d65aa83c24e383aa03781de0bc96da3fb8aa247d917636963d73b388e2107a3c96aed6ba3c88356216908a31582ba37683b2053a2fe6ae5caf10786d280d5abb4e396d6068817a8f58f6223896aa1a4865e72b9cfa0c684766ae63d7728831a1079aaa5aa84761979ce510ed08a22788f223d96ba5aa8ece107a3ca10e94458f4cc560e89e9e8f3c0ca11463cb0a88b9a1e790a24838fe68f1c2620ba443b5b5908a23c96ba23d96aa1078c562ee82ba4e3870e06886d205e9c9664384398eee3ba5ba8f765c663bb3dba3b98f0c41e1e763bf2b0a2418eecf6a5b863b763682e98eccc560b483560ec639f0cf887a09883718e6c17a0db639709d80458e1cea6327637b09c8c363a490418ddc29a41663732fc8bf6215636f09c8af9469cc56469636729b81ed8d7cd5647b63570d0881b1e5881a8d4d0a68d2d20642d4af32b3893e2bc634701c819d8cbd20e428514b483914a2cf632b2eb8b19438d0e6438512347791218c5cb6e27d630b09982e93b1cec687663031c5a1fd479e23e47962d32b88c1d479c8ee215885a1cd91e58b1e1c201162bb35a8c9e8a6cde23c78f498a5ccda102627b2e48ab2317627730f8b19896d1f642a623745da1eb47d8fed58cced658aced2)) (q (ReplayFast.packedGroup 6 0x31383913d9cc4a3d94a5f3118a5d296cc462964a573118a55427d0e64274be34608be13f8d1823f8500b460900945ad2028bc50ef48090ed40ad20240a516748091b9444d1de444506b47790693f6d1de3f6504f477904d43fd1f643f514f47d91f1425d1f6425510b4819109443d20644350934819091419d20641950cb483914d08ed20e08e50b348390b141bd20e41b4a0b4328a093e6d0ca3e6516343291d9457d0ca46c50fb43290f925ed16a25e512f45a912d3f2d16a3f24faf45a8fad456d1d64854c7747f8c753dfd1fe3df515747f91c93f1d1fe3f14c774628c75454d19631d4be34598be1453d15e2f8510b4588be12cfd1522cf51034568b3d43fd14e2cf4fe34558b3d282d10a282497b43f89793e6d10225e423b3f88239006cf9a00662771578d920f3a2b5897cd0610dc3ca10d62030ab838b313838987bcb9a317cc423174deb39e8de9879c2ba0e961cf313a1cd2c4cc3e2c456d32b096d131ccc5631c4ddb3158dd93fdc06a3fd47ab0f387a96e1ccee897495f24b895d25ac92e25a4e872b88e85094cae60944b1f2b68b1d2c5cada2c54a1b24d8a19258c92e258496724b896529fcc5229f499724c89952a0cc522a04a7b3148a792a1cc522a14a8b3148a896cac0126ca40170059b850ebcc560eb43a331583a1878cc5687843a731583a50eacc560ea61cb23ca3b1810c5968b65bcf315a1ed69cc2b60ca59570b488fa0eccc560ec53974e582e9637c9822de56ff0a69bcd5becbb235d8f095bac0720454b132b68eb62c456bb314897e2de56ab8d290154e5c2a25ae50f3375a28643c513744d92063fa82f5445d182445513b8d78ef142dd8de0bd5073313829a0e24fef30d82666b2464f26f812110ecf1e3c68c9d0b8d08a10e8a220b8913a2ee8baa2ec864e3fb4fff2ee87e52bdcace0999aca88a8af53fbd6f65b2970e6cd944d193e40a3dca3f90b8d13a288843a4228ffe35d864e42d971a51396ca879833e0b896be3b68f0a3aba2765c38b8e87242e322b82a24e586e6037891e69c90d65c391f641c8fee09582e14decc9e40e8ed23c250b735d8c2e902833e21c8f725148b9a4de96c222890b54deceda8108f0942dc2a24e786e6037891e45f82f1428cdee5ba464f44e8a2210e908a1f7864e5b2971a87996be22ba2763b3a3fe1c590b642c920648390d2429908e247879211a8779193e40a21c8c2e1f78f725b096aa2289aca402937a193891d3ffd13a288843a42290a25be96fe288913a42296f651380ea69c970e41c82560bd8fea4818ffe8809ac95bfca2244e90a2422843a5b296fb9028c2e3dc96fa514a3fa03a90720959955428d08a10e8a2244e90a25bf9719408d0224de891d5bfca22422843a44e90a25b288ae21c93961b9891e433920e42ca3fe8f950a390290a222b88a25bf50a3428887230b8f724e78c421b9a27a4e4891d902cf725b364076b2a4035b6891d403d0e640363fb51496fa5c49b3703a9a7330d8266655c2f66369ac95bacde232756d338aa20d44eca226559a7228850a33dc96f9404e39e0988da7400a1ea0bd4a235b8908a10e9b3640496c65ba94460cf8f128fe96ba4288baa2ec96de5b48a222a996d5288c2662b38b9a30b8c42369a22645b9172483920645791362f88af628896d5428ceda2e68c2e8e782623ff900248191f63fa913a0bd90a203a8f0a35d96d18fed4462e68c2e31082a28f18fee47d91763698a8e0f09b51421d08642d50135b89b3610e96ea30b8bba5b1833e21ea3fa0dc8ffa48390b2404a3ff3c488ce8c063fb095827241c96dd6d4db524e363f70d3a2398fbc2a28f18fea4818ffe8e7620f31581de883639b2b38af58c2c17a0dd5aaf09990595bfc7de5b056db3ee90d1404c7de5ae4c5b4468fd12c6cc3a8e6443b10e83323c8a3c231696da6ab944e0a6a3ee404920e3f98ffa8c28b7e2e3970e2b68eae5bf8c3a2c663ef0cc8c4e0e288c65c6630b8c282ea5c382568dbcbaa41c5aaf10e8c5a5b68f726ab8b9a5145aaf3dc888630b8332514829a0989aad5b6c43a316a3c25b68bba89d88868dba3e71f796bd8dbcf86880cc3a5bf61cb3a28eae5c3904330d90415b6e3c210e8c5a1f796d9810ce8a3ab971266dc27241056db2ee8c2e2218f725b08f865aac25609c90725c450ab09c8371428ceae8db8ace5b74c5b10ea3c23c8908a5ba96e230b83323138c5a23996ba1f794460a68b9a098a3c63f98fea3fb920e48191f64048ffe45d83860db8da6080938d316d6e20cc8c4e31696ba1f794460a68b9a0e2a2028f14c5b5b8833231382ae87290124838fe631694462e6a3c5316c3325b88c2e313a1ca404920e3fe8ece0ab901a47d90aa1e5a04242896aa45b91320e08bba31696da0ee99b68db9f51810c7661d683715b6cc4e5b88c5e8f98a8e8fb86724e3a27a2a896d289096d9316cc2e2e08c5a5b7a0422b68b198fbca8e39a8d765b58aa65b463e738a96da2a8938d8f0e07a6cd4f93006916a3e463bb) (ReplayFast.packedGroup 6 0xda8bca0df660727a84e227b660330f8dee3ad8f4997fc27e2c54bc32958bc231765fb3ad8ce26dc65f735fa4f9076c1da074804597cc08a97bc13e06665eb46b8d49979ce6e29b8e5d978c08e2c765df02380962c5479b0f283d21e665279499171976cc3a88665d72e882e9973db729739bbd974dbbe6dc8246973c09209f65cb2fc8bf621665c714385e5970c44234d65bf2c3846196eca1201165b7020808a2c565b330f8b1588ee5960eb83aa0b3a239948c08694865af04f81e996acc821d165a7352a5a34579035967c3560ea659b2d48b7227d64273258eb97c1df06909875e1d59e797c1ddda7c1876a79d562f58ba1ed965c34e0b183a58aec34e8ae659314385ed8adcb8230b90168988fba355916e0dba39a28a8c5d46ec6163d941732e08c362ab817a31791ba45c8bda4438d5628ea2b62be416705c8165963ce92814827221e8716426658b15a8586793658735280f23eb91ad8a9c6fe32fa2a642063b70988c2e8eda39d960c072066657f2818a5595ec6ca738657737d8f55958e55e9589445902c2ce902657305e9bf995bc752795513b2e2913a2be5aaf30d82a26ab656b37d8f4d957c2ae95765672868c1d958d02e42b6427777875277240ab02aa425957c8ca3b1655b2be909b426877d955dcfe154a0a5954cdf617d6547951a556954a08e15f9cb5955c53e15a856672f6553153855273865479519fb271b855a7e265479519c6a15c9f91953c53e15b8566830654b15385568446547151854271d654314f856a736653f023a53b33b84158ddcc268dd56ff23696fd463cdf617950730a6918e41c65370248fbd26ec9da26e8b79346cd1a3458b7994ccc262be652f33b8eb994ae4d210e65274438a39934ccd293465131c593b5942e50a944650f37d819d942e50a1d6a50d948cce61778415947c2a20ba65137cfa5127c8651b24fa399945c02214b65131d49e95943c76e79d650b7c1876279e45bb16e9369941c79e1918f65450c51a327509b4509099940c2a28d4c7162338ece8ffa3521e562ef8bb907d93fdbda6af821275d64fb25f8ac227e64f73ee837593ccdfe39764ef0dc900a42f562b5bea08658a64eb58ba4b10a4c0de0bd42870a480260a164e72ab817a46e64e32ec8d7627a64df4328ff98adce8a8ad50530e290522be416705e8166251a4db43e8019935c08606562ff053a2fd934ccce3d364cf0778a89932cd7e39b64c709a82e9930c14614b64bf8cb8fe592ec0be5ba64b724d8c1d92ccc2631764af898916e46564ab24fa161929c8de06d8391928c8d20e3649f3678c9d4e3c1ba4e38a55926c1ba089649706e8385512e4965128b9a5c364972e38b82513649343e9035923dbbe6dc8f4a09ea47d922c35207483a183ec33283e64870cc8389920c9962de57073fea26244696d75b583855b8e2620e354fb33a895d288d6e228894fa0b887e25c1647f37b896591ec97e29e64770cc837191cca06432646f2d38b760ca4963022896191ac08a919ccea25a64630eca45f07381d6011645b58b8c5d1cdc7363a15d4305e9d41915ccf23ef64432ab8c5d8bcd12245e5b536d48af98b6e39a6d4cd565b7d17231756d72cd8a515b1cd7627e89f22dba34e5be54472328342880538f2f68385288d6e2915a2f251194fa4e396e24e591724438fba28896de30f8c2e2e696d605e91ba0df8bda0cf886628e96c63718f223d556e705ea441288d6e253e83c26d48a228b696e5288d4fa51182660f08a2245d93966d4ca8e6d442230368221915d38e2ab96d526cc93e30c89b28e642ef0a882ed914c08a25964232b0a421111c4463b88d35913d1124014a235118b8e288644b00c827d416c26a416644706b8225910cc3a3ee910e0dba43f2f68a35147c51e216643b327a4372838e1a29e643345991a190bc3560ec642b00e827d909cf7e409642325f8a7d907e086906c43a3d442f30a882f10b5c07e25841a704f81a50b2c2d60b264170a683320e1641345ba2620e1640f24e8b15902c2c601163fb0e8835623f63e733a89658ece1ae1c886fd8e0c9768d7ca0629462f72f68a518bcd44609894f98b6d44653e826630994462e68c5e45c8d563a48af98aec2c609462a78a9a1ad8adcdc63d3624730e826689162873e491518a0ccd6259627b025a25733c84154e5cc2e87b4a2387a8a2251187da4e5624f0248965891c93e8e691463e9a3e988bc2a28fa622730da1ee45d99b787aa3e95abcd8227c563b335895d485c97e27a4a2328894f9483c07601f8b15481c0c22de520325f89ed0b2c2ca01151ff356a2b947dc9228a051f3367a24d477cc3666d51db31396ad475cc3658e51cb2b3a22d46ecc4288951b333ea2f50ffc5620ff5197310a2790fcccca0fc518b329a381173c3ca173518311da245439c47e895438f313838d10cc3ca10c442f0f2842d140c3ce14045070f38505251c922251494b2488949253c9222534a533118a512becace2be4aff2b38afd0e1cc4e0e14393)))) (q (q (q (ReplayFast.packedGroup 6 0x6d4cc266d44b732d28b713e6c53e9524ad70aba4a5282cc2e91d423b2b5823924ac92a28249272498f9925ec92625e608312aa4b9806c5fa9c95f83051a6690fcc07a98243c70f183f1212c6862124b132e08c268b64a872e98b11263ca862a0898e96e5f7b2b6a3616d3c3560e8528b6d3928a11f848a7e05bd3130840d6ddcc1a3d54bbf2ef8b796d3dbd2820846e80651836c69b764609f7a1209b4d6cfc7526cf652724b89322ed89f580ee6629975fbf0f5a642160a6594bed00e0de52ef2e191dd414cc3641452eb2a3a4e24ba8a922a992ed4bad2fa2a692e94cacc2a2a48a06949a4b14b8d2e23dd8f724ca52e34b88f6a4b95b776c69b767ef846e80e64e324b89329386633309a63292c67c30cf91d59efcbba2b789323b682c22de67bb21e833e0dc639f4e5a2228e767b709a826249464eb93a8389414c2720cc90519ebc8869eb67b324ba6799ebc27230d8f859eaddda1d89dc94bdd2d224f92d9485d3064bd893e4c748172b09215204c8162f78811475cb8e47566870538db69a167779eaa77668a85666766777150a7759eada4e678854e68767a725b86b19e8c01e00b819d9e7c08a9e6cce23ef67974f6981e2aa980969ed9f269e856669567933898e1e327678f4b992de3da92e19e2d84260e8f6a60f591f154991d9e1d7d25f28f6a5f367833478496336840e007845916ec14616e677f3708c9d439c3ca439673b02f811562fd8be9ce677b9688d459ddc53e67b530f3dc930d9dcce4e3d56653021a6519dbc14614954b752d8f7252b676b021840d66ad992672856e66a67671eca76334784559d7e75e644991e15998f99d7e75e678857267b675f15a857e693675b3dc95019d5cf725a767533348d859d3ccda134807a103672f12ea72d67ed15646758e303c8fae40c56ef28c96ed62fd8be638848267e58bf12198bd9d2cd2a1176747278811d9d0d54a5538f6a554673f0c383b59ced9e2633848a6996737347845d653c1ba6535a1368496019ccc8da5db43ff32e83fd9cbcd1e02f845d9cacd9214067273159a0e9c988ea23595d99c9cc5658088d25f466e75d0974a3da974562fc48e62f5a0f9b9a725674c8ea5f458c36309a0e633846e67858c3630846a11d98bd630d8c212099d15ced73a06e93a19c9cc569c9972e23195b19c9cc5622a88ae5706713347a7119c8c0be114671f3478459685e71e9c899d21219a159c8c47a11a99f99c7d9e26998472683657707f86fd03bc1fa02880ed657cbfe2f9a575656d95e1879959657d95e69567179c599bd9c6cb9260155c723188ba22b95c59c5cc560ee67131168036327670f53ca70b3dc94f59c1c8da59d670322b95a19bfc8e623395d99becc565c995b623697499bdd37e9bcd3863dc938907dc68207d66ef029a6cd684c8ca5f4595b17e864a190995a07d9a0d657c5fa188861665781f668466eb34a84599b9cc5623088be22995e59b8c0a610d66df26b8d499b0c6869b066db02d81e99b5ccfa35266d302b86469b3442f8c9842d9b3cd0a10c66cb04f81e59b1cc6e3e066c33148db634a8e2d9afcc5236d8d1238b66bb053a2059adc33230b836d9acd16e92ccb8292c66af3dc959d9aad66e5998a9259866a710ca6a3352a69f45790491e4cd2a36241f73148c5605380ca07d478f1e48b3a1e362c3053868214b418701889468b081859a6c05686b669703580ca29f412b36a85a204a669333e8cb2969a68f017a1ad9a2c9ce8ba632302ba3219a1c69214b632334186121bca32210c635b318a3599a0d0fa3ec667f01ca5ed99ecbaa30f8eae6dc649b2a5a4992c6cafa88a8b192dccb72270832999ddce27ec8586844667314a853605185f599bc07e33589d6259666b16aa4d57d9cc3e3ef5b3b3388cea3d35b1b6c6848611e848e6c45b1b6c6848a11c9b396c6df666c666677f1857e73f63af8eb819982ac026066604f813a0be7f9853e843604f81385421599f9d813dfbe153a09d7f2cdb69305f8f7e39fe6747856a8435f8f7e39cf21599c817e3c57e15c9fbd6e2cac639b5b3f6e2848a11c9b3d6e2e04e11b9b897c5de767a884727c55d037e39d0282a857e72e5d0315385527405f8f7e39fca1569c71998e6627f885527466663156854e71f665f82e9cca15f9f99990e65e9909cbe1559c75990c562990665f7489fea154a0c1996e65a156857e7e8665b734854e721665711c847a7ec6653339840d993cca63735b532e09b51992cfde46164eb2e0a4e9991c87a477423305e823198bce9298b66431619f9198fc08610164f793d901507ccc3e3ad81f26dc663b3faa6373ee836998ce2220dd56df3ee96dd98be05209c9146427878198ae2a236d88523075f6711f9f65982c4c2101655f0d0a55e232a609989e62698a85561549d0d98adfd21589c71989e0ae7e3858672e66230a8a3b72e6a3b5987c03a0a3661b870a5b6065637b2e2a379985ce9244e66133398409983c0820a3660b429a34a204437f30e81820de436b) (ReplayFast.packedGroup 6 0x1b386da5ac668332b89aa000a682251693b3468bae3ae45270538525a4dcae62b6828d9f8cbae09ea7e1a4cdbbea4bce7a1d1638730fa6028e18f499b7cca6341a6dda4accae439894643b903da49c4d60c68115a48c2126be691f8148272451900e0da667700881e976be67676b65eb14aa5ea14c4dbb36e8531194c41e194691b169882e8c6874e00ea7d1a45c07aa44ccda104690f02b861210c6677a43a676159856a7486677a439cf615fa675a43c582161856e7385dafa439dae71b858a99d5daf15d9dada43dfc272185727fa64832c3a481a42c8ee1fb69073b3879da40cdba14a68ff1c0a8fb9e48e5da3dc26247668f32818a9606f8a56a3bcc5a7f551f7090827d411c026007874a323845d203c0967bc89220219c3e01e9af20239dd6012801e0f4876608d87567c09eea33b90467b08132a3b840a14e85da7bf8d9247da2de3df850602880a62039d767a79eeea37c7b2a3768ef0219c3e0239dd61d59eea1d99f0233b90467b081320259ef201e9af20128466133849aa3b9efa7a78faa43a89aa32b80a645ac0f609a8949411c08e77582360f480967bc808670f807a6bc804a00885a61028466133849a7be9e9e26a8cae34180a605aa8f210c878a17e9eee209852505ac92240f904643b916a3eb894605a80f18c6c026008882e169a319a3cc466133a25e7be68ef0259ef2248807a6bc808e775804a0f482363df849a0299e9d47dccba28c91f5a3ac04e3298a32a39c9aa25168e316ba271a37c6961268451a36c2722239c11991c33e99165bb36f852d94cc26641c647709991d924ac92a418538f4e388da22a98354e3d7c223197e52f0d11a898938d296d01e2f091222c98a59571e47657147332e0a5310d6c35a1cc47373b78735929cb86929601b2eda5b9683da0e8065f7b36f9f79765e08676563cb92da3c92c6cc362c6661b2b6a619923cc3e92351f701891f55b1cbb25b162472e3a2459accaa20e4a6b1a35c8b623197a90e4caa20e468d309a9b5176bc57a71d5bf36fc821276b68bf2b98ae21d262f73c28d7a1f95a5b35d89f12cdda5a3074393446a26206e83920e38b368bd51e723ba8be47968cb35ba8c9a33cb521f468cb3578c9d92dcade92d58032a898019becae23ae47331cca6f9a31c7061fa68c31b886e642268bf11286b5928d0ee468538f06e938e2cd8a5981fc34281f644330aa4418b4cc9e88fa2d15b5ca0606e96d52f0d01e898912245b8bc181fc1b6928600b09aa3756f0dbc2802846e81f62c72d782be8b168bb2628b790dfc866225837e28868b72378332880451f8cc851e011487f21f8a21466c8ee46668b30998af9a2bc87e8b268ab6ef8b1e2e9a2e9a29d66e3da9675a28c93e4c0689f1619efd958e5625fd504b45890498f9cb168f99bbda26c08e10151cf45991cda25c2ae22d8391026cbb609e809991dc8c691d68930cc826241c688f3a987359bbc4769bb688b09a9585a21db3a3ef6883222a2c9a1fc0820a0574b636a3b9234c8d25d2687b23a9731a1dcdaa21468732a998055aad6aa207686f02d8045a1ac17a24f91c98b2cc3a0608375062c18a8b28dd5a19cbe242f41e303281e1255e5b6066409b255920e96da5de026686343b91cd5b8d6e2433477f425877d5c1c1ba28197060dd54df53786e64d150432e28e920cc827222190418d7ca928d76733239a731a17c8ee10f87061ad65f7044a5f5a16cee26376857338895da14ce2a2a0684f36f8a19886ca96886684b8588a32746490f24c890d319d0e60298c65a11cfae03c684358f86c6422683f23188be5d9683b3ad9bbda0dceb637b8f59a0ce8325f288c65fd683322a88da612682f021a7f93b9cc923268ee69f36457025a455a0adb3a25768270238411a08c08e89c681f04f81e1a06c45211580d22c36817273920e2595f7b0568535261c9867de656395897b18a0c9ca8a04107261810627d676b33b85c29da681333a808a3ef680f2d18c1d337ccde3388b1da02ce0606fa57da01cdaa14a680337f86b59ffc51621667fb33b84119fdcc5225f9f7997ac14e1ad497b25ea5e99fcc1ae890cac28906447036a445982cac298267ef1128d3594dcce294d67eb02f811d909cc7e90967e706d838d13bc4ee20767e3483832991dc8b622a9779571d5c691d95e59f7c01e00881e19f6c74e1f467d77f08f9a82867d314c8c7e10567cf24c8ade2de5a732eb827669c67cb2d08b5e0ca67c773f8aee70267279c9857a151a0d59c9e132158a0959bfcc7e3228d859bec2b6094666b984840a33b8f49998dc266ff856e702665f841a11a2bb9e3d569cb4a569647722aa475494c9fa27b8cd63ef510b02d807204740ff2b38c3244240fb4948045000c0fa00080fd982ce2a91e65bb0af81020ca655f23da59d952c8f6878624338aa241946c8ae228952592ec2d223e83ad929cc32946647722888ae575632311ea3218f1c716957630b30ea3098d8c2a28f149b32e189b18b6c8ba9bf601b806a6f9)) (q (ReplayFast.packedGroup 5 0x12487f206383663478dd63738cd2361904e9cda01a1fd504f3758d1e3348d86390863e8ef8e561ec875e75c9e7e7a49e863d88a4a1414ab72928ab5411cb521ef8d153edc5ca0684dd73bf8dcf1d787667a54a9f2f98bfe3d2480f66f99ba2de450762698363dd98950d9c7f2a658492063875e79a418f0d985067738756063450733685060639dda1e99046104450781083662039dd2202863e75a813a3939df23908e56364855e77d9dea141863a292a2764188c624588e0d203c7560d9ccda20183667a9480716f84090d9cd1e18fa04239083669e0845a17085be02f9c4675f9eca7ce9afa07ea7667c986323d893a90d9ccda1c08409063ccda0638efe10285be1718f4d063c7ea336880e7a887a27aa84123e5840a01280867ab853a16585be1719c367a69ea67ad836628c813236488060638fb6141480f3368d1e18f8e4e81087be1ec87a63619ec67c299b266b9d7a7c6899a3908e5618c8d921429f1e7c49f0e3d88a4a289806a32e8e12a1889451fce9967a787f22a787a62039ee52a7cd1e336845e0078411203ccda20384111fcddd679c87f23bf8a9d345c72611780d22de47f37759e727a7a9961fc87a61d79ee51fcddd6347845e1fca01a3618cd22a7c7767c04493a658b4e2dd8efa12487c2a5d832a1fc44933be8b762d3a996124832a1fe49d32698a26251899f8e891c23734493a659e9e7738dd6390a9963458efa7a78e4e7ad9eba363a9867aa85faa649eae01a8cba0368ebe34e8e561c09eb29d38a263d89e6a2748b0642291b646f8492455a2be4138e122518ff647e8a9e2678ef24e649d3161855670d89d27a64dd77738dd63909eb9375cefa345a9927ab8e4e7ad8cba01a870e3938e5614e9eb67ac8d8e2898dd646fa2be2518ff6266a7527af699713684b67a76993275a9698fee3fa242698f6028a9e60b698b00b802204769871ee8efa13887e9a60c5ae9d3697f7ba846a7a9697b0809c3d996c02e0088115990e642996858a1579c69a5dc7c29cb49d301c89d1a5cc32627981213f2c13a1ea81ca3f2905da5bc8c6476696b3358d85243cbb6243804604089eda59cc2a2aba1eda58c0b696b695f0d383a1a56c1de0f0a4b944dd13692956d7446a2620cc96d5944e5124f0695726089f5a54c03200e81e94bed2fa451424b1d09b4a0928329a53c75683f43630908361a52cc2630a8c2e55969472a49b51a50c2ae8d4693f05385355b7cb9630b96de282664b9928229a10e842) (ReplayFast.packedGroup 3 0x2c187fa1fa82c21dd9ebe3348e7aa4e8d852c1c7fa1fa82c22adcbb62dc8b79211cd161e99e75142d9ae1e9a8bd0d9c18e7729dda77387a63758509035e99612487f206383667729dce035850b3939df1035c63e75a996665b8d1e4118cbe211845a02f80d66b38b7a0158f06395850a77a9de6269820a28989468af912a2ad8e4277d484737587b27788cbe659996e347904617e865619b9dd277d855621190623e78b063bf876277e4b07659996e395850a77a9de62898b05375c63e75a8d1e9cb84569cd9ace17e865619b809e7749df6395855677a820a2928fc90d9e996))) (q (ReplayFast.packedGroup 2 0x2b88c06302a77d063ca262698945035e99612487f206380d60d98b061428ab63478efe3c188461dd9f226738b71211d9922114b731e98d152adcab679d87a61fa4ab71428d1e1dd87fa1fa82c21e999b27c88cd22ad8d852c1c3667a88b063bf9ebe063877679a4b070639e6a665999a) (ReplayFast.packedGroup 0 0x124c6823478d890d9cade))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,14317174956040),(2,219929),(3,44898948),(4,14315832778760),(5,14311925769224),(6,7316170302288301060),(38,15146926027397),(42,2703729353600061149700),(53,16033151737894),(59,4757210232670917124),(62,3824198903642761244),(63,7516303142908367898),(65,8177644760814215),(72,26887663753),(73,19662509981209),(74,31856088719),(89,242125811912511557938190854),(90,365434437400631317535345871876),(92,3390125655373129745),(97,923708835992394799626),(98,515717428185586969351172),(99,5840507096467247620),(104,88205),(105,23123008132),(106,15828877659785),(118,7296517979840132),(120,11979644804746),(123,27694546063),(124,33614573781),(125,29975465615),(136,9579570223389708),(140,4902736442195976712),(142,14534585141962771),(146,3897666902268392072),(148,12252775786643),(161,55652501),(164,19246962976785),(178,13356179985540),(181,28506688137),(184,23129511965),(187,9857678887364616),(188,19253279076872),(189,37587527688),(214,12875144177811),(216,12803069782666),(217,8390129283606186),(218,19524392069132),(223,2622848964562626294804),(225,19657937923086),(226,19662099985430),(227,19662099985422),(228,14537822081400337),(232,11016497343630),(233,13078217176214),(234,13078217176206),(235,13078217174158),(236,13078081645710),(241,20075359784997),(247,23124581002),(248,16172475043465),(252,23801711241),(255,7499696068109),(256,32928518309),(266,20149464254508),(267,941938772593326706727),(268,10351220965264902),(269,10351222039006726),(270,33749059778),(273,8389854532038313),(292,16034633436815),(315,2898338761752725707290),(318,10700385030789160),(319,2272956331814239162006),(320,10492233332577802),(321,33340062798),(327,1182384384255813952801924),(329,12805221734031),(366,31855302285),(371,10492233063878159),(399,31319215759),(403,14389124083849),(404,2787442124183280833038),(442,6556823552086183),(445,1007260601101019797520),(455,4006810747964313238),(456,156453),(457,26757124263),(459,24754742676520),(460,23380216818196),(461,17212682106551),(463,5840788570236004868),(479,28946484716564),(483,21311373730854),(484,16447352950415),(486,21318889915926),(490,20493313791503),(513,15693454332069),(515,4439155489703537726),(516,11052161512006698),(517,15971963998916),(518,577218187818277337052182),(530,16448427742887),(531,13081982624938),(532,16105769883291),(543,11828355954205),(548,20286903207980),(564,6130748004005407),(579,1922089187255280800900),(585,14327059314675206),(586,10527422008038922),(593,11406618723912196),(594,11406619797654020),(595,11406619798702596),(597,15147331820170),(599,30657319109),(600,28506688141),(601,30654171780),(602,15696547383940),(603,31858448013),(606,970295056324728999942),(609,8670639898832007),(611,4294759445659458692),(613,15833181032070),(615,22348487510092),(620,1876493624525727752),(621,4439755275991616150),(622,4439755275993715350),(628,1967305863812354564),(636,15970888681608),(639,13839371951271),(642,9999035523676692),(646,31461054090),(648,45121580),(660,11757088458443790),(661,11759150178276366),(662,10105486972067342),(663,11759150042745870),(669,32130567823),(670,16383207118022),(671,14321487285390),(672,16383207117966),(673,60140233),(674,16383071587470),(679,64084191),(693,19661164658193),(700,6128983214411520585),(701,850138489812765391385),(702,11970670340647444),(703,11970670339852308),(707,8142874722520726),(708,6677218756628),(709,15147331848340),(710,1071499419310914807825),(711,16797136160916),(717,1182643179598000991799344),(719,7642263195390348310),(751,1173419843942752261320854),(752,14538715573272081),(760,7732475925962986522),(790,171793),(791,24202299093072),(793,969752721797568008708),(794,16447085301389),(796,13078217174155),(797,7011619336587609122),(823,16317309627028),(837,2273100658525699920039),(838,8213862748890262),(852,24755145314344),(853,213845),(866,15828877659791),(872,8354875116201114),(873,38258616328),(875,8425243860378778),(878,17273598334602),(882,25411275405),(883,16789606000149),(886,13081841319577),(889,147229),(890,64317079),(894,19662508932637),(920,28493287044),(924,8707201487456450),(927,30657317523),(929,17212950832818),(934,8141291204973700),(945,10915478741216790),(953,8741009044106390),(979,64084156),(983,10104245042033684),(985,13449173917031486),(991,7009925527627107332),(992,1007260601101019797544),(993,1659615777616837140),(994,164639),(995,4439367835572841607),(996,7298155903778819076),(997,51728549),(998,8316454708729381),(999,208749),(1000,219983),(1001,221977),(1003,207625),(1005,49635981),(1006,213789),(1007,30657317508),(1009,199439),(1010,1025201040685168336390),(1014,217873),(1015,221969),(1016,7732335187937758230),(1019,9998211568384537),(1020,12426413599896596),(1021,22280833894933),(1023,33477192872),(1026,219933),(1027,221981),(1028,6330118320648),(1032,19731230259248),(1034,201509),(1035,219935),(1038,17144094510274),(1040,8326482247197),(1041,4439649722866683543),(1042,188199),(1044,2092772301328890390),(1045,174873),(1046,7983829627414),(1049,213805),(1050,217901),(1051,211759),(1052,3100489518952980),(1057,196411),(1058,23129511976),(1060,213813),(1061,215861),(1062,23448926577684),(1063,222005),(1064,32542936258),(1066,9998695289338394),(1068,211771),(1069,1659437721558722568),(1072,4439367835568381575),(1073,31854514341),(1074,7444245549811274778),(1080,222017),(1081,20217631100425),(1083,201541),(1084,11442425605167148),(1085,215893),(1086,208709),(1087,7588219999861902358),(1088,7786378383466204182),(1089,1478266332063900906001),(1090,13766481484425),(1091,213837),(1092,217933),(1093,219981),(1094,211791),(1096,217935),(1097,5957172802373644),(1099,207697),(1101,2995972831717384),(1102,2183901960995908116),(1104,4367592539003116203),(1106,7444104811786046486),(1107,215929),(1108,7281835314229838882),(1109,199535),(1110,204673),(1111,208745),(1112,208751),(1113,201581),(1114,784631559498428142980434948),(1119,164633),(1120,8174891275718697),(1122,25028816327212),(1123,12942929384612),(1124,8177645703238280),(1125,24202299085329),(1126,4439682498435833494),(1129,25146769567),(1132,12885122301066798),(1134,3525620247299856031271),(1137,31853726340),(1138,1588262417285523468),(1139,188269),(1141,4087236378506265),(1142,1659510221278818836),(1143,4087445900507674),(1144,11559787068968),(1145,576527182422131912791110798),(1148,8531073869913794),(1149,20843670148),(1151,8777708744325314),(1152,7614145858209928),(1153,4439367835568378503),(1154,211839),(1155,15147331818117),(1157,14595423796293),(1172,3898583485611839620),(1186,4295601049061874729),(1187,199463),(1188,10383794401464336),(1208,65111649),(1210,17138849727057),(1211,4087238131464730),(1213,14594720696896),(1214,6146150981033273356),(1219,14182410132545),(1226,3806589404092940),(1242,16309915047562),(1246,4493834345778360514),(1251,14181197184543),(1252,181057),(1253,24202295917081),(1297,38401764895),(1298,14591654408748),(1325,17062862815768),(1335,6133634352569372),(1342,32939020485),(1385,13696690890888),(1393,12806291751487),(1418,4494186326666613442),(1419,19735533101081),(1420,17144362944706),(1422,31328407749),(1450,5174429134292276250),(1451,8775229330510472),(1454,8670227180917398),(1457,17139119762056),(1460,27835850399),(1461,7442766773364734481),(1462,164637),(1463,2183160609359280660),(1464,22067281671182),(1465,7514824228755220497),(1466,11565310218886),(1467,3608938914000427021),(1470,33484826825),(1471,4475088971510292),(1473,222820870163334133048680972),(1474,4475182221109831816),(1486,7259946441260559),(1490,19596870169108),(1536,3718009644050841617),(1583,8178122433302569),(1584,7858231926919209),(1590,146201),(1591,4439684908055106198),(1592,5280754788997532676),(1607,4023835158358808101),(1619,7857129171729937),(1621,12599194104974),(1622,7859195343593007),(1623,58554541),(1642,8318859921670189),(1645,28942315827734),(1652,6548699725979167),(1662,188265),(1667,29979401279),(1668,6555167814090295),(1669,8178122433841193),(1686,17139119786120),(1692,14658763564680),(1694,4023908841238330413),(1707,7982882241049),(1710,11263473901919785),(1714,9998692604721684),(1734,6203878968185385),(1738,14311925762056),(1741,1533796807164049945),(1742,60132028),(1743,4185614698134393381),(1746,25012299413),(1747,12872058743950),(1748,7984500744212),(1752,220001),(1756,16797136956100),(1757,31733151899),(1761,17075369240229),(1762,16248989126832),(1775,16797136956052),(1776,2143575159334322085929),(1777,2198555448270330287631),(1778,23125371533),(1779,25543124622),(1780,8034223312409220),(1788,1921636923615767436297),(1835,2180108357854895044646),(1856,3392981442373903405),(1872,1921997137093655018001),(1893,603209014832459006557629574),(1899,8316454739974189),(1985,12943195455636),(1989,4185614701918446633),(2009,30659676804),(2014,27295046827),(2016,44911245),(2019,4185967232828887085),(2031,8316453928327717),(2034,16447354001037),(2037,4902701257823887886),(2050,7984500719129),(2059,33482721968),(2062,3753621256284446765),(2064,23801450149),(2065,16448428265639),(2067,4185967233640484909),(2068,45665790493),(2078,33331118636),(2079,19661701529105),(2080,12185801661065),(2081,33484295896),(2090,38607498),(2110,19670830431773),(2154,39131786),(2155,10280714513697284),(2156,32528492181),(2157,3416945931858452),(2158,30646815381),(2159,31586339477),(2160,8811378329066123),(2161,5984198490590290444),(2162,25146769038),(2163,19662508932634),(2164,10844766802308628),(2165,8706509853774489),(2166,10915272582786582),(2167,10915272985439766),(2168,13081841319574),(2169,13078217176217),(2170,215833),(2171,24202299088921),(2172,12885122159762475),(2173,25028545501227),(2174,4511883240118245018),(2175,11056284949046301),(2176,19662106279450),(2177,16448965138058),(2178,1755833597797380152840),(2179,8388202044153503),(2180,13081845258906),(2181,6907772013666340),(2182,5984022706571452940),(2183,21998972985373),(2184,181021),(2185,3418735993172502),(2186,174877),(2187,19252876425753),(2188,181077),(2189,181017),(2190,6838846402403460),(2191,17279518606523),(2192,27835850382),(2193,2995972832768534),(2194,49640493),(2195,30654171797),(2196,4511425704489727115),(2197,26486065796),(2198,215863),(2199,10351428197436934),(2200,211743),(2201,10351220562611727),(2202,12806297311397),(2203,30646815373),(2204,31854774916),(2206,51730597),(2207,32529540757),(2208,31327619716),(2209,276136600307031751799606276),(2210,4241209726855632538),(2211,23801711253),(2212,16861283309733),(2213,31317905573),(2214,64083676),(2215,16861685962389),(2216,27295045803),(2217,1006502200585045155844),(2218,187173),(2219,26486067365),(2220,32932193938),(2221,5173551107811849236),(2222,23932512403),(2224,16103487917711),(2225,1182643179313567720086148),(2226,9997661137811994),(2227,8177095005516424),(2228,1107159247668909791868570),(2229,30648126084),(2230,12803062398519),(2231,199467),(2232,16311525660298),(2233,28506688165),(2234,52529829),(2235,156459),(2236,181071),(2237,8777846447238296),(2238,5480287018699479080),(2239,12530075127439),(2240,11056284949048861),(2241,12944407090330),(2242,9997661133616145),(2243,10527142423055887),(2244,16860746438821),(2245,8706511868364936),(2246,13012050987653),(2247,16105367230099),(2248,3697732239499279),(2249,10383794401466408),(2250,32805040788),(2251,211767),(2252,13356717902980),(2253,203559),(2254,23130348164),(2255,203625),(2256,32931145365),(2257,23122482313),(2258,213819),(2259,64326293),(2260,8735306824214),(2261,577218187818277337054742),(2262,25028546304044),(2263,11758256690334734),(2264,19253279078937),(2265,16452052139151),(2266,20440229005),(2267,65383060),(2268,15212555105970),(2269,4088064368194068),(2270,8326480935450),(2271,33330119317),(2272,11757088459231758),(2273,8812342286068418),(2274,15829953760902),(2275,151333),(2276,1921456566119264700936),(2277,3843903184819522692),(2278,11969020535539732),(2279,3419217037376025),(2280,207685),(2281,4511425704489982596),(2282,32931145362),(2283,11978432912010),(2284,923491852253352173572),(2285,6673715704342),(2286,19253272785428),(2287,31998186126),(2288,65099820),(2289,4261440124638239),(2290,2310246348527135962250),(2291,12530342776463),(2292,1750181518664540686),(2293,65367713),(2294,33469329055),(2295,21314999447078),(2296,19532855917076),(2297,7755433907398788),(2298,19252869607958),(2299,3243017479404057),(2300,25146769048),(2301,13352959806596),(2302,6732745409637518),(2303,21594976841245),(2304,19593791305776),(2305,849723348855925258772),(2306,13352958760068),(2307,15147331823685),(2308,24262142864398),(2309,19657938711054),(2310,8600822928737468),(2311,4494185913276007612),(2312,27836125838),(2313,33350342356),(2314,20440225412),(2315,13081841052814),(2316,187241),(2317,31595798214),(2318,4367592540887420098),(2319,5984022775290934796),(2320,24202298038801),(2321,9579994502144524),(2322,20440223364),(2323,170781),(2324,30654171789),(2325,55675557),(2326,19735533105232),(2327,6837815472627332),(2328,1792763079078849356932),(2329,16864778488452),(2330,16864778488461),(2331,16995225774216),(2332,3811453721503374023194),(2333,1660319603168655897),(2334,16383207118025),(2335,31862131332),(2336,1163753641891093769170054),(2337,19662099986966),(2338,14246448278667),(2339,8812889621500057),(2340,166693),(2341,10068163423644689),(2342,4902701255539038216),(2343,8531073870448834),(2344,185157),(2345,23376050819604),(2346,1921998826287517700668),(2347,19735533097489),(2348,47270111824),(2349,17209723291290),(2350,12599194369678),(2351,159513),(2352,16103756617357),(2353,19253286941206),(2354,16245766578345),(2355,8388132652801695),(2356,61196988),(2357,23128775306),(2358,5857004023020260356),(2359,5138402540597580826),(2360,33474843331),(2361,1750498175462418449),(2362,1750392832935080982),(2363,11089407460520980),(2364,31736291439),(2365,10104245042033676),(2366,15971963998856),(2367,3176173414194881038),(2368,8735306824217),(2369,925084433365427602113440783),(2370,16792832002208),(2371,31846634628),(2372,12806275491344),(2373,16103756617349),(2374,12515685463580),(2375,19253279076884),(2376,62212749),(2377,15969947562632),(2378,17279921783996),(2379,17075377121445),(2380,1588262005237888025),(2381,31865277077),(2382,32928516740),(2383,32928516757),(2384,4401504215877573157),(2385,6626779440683053),(2386,12874072276630),(2387,8316453904472613),(2388,12942929381516),(2389,2253679302109797833253),(2390,2092913248070296596),(2391,12874072276622),(2392,6556817096491039),(2393,2310066204542041142410),(2394,64059565),(2395,3429008713853454868),(2396,2887520679655385105),(2397,5478632319866641933),(2398,1737169407007947760140),(2399,11759150178277902),(2400,37033097),(2401,496791068624948602080260),(2402,4257600674257446925),(2403,8326480686621),(2404,4258025584400882316),(2405,25543392915),(2406,15969947823752),(2407,13081841319566),(2408,185125),(2409,10316250283544616),(2410,30784711859),(2411,14179603651206),(2412,29046966420),(2413,15147331820165),(2414,13973452838538),(2415,2051487103508289498246),(2416,4439931887864602281),(2417,4258025584400882340),(2418,15212555105962),(2419,8600134121500818),(2420,8600134121514648),(2421,19257700396052),(2422,5983600494106393100),(2423,15147331832453),(2424,8600133714397829),(2425,16248989376655),(2426,2199384611858842474150),(2427,37558916),(2428,51715725),(2429,14871242822297),(2430,16317309628629),(2431,3970782160052364420),(2432,65653461),(2433,7614145052117161),(2434,27836125871),(2435,28493292685),(2436,31854776485),(2437,4265431903808020),(2438,4511425705306052749),(2439,28493289092),(2440,6673722522137),(2441,4257672570829038637),(2442,1182800013585707065497771),(2443,8326480939037),(2444,1750392832666121228),(2445,28664082475020),(2446,19318233638924),(2447,23129574029),(2448,4258024414549924388),(2449,7983292773917),(2450,12425587352411148),(2451,25028547105356),(2452,16309645560461),(2453,3392910653373043239),(2454,22588495497),(2455,2254040225876890908720),(2456,2179892115261703333900),(2457,2253679091003568709677),(2458,17209442259109),(2459,61180553),(2460,2180937797416389269156),(2461,14179603647621),(2462,65383108),(2463,37558921),(2464,969825588630150713860),(2465,32123213455),(2466,28103232137),(2467,10280714513697293),(2468,2003297547340237325),(2469,14321487269511),(2470,10280714513697289),(2471,185127),(2472,10386619027722280),(2473,970295055908914351622),(2474,14178782052392),(2475,5921849250959390),(2476,3418735867608593),(2477,9999031630833676),(2478,16448965138063),(2479,16455286217899),(2480,32136582823),(2481,1007206557905491351592),(2482,14177456167558),(2483,10351839440555526),(2484,20218434833935),(2485,12674015933009960),(2486,14179603649673),(2487,6489025786398395913),(2488,10351222039006729),(2489,33331642414),(2490,16447352950406),(2491,10351839844781577),(2492,22565638160),(2493,44060688),(2494,17075373451475),(2495,17074032578728),(2496,3031982555620200478),(2497,5915381028638751),(2498,11557908271132),(2499,22565638172),(2500,4367733624648847527),(2501,58555454),(2502,7472843820673088),(2503,16035036089990),(2504,12530342776457),(2505,4258306302629927437),(2506,10492439491008010),(2507,31320526473),(2508,6556817215749663),(2509,16036109831814),(2510,11567326368388),(2511,42286229),(2512,65044508),(2513,8212343651896452),(2514,16448426692230),(2515,31317904009),(2517,8737286227264040),(2518,11832786180124),(2519,7859057902819373),(2520,16036111405223),(2521,16037319364775),(2522,16860072462989),(2523,12805221734029),(2524,17211199682737),(2525,7859057904404525),(2526,10317281478887464),(2529,33334788154),(2530,33341614144),(2531,65111616),(2532,16662251275439),(2533,26868752960),(2534,31865277060),(2535,31865277069),(2536,45161095),(2537,2199438655054371691661),(2538,6274109739690516),(2539,5849894108701),(2540,65383107),(2541,28505289237),(2542,19528694905364),(2543,17140997254809),(2544,4087236386372121),(2545,2253678528049456635916),(2546,14521324611720),(2547,16934844335766),(2548,6556135953077380),(2549,2180108711771348426797),(2550,2273315703342694476946),(2551,23395376773),(2552,7755220623109253),(2553,10066997341336593),(2554,13766487773828),(2555,4439931887864606383),(2556,27835850255),(2557,16933634019990),(2558,32927468164),(2559,4510297602473145483),(2560,6697148856474735),(2561,16311526185131),(2562,6021283025603812881),(2563,8811240487490714),(2564,32939018893),(2565,4115038294071675529),(2566,4006810749039628455),(2567,11978432912006),(2568,31854774933),(2569,30645766805),(2570,28506688188),(2571,32927468173),(2572,24989695519),(2573,17210662824636),(2574,15766344805012),(2575,11970090925599),(2576,6133923067232817),(2577,7298367422059514884),(2578,1921998830070982023740),(2579,27702154890),(2580,14321487273614),(2581,31865278661),(2582,4169151857939541654),(2583,8386755707097742),(2585,5678834495882040346),(2586,813190677333598021649),(2587,6835820458218116),(2588,3826096035512752704),(2589,16311928313499),(2590,3609010519693884959),(2591,14588969297037),(2592,9997661808900634),(2593,28505897092),(2594,14585447854613),(2595,8813030684325559),(2596,6055643593241),(2597,19662508932622),(2598,23129574037),(2599,4257601499295926797),(2600,13413205185093),(2601,22580330536),(2602,16797136145044),(2603,9997661003594266),(2604,6128983214411495961),(2605,19661164658205),(2606,4439684908055109270),(2607,55405747),(2608,11842315641361),(2609,33333797551),(2610,16661581501122),(2611,8670293209736358),(2612,7984500744217),(2613,7471605118959135),(2614,3391923838998821388),(2615,13147877744262),(2616,31854512772),(2617,5840366358307803652),(2618,11407241090701833),(2619,6037608363921252878),(2620,1984368699292531217),(2621,3241230900935193),(2622,4367803924678795439),(2623,4367803924678794925),(2624,17273598859435),(2625,10915891057019926),(2626,17068114927256),(2627,10351221367918095),(2628,31316855428),(2629,31316855433),(2630,16655527532197),(2631,8326480935436),(2632,3392345773231579661),(2633,12184992418948),(2634,969825696179090625028),(2635,32932195507),(2636,3970782158718068372),(2637,55388804),(2639,16105367754383),(2640,8735306825245),(2641,4088064380803604),(2642,55624285),(2643,4401788164758593557),(2644,27694540431),(2645,8178677567555720),(2646,14249539485336),(2647,11016496293518),(2648,14179603651209),(2649,24202295128593),(2650,8741766838717096),(2651,1173027864454951612948),(2652,31329702025),(2654,3176173268814012943),(2655,3392910798193971749),(2656,16317833628297),(2657,33212956297),(2658,26887657097),(2659,7261737451814929)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34813,get4 s34813 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34813 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c53a7a09e6e371a9c2a6f808694e9ee232d8052a78e3a246ba9d5a77ccda89b69d7119849a1339e9a7b68d0626a8d49014c05214e9e8279b8dc6a70a9be021a53a7b88cb61cf89aa1339ed9a71de8279ba987132a6a714e807a10165e3390a5e199ac0ba0c18115035ce4227080d62de841a978e9861ae653711c8d0602ba6a58a3c072a62819587cc4da3bf87f97a0c556161a9ca70e5bd314e840233ba26e6f484bea704fb343e8fb203d5bd312fa9bd6c2e5e27119c3a1579c595b1de6e7a3855e79e4d43341a69d2c0c4d60c487f9201cd4e2c088067d58d4215485866bb9ede3cf9ee213596c61fe87760c49dd15b1cd4e2019f5635085521619ede3938b026bb84d63cf9ee21dd87627749ec60c482460488bb28e248072c08d4e14e88060fc9b0a1589aed201cb02353853a33995666bb855a2019af9559c07a6f44d432c08d4e7d59aea79b85627a38d423939e89350c5627a38d423949e85350c5627a38d4226689a27a0807e91f4d431589e8e3cf9e961589e8e14e8e3a7a48d9a33e8d424679156135870e17ea1f246c8a4a79f867275c4b0335395667d58b0215885525b19e8d350ccaa3bb8d415b1ce4e7a280da3cf9e963bb8e527a1821626ba536394a28e5b193eb4fa93ca3dc93ed94dce4e7a28f3e7a58eee38e9e9233e8caa3949e8626b8d4246890ee085804e0369dca1cf9e828a3a36ea15a8e62db96f98a3d40e4f79ed73dc94152c0d5667d59e6e1619ede2c09dd23cf87767b84b035599e6e1619ede7d58f3e2c053f728a82164f94b03353956679b85867b78e4e5599e6e7b89eda3bb9ed68a39ed22c087627b182464fda38b3c28eda3b487498a3ded67b8893a99ea28d7b5d56679b9ee235385867b7804e94d9ed28a38eea3939eda12289aa35491a243ba7fe28a8e527b5628f5599e6e1619ede353a28e3939ed98a3ceee4fd5f577d59e6e15f9ec97d5c55a1549e79559e9d68e2a66a353a28ea77a9c61589df29159f565599f5d8e2e9d699aa4567b4804e353853a12f88061018c7a3368ce633ba28e1c3801e7b69ede7b89dd217e89aa28ca92a1d99e9a7b187a68e269d7a75a5e1a77cce620169d714e8d4e12fa611525ca322bb9495a71ccee201666b353a9c633ba66a201a5e199ac53a3ce8f2e12fa6694fdd3f605d817e55b69d312fa2ada71cd4ea71a28f14ea28da71cc3ea2a65e39789ede1569f35978c58a1589ec9353c53aa71a9ca7bca9d6a768ce6a74a1ba025807a35385467749ed26bb82123cf9ee22bba5e246d53f74fd81824d84d4fa729ef2a75a9c63538f3e7184d4fa729ef2a76a9d6a74807a6a58096713853aa718ce686e9bfa2bba612119a9de46d821e7148e363929c5e7158cfa3bb8d4da77ce8a978cf4697869dba769c3a14f9c31a76c56a1519e6da75e9d615c85467b269d7711854270e69d314ea272a715ef3a72a9c67b09c3e7bc855a3d19ee9a73e4a23545ef370f855279c855a7ba8f3e14e8ce686e9dd689c9f0297880967bc95672bb91b605d817e55969cb14e81a1a71c53aa7081a2a6f69c3a70857a1589ec1a70dede1519efda6fdc3e716854a70e69bb3dd988145fc2f621bd17e24744ef21b84ed9d5e7565a96493332894a92483c5978c096978642f0f083ba0aea42d476cc3609988aa21c91d98f7e3de2be69b722286c624769b3099a399a6bcc3e8db8eae99e8f4a024a47da2ccc36a2c4da70988da60da56d705e96d63f4a499a6ac8f690b69a700b81990dbcc36099836d05cc17a0da886605c69a33818f65886cc3a05ea219937cc4a30d8ace0cf8fee3c4a4dda67cc3e307699b898a48523ac1b623a838da65e4020dd57070cc817a2a59705a64c57a6e767e722fa7e536cc91e3e28125286cdb228669773358f09a4ecbb25ae59b766d9001a3bc8d63818f123d968e72ec89f9a18cceea0967ff32ba8e5173d28e8b7a26631b85cd9e0e0be819862a76f5f779e09f7611f9bc19e0c3d61229bc19a7c4329a78d459dfca06a3b8a519d4cdf641365332a9a4b13a0e8be86c8e8230746531b4865144dc26603a91350b9c1fa0b9414305081995ddc8b622a977592fc4d60ca630f2b8874d8bcc2ba0e862c705481e98afdc3e07e9af1061c9aa06162770af9205884c45e0c18b0d806e01a79c62031589f89806dec21549c3d7c7c9be03089957c6c2b68b14daf36b8a622864f9b7c6a54e3e6a08d7c6dfb27fa854a7e45f0f2e3833294c5ebb83e8de642a44c7131a2957acc0468cca7fd7abce1a91e50ab30d90a9776c88630b8f8566ec4b69cd4d4f0148caa26a8aee252a4a2353599b0c883022de540b015a6e28e3a1ad201c4be201540716f83f11c7e81a1ef871d4f5ccbe161a68d4e6c0760a351b746d93d5417c35641751b75018f72502512b8bc8c5d3b1cec692fa361417c8f6884504f3c888963d54dd73e4905d337d0228804b73483a3e52c1c2d22adc3c20e9487f1bb90828cda6d1211c87221f47f38c385cd142ccde2c79bbe2e9a451) (ReplayFast.packedGroup 6 0x169882e9f461fb08686fd876c4ca9fe607b2fb8a897bcc87a8c082728f85a9707f9a957b6c28e007a6757b4c18205f93457b1d11228d50af9ec90ad7a0cd7a3975c3737d800942bcbaa42b5bd396a84116cedb2211d9f6d6c2c2a287656d72a596d55c6c2ba952570709aa3b95bdc8c67c356e3977a5395b3cc3a05e833293da1cd5b2c39a07b4f8f3e3a481379c87a0cfa4ee8ff438b0cc8a0a37983895b1cb82991509b3a490995adcc5e888a309421cece3c4a3fe4218f655ace1fa218562b8cba1dd56bc13e86a509b814887a09c909956ad9b63fb5503016a7fd53fc38645b94072cb8c5d4a7e032769862a823529b0c4a34e27d400b00282e253f800a28882e29d6519f2ec8d7693e51632e6a36142be67a3ab8c3e6cea41d429c3160be8b7940bd02e51150132b0a4793f8e3fe0cf887a42f900a42a4fcf3238d8531dc27231d4ecb98484023d34e0f03790b531dcc369854c5b5b8891d2f4cc2e4044b9f30da475206cc3a5c1434b05e9d110d1cece0ab88b621a8f120bbc7168d540ab88b98da3fb400b2888e0e81e87da1f8919e0028f722e696c23b29161002ca2281e919e119929e4a6971a5af8fce3128ece22e82a22e78c5a5b2886a87787163c490a642b881a424800a2f483460d2a1d21de82ee3f88cc601580aa9a64c5b2888b9e35e919e5af82a222e8ece3f38f2231695aa0d594fe221a3625018fe63fa8c768cb920a3ee87062ad87968f88b522dd87123d98f0a2158dfe514cf3e3974c5b41c833253f4a533168a51383ca22383a0794e4c91e4e4a4b1512d0aa3fe8fba8cb90b2434878e20485fe2474e0f1f88e0e467ca225138f725144e0f28887e21f68e0e227919e3dc96be3f38b9e53f94073b382a2221a36246ecfe63faa1ea8cb920a3ee90d6a41a3e246e891d467c7da5b0971a3b28b9a458e51e87a91765c0a9664e751572a49395449cc2a3174f7f1b58e06a3c4b338d4a3fe30e8b32a194e0f8f08a221f887da31d8e0e5c6a3c21f687e22888c7638396be5138b9e3f391252e7d44e2e7944a5bda67a30f8eae254a29a3df51273b382a20ba8fe6898a32e87796ca23d95aa83e94fd3f3c25609aa36e5c34f7f51392a22df8b9e51296f63ab9629383ca223dc96c251482a238395ae23d96ce8ed95013b2c25609aa36e5c44e0f5b08a2254082627764c775ac8f725ad4bcf2a38e65274c8221d1497b022a3a5096ccd691440d719ba6e9014c0d60148562152855e7a08dc614e825a5b19f2aa749ee9096c97a0969c4e449a2ad096e26e3728cf288541cb33e8d4a467928e18b90e503dcd0a29281ca38391623f340d701485621529e8214e9b0a03d80d609689d270fa9de7be49d312f84c63729c55096c05a32e8d9279c9e8a39589d27a140d703d9b0a01485621529e8214e825a663999279c9c326ba9e8a135807299aa9721c3872a035812204780be978a275035cd762c080d503ddb0a01485621529e8214e80f626689aa2f3825b0968dca101807a6a5425b12f82592f3de7270c9aea135a28d0f3cbae6dc40f76c28052158854a7a080f60f39e723729c3d0f3c0f66c283ce37280526c280f60f38ad217e8cba1588d92371853a6f484065019c620239a966fe873e43a928e45590e670d866619b9c4a46c9c5d2cfc47e7b14ad314e870d13cc7b281143cf7a08052158a9ca70c40f70149e8203d805a0f384f21359ae913cc4be0f3c54a79c825b1329af103dc0521529e8203d8d062b484be7a080f634183cd03dc0521529e8209680f613c8ad379c849a7a744f312f9e8209680f60f3c4a679a425b119825a01485627a0853a89983ce13c849625ec1a270c44f30689c350f3c0521529ef1096ccba9a840f711980f67b18052158854a7a0853a096897a14e9e7270f9d7601e81a503dc4660148562364854a0f39e8214e84f218a862e03d825a7bc897b1309c3275c872b01c81a5096c53a6ba9a966af823b02181a503dccba24880a67b4919e46891ae4a38c763df90ee3eba6e22b4818e9ff894a03d80f20a8872a3b28a1e2e3825a08a8fd23f6911a08e8a562f3897a2cf5ed332e8d496c2c052152855e7a08dc65b19eea12f9b097b1cd0626a8cba7a6e6a24395b0b3719e825b19b0a0219aef14e8405014e2567b48cba7b19e8279b8dc614e9bd27a684ca12f84ce6bba9c27b68052a6fa9c6a755e9b7b88cba26684061028026023807a3208cda7749aee7b6873e43a928e7a669c74689dd2021a9c51cfc06a1cf62577a09e6e86ec09614ea2557b1de8279ba1ba12f9ec5a71d0eea7a5ec786e9e8279b853a7b184c67b65ec77a09e6e14ea89aa719aee7a09e6e14ea2ae7b49dd298f9c3aa3a90ea4a3840600984021029ee23209e9b1d99ec61d287861e99e9a10dc0a6341847e10d61bb7a09e6e371853aa70a9be021840614e9e8279b8dc6a70a9be021a53a7b88cb6a719aeea79a1ba3368cf27b69ed2a78a9eb01689aa2528aea0a3803a0f769e77a09e6ea719aee77480528ba9ed1)) (q (ReplayFast.packedGroup 6 0x876c542748609b826a1da72d855e73861db1628562823609b73da0a2156a111806e01a15a857a1519fa1806e01a721853e734601b152856e71a59ff15a857a67f5eaf7ab98252bccb862bc5fbf0e683b94fdc9a64fd4a733148b5629c8c1d7abe9ba621540b342940949fc3c649fa16903dc0ae03d40d712a80d503dc64604b80f5765dd267fb85868614e733b78e71750e7c673a54fba76a019257c95e53ea9750bac13e29b80ca0ba56d73298cfa462a43235250472dd90453f2c63a3f255ab016a9294cac05a9a040ef01380ed421c8ce421406f01ba4914c7cb8ea6c418f32e818d49cc54a49c53078c6a21513cc69a13c49d31e889d14c0cb8ea2c52ff2839ead4aec4b69d94f273c992b94bdc07a87645b716da875177c5de994415b056a84d4b5c15a96e46cb1b586ca28852cf1a08d8a322a2c14b1c0fa765416724881654b0cbae92352bf2e6a3b94aecedea23519b3b891994accc3ea0d52af231a7314aac31a1394fef30b8fed4a9c2ae0e247373c987354a5ddae4a552a378a8552702529717d80094a1c0728ce4793245a2f9035c0be035469f1a7879149fccbe86b5273181813a9ca526f20c824e8ac526715b857a70c526315b8009497c02200f814e88e524f102840631f802214c52472b18e65267ccbe9a6494f32e899e25352432ed810a0ca523b1a4a6b948dcf725ea522b96587427c251077049c0a1599bfd2f0c02a00d811a00f819a48c92d2492921a44192cd03ecbc203e92be4b7522730fa4b5485e42e9674bc303e8eea4b84b33219a379044d04e00240ff0cc838d03ec0fa4c980fa4b780fa03f927e48d92562cc81124ae4b3303e80fe49f92361f7a5e248e41139eba5a903fc0fa48d80fe4b5802a00f8c863158b324b192262f0923a9ef93264ae88ba49593020668a9605e8f7e4ab88f64179d324a88ac6044928610383da71e4bc303e92360b783c249582de489802a010803e96a8aea09982824c0819a95c4b334b780fb48d921600d803e079922a03f92d624b893249b8ac62ec8d7627d80da03e81ba49892662cc92722a8802a00f819a490817a92c932a4618dc63f782321af822649786e249a4227225a59103ecaa203e92722cc8c2a2e09242317817a4618fde08940fb24ba67a2a880fa92c924645b91864938bc23f78dfe089822e05d86be56a929503ec0fa5b592fd491d6d62a8a4b245b91862f08fde37fa49a08b817e1af95aa491526f2a8a4e249b81ba0ee9d8549bc92e00a803e49c8b3249b893e0669d42490521748d92c24b5922a2a8892e24c92164b48c2a99e92da4928b8205e8c5e45c91864438fde88692f64b38bb235d89f6036822606b81be4aa88f690ba55d485d2364b0892e99e922a4b58aa224c8f724c79306496a4b245c91864438fde88692162ec8d7627d80da08c86d61b892b241792a54b2c8660da52c303f92ca3dc92c1653cbb227d522b48a8f72486526306e926153fc41e7734a5b30b83322a881ba2968bc253f55ab37d8e5d4c4e0ba82685667e6526306f92614bcc92e00a804230fa5fd4bac0e242d4ff32eba5b103fc0fe48d8ff23dd92bf3db932548dd2e24c84ff303fa78d360c1be29542eb1a781e903fc0fe4b792d64af8aa2360892e99e82ea48d8c2648b833e09c887a3fc42eb4b592be2a880fe0baa39e49252bf03f92193fccff292c5283002923f7efa641360c0fe36092e6492892e99e8fe24b64d832ee80fe4b5803e00d921a4ada7be93b926a07983ba65341130448d829494fef916a4852ccc92e3fb42eb0ba925630da5a90bacc2e30980f9049cc1a3d240ff2cc923e0ba81264b5923a4a0932696a8f12281834231180fe405a1ce1f792b94a0c2ea4c04b330ba81264b5923a4c98f12315a7be4ae8c46495833e4c08a062cc52774019112886523f0ba927d3fbe67a49d42eb0ba8fee3dc92813fbcfee22a83423dc92ea4c7a4ea0ab87de4af4fef0498f7248f42eb31581263dc931e496923e4baa7be92c92be45b917222890b23ee9ef1049c12631582ea0a58b2e0a891563fb92ba93b930e2ec93124bc8c36a288af53fbd1563dc931e3fb8fba45c92ea92c42eb0ba80fa0baa3b696a51574958f7249642eb2e38aea56a92564baa4b245da1ea9ed82e9049d156049a5aa4769255049c126898916e99280fa4ba9395992c34222a829a4baa4e9449ca9244951574b5892e99e92764908fee3ee927e49c917245565e33dc92565bda5a94c7c92e99e931d96ac92e99e931103ec92e00a804200f803699e80f992dcf2292d530f2ea8eda9f3530b1b5891d4b5d30a4c392d594acbae2c564b7315835692d64f7134a9158adc3328ada0f993bceda31582d29f364833028bfe2de647b3638cbe374a2aa9a6647736aa2c1907e64a3175b772fd9b75385d76622997f5384ce1231b8e158f0cc2e8e763a794a8f555d2d74a0da635716f84018a3cc3e8a69b7224b8c9d89dcc3e6dc626706081764fe625719a8d8903dcd8e03d473f32a89aa1cf6217) (ReplayFast.packedGroup 6 0x68f8a322bb968611d87666829a221e999b9064c002675818e63180666868ada1418cda8e784ce0a29a46372a2963e5a826012990614e85da68c99760849a3e28c94963fd90fa0988fc2064450700099d606398c60199a1a68e848e1059906130853a1769a3e329828268c89aaa3a8a328e891c246ba35a35244c368e841600099d606398c62d58b4289e9a3227d89aa1418f3ea089a461309975141da3264180666869a3e15e96ed130d8c600099d689e9a3226a8066686848e2b68aee1cf967a5bc90ea126928e6019a0a1b190e5105c06668698c61238002675818e02185d62588dca886841694ea27a12699763289a4668c9a0a1cf8d060fce4a2352418f2b98ae23028c0e06383f2217428b133a911063da262b88ae61d39a2200099d62b687561d6818e65d9a46023828a1f8a52d0a0c0026758ada915406700099d612f8002675806616f8c0e3028ae22b982821d383f31d287a2216428300099d601985be6899a22063c00267587561d69976a189a45019c0026758066100800212f99d5019c0026759a4601984be000a89a675406700099d601984c668e406765d800267584be8ab9a322bb80666318b562d08d3a26a89f6063a63e641418f2b696f26148182555406700099d60fc8002675807a130a7fa3028bea16f85c63d64003000818e65d40036678696019828268e8cb2000831a17a84d6048899a1419a0a11c8d069699399141c0020c684d61418c0e2d787029c883be1ec83b117ac0020c68696654877669180660a09a3a14183d668685ea12180724e690264a3896a68284b29ce496b341a90d1a5c776691800214183d61a5999e25a830a17a496b000831a14180b60a09a3a14e8b42135a65a04896ea266990625a867a19a9a4268284729a4496b20581e91a5c0021dd9a4602d80662b6807e919899a2d6828268e8cb20009a1a121939a40d86964579a0a9b584b22ae45eb1788f3e17a472f01fa7991a5c28268e8d0611c800201f903645790264a385060f58ada686a90e654869625a899a0ba4697338830a17a42eb32c8472340428306399768e78776691418f00080760a040032d58b4263182ea1a59a36063995208280023338cd668f9a3227b8a2626993e5000c2ea631872e11b9a0a34780026868e4e39083651cbc69668d98c6063995208280a22d58c0629f800268682ea13680564e693824e190322a6a845063d8c60ba8002686863e682846e015939a40ca3a21a59a363028c062b88ade2b68e4e3909a3e370818ea32963a68c46970009a1a39582eb0009a1a631805668e8cb2122939a40c90363eb915e1a582ea25880e264180ee654872e33d8d062af9a090bada3a6318056122939a40d915e32c82ea68d8a5e33f42eb1a598c6015848a4e690364578cb20009a1a1418216082990665485d268fa6de0ba4abf129a255297c0023919a191a5d8c6015848a4e6903645790323eb8cb20009a1a1a59a362978e466904a5f631805632c848a4e690364578cfa1cb469726b80f202880a665482eb68284a68958cf635240036318056141853a120939a409903640a928e457907e0ba9a360878002690829e1bc9a0a17e861e68b92ba68e8cb226ba6d5000d8c60ba9a360878056120939a40a907e40d915e40c912e3eb850614e98ae2b2869668e89ae0008d523dd86fd1a5cd128c698c60ba9a3601584824e690328e886be14183d62b68b562d09a3e17a818e68c8cd6022925225a42eb63186be0ba8abe68e8e3e63186be0ba8abe68e9a4229782061a599510bad8c601584824e690323eb86be14183d68be99520ba85ea33a8e361a542eb6318482015939a40c8fae8be99520ba9a3a38f869768e98c61a59a410bac482015939a40c8fae8be995240d915e32c82e9340cd063524cff9b59a4133ac50614e83d664185ea38da6926904abf14183d62588cea17a42eb3528d0633e9a0a0ba9a412aec69e690469701584824e6902a41f90264a3850614e829e1e49a0a68b86964ae4a5f01584824e6902a41f90264a3850614e829e68284b634786f217e862236299510a7c6169bb400308784820158cb226ba2fa3528d522ae80f20008abe33e8d0233f8ba2281829e43f911e2974ceb2b6899a26aa4591cbcae22b68d4a351872e26a8eea6919a3233a8eb94e6c50614ea1ae3318cb2691a39e68e49632b68961498cada2b993992d6e92666745078ed9a268ee8e8a4988c0a3018ae22d58b5a2fa8b423d28e3a3948e4e6909a3629e9a3a3c28eee1418f6268b89d21d89a21916e85668c450714198862a498a956ac9aa56a63bb691a3ba3cf9a268edc00a15fa3b58eec00a68f85868edc1a2641639f2b88ada3348efe3ae5263686a39e8ed9a463cf926268f63b7686800a15a99061dda21a65d639f6898566002631b2b88ade333a49d258c99a26a896268c62fb028820603c62c317a8009886c082a4d42830a0999d0c2c0722b78ae604fa86d0a0cada2b9830a0a062172d0a80d5b2c68a5b240f708080f5))) (q (q (ReplayFast.packedGroup 6 0x992c1ae48566430aea9a998fc33e21c83755b6d6da0da661f222800948dd2365e965ff2838dc1398c076398811d97ec98238b65e3007a9a5971c59e06865bb3048c1621565b32fb8c123d449ef0cfa8ad13bc9ee13b65a7965a45e0eb659342ca30148dd2365e164af3dc958523ae4ae23a561b3dc9619961ca8a03e587b9618f7261e658760f8f6a61057135d7905e5c4655f45da1ea458654f6368a0961ed8423dd98a561dc1760da581b606987661e652705d9bf961dcf7261d64ef93ba5267f9858a7206527160858674764ef756a01615fa17d8b1c83e20e815a3074a730338b563078a728b145e395185e242264eb021a91140bc2662c44f5b40b8f5a507523f0028eca48f64e340e8f4d92de1ca1f9643f90fa755928e4a23dd8f725da64a35d98f6e5d85673a29967190fcf763db96a183fc1969834cab90f846a11b8ca9217cbf62175c8f723a0fe159856a74a60ff999a119723dff27f1857272353137b89e9614f9f013e6cbae0c48b71150d312150854e3e645431509fe1463d18e0025fd31dda0fd68edbfe68e9e0571cdc727eb857a7f44fcf3208fcd927cdee99e963202496fa91f649b759876674364930219fc389ca53a3d352934a490e57eec0a6341a58532adb6a1539b552d6ccaa3bb8b597e8e0c61889d9d7e2e42a1aa45434c485427ee4f9b82e853e8424a7b24c893629e80f915dc00a3e6a4927e2854215d9fa17e2dfc21579f89924cf9a95385829f5609b826800936ec14625b8dba3d561b786d9535923e68638a92d629f64671cb89e930ce44a3274af330c8af1918cba2a24645b3998d1239b644b30f8f1a3a98f5190fe43e809853e80c643f159854e808642b38a80fa9e4641337da5c58eec3320a699b60db4fef2a98fed876cd6210e609b826a3ba904854687664138eea0c215c9cd18eec57615e854a72f60db8369e058edc61280963a38bb82858e7cadaa67473b3b780461ce8e858c7cc8e3b8a7d98becf3e3cda2f98c6cf3e654630f06097dd8bece8642862ef10ea3858b2c032007828d4bec27230d92fa8146257917a239806cbae8865edf0149ede8069efd7b7c0527b7601b14f9e8d499e01a4999e8e15a9c59806de72a279c3d654e01a654622305583a1886cc3e6dce27a6dc620330f8b1d829c27209894a9736e0a6736857a83a61af86b85461589e4d86bdc0a1529c256dcd6e26dc4b9f2368b9d654d95286b858688061af71b855672d5fab72385467ea60db688854a78460d33cfa01982acaae5a3607f3468d85065c03a00981957b6e2ca76be2224495a0b6829ce56afc0229875a4705183dd690c6de71b5a3f356903968ec54678056ab0d096aa5115a373a78eaa35ea8f968cccee89b4b1324f8aa62c45a2f1d18742325a31d689c5567935a2378c9e2a15b9e015d2c2622e89749686c6be08782066fc5a0b74e856e71e59d73fd91f695959bb1438009667cb0e06a59773c885d21678f4e6dd885e8ea940700ea0a945ee9527b641732aba4b209c91723ee81713f4e9660a6a4110e1cfd23f6a26245e94060e159538069fc2828855273d511705e900a445a43e8c2590705e8c3aa6558c732e90f2251486b221886a54c57775dd95d222895e114ac52e4b5852a0d78c1d62be9c2a6f585361498ae7e5856271e58af1618556730585374ea002154a0d15d3cc3ea0e56f30b488fa91856ef221827242a968788aa4a559ec69202d8a6e58e494732e8062251563b05381e956ed5ba083821e6af55bb6bc820a75d55573908e4627e549752588c223195b9525d74e22f96094f9c552002539b32c848a86b5383154855a67a532b5ff98563dc9859498ce9e3a14c670138c65494d74256f975a5c8a7ae54451c70149c5a7b785527a351c32ea8b7944be0da7538552803511f152820618192728bb86f143fe5ce0a150fb3fe8b2ea665033007a449383c2623834f5f0cf8f5e81f46971a59b4140bc272098947d3fdc02290a4f8f0b08f8e1f44fc32ea8cd23ac8f093d6c26a5514cd797e8e5e334ccd63349b71340c6be1ac496b232896a8c04cff7bb847a7d14ceb009811d328cc2e4654c5b06d8c592d6c0ae34186129a746971a5a0652d0c08ea444adf18a863a81b4acb178a5460024abf1798f9a0024abb76b80092a6e3622ca9b09297c91e20489ef42c90cd25ad02e42f49636da847e84346971229f6d17acae68c345db23da461149c68a14945a70c681210b5c9ce0b5450718886f113ecd8e10a44c31a181a9105c60e13e42831698009064c1fe8c8418f058a2c1019c49e06a400300099d6064a4f600099d6064807a0199a1a2b88ada2b99a3a0a09a3206399064bd9a4649884ca65d91c62bb9a3e28c968611e87666829a221e98749063c002675819206384ca3724193063806668680026758ada63181920b7850668e84c21238416176990668f821217aa45668c45eb28c9329141c002675818e63180666868ada336a39e133828a6918dca8a58f96a09801e64185da68c9976) (ReplayFast.packedGroup 6 0x4348fba0da817605e82e295a97525e6968a3a2841e8f7508f95aa0860b8870e11581a205d9c95415d05e990a78ea3082e206b888a05d82720da90063ee8fda434a7d25e89fd65e642b30ac96a2417a6429e3827222186e60b881ae62581760da90063f69fd66204e975958fe25924e8f5ec97f65a88d971b99629109c8c222e97210f9c6e61b596410acd7665ec86d622c8272221891e4348fba9ff83690a9c8ba22b977104dd0564e287de1f88f724eb8c4a30d8ace944921e4ed922222193c24e190868d482728ff833e3c482a60ac908e42e90be3a58e8e425a25a4028be21de878e0de8d9604d83e6109a2854e9e42a24da4ce03e538b4158bba1f787e24e28f7231593a64ed93864ea827222186ce1078df69d4889695a8bea4fca81a80c9e1e81a99768d39c9e28ca05d4eac2e24e993b64e182722229aba4348fba0da939f06093f14e2c7e21f783563c88bba5c688f6417a6420c382e23dc93b64e188ba09c86da0f69e42783865e10084068a58862009a389415d49e41593aa4f188a651287de4ee505752787de22182724ea8c364ee90561f8938a1079aba434a3de3ee8e8a0daa56a899939d596c586711549f52788864f1833e09c90aa3fe90028cb90961f793ba228962a1c5878e1de846a1f89389527d4122e0905e9e3939e500888a09ca2664fe949b76b8369523ca8e396546f1c28009513c17a87154435f6965a5f886e638051d71b986d658f50574ee88b24ea401b2218019380caaa0398231343cd7620542f785c9fe211ca06102cc0b23808f7238082f641591d63a282722ba828651b88ae3c488720cf8c3652391de9ee8d761f68b2a3fe94424828d0e39d8f6637d93031afa4f1475ceda46ed6fa52350570bd8e02415946d440cc1a3c683a247f909f2d48b763c250573f8946139dc8729014e030bd947252c833e21c8af7527a6324ce4a1f5bea7cd250ce8a47742f72508f7225080ab02a88862e382662bd8e8a4c091d64518d560cf8fa645c97e2287912635d8bb25f982f6036a4f92bdceda2e382661f696fa287833e2bd8b1293993ed343c89a0b88eca0f69e092bdd68e6cd9859287d7e22c497d902acb8e0998886287833e02a979e93993b9287c2665dea2265f8494309987961e688862508e8a4c091d6451832e0cf90e24278fa62c1972a1e082f6247848238049431e68aea0a1894237d8eda2e3826630d96fa1f68d0e39da4de2bd8a1e0f09df139dd7d644d9655250c8863b6826630d889a002894240090f64c08e8a5be8f4e37b87da1028d0e782a4a60f6967d380c7da5954d0f5f798566cd9689250daca8c383691e6c8862e38c361e6979a5dc833e9378af65bb8a0624e97965e8892735d8bb2205479b02a801a5f747975fd833e21c80aa47597b23a28eda5be87da9d940b35c080b23dca3f2526946222182722ba82861e5944e060836a3ee90d29f486e24cd479722583c277740b35c08f728fc9702221826646e801a02c8e8a4c09146403836a05e93b502ccb8e0998c3695a96be060836a400a1ea43d82f68e6a4a6036893a5e58d762eca3165be401b2e382663128c362b39aae0a8a22e3b388ba89190563f98fea3e991022488cc2250a32e4828fba1e5a9061e683728f88e7602c8d0e0ce83363d9801a8a18e0224951bb2ba8286099979a0a8a22e3b388ba46e8fe63faa1ea5d4a32e4828fba435a75a23da9068f8a7d2778841a3d986be0e5a8015c0d70252c949e05c93395c0e3f2221a80e09c970288981724ee62270a8a22e415a2263fa8a2a98d57035e7a80e6ab82a288b8e8a889a1ea2a390d65c097569d68b522dda2f55c0c8b2247a9b61afa83a5c0680f8fca80da0ecdf62258e6ea0dcefe3d3680f22182725eca22e3fa8fba620836a05e94115cac8c222b972946ec88609988c23b3a22e0a891b99ffc17a62067db00b84619f5e87e020803a06667d322e891d58ac87258a51db47694b19f3d49e5bb94919f1d3ba9eb93759edd6229eb97b14ebc8ba22b93ad9ecc93e28d51db58891da5fd679b26a8c659e4c8fa0b483a59e3c1de9904b0723e8b059d9d7f652c986a6cd96a18f7d0ce434a32e355a3dd9bbc3322e388869bb62470a8a2459d6c35623d8ab595ac89695a544b1c5833e22194499d5cdfa22d90219cccb86a1a66332ab817a98c672b5eb88a25fc66ef5c198da42a486f22c886d37cc70a37c66eb25d98659b7d18217866d704384e5415cc368fa90564c766bb7779f2a2bb9f3d6f1dda66f1a08d9a8c072a628199888e20648ea2219a7c1be1944aff30d82722bf669b179a4ea17b6693179a82e17b6683654a2c1523d46e523949a0cf96ed581d5de5679b365816677060a99599cc6da24750fb0cc90f9874e6722af50fb42a90fa47753734dca7ae4ed562b0cf88a2900508f1c5a1d2956908e2cb8b2a58a640390090a966dc29a0cc826630d99b60dc4df337c8d7239b589f61e989d999c17aa6558a79e298a63db987a62858a76278f7262966531b88cdd)) (q (ReplayFast.packedGroup 6 0x3fe90b2259a3021b88f0e0028df63d24a7f99e893a24ba36e0958eae30f8baa5f887e28a6a0869278aae5b9a3863f5843a2a19441109cc2e99e892e8db82563ab8c3e2ea93c66b288a28a6a0869278ffa109a3850cec9b60f988868db82565fd94121f797b20ce8967228891e39d90ce2f1a5910f9e36e99e80920958eae30f8baa0f0896630b8a7e2ca888697391f6965889e2a69aca3ee90d245c891e2e18b061f683e52e1d466a59979d2a6e36e99e892e3ab8c3e2ea8a9a5de4b2b8dba67a0248eae30f8baa1e18aff97391f608fa5960e887e623f86a219c8afb99e892e8db8eae30fa29a9279e8129fcc2e99e892e8db82563ab8c3e2ea93c64ce9aca400a1ea29f93ba2a6ceda8a6a0869278fc28e8496731589665fd49b746d981a62897ee30e817a2aba63e3fe8fba26da32e45c94aa3178b2e2ca87de87797a901ac01a01a8a3b4898a99252c1be8f4433b1b987e25a8433709d827a91741b33498b7901ac88646d981a628806a8f697a901acaae05e8c3a4c5931a2be94aa2bf975e1b588b2247a99643490da4378bda0ce83363ee910e3f69b624458a3a0da822a4658cba01a894a06ca4d92bfc5fa9e3a6425c4988e06b86e28f44afb30e8af7957a1ed2a4c7de5294a7f2e6a51d26de3c22f48aa62a480da618919e62349676208c3a8db82566b2900287a8ffa8cba67a0248eae30f8baa2b694b29738a7e08f97b23b68f0a3f089b62594a9b8db8eae30f8ada31583563c88f4a368a49d29fc8a22a64a1f29f80f91e6cf1e8db8eae2ea8ada973823e10e96323468f091e5cf22a6b434b1f8969504dcc4691c401b1e68f721e68c4a006834a21a8c362b397f209c833e3c488ae04d961e6b28ffa89890b248290ca0e3a4862078a022ce8f66293863a624a4a2982987e5bb986504dc79a0d2801a5fc88ae09c886a30d9aca3ee90d250381364c2976104dc01a503834a1e697f23f897ae04d801a0d2879a5fc88ae30d82723f897ae39d87831b98a1d0d2c34a3dc801a1e5834b1e0801a221834a587833242a8ffa898a7e6503434b0d5801a62a87822308f222218af623c940e1b58afa225885a840987e16783492bec782006827222198aa230940e5c581760da8fba434a9b52bdc01a62a878222182725eb987e50386d605e96da9f44aeba6d90d23ee836a05d940d1e0c8861e68f721e6801a30d976209c878258783329bb88c63e190aa52b90fa5eb8fba3a290d295a971699c8a1f1f5969d1e0c01a09c835641797161e0a78e990940e62481ae1b881760da90063f69fd661f479b00698aa1e5deae05c94151e0c01a164cb061fb43eb22e88c657442e30cc833e578413700694aea56a4de6248a0661f40b32eda5f502ad6ce621401b02a801a02c82e23dc8136231833230d8aea22182729eb90aa3fe87de89890b248289025dca48603f8f122ce81ae2078f6613a863a37f92523408e750b8c0aa02c801a3dc8136231833209c88869eb90fa42a8e8a3fe8fba1f7a56a89890d25af979a92181825bb8b2e472979624e8d765bea1d699c9649059cdf608941371f781363dc95de3f895cd04dc7de1648c363dc927a04d95ce09c88861e68e8a3bf82e22e193721b9891e90090d28f783363ee909235584220da87822bf83ea05942e322182721198c361e58afa37d91460b890e299c479b119a56a0b8960e99c81825b647973b3888609c8c362be91de44c91462f7920a4388f664c0a7d1164c7e29ab40ab00680b21f780aa30d95c61f8a7c61e585929eb964e09c86e639d479757995d636595a1164e7ae5de40ab1f7a7b61f887de02a88860cc8b8230d82729eb90aa477964e40090063ee8e8a43d906a45ca56a8e68c5e5e796c22898a2a0f686da16440ab58481724dd401b02c801a02a87963a588c63a38eda3dc888643e8e8a46e479702c801a02a8b8e5bd879a3b687da3dc95de581a6460acce8a5be40ab02a94720cf88722bd91d902ac0aa1e5401b02c83b60ac801a3a583322318e8e1f68f722ba828609c888642a9de27778fba23b8896434a842247494337e8f8a99c401b02c82b25bd826602c82b20ed8aea00687da0a18f72567888677788960b883da772a61289e8dca77c9de66fe8a32583401b02c82b23dc95ce006960d0acc2b250e94b20cc8b829eb94663b688862508a1d0ace6ee09983b62ba90563b687da0a195a22219dde22582e20f69dca10096fa0ac50575888266575888688996111e6cf721e64e973dc94353a3cf729eb94610acd43a568961244d96090a9c8c223195bd04dc8ba23195cd02cc0b204d87de1f882b20a98f7205c968e1b9979e58a97e1109cf0e96442a70ac87e21f781363a382a62218c3609c8e961b9891e39d90d23ee836a05e97dd0acc2b23dc82b21f887de04d8bba30d84260f9827222181725e797565a39aba22c841e8f78e8a42344270ac8b821f8813630d905e990a78ea3082e206b81769078aae2a898710acc7e21f7813630d82b241591d61098272221891e) (ReplayFast.packedGroup 6 0x221823258798aa90a8332231987ea208ffa3eea26243480fe99c81aea17969d25acc523b8a8b908cc59202a82c22508bae2b6806a315835623ca1ca08c8f724c88c3e3c88f269d48c1e886800a986896a9288a724b588c22de98523b890a125ac59202a806a08c8f72503894230fa75200286e24c8a1ca06b83569e38336624835a61f8a965bca77e026a6e90faca6a2de423302aa1ca23c85920d58c560b089422eb8ada01a82325058c3e3c8a7523078a0225a8a724b58b7a1eb886108cc06a62a40ab250806a02a82320fa8c3e3dca7525eb940e58788860028332994423302a85922508bae2b6806a31582ba0d58ee63dc97ae503888630f8f2222e8c1e9d4a602280800a98681761b8891e43490de3ee910e0da82562c59bbe24e8ea608ca4a22949892283987e3278c3a28f91163888d1a371948d294c06a5038f7e61f423323da8c673940ab01a823258997b6505888602a423316489422eb8ada01a8c560d598aa5ed941630b888630f8f223078a0225a976a22c86d624790da4378fda6d88ca261b98862ab894a08c911662680da24e8ac2480496b30b806a417a6429e3971e06b989a05d86e22a8a41e08a8b262944943006806a627459301a859252d479b37f8e65164c79a3dc879a164806a5878886098896aa5b479b164806a62a9626221826209b459301a94b6006806a6298886098859230b8f7225097fa6b28fba434879a92888a624786d6505479b5fea3c22a3a6225ed92e22c18c1a1e6870237da45a3998e1e8e1479b5fe800a1e69885250c06a1648f72098888600698a630fa75200283c250591a605d97b60da98da458459301a826262a859292888c225097f250386d639d896b30e987d13bc33e13ba9b5250c06a164a4a2098888600698a630fa752002806a62a88c22ba459301a98aa4c8826222185925fca50222b97ae0b488fa0f0a5a67c99de222680920208df67d09c4a7d28a3261f45930d585911e6c33e2e68c2e27b9eda3ee989a45c96d287b8aa661b478f3218c9a4e9450f2258009140c93224da585108cb522ad425f3ab825d0dde23e5ac8c9d05bc8b6337406b01a816e2ea8c3e3aba36e99ea29a821892e02483763b687de2bf96fa91fa3a10ddc42299e8eae1f88f9624b8baa8218c3e8a6a36e927830e8e18a9e3048c1a3c88e820dd442399e892e2ea8eae8218c3e8a6a36e0eda5d2927a3868e88f2233c837724095c608943473aba67a24b825f8db8c3e8a68f229278f49089df5279f87627c2416f006806a05b87de09782263dc888652aa0a609be54e4af425f586822705b961662888c62a48886311416f0d18f720d1850e5868886a3583326068c2e5ea931a4c58dfa7768cde405901a898825e09b86be3eea34a89690ce1f8a8820dd969a002816205b9aba37d975e08997ee1c5896a204878e3c585021088dd5143cc2e586a8d63dc879a52a434758597a6221833222d8dfa337a2621af90ce62883465fa8c4a1f896962509aba5c3925237da56a225850e9a44c4b58594a6311e8f62e1cc3a606494322296165e9969622d89412cadee67c0876279c4aff2ea8eb235a8f092a6c0fa314930d26dcbaa3c2479b221a8f5109c68638b43e742ca3fd0d2e9526f3406b006806a0f98f7296a84260d28eae8dba67a1e6972a1f788fe1f88f960c39e7e48a87627d4479b8db8eae30f83368a6830e92791023d2434b109834a1f79235109c34a109a5aa31583c226d8ada2ea8c3e3aba36e9738ff600c834e08fa5960e8879a23f81ea3b68b7a2628a723f084391e6c8fa1e649b722197ea48d94a60a188ae0989de223e87da5a591d6037917d0d2c42696a834a26d82ba8db8eae30f87868a6830e9278f4a30691020e98a7f0cd88fd26de36e99e80923ab8c3e2ea87860f08afd1e6c6a219c8afa1f9434b22197ea940a3fe529a34a434a7d21b98349109c88696a91b64f084261e687de4ed479b8db82563ab8c3e2ea90862598dfe1af8cd6821a29a10ea49e8e144278dba67a0248eae30f8baa4f08c560f0933697391f6940823e96583a24ed88faa548eda9fd8fc21e6a9ad0f9c06a0068a3a0f984263dc87de5e943e728e8f7222191b610989b65d686d622e8ece24790ce43490da4828fba3f683e6622981a8c28bde3d98dfe29f8a9a9d48bee40487e26178e025a54a9b46d970e05d81a21f896961c384020f69c6d29fd75a1e18bba1f89696107908d0f9d1b610989b65d686d622e891e433906e0f9834926dd05e9e3a64206b8f7222188ba5c3988a1b8891e4368fda7f59819109ca3a10983c24698f725e9442728e83c246d8f72109975a22186d652988ba24790d23ee82860989dde0da889605d970d109c8ba46988f6417970e1b89eee1c187e50f9ce069a7433b0d585d901ac01a01a89b62ea8c3e3aba36e99e825624b83e60ce8c2e10987de4ee977a1f8a29a8219aca593830e92790065e786e68e18fda05e8aae08a81ae440442730b88868db82563ab8c3e1098a7e6b288a2)))) (q (q (q (ReplayFast.packedGroup 6 0xcb82a62a4c01a07c8ba23dba89258842a7a0f82a6588432f311801a3db81f20b7806a33788862a48b060cb82624c988fa1c082d20f0941296987fa10f83f631681f242d92ea036986a35f84e5337cc4601a81f20b78a928fc801a2558f6e92890125fd4c5b30e9881228c8a207c82a20068ba23b1434f0b1834e2ad416701a801a3dd8f6e07c97f61c081669d4905e0588c3e588a3ba6294a9307c82de38541f3311801a3db81f125dc2c23c88ada2eb8f264ac896a32741f307c941121ce0be8558626819481b8e5a3e50cdc3fa00241f307c8f7e2068336221a83221c86e6401487300683323f5481b07c801a958833507cc8723df801a25d82c23c883364c9a9ba2218cde20698a26258ada2eb8f2607c8e2a25a8c9e428852297f43370cd962125dc33658888869ed97b2628a75630f86e2222e7520024873221833621c86d65d9487301a9622928a83e0cc8c590cdc01a3db8335176db6a163c1fa76943373118f7e163887250486e205d888a14e8f8a6288bae0cd8c3e88685da22681a271d87d60f696a1176d3260ae801a0d5a78e990806e62581aea6e85da2a4809a25d98690cdc1763e298a22eb86e2222853a01a97b21faa21a0cd889a5fd871691287061d1a0ed0cdc1763e298a21b89326222853a9908e820cd81a21c19ce271b9c0a3cf875e654882e737487331188713a0e78e03ea6422eb8c3e0cd9bbd21cc58e3df8e0a0028f0e37d87025fd833e21c932623e82ba315801a01aa37a62889422eb8c3e5d39bbe2c58ea63a0a8fe90a843e1128e662728d853c3d41201a97f600697b296398a22eb8df61c093261fa8f0e38a8e5e4108d628e1851297f4f0f01a97f621c801a5eca58e6288bae1fa88a20cf93263e18f0e8c090be4028fc1410cc3e3978cd68764f8730f8df61c08f4a07c8ea6a3fa42a35f9245382d05e002458f311858d10cc4324128e0927bc1764e7458f3e18f7e16389565fd9766006a9b64348fba27ba9b9406cf3e3d1a3c9163d01a1f5941205d8f8a6288bae2b6901a0d597661b1888a14e8c565ec88b224790d23ee90660da82563c88c3e886a61a3079bbe4b5858e8c69ce1163cf2209583560aea4be129858e2168f5672f839a38e8ade6fb458f3cf98520e68822989875e1639c6618a9bdd406c01a22296a20f6a62e6288bae5d986c614e8c56504870e05d8f2230fa21a9869c6d3e1cc463e1501350486d688790d23ee833e21c8fc200650071f596a13e1cf86006976650497f625586d621c833e3f5c91e4348fba3f0e30aa6e4f87002801a504a75230fa9ba3e198a13e2c01a221a91d3e1c88605ea91e0064f7f0068f6e0068f7652c4b8730d8b853c5e44e8c24ee717280093acdade79782167054e9737c80093a3d1422164e8337d8ada3a98eb6a3f9f8a34685128bb4e1701a87ed29ec57a87e4a3f3018a3d263ca7a2634b5f2d790451e3c9321e34dfb16c9a45375c0564e6494728c894536bced24984d9730d931d340c0caa374cdf4108019321c08a8a04c4b2b092fd311cf76006406b3ba806905ac04e05a42ef23282ed072c47e0724aeb0c592992a4ca969df4a532da9f1921fc61221f4a3f2fb8dad255d72a385486b17581a11e0ccb294d477b0369f75164e4fe8af82066a5435b870895502acb6e3b7a43901bc2760d6401b01a80aa0068a3e5fc88720cf98aa3c4859201b90be4028779164c59201a801a28f878221a49671c081a5250c27a0b088fa0c3a5a521ac0aa01a801a5fc98aa22b833e21c8a3e641987d1dee30a61f406f02a806a00697f25eba72a8c0401b01a801a61e80aa01a894221a8a521648bae02a806a21c833e30f8f722a4806e6ef8b16a4b893a5ed8c46228871623fa4a284f86d622687ea1c2a0f101bca923dc887221a8c2e01a801a0959aca3fe90024018fba42c9096444917246597b61c58966228877a87f86e21b99eae01b8bd65134a933dc806a505486b02a806a250833e2948c3e16482ba01a92e23dc941621aa7e21f596a61b98a9222788a6969a4a121ac06a2948f72505833e02a859221a8c3e2eb8aea229a4a20c38b1624e8c47311986e5b49eae62692768c24c473dc806a30b919645c8fba8c298852bac06a3dc94160cf85922a486e61f596a52a4c06a3dc941602a886a30ba6667ab4a5301a80aa25080aa01a8a525dd859221a8c3e0ee8bae30b89023dc97b658987163e19f0a095a931294c06a02a894201a80aa21a8f7201a80aa0b88c2e164962650588aa1f596a61b9a99605e9885283cf7258949433dc97f90f9cd1e63042330f98ff902ac59201a89422eb80aa08c888630f8f229d4800a28381761b883ba2ba961e2a4833229488ee316a4a12bac23228383ba250806a02a8c3e9d4800a05d85922eba21a3dc87d65a981a20f69c312a4d61e23198a9294e7169869c49283c94201a8c3e9d4800a2218232283a4a21b18a3e30b8f72589833222fa6766214a3f01a940d283c06a7b5894201a80aa30fa7520028f229808f26) (ReplayFast.packedGroup 6 0x2eca95601e91d90b3cbb2132a955041cdb61a4963a4808e2e0b381063158d22261a45547dd1f685952031a4a36547dddb68c8a05d479d38e57c51db9fea085475e4b60ef51cb16a9fc946ecd2238b46071819d9e17f9d99181c6068ed519f087821274646f31bc9b960839ac53e1cf8675f51637db9d8e7f98b5a7fc442736d8d2a10950b790c8d45401c07a9ce442b28c8a2e8419006842406310a90b6458a1128458d8e3998e5e35e90068418cda3bfa82693aa11a78f806273851633978e6642da11210a9162401a10693a9ce228c956a55b8f6a55c516310a84ce39751373dd956943ed2e24c992de3db932110ccd0a10c50c33c28eda1f940c707980c643042ef0ab82ed42dd0b639740f301380f1078c14e07850b742d842a3fcd2f63d3494fa188ff1018ca320188aee25350b7a0d913610a90b617b8e664588ac626689ca43c90fa45fd3624d48f764d750fb438849245f50f36a99b9e6e890fa6e489463638a3232e90f145fc2127279c4611d96ca744891659c5163336a8262b0a2ea3618c8e3d38ff394b8ff21fe51371338429445daa66e78a326e451036a9821a00450e34389aa607f9ac517bc5ee82650fba649aa5438c2060849bed42dce5e10a808613390979fe8f4d41bc48e11da065031c0c6079461726a96d50a7c29e185a3253e1c2066be4f073478f063e1502b6d69b9e49c9ac52d7dfa21828606771462382f9b9a85f911e76f442b10a84661888b5e41ba032995a10e39989e240a812141bcb5e02f929601c862210a8466045902b0c69ee92d7c6226da86228458abe7ec842a11ba032122a10e40aa1023d884666938d1e2d79a4a4a58146399819a007a7361f089ba4d980e65584623188a9ca4a5503f048906e40f46232af9296051a582188506f0c6a97d188c42a1889fee1209ba1188c62239946f71bd9b221239fe51bdc4861209b99188d06e10a85064a58abe3978c864259fea6c89fde7638d8e32e8206188902a7f689161bd50974a58e5e10a85061198abe0518482066801e020a7366b687a61d79b7d41bc42a14184662af849239745076ce848211a9b4110ad296141842a6da906b01c800e2af47931e4a05910ac5062af9296051842a9609ba110ac5062af9296051906a14e819a01280720229b226e7927e3638cbe10a506b002a33a01c9b2215b9b9d40fc31a79e502b19f92b90c2c30a6344723817909681641e31a081e1141ce5e4a5850639946f3087820676e450741a81a20298c862af853a1059fb2845805649f90264a3a6d29b39da6190a10241b9ee9105c53a42484161419dc67fb86121bc80561c8927d141c29e40f928e40a907a267850676350938619fea0a780568e3927d105c53a1059fde7fb8cba36388920a7441714e8abe015927e409902a4a3907e0a78416857906e7ce508f4239f6d41ad06a068508f80c856e81a506b14e906a423909280c9f6e81aa06e766899e1c88505424c53a3218abe42485fa19f90b67ec9fea7f79fee7f68d8e32e89163e050b717e805642d927e40a907e43886f308186f1438e112436e47a84550b776d9da67719db2425c3c61c88791424cabe347845a007800d423c53a2af849280c9f6e81aa06e267902a41f87928169ea641bc68a051839a8eb506b14e84b67dba06a91ea06d419c07299a5057a018f2214a504b36485621fc50471988db613743f30fc9501410c9ae07244df167a4c1130c4de347865606a44bb34484ba130496f33385ba02fa72e410807225ba332479504312e84913f5c0be12e8fd5404cd2a36d8a6e38b500b0c683c1174c5d20684c333398c31401c9ca8ba4fd701ca745141c20614142eb11c82ea96893d53f0cce61719565061cca628c8185338cce29144f8b4d1935a3819365038d34250680e253a4f873be8d153dfd5eaa1e98113c9cb8e5c1419f14e819d3c3cf0e946953622e95193c3d52a55488ce5474ec73b188a623095353b1d50622b95153a3d33251d80e650f41c33a3973a06d81c24f44e8f4db95f206f95b53a0d57224f956139ddf7a8a24e1715e9dd5337dbfa7138aee7184c5b8369a2214f9a25311c05277c4bc77118a9315a9e79228df365969e79221cbae89e96e20f3441f1079c9521bdc861d89d0d13bdc3271891c61d8882e710436b006817606093cd0d6dfee7498552831432f2b683590a5e92271141f307c937e03a93c907cc0e2037965d059e23e3a340ab87aa36101acac202aa7f5006c16698781f201a801a3db8166002974a060a9b901acc46059800a0068f6e0cb888607c82de01a96224c9829622697f60cf88a28de97b262988fa0b48b06912834e6dd90a2112a31d0a5c1f209882de006a75a0a5a5d63fa8fba0da8182620432f0068f6e5d984ee059800a1b1801a3db81f225597f60988e762f1832d13bc01a3db9766059800a1b1801a3db888607c8ba20b7962209884ee8fc97b113bc86e947432f22984ed0a9df3a18b9ec9059cc460a9832e0068f6e0598a9222a96210a9cc46)) (q (ReplayFast.packedGroup 6 0x51393cd28bc00e006a1126daa10a738821628b93cd487c14a4a58abe051939e487a0314e7c14a4a58abe051a582457c5064579fb103cc0a603c523f66683c1101d39e727418b102840631fa515052c18a05285963b2414b48f814a3909065052c14a5189439052c14a4ed946339590654edd2760068e5a21c8ade99b93b672b944e11b9fea28b9c75513db9e28b9aa54e2c2ba0ec418b062923f3d3931629dceae50d418b052927e3d392f60624873609981e3da9821062c14a49f8f4e33b923e1c09442062938a3908e4621c8cf210489f2007802200a8a7607aa436512ce22938487349d801a21c9c9e6d0a06208593ab4f793e23da93d921cd44a7ef93aa11f8871512df3211f9af94e2d23e1c094420a9818b48f870214e814a49f8f4e51092f61b58e42391a7824e2a06a727a0261fc9b428188ca601381323648a2e062538b11f9389510cf4e476927a3ab801a5cf97424e881725cd523f052923d506cac639652ff6128e0660b414b9718149072cf62612414b052a76a3d3414b072814a3908f4e3ab92fd4e1cbb2a39919297e52ff50d90671a5900a4e3414b50581ca39092764c591da6dd801a1a58072419a6a299f819a4e1a78200b814a11ca9269089d9a0e881c13c7d7420069511072d41a505870e5108e5614e8f4e3aba8120728072442819a4bf814a3c78dc1510d41a50ee8363965437488801a59a966e59881724df541b50592bb4ae91d9505c702068540f2ec81214f1c0729fa53b74ed9b954f0c3063bd96b94eec0ca58e4cf333c80968b553ab6d686266e34e2f38b93a90fccd0626a83f14eddfe211ba061191e16e817864676d53af6e59aa60809ac5462e18681a864285642cf0b3a061332d3428609dbe192a1551eac7aa6e84617032a5ad072c69618581ca85aa16e91e9b91072c6960f18cca40d8f9e46293ae85f89aa07253af4c3a1f683153ab26b9b9138bc9a22699b9913ccd2a36d86623918466811845a13c87a600ba20696ea69638b4ddf377939e08093a776f8472763539f71d8472747539b3298cb27fa538f79e9ea611c9f314e2dac618a9b594e1df927db862a76346331928632831537382f8636855518b6e79ba24629b99185dfea7fb9fe66c886167f7536358d96423dc963d4bfcf4e3aa85024bf535b2ff8c0a820a72206a80be04782c2277a8594bfd2fe938531790f96714a0d28272752bb1b582a74c59fbe0a94adf2b7a1764ae9d214d0d3421229ba26b1864a6e353437fb9d8e1929fd94c6cd0632c8d46968a68d1a5d31a1a5533b7709bee1619d8d4cddfda856858674452b34a092b2161a1861919dc14c9dfbe228531b4c6847211f9b21072e18685f9fea8309b9e81a8cb2072532332c848a9de8dd51eadb5a1ea9ac54c7db5a6e8863a6b1531b7f99b9a11ba065470cada47042a70a99ea54c5d31a4c5a06e189a0c54c6e0b2857862e816510b4428ac2a5853171908636809530f3638dd24628cbe7f9530b2a293036538ac54bfd63234d89824bac98a2b152bb28aa1694acdfee1919d8d4a6dc9e1619f6d4a0dd261919bed49fc5f24a051cb85d91bf7f885867464ddf72782027664adfa128a2e2899d15028c63e34781aa7709b9e0288a4a0828fc91fce0626d0820a76646d71b5a06e809863a76646d71b58ade18b9dc51b5e0c61919d9d0b3e17a1919db9018c0867e081a2066a08e14e813e36487f2769400f49d80620038e2638a8e1e03ea4e1061c3b67ba400f49d82ce84480624558f4e4a6a10e39b8dde00392221b5a82e9fe8f9649f9ce201ea1060619da5003c0620b392764558dde844929a8438f4e3ab8eaa3ba91be17b800e45f51bf1198ca6472a26e823853a87d91be8cf8d52351899a341a46a80ca10612789aa6da4ddf4a6a10e3d38eae2af917e34a8e2280ca656377529b3448d7a45f86d5061db6a04b81fa061515f11b9b69176c5da7384947a0b8f4d163e10e32984662b1899a35291a243b8946841a68a2719b6a041858d377e1122af92967ec9fcaa048cbe14ea1060f190363e7915e3778dd22898c6e8428e3e8438d4a2668ac549fc69e59ea03211f9b69491c20a769522b051a58213952239c394e51b5d2463d342cf3d392760b38eaa0188e9e90a86cd0b3cf4e49d8eaa0188e9e90a86d6455927a3d38eaa3a7a42a48a8d2a0038abe48885ed003ce2234a8f4e3ab8e6e2b1800e91582cd003d2969b5800d48acf4e3aa8e9e90a917e2af85ee02187da48a527b54495163dc95090c7d25a3dc92490bfc31e0bf8b791b5c6d69348f4e018a42a3a792779d092763dd8f72564527756292633db958d455d15649252537cd9f2a2899f2d491cabe9a48ec945fcdb693846d71b38d7a45fa7421b5a4a148dcabe36da1d1487e58214146cf48794de1b586ce4d0522b066a7da4885227145a409488c086472819a04f8605440d19e440521f54294e61b49351480d20211a847a7f952037db848681951db928a6e5348e172818a16232b8d41261cbb24768096) (ReplayFast.packedGroup 6 0x1c0a71e007a9110f1c05649f801218f8496002a2ae9d392063958ade43c812f4fc93fa3dc93cd015c012129812e068a0c21709fea14e80121c083c63908d2a0358e461a7a17e1169b9e85d9dc20278dd6015848a26b820a63843c71c085c27fa853a69f9a82004a1860f1a17e3968cfa10a9b9e82093c6134c1aa9c882c22778b0d0f1ce56028a17504bc012129812e004866e34a830b9788459064db5a1349ba104bc012129819239680120f1866a0328d8a04f910a185a3cea078d3234b812e31482d20c283fa173858e860848a7fb45cf4c591c250d458f1ec93721229f9218d9fd90c2c01219a86163148d8a0c29b5a6e88b0e12b84d318d906912bd1da105cf023d343c70648e5a00481a217087020f1a0824f181aa9c880724d682c2277995e3d58bea2c343c7004a5e214e83c6114845a33d83fa105a1827fb842b4c8848a3ba9315105c53a1059dbe763848a91e441718c863a1eca0b10fed0264d8927a47680de00687de51543c71ea9ba2418825b3e7930d064e9ca002801212b8702022e5e29c7405f39b967a397404f15585cd004c1923ba804e81a805e80c800e0068012119808a17b9296727857a0fea0660968a7a95d86fe8189d9a0849b427a9967a7ef879281b425b3298259022c08a0fe83c600443fb0048d7a064425b420907e8cf91663548d46266825a8d64193017801206483fa13292950fec19200483fa0f1c4ca0f143fb017801206484d22584193013805e80c800e6d0808a727821210a408b017801202284e6021804e81a9b4280c84667e0a026447a5ee766408b01780120648089096ca328baa05d064c04e6d0805e80c800e006801211984ce7db841642382060879d9a7a9a0627ef8e3e321872281b410743885d9018cb923fb404f01780624a58012132825a017801201885ee3978e6e2a39296003804e06487e21f683fa2b08bb213e810643844fb00693da4cc93b230b8af50fec3c217b8e5e36d8e6e003801a2b18bc25124193004805e018825a0139296119800e17b8e5e13e83fa14e8e6e064858e2b0842a43882120419c462ed83c1163c05e17b8e5e36d8e6e4a5800e006a2ea2b190fa21ca5e6388843a8e190e247d91b624f93c9064c46600385ee39784fa14e8e6e4a5801a6a99b9a0649ac69798ac621c81062719115013d29617b9ce201387e20f09ee9013db6a013a10e341a1123298e5e39b8466188899a2b0858e7ee4623003801a8ba887205e8a7513ec01a002a6860da9bee7389d1e6a990e21849291096c05e0188012022c4ce4a540630178012119808a0f184fa14e85aa1328086003801a97b8086096860601889ca18840638448062341a10d13ec08a92483c7017801248a8abd022c0121338089096db6a6d685fe1bb907a8b7a5ee40a408b0178962017801211983c613e808a84486420878e3e85d408b004805e2af8d7e35e8d723588f86022923a1a48db638f8146003801a3d39b763c8819a096802a9f78c9e39e8872215839a4944f87004805e0f184fa0228e3e1bc887f491a109022c05e00481a20f1853a2af8146119819a02290da7ec44fb35e800e10ac01a4ea43c7004805e068853a2af814635e800e00684666da9b9e6c88cbe3e1842a0f18e661a49afa0ee839a88291d90f1ccbe38f8c866e89b9213e83c510adac61bc887e10a4f87119a3b2012819911ecf867ba41c726aa9ce540405f017a06a004870a002918a12f929904bc5c2935405f07180121c1870a462921e11ea17e748805e9a1812e00290267b48176543405f12f9dc2748870a00287061199fea4e6805e1359b9e07e90267ee92b226b8e4685d447b004870a487918a3ea84be11e506b4249b8d11ee686002846676584d611e4fab462801207184be1c2800a1c1846693b939a135906a3ea8e4646f90f226b9fba015804e71d4fab4ce80ae4e692b23ea8d41487d18a00484be49f52076a985626d6518b0048fc71c281a13eaceea47641c7136801104bcfaa46240ef07e812e0f083ba0b7838207180ed3eadfbe7cd41c70718fc63ea50274e8801a4d145cf173902626750f343c9d1a07e9db943cc2160829bed424dfbe6be447b41a80a611e93264cd506b6c885866a940bb02e9205181c6064a74a2f01ea7f9258d06a4a54013004896228b4ff33648f8129de1126daa10e8418ca626a805a7ee4a2f0049315272e326439441780ca06a42384167db496329d8f4d190ce66321a9ca424447b3638f621908431105c0568a9408b4a5808a105442b38f9ba1052c96211e84766e6401348780120528ff26d0414b004921e425814a80ca06a003801a02580868179c9e0848a324f34013487814a004842a01e909510ac42a11e8476a0d9b9910adb6a11fa8368434013487814a3fc800e251801210a847a11d98d26359b9a3368e3e6be83c20c0832281f899a27290f110ada4e692a1126da9ce211fa10e3368e3e8458d8e7ba83c20c0832281f899a272836a10a98c68414013003801a28b910211d8012))) (q (q (ReplayFast.packedGroup 6 0x47644c304b870a12b87061b591da002812e0c2c7e20f0830912ecd3640e44af3f1812d128c00e127c4322b2447b7f99d1e154a0bd0f8dfda82c8552744430b7d59c4504bc12e0f8830a11e44974c5845a35d966e5988aa6597447b0038df6002936211886ca1b1937d118e032823862e845430b003812e10983fa0f88df60c2800a181a54601ca7a20478d76476445b00692210f8c12e0f885e2003843337d81a110acd5a68fa419109d20280ca65684343fb457850680c43e3003812e1ab830b37d800a951813e8d1915e32a9f6d04bc12e00382ff37d870d078d03a906412f04b867217e800e3938e521c0800a07893163ba825a9bc82f685ca03a8189fe232c8d421ca80a66e542f70bd968a42b8aaa2a5967e5a4897ea398bb21cb88150bdcf7282a425b59b937e59896762aba1523d8a17904bc6d604b81e24d841f74e99d99078c00e393906504bc6d60038e4e394812e7669dc67639dba76f8d0a32c8472034801a9bc94f23dc8f762a88e1267e8d45034d66e034937d04bc00e3948e4e1b5809e04ba6f2078a06e8609fee85e87822ac8aaa5a241e31b581e28189fe282ea17202b8d9a32c8d423db8431078ca4a07896928ef968a2aa967d078ca4a3dc8f762ac8e12474a33e8cd8d529b4a06504bc6d659b937e034a0627f8a0ba85c80ae32c8d423daa17a3668431034caae598409f0038e5239386960bd812e29280d20278dde4e3831a0ef812288394023dc93fd04be06e86084727fb40d30038e4e39482f61a5809e37793d28ef85a64e3409f0038e4e1a580724e3a92600ba50d022c2967ba40572d79bc500dcbfe3d540131bd9fb26da848a843400f015809e39b801202280d21098ac229981e2404803634a800e00681f61279f82041921a04b41f7004808a9b0803634a80564a5923631aa5e29d484622fa8c3e1f587da1f087be2ef40d300d80560348011078c036015808a0048686034c49a2af4037004808a1a7805634a800e00680d217b868606a845a041803604bd17e4ea40d3004808a34a80d21a18309034c0562af808601590962af409f00484b60228056003801a004869e03485ee4a5868612e8db63368106027a711034c08a38f801234a80d21a184269c7a69600d8bee8e940d301580d103bc6f221f9b69022c0560048e5e399808a17b92961288492140801201585ee4a584a21248d1e003801a04b810603b9096007a71d04bc4a2278807a9fa40ef4ea8eca144a4e1022c0120158e5e12d8089035c8d6612408b0158e5e934801202280d60048056003801a3978e6612485023f58d1e068a5e2144a73639c8c9e2b8809e11e83c20ee82c231589ba1f78d85027d3da4f88f4e3a7809d035c05639780d30048abe128a4e9027cf6a4f7406743c93ad015c0561298011015c0660048056195812e41184f234a80d6109869e3919d221169b9e2909dc29a5809e03481e230580ee0e8412f019a18600480568109fea69f9a82195870e14e859e04ba17e3968cfa10a9b9e12580be06a83e234c8d2e07882d213084fe00889de14d81220bf91a5078c3ba7cd40670048056195806613c8d2a4c5845a00d917d019c0660158012195825a03684ae0fe81e236281f60538c8a34c8d2e14d88f246983560f0999a1e98c0a21543fb03684ae015859e04b801281086560fe84d2163d31642b9435134c7b233244af015859e04b801219586ea8f38452115801e034801231e8726396995e9d48bea2fb9f662c38a8a4c28ac62ed87f5096c0560048656125825a0788d8a4ee8c7a3228c8e324a93e46983c21f78f4e25d8eb9096c066015859e04b849614e8012810865612b81aa09644af0198056167812e1258e5a004a0421958c8a34c8d2e11384ae130802201d853687283ba1e99f05130c11e04589de0b0a4823d5995e2faa85912bc066015859e04b849614e8012810825b6a99b226359ba26349b9a12b825a40d44af015801281086564f587b21c7934212b4497004805619587268f3a72211484566359ba26349ac60348d2ea0684ae1929b8e48fa3f904bc0120158656347863e1308e569c78502007803226380a243ca4d28e99f662b7812d0f1c01a4f340a36e59ba26b193ae2928f8a00693d1019c01201586561c34057004805649f849616387020f1858e1c08066004805649fa0c20289a7e6a084968618e5a1349b9e173a0c2004944218d8d0285644d302f900601e84d204740a3748849618f8e423959dc2861a17608085da14e870202845db3958496002a2ae2b7836a4d54067004805649f8496019866e0f1cd2a116801e4254067004858e1c0805649f84960f180661738d8a323a3ce3d39b7606490961f7a7de0f082d234083a5173d27e39680da0048f4e657a7fa00780961168c8e34c81923c0930a301871d064e7fa025894d019c58e004805649f84961c0819201e806631e8411064c58e1c085ce0649441173d31e510458f004805649f84961638cee3d3458f102927d0f1c3c6004805649f8496) (ReplayFast.packedGroup 6 0x37d8de240e90a210e96323a1a7a29cd87361f1a7a5132d03a96c44971f7849512ed9ee6479a29125c0be2eea211022c08a6a944636d6853e6c840c37f780c284144276048f6a60341e310e81e236ba5ca1d044231268029103ca962ab982d101cce60fec07a37d840d00fc03e27881050a5c7e20ed425b611823b0069589046e23a8fe922623f409f2eca605022db5a1549b2100fc08a125811900ac00e37d809e003803e38ea6860a5802904bc17e95e402b00f825a0038e363678e3208e9386002809e9a1812e3398e3a94890ae052a82a118801e008802a02381ea40991b647c8e9e141a65e0da86c64d4423b003803e096800a027a68604b8e3a476823a1309ce272785fe72f412f38e8e3204b8e363678aca813854213993164e18ce238b82a759796823dc967d096c00e37d803e02786920038e3a09682970a98ce60a542a71ca8ac9096c00a00f8e2a03e8e2602786921a8800e367825a339a42a0a982f710e81e236ba5ca89a87da10242a7003800a0fe825b003803e38e8e3204b8e2a027869238d854213993169aa82f69bd409f0038df6003809e3398296096800e027803e38e814a9488022041936a1819025096c00e0278ce600f8e3602b8d9e3898c320a9825a0a5c07a171425b003809e00f8ce638d80ae389868e7e0a45638c8e3a367812e0968106128814a58c903a07887e20238f0a2fd84220a542a7027800e00f8d9e38d80ae3898c329158ce610ea42a38c8e3a1a982a6052a52258c903a36b808e01e8f0a1e8a26a2ee88f60a5c3c20a542a7027800e00f8e3a0a984ca027800e0fec03e38e8e3600384a29488461027c00e00f8e3602b809d0b3cbaa3a88f0907dc2c6a5740c314fa0b502bc93224d8a1d027c00e37d800a37b803e38c8e3a1098e3636780ae12785ba14ba75e12b9f8e008810e3ce9f66723809e13080c258c96fa176a10a84189a24ca40af0038df60028dee00f8e3238e81f61398e363678e260b3a42a10e83fa1f687e258c903a36b8f0a68b8b524a180ad0fecdf6139818600284a24a1817e022c08a6fb42cf00f800e37d8e3a0688ac907dc03e0038e3238e842637d81f60b38e2a03e82590b3c00a10985ba9d784ae7e3810e4888f3a0069c8e5988182027425b0038dee367931658c8e3638c868e38a8e2640e81e23c28bf62d48bba4888ab60ed801a9aa9f2d07dc00e00f8e3238e842637d800a38d8542181936238a845a9aa411b7698202842410f36a9055030c56a45840af402a75a04a408b738820e746403f02b8466030811a003803e16b83fa7e0810e052802201e80964da85fa1f883c20229c466be9f327a9a79a7ca410f00f811a00380ae03084ca043418721c9eae3db8f7261f410f1289f8216b800a041814e4da868a02283c2806830e49d84c20069d26744a8da3d89841030c03e12f80af003811a431803d028c0261d0409f7389c9e2d69bed00fc3fa003811a37d800a02780a202b800e37d84e64a187e239a8dee36a803e3c8900a030814e4da868a04a878e965a45e077810e2b1412b2f18185030c50258c80c240e8f0a5be8f522d2a07a2b140c334d89be4ba403f97a85328a88526008803e030963226f84ba5be40af02783fa028800e04684e637d928600284c24029c45028c3fa0278426163409f0038df637b83fa0468daa394812a10190ae027870613792d64da8a820088fbe13580665ab80a240992820b393f6191409f003811a0fe84d210190ae3ba812a3948df61c385fa19685a61cb809e096a6f20bda06234880ae76e409f046800e04a809e07d45a73948696019a6f209644d310190ae3ba812a3948df616e92869e785fa1968696096a6f20bd87f26e580a6348440704a8df60028daa101870613791da1309281101cdf600293161a5928613084050fec00e04683fa1789f82a608e4a16990c635e84a1125c21a07f9db90fec4d20fe84960038e4e35d8d7a40f44d30fe84e20038e4e0fe93160038df6046928613444af67a9a4a15a99190fec4ae17883fa125cd760038e4a35e90ae1169662125a85659aa4aa59745e3393800d169c5a6178a10a4679b95178c2160869b69169dce24679aa512bc00e3928e4e12b44f3a47983912bc00e37d81a213c429706182969ae91b5052cdf67f0412f05285a680c411b12b800e04b811a37d800a18587e21784617173800d178c3c235345db8418a2a84245cf37da61112bc12e12f84ad171c4ca10345a7052906e6d045077049d162bb9d29118d1026da9ce2085a1090a9c00e37d800a33985de103931601e84c27389c9e11d9aa5046c00e37d800a0a9811a47684621b186ca4ea411b0a986aa003811a37d800a7ef8d4d13ccdf60029276130801a7389aa646793a9134cdf60029276130801a73886de4ea44c349d801a06088710a9c2a612bc12e00385c698444a34ea830b00692750a9c7064ae411b18186ae47640c30468ac60308a8904bc12e12840030009382646412f04b870612b870a00284c20c282a6)) (q (ReplayFast.packedGroup 5 0x722400f0039cca0829be1003c1fa0859da1000c002003801200a866a37d870e00484a600a4013003802a000802e004805600f80ca9c7869e39a8df64b3910a2b2403f3628c7a0fe401300a802e0008056032a71e1a7800e00f85de16e80124c58df642b8e6a002a79e030a5ae2b082a5015c00e10c800200a868200b800e1738ac900fc00e00a800200b8df64b3a6122b2402f00a800200384221278df691d400300a802e000800e00f84aa0bf403f00a802e000800e019803e06a8d2a37d800a1288186476805616e812d019c02a00b80be000800e00fa7221f784065baa65a2b28df64da403f00a84b200bc00e37d81a200b800e00f8e5201984a100fc02e04184a100bc00e37d81a200f800e37d80021c3803e003800200a810600ba71e04a402f37d801e00b814a4da8ac900fc00e37d81a200a84a635e800e37d802a00f8e6a12687da2128ac900fcd7a0038df6002802a37b800238d80ee34c849a2b284ae9d7936a4b5810e0089f664c2400300a80ae19b808a0038fc2195866600084a239487020028186068817e74683e20d68a962ab8aaa3d881e28ef9895000c0ae00a808a12a803e003800282093c62ed87de39490ae1c9a465000c0ae003808a3f0802a12a866e140865600f8e521c08dee37890ae002872e12e800212581222ec89ea34c9379078d86661a8f6e602408b022800e17480ad022c02a02b866e195866600f800e39487061c08066002a6f6984806611ea03a02283e20d6848a26b8f6276393ee292a3be50040af003843200380ae12881e237d800a4c581861b7817e73841e300a84b202b800e37d84a2068810502bc00e37d81a2003802a00f80ae07882f61408de237d800a37b963239a84062b284ae9d7867e1258df602f812299681161938bb28b880262de91d696787be0b642f702f86869d287de5ba90062b241e3003843207840c3118a04e26a80c1078c0ae00f810604ac00e37da6f6984801102bc02a12c800e00a803e11080ae03bce6a1408dee3788afa132937a2d28bb2a15930902bc02a110843e0038e361a1869a02b8d9e37b8df642882f607881962b2403f00a800e3478cce1418e4e38c8e4a140812a36184a200f80ee177896e9cb89e627086b21f287ce37d90a20028ae29dd8b7904ac00e38c85023938506333802a37d8de2134800a10a8bf614987de98483c22c18129149c02a0038e321408cce378842a2f98d1e4288ae23c1850712d8029118c4626da44d33338d1e) (ReplayFast.packedGroup 0 0xae0e673585867e940138078562)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,96316),(2,88108),(3,3752986010194551305),(4,2199419722692199470628),(6,33309),(10,2199419935451743017514),(13,31733954748),(19,1965085119556623881),(20,22859012653),(23,8319478398787209),(24,1750110876922034710),(26,2125490359859975646870),(27,14662395310739),(39,8775229331048617),(40,25012299397),(42,28942725298713),(44,27835847321),(46,8670640303837831),(49,2272956331818531495562),(52,22569844776),(53,6605676246575),(56,7048439701452809),(60,4758337235311401481),(61,3912966606691853),(62,105667),(63,19662099986958),(67,4277238523867257003),(68,31733151276),(70,917820891991428308999300),(73,32811104411),(77,7444245411029359130),(80,40704644),(86,54105771),(89,1144938178544641069898394),(90,713739135548108042061222406),(91,2291114748952090),(92,6677217950225),(97,127052),(98,11980319314085),(99,8315629300897805),(100,17075377098917),(101,45164173),(103,18960943149),(108,4439967002313991318),(112,14179607543823),(113,4229350414372873),(114,14923366463),(124,13766460715529),(125,21516592782),(137,8598067424084030),(140,19602112015901),(142,33317503041),(150,65073248),(151,33476150459),(155,3417011429585428),(160,25412061740),(162,61164164),(165,33464599198),(167,2001853407536631305),(172,33484804725),(179,17144231088341),(181,28509047433),(184,8738527338576411),(185,2584130318511991168525),(186,3842321776658957),(187,4300610361650719),(194,127041),(199,51167772),(203,8811378330675853),(205,30780246572),(206,3501384835708560516),(209,65383099),(210,14181759270547),(211,25543127187),(214,2198555244323287889965),(218,11811341),(219,9998206727893516),(221,300138674135202012154175513754),(225,4921350010118616078),(226,1749582213826227220),(241,19937808),(243,16797136160921),(248,1755833386554246068269),(249,4205497790770516009),(250,2272956331818946997391),(252,1895035512656252425),(259,14167104061457),(261,33482191548),(263,1626308798237133001228),(265,17069299241024),(269,20217633197577),(278,44073512),(296,126992),(304,65034765),(305,31319218341),(311,16104159794829),(315,1154437548932978537683468),(316,3823316398708374028),(318,12527366846992),(322,8601302889474189),(323,49641004),(330,2310066204542032763051),(349,8316454742086820),(356,6203463699599377),(365,31859234459),(372,62218893),(375,31853726349),(378,55407795),(379,16243075667084),(404,2787442124183145030158),(421,4185966545633048617),(434,23098318353),(435,23397949980),(455,7825802242117799),(461,32812922551),(462,2310247085608601717892),(463,11407790846519817),(478,4186670233060135433),(485,33476153531),(486,31729999983),(513,22858979853),(518,1040916718708391666060420),(529,23101470237),(535,8811305308611754),(538,49629837),(539,4257672155284953100),(545,15146918431385),(546,57767468),(552,4258024001696200749),(570,1173118887321046627345),(585,33474581188),(592,3843905249899000469),(593,16243073567373),(594,1750181518669265425),(597,12805201756735),(599,8777842688102597),(601,12186873043588),(602,8142461599575702),(606,4511425704496552077),(609,8776882625794213),(615,10281332988987913),(621,17144231350485),(628,32530856627),(635,12896713229),(643,8736598086943262),(646,32132142730),(651,32927468169),(654,33476146847),(655,8424348757865610),(660,4511353541383494276),(662,3876957330356753),(663,1173121465286418474),(668,4511425703014118543),(671,1007656842333321102174863),(676,3392488159987390989),(678,17139789295254),(686,8316454742083724),(690,12942928595084),(692,23802236973),(698,8636141110112917),(700,23380213668425),(703,33484819157),(704,33332472457),(705,12599194104984),(708,6677217972756),(714,8597242521927728),(716,13004243745306),(719,3842321375841801),(720,31316855445),(732,7755433907398793),(737,55622173),(743,2290823413427354137),(755,32005775441),(756,6673715704328),(785,8315215637666324),(786,61710025),(790,4257602202086955540),(793,969752721797568010761),(797,8330921683485),(801,31327619725),(808,24202294082065),(820,16042431721685),(821,8389646901947056),(823,4402420388260260364),(824,31862131341),(826,13766482530950),(828,51733157),(831,4186037601015714343),(835,17140195103428),(851,23666966573),(864,6020684891277516305),(869,23376048437785),(873,4127067478024),(875,33619830450),(876,1173121465285885465),(878,7753506130843277),(889,4474745380420116),(892,30790474409),(894,25412053645),(896,4902630614204955153),(898,25144671788),(899,1659438546595361297),(901,3176173822327138317),(920,14595416730249),(925,2171499380147937171098),(928,13760829098524),(931,7048439707742217),(933,30790472236),(940,1921889336308660709393),(945,12805193629212),(946,25278107813),(953,25413622316),(963,25012239900),(965,11721695365968913),(967,45662254),(969,37603261977),(982,28494037013),(983,849633170413145303057),(991,7048852832026687),(995,595841864648240012910748825),(998,15146925765257),(1004,5857215542374697988),(1010,2002345645007969798),(1011,17075106320552),(1012,1750107985870594574),(1016,8738797547037),(1020,1007151247041372378664),(1021,39922315),(1026,82569),(1030,2310120247049833493642),(1035,3418735602055705),(1036,39922311),(1040,2003299476452429321),(1042,1967161203803037197),(1043,31733151405),(1047,25144679071),(1057,8742152990237),(1062,8326480684061),(1063,33484296343),(1065,8670639495393941),(1066,19527755643418),(1067,65383100),(1069,12850556269283368),(1072,8777707397664920),(1086,127171),(1087,8600134105508498),(1089,1737170257492674095116),(1090,7365513541655177),(1095,3838469593898505),(1097,24202298039885),(1098,23034067988560),(1099,2180468788219767463981),(1101,16260301340),(1109,99868),(1118,14596223609487),(1123,12942928594988),(1126,8140465103265430),(1133,55617552),(1134,17005850238126),(1137,8315216177731629),(1138,2180469421538457712685),(1142,65100846),(1145,7260783699853375),(1157,25550470798),(1160,44060700),(1166,32126883471),(1168,7083074480842885),(1171,12804953034917),(1175,13079693835915),(1176,16265544220),(1177,8315628494592045),(1179,32932980379),(1180,20493046666767),(1181,127004),(1183,16243074091148),(1189,16243075664012),(1192,1626381143147302636052),(1193,1749582217047980564),(1194,4185544539602240153),(1195,12806283623967),(1199,19254480744980),(1200,17212674248857),(1201,1178142607094646497160326),(1202,19541706156044),(1205,27291900075),(1212,29046965912),(1213,64309897),(1214,4263158238950412),(1215,14171135574063),(1216,4493762393257117832),(1217,13012050987658),(1220,4401717390165993517),(1221,65097768),(1222,2165425209243093517),(1250,13078081647246),(1252,1750392833345878064),(1264,2301040779094959403657),(1273,23096740365),(1274,52465680),(1277,13754785077769),(1281,75405),(1282,1025597638926957038089),(1283,17140319072393),(1285,46489229),(1286,16386971770056),(1300,16868276533936),(1307,46486060),(1317,7048852832027199),(1318,896255139508603070476),(1342,6204153852401709),(1343,2996029829985096212),(1344,22279223282185),(1365,8423935365964424),(1386,3699591022661129),(1387,39132813),(1390,6203463698522641),(1422,14179610992262),(1441,19596479599124),(1450,2199942180328199199),(1452,1182763120097559780877466),(1453,458919687152864287011857),(1457,7984500733469),(1478,12874072276633),(1491,30792592020),(1501,4474127651742712383),(1542,55617612),(1556,4258094783294110765),(1565,9996490889242641),(1566,33341620820),(1575,33341632596),(1577,65120340),(1579,8315629299898413),(1620,8315629300946989),(1639,2051487102957728377993),(1645,5849216727577),(1646,25144677932),(1653,1182753896725525064395396),(1663,8318033647131149),(1666,2180144740152817244684),(1670,7328126363509257),(1676,32928516749),(1677,4494221643903753897),(1678,1626381706659359901716),(1679,17144094511810),(1680,1626272768751976849932),(1711,55650955),(1723,22591899693),(1730,10915272582786585),(1756,15147331836069),(1757,61962395),(1780,6556824222386820),(1805,121388),(1820,2179928567370700315172),(1846,2254760379191422638634),(1872,2254039801739206746124),(1952,17143155482793),(1958,970295055908914351625),(1964,1182384384255813684366468),(1966,2290823412890483226),(1969,7659361836674353164),(1975,8315629300957229),(1980,5666519343143087645),(1987,5849485163033),(1991,15833585258121),(2018,4367519556499756198),(2026,2253571004612508670500),(2030,970258039749507813892),(2031,50152079),(2032,25278106244),(2036,4401788155896810005),(2054,28633549465),(2079,1173300048544921586585750),(2100,4420189185507353133),(2111,28499323533),(2155,4257600687010240020),(2157,1717820429735014969876),(2158,51726893),(2172,32944513688),(2176,32805062804),(2181,17209454072986),(2182,29046954149),(2184,4311997517156925078),(2197,3501490388961404036),(2205,32805857988),(2211,8601647833002197),(2221,1173118641306393655828),(2224,8315629300946988),(2225,4006951489753151147),(2226,55650951),(2236,11016497345166),(2238,8671672970869426),(2247,4168023892815326354),(2261,16861685436581),(2274,8777707397670546),(2279,17209721459866),(2280,4259647027438760085),(2288,6676542143001),(2308,6627536163134116),(2311,896327513966534466572),(2314,32543459503),(2315,25550471822),(2328,8323386325529),(2339,8423386415454379),(2342,4403828999012231692),(2347,14581570241052),(2360,8777157913969852),(2362,31316855437),(2365,61164169),(2377,2887520675360417809),(2378,15146924716692),(2380,24202297252425),(2394,64059053),(2424,72327),(2448,12874072011406),(2450,25550470671),(2460,11263474171664937),(2464,16241463478412),(2468,4421844089565435048),(2470,4259608949863830696),(2473,22591902253),(2487,1097326194495734506657928),(2508,1533938090377750545),(2516,57767597),(2518,12874072010902),(2531,14250076356249),(2532,12599194369690),(2540,3063819837078197801484),(2548,11267735181880880),(2549,28494080653),(2573,33482199740),(2584,32927468181),(2619,13449173369910831),(2638,8777841881485974),(2657,43323949),(2664,6885977045511994415),(2674,72237)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1288a3a4ef41d38db827a99e879691f85a5068cf6a00681d208c841e08c809e0f18bb607482ba315801a10185264b681a2417a75295a973e2fa87e202a966a40e86d2312894a60a41a3006809e28881a299096d21f881ae60a84ca59a41a3068817a2ab809e006973e1b2894a60a8ac202c870e73b452708c817207444cb1b7a3d1101c232074813600681725f142333da801a608981a2e083c607481360278c2e006840609c8232417a6425b487e228881ae60587f259842331f7978235d8bb65cd823260580b293e96629c883120c694fd101c01a5ef43c70748f6a00684060f1841f05c983d0f1c1d2101801a171a44245b911a2ab83c60278172107973e990a78e06b8525107c01a0748406171a442027817260191863f784ca1f89669101c3c6074981a006854218c827245c9b523ee8e8a1f2a56a28843c704d801a5f197ba1f097bd074c4a204d84061fd83c600691b62e08272074905e5b48a224f481822239499074c09e04d84061fd91b6006827248687de0f18bb61078e8a3aaa9464f48d0e39f81d1107c01a4e893b2821a56a1f8845628881a24df870e06086c210747f70f193ea46d87c309c8b111e4e56a0024527006982a606a38260142332a881be381a4b245b911a4828a562f58791074cbba35da4fa042810201181d2284a42104dc09e08c8bae2b685260cf87fe0ae8c5630b801a37d85a64b8887a12887c21098a860618aae8c28ffa3ee90b245c8c5e2c88b966138f128ff81361e38622a1680691f0c87a0cf8ca245c87bf3eea30a06145a730f82ba8db8eae99e87de3d2892e306830e8798a7e0e842331ef823261e817206142331ef833e027801a2ee85a61f7887a1f09786606984208ca3091f0c87a35d833e30b8b82991827242a8e8a4008fba5be90f645c8b6e8e6a4b224e8a8e27a45a71ef833e30b801a171887a169801a42a8fba45c863d169c5a65ad98191efc4a21498df60cf809e30b8c4200687be35d87de46d93e24ec8ace3c490868ff8dfe42f8e5a2f893ce2b08a064f447bf027801a46d93e24fa82721f793b28ff90ba43da4a64f345271ff889a211800113ecaa206f86d290740432a18c3e2b68d768db8eae02a80428a69379132c6d2380428f31ca6da0eb4043010892e99e828d12ee52225140ab3b598dd027c09e1fb80aa0988b9a027801a0f091a6128a7860cf8443939818502ac09e0068781027c44212e85260278a3a0988b9a00683c20a184ca95a8e8a13e8172a59978602a917513ec01a6069aae5e0409f2e6801a31093b248684fa4f882a28d8825e2a38ece3f98fea87a91b635591762b38d96452893a1f9863e25c809d149c7c21ef8a8e1fd8aae1498baa30f8eae4bc87e68a6a08635e8df24de47f7006840698893b112ec4420068c2e4cc948a51784aa379946a28e947e05c9479110c3c20b491a63b687be37d880611084ba2ea8a9a2bf8c3e3ab87f68db44bb00684aa3b6828665984ba21c939645da1ea1f6829259448732ac8aa25eea93a5f044bb2e68c2e006833e21e8e0e93984b9110cb9a3b6801a10184421f696fa07c8bd1201c01a12a8c2e4cc946a9ee90023ee90f645c8ca251d96fa3a28eae1cc947d1fde0868a6a3a11fccaa205d86de90747cf2b089f11f2c88e61d47c73888e1a93847c32e6801a4e5a3c245d80aa5db47bf0068a2222687ab22380011e4cece238a9a11e3d7923da978d1e0d4863da94891cee0469d88e5d163caae163472f11c93190a7c4760a742d7a0582d5013c46e013472b0068ec51a4c7021a447232fe8a3d190ceb619042cf3b482cd1c2cf1a36b46ffa4d99d51bdc47e7ee46f33ca96b10dfc01a0df46ef220a6711b5cc9a1ce469f2d88a711a4c896904467f11f8c6519be5427ea464b11b9409191c8d610c4643256a20118fcc2e1718632317a4422a993c918cd3ce32897fd188d8363da9831185d25600692dd181d78a0069521178d4da0069601030c17603045db2a8981510ac57a10a42db22b82d9173d5fa00694d1171cb829c645af23296a9169e872606458f30a817e90745432ac8aae5ff45272e1801a51e978260697be2e3a3ed141d0222b5450322a8db1134d13e2f69ec5132c1a29498009127c49e03880e650844bb1f696610ded13e45191124038a362f6837912bc2568dba88912ac2568db8f59127c2de03780e1125c866a47447b0d09529118c2a241640ef57180ed110ce8a3aba64646d44333c4881d10ac5867ed442357d801a53344074ef801a4d343fb4db801a4cf42ff57a801a53142f72019c5900ac332576401300480290b6c8da23595b50a9cdce7c8877679d41e369a99fe65041ab6bc9efa1229e71052deee71282126bf412f566a70659440ef03b9a125e440ef4ab80ed04ad46a2369431041e59689540ef8b695c9030c26698ea3e9005db2a6b8875e00540bf1ed87ed02bc95201a408b083821a6a340670859be5015c8c652f403f6a69ab61559a9d00bd5424d48a9654f401300485561549d61) (ReplayFast.packedGroup 6 0x869a0de155a01115dceda23f45370b087d1118cc26118451f11f9b15121ce5249f444f1e8a2b9112cf22a4041a30ee91c5018c2ae01840fb43e861603e92e6006925903ecf7203e926a010924903ec0fa2e6892e3dc921a99e92da4b4a442068924903ec0fa48c801a48b431f2689bad03ec92e99e8bba03e8c529ef86160c79156006926a4ad92e683ea26245b8d0e18f431f18580420c743cf24680010f1dfae7f18766781435f824a03618a9da90d2c90203b9eed0ced7c65ee893e5ef415f05795b25cb88c65c9415f05788be674415f57988c257641530a8a4c5047d81e006956901bd7ce006953100dc2c22eb8c3e2b6803601ba85a2ff8c0204787d6054889605785a2413415f21687a28c141533578c8e260870e1128ee231ea42a34d411f01b89822b68bae0b0a85a00d8c923238c8aa32811e2ba806e2608c8e3248c8aa3287de2b68bae0b0a85a315803631e8c3e2c587d6057815227382530ee9709057cee237d8e3a9fb870d054cc56396a42a2419a0e9c5411f3158c3e8ca83ce0eea27e33c80c766499ce1d899b101bcbae323809a30f811e0578152031811e30f87d60f18ee2324809a0b08bae2b68f2201b82522108df665785f22dea1c23a642533c88ee23249eb2264995e2de41530478c3e2eb8c8e0268152057e27e8f941533238c7a00d87d61c3a42a11280c63b88c920268c3e3c8806e23b851e264a77234d40c70478c3e1f583c600d8bae2b682c225a8c92026815e1c382523238c7a90a844a3b8889a0ee8f2223b883220b86ba25980c666899924f998f1031cada8e78152031425302682c2226806e0ce415f04787d600d8bae2b682c225a8c8e225874e0749a720ee87a21c08349047c7d600d8bae2b682c225a8ee2324809a0478f8e1f48c562fe8c02112844e07b82521c380460d785ca166815d0d7c7d600d82c23b8811e1f4844a1c38df62b68bae25a85363e3411f1f580361f7811e1c388ee226809d047c0360d788961c089062eb8ada0b0896a1f58c3e0f187de1ec8c563468ee22de8d260268992047931649d830a476928a01092fd0d7c0361c08ee2324809a0b08bae2b6995e2de89920d7a3328fd89050d7c09a0b08ada2eb8ee26578b7a26487de3248252011835e00092760c283e721ea7850bbc88e21d888254a415b566801a52e40372eb8ada0b08c3e1f787d60f1815a3468b0e00da32a0c491824c540370b08ada2eb8ee20568b7a3498d1a5148035056cc3e1f583c61f780363248c8e322809a2eb815a3cf82ee0f99316630a8ca0c4a3e50f9da164c542ef34a8d1e397415b30f87d60f187de8ca83120f9931500dc0368068ee20b08bae2b687d60568b0e1128d1e1ec87a62ff8c022159a0e67c82ee69e9a861219089056c7d61f780368068bae30f815a15d85f66309a160c489d62c545f71f787d64c54577806931630f8f9a630415b00da01a0568aba05680368068c3e17d8f2236e857517dc15a02680362b68bae0b08ee22de89928068c923228c3e870804601b853215d415b0268ada2eb82c2a168ee22de899217d8c9230f8f2e0568ce2870a3962c5415b02680361f58ada2eb82c2a168d1a17d8f2e8068c3e0568f9a9b745f731e8c3e179e32a89383cd00dcdf630f80360268ada2eb82c2a168ee22de899237d8c9230f863217d85e6051881918ccc3e169c7d60f1415b2eb8ada0b0896a0568ee2324a85a2de8c1e8f98992055a395149c77a6f0a3926ca409b09e86428db8c3e0268ada0b08bae1f5852681fa5b6483a7e20ee830a49d81864c584a2010817a611980a0398d3e6ac43e70f998bd027c09e49d45372ff8c3e3d545273158c3e0b083ba9f844ff66498f216199c9132c4ca160857e71644cb70c858a7a344833859bf9107dc3e711856670c435f0d785168c144073028bfe34684390f1cbae3e5a5de9fe83cd0dbcb8a3a482722c6432f39d8535094c27609440ab2ec80a90bbda5669484fd028c0a26f442e73c48ece0bb425f3b08ef106ac1aa0979aea1239e89099cc821d2425f06a84861209b0508cdfda1d7a13d074c03233a409f0278001068d17687a91723ee916e8988332099829a90582e60db413794ca2322bc409f2238009010c1360d581a202781d22eb82320108c56006984e2e58c3e3c8a39e9d48a022888176609a44245c8fba44387ca095a40e87141d3068804200681d108cc04200681a204d92e609781d3610817260941a3010801a4f84137010813600697d1010c1360278c560068f6a0688c3e2eb823207480425f38f229d4832e288a21a06181762ab83c62b080b271f83da4c543c7068809e010801a3da81365f38c3e9d48a2222380020618bae8868c5608c8f220cb8ada0d58c1e188815a0f191da99081ae073a3d2834a3c90f1c6ca252404302781a230f81d20268bae0ae8c5601041d3006809e04d8f6a06882322eb8ada30f8c5630b81d25f384260d58f229d491963078a2245c8a0205d8fba44387ca0958b1624ea1c66084233)) (q (ReplayFast.packedGroup 6 0x6816e21d8b1b3dc85e12c5da0e66f4ae73ff8f092afc7ea1fb83121394ab712c871d229c20e0809aa1087c20a2af40676fc821e01946ef1bb9d7121bcae67a142db0ee82a5057c15e21b82da229816e57043c70f18ab678e87627944ab71d79fd1231cab62314b0f21b815d2becdea39e926e27483a50a9c2a62be4aff1f486261c74afb9ea9df92bdd4ba05b94e5032c0ca96f4af3551883387ba236054424f20c824e1d046ab1e987a21aa4aef20889011accb462da8329106c41a1ac4ae777a875e7c44ab72ada0061d99fcd2adc7761d7a14d231de56783876279841ff7bd9c5207f9d8520dc3563158ae68ae8da220da56522dc16e55248ab567816e59b479f583816e60746ef75a875e75e46c717a862766399661d799ad140d99265b875e66c44af7e19dfe1d99f690e4c6262cf43430d09f9e1619ccd0d0c5561589c810b9c3be62b416f0e4816e0b9834222a801a3dc830a1f7942e2e684ae41c423b0849c1505bc16e181823a00685021f694f1140c23a05b86061f7801a50a82e62198502141c6e64d7423b08e801a498441b1ec86ad0b9c30a0b987de0e4c16e181801a3dc95250b9c2e62ad82e600682f33dc95350b9c2e60d183090b9c2f20b986b6231801a143942a560830a3c9a1ea43587da1bb94f10bcc16e0068f72549801a3dc95863098b8250ba00a3c9826a3a28fea355a39a006830a3a08eda5be42e7181816f00682e63dc830a05b94f60bc87e250b42f30b9830a3dc82f2006850e12ba1b505bc2e63dc801a4d988660b98f7222d801a1b9891e05b850643390de2f2951689883926d89196a25957e9fc95610b9c2f2006886656382e6143952d0e0c34689242f31068f7200693660bc841a22d879e1de90ce898a89606b90de6d8886605b8bca3dc87860e085060e491961b1801a55f46c7006956202c8ac28908ad224297562aba1210bcc41a22d879e1de90ce898a89606b90de6d890d687a886605b8bca3dc86c6141839246582f251694a289094910bccb9a87b820a0bc479f10686e21b1c01a3dc9365106c41a1adc01a563441b3b382ae22d801a21986c6892830a3c783465608aee898a32e482a1cea25879e2f28bda2f781ae1068f6637f86b61afa7d24d790d206e910e55da242047955a2aa817e9ec46b71ab88261ad4aef006a24a0d195824338fe61bb8f2653c87e250a46c73b382ae22d88661b1a7d205b90ce2f7a2628cb920a941a8952b7caa23818d812b5cca6341847e3524abf6869bf207e9ced14ccdb614c4abb5f28ab7006952d2a6e12a80f86268284a8b1bc85292a0e30621688f28ea4a7f736a13a1589cfd1f2e08a1f2856273746f732b89aa1bd4a7b0068f7255c495b5848f7257b453b92b9545112c53a112400b256800929dc53a6dc409f14e809d062c53a062410f14e810d046c11a002488714e888529cc53a80641670598009299c53a4da4a579a68009294e6920024a4b14e9fc1290c53a83f46931a4800928fc53a9234a2b14e9a3114ac53a14a4a2314ea219065c53a0654a1f14ea76d284c53a49346cb14e86c9280c53aa2649f314ea29527ac53a3b2497b14e8979131c53a131440314e840123bc8ee00249e714e92d5277c53a94e49d714ea271273c53aa0849cb6578009271c53a98a41a714e81a5270c53a98449bf14ea53d268e552002499314e9bc9263c53a8bf43df14e83dd212c53a212497714ea2ad25cc53a8a4496f14ea311259c53a86f43f70fd800916fc5be00245d7175800916ac5aa00245b316c8009170c5c2002485314e8851165c596002459f1678009144c512002451b1468009166c59a002440b14e84091c0c702002453314e853114bc53a14b451714580091dec882247450722c850510ada0a10a8779258c60e2cf487754b8716548474f4d287164d346439d2887518fc75e1d3858618f46331908631101cdb616240fb03e8405256c0fa45041db03e81d91f1c0fa1f1410703e810502bc0fa02b411b03e811901ac0fa01a416703e81650ddc0fa0dd494303e8941254c0fa938494f03e9a3d252c0fa8e8494703ea2f924dc0fa68d493303e963124bc0fa428491b03ea409243c0fa29448ef03ea8fd234c0fa24348af03ea385228c0faa32489b03ea2d10b2c0fa0b2489703ea23910ec0fa10e487f03e91fd1fdc0fa40e458b03e8c9d011c0fa011458347287f6160858a71f48779cd8e5d09fc27e0a1809289d487357b801a532486f0b688d2580485721598f918ddc5e70e8636712485715199e1211d4963df481b96588228ae480764299da15a9a1d1ffdfa615f9cd51fde00e15f9d4d132c4ca22847f315285626a8467f26a867d1f2e0f6743854682b479786b9e311dee002682856a84a474f71ca0f615a9d0d1c3e58a99846c37809e121589bfd19bd9de67f98f5190c56a161a13a1d8a0f518cc63221b876218fc56e7374633759856e73f4617808857a72445f79c99cc517ce03e84c95aa84d40ab03e80aa40e45cb19ba5567f145a3) (ReplayFast.packedGroup 6 0xfe82721f793b28ad93cd201c7f212883461f793be4ec8b5e4d4a9420fe47f34f684a24cc87f20d1a36e4ef82565bf88051fcd33246d93da1fc8e8a80288072d7936d1fcd1b64cc87f22198b5e4d499b60fe47ff4f68dee37893ce24c96fa2c493c91fccf4e70d87aa4d4479736d8e5d1dec04249d433b2028339153cc0a2fa8f55127d47e0069425025c09602198ee62e99c212f849a13399a666599c6084849d0f8c3e27e5857e153455b2018856154853e64443e30f8855a153472327b956a05f935d153c3e2730854e71e471b7189c321d89c411beceee718435b0d687fe156854e722405b26a95020168fb11bde1e24978919157db161579b31121c4862b242676bb840a009826519fca66008a8e101fc92635d8ac22ec919201f90aea21461707b9d8117fe42a39745f33888e1a1fd453370d946e7a040af3128ada2e9a7f625a8ede02b88a220544f7359898512ec20a229449f01686f5054cb8e054444737284b9107cf024f043f31c189350b9ce220b943d31b88779087cbf2217421b1559bdd083c4726d1420707c801a12741ff603801a55741f307c8e8d022c1fe0229bda0869d75022c20ea5e406756e9ef676182066c0405700680660159515019c8be23085e1001c06600188a60229ac1019c21e01943cb0f2841e15c8a910f2c41e7ba857e79c42e72628d62111423701094e5071d79205b95d505ad54e010984504ce03e84d85f205f867d012c402133849a1c88f3e0b98466277807a012802228a89be3cc8f4214c84f605a9e4e80f83ca04c9306209a0f684a878a08d89c504ccf3e33b89be28a89de008804a01e840211982e61c8849a1338f323d0853213d816a04c8e7a25b89d21f68a9a7e291d905ac3f228a8f3e26f89de008804a01e840211982e61c8849a1338f323d0853213d8ad686e856205a8132827a022825896e1f686f605d927505ac3f226f8a2a2778022012807a10084660b98f3e1c8849a1338f323d0853213da1ba4c18826071816a1c641c765e997e7919e1679286f22cf85fa14b416b26f8a2a2778022012807a10084660b98f3e1c8849a1338f323d0853213d81c617f8169071c01a0fc8a2a3cf89be2778022012807a10084660b9872212684ce3cc8f4214c84f62b5a1ba17f83d228c913607145ff3cf840227989360c243f326f8a2a2778022012807a10084660b98f3e1c8849a1338f323d0853213d9b7a1fc9ad60fc9b5636f89e624d8e5e389927622b85f709c98a513de1ba17d930620985fe185857a13d9a926aa891636f892227946176ec87966b945ff86e85f620985fe18582122f189621838972439928e41e89161be49731e59e65258de221e5c9161c6cf5a12a8a2222187ed185dd3a7519caa7568cae26a8d061839e9917fc57a17f86161bc852a17e871a74d9ca22cf9d2d1c6c57a25887961c69c19258c71a70849233d68e5e38988ad1e5c5fa15e8b3e700871b3978e2624588ae3d6461715e993a64a98fe258992117fc57a649990264b896264f453310084ce3cf89de008897204c853239744f762c98b630743f363398ca30743d36978b3505ada626998c1d04cc402133849a3cf8466277807a012a1ba28a85f62b587ca9c98132158861632e8a3282783f26d541333cfa1ba28a8ad69c989220f48402133849a11989de01e804a26f87968289b7a80fa13608d813226a80a63418cae2718f9205a871a43984f645445f717d857a1518bd20849b6517dc5f67349ab67519caa75685fe1b2c9aa32b8d067a645f7152861617d9cce6a78b3e1b286f5221cb4ea3347231008cee1f88a729be88860c8840213387e23cf82e6277807a008a1ba3cc8f4229ca42627d9b8a314872230749f727d897e2d8a565221c4021338f3e0b989de01e89be9f286b23cc8f4230780221c8ce6e1c88e5d022da1a02242e73cf82e5214c54a18585f67309cce2589a9d0b9ca2a0b98bca89283b620e98ad0b9c2e62fd888628aa4262148bca2f5c3ba62b4bd3151a726838a02a1bd9b65271c40211989de01ea1ba28a8ad66dea13280fa136029a25e32b89aa05a42e728a84023bf87e22f28e5e27182e52f2c35689249c73068c023038bf620e89c52f1dbb2864a1a21bda075101cd121014bc33aa8e9e3d08f322b599523bf990e6448e5e36da42a14a4ad786e9cea73d8cba277807a6a889be702804a1008466133849a73c9c9626a80a62b591a246b90ee3eb91692efd78a010951d2e4c3ba7a54b5f4f680424d44a632c1832d286ca622864b5b3d28c3e2904b4b80e865a74c4b27898916e40791224498b268d74b471f78bba0a58e8a3a78eae3aa8efe2408b462d280ee3ba8b5a0ee887633f9ea92d6c5be3b983ba7129eaa79f872e7d14b4b2d284520afa2ca0ee83292d2dc3623b4b471f7890203b831a0c4829628b87dea4b8b237c29e7e1d79de122ac01a219a64600a91dd21dcaf622a801a59496c659a42971f6946e70d87e20a589361438e9e3ab815e24187460a19de27c284aa))) (q (q (ReplayFast.packedGroup 6 0x26f8f3e3d082862b68eae3ad8ea61fb87faa42843e08fa36a0918bca2c142479cf8243034926508fc24208f82461f4919a2d9837506ac59214d816e0fe40670348f3e0198e5e3bf80d206a87ea56b841906ac0d239784b656b86ad019cf3e3cc8e8a0348e2638a8e1e1fd88ae0a19abe8b2a60e0c4830e0908a4214385d60d287ea9e481e621d81aa38f8066128434b38a80d211987d60d289021a8a2f10d2e1e603b81e67b3834a6bf9f4a4479d81134c82e36a85b63d189462d98899132d66e00694f1131c0d22b4444b287844a122c82620b883a2a241b336d800a24c81b1103c3327ae440305e8c3a9cca4a624f84d10f8c01a12a42f78329b5e26aa0cd083c20e0bd41f346987ed075caae54f40eb0da81d5038c20607c88064fa801a03a80e1034c0d203d87021c189e90e5c1860e584a1034d416034435b244800100bc02e2d78042094c40e04741d71009351034c0f61c082523938e3a3948002075888214d858e034865619987a60d683e2740884e3d888025f4440305f953d034c0f61c087060349d5271f9ca67528b4a11c91e1034c0d21c083da7199c8211f9a9a4029c31094c0f61c081de49f8252196865e100446f2ee8a029a98329075c1d603d870631e8c8224b8c7e25487e9100db764e241d71c181d61fa43972a58aae10398923db98950d0c426602420f083a07211b9bad083c48a08342f70e59ffd075c0f61c0870610287e60d084020f68002220888e0bb9352552a9ca54f82f63948252075927d100c0f61c087061af84021ea94e5100c01a22094f653894f222e939242b94ed0e5df7211f9b250d0c3420e540d31c180d10e5c0f6000434303d8702220888e55293522ab8aa2605807e15042530ee84c9077c3c213241d7197a641073c82e89241cb08d83b903dc70603d825208d870289288f62f2921619781ce077866a1008c5614d84c640283c20c881d60728342103839635d81850e5c3da8928f2227e8b56a72901a14741d70f68e52395a9ca14741cb1c182521c08bca89284c60f0832223d92160e5900a03d82360f681de075866a1008c5667d852607287ea3bf8efa4b144c79e4971a1f9423708d966d072c0f609487022f28b061f7a24a23d9216197867a100870639385a2a7281c9117c5429e544031c0a24a1c082522f2870603d84c61008662117865e19c86760b48a0225d83d6219a75a88087de1adc3be05a46772f282668928f22218445f1028c7a6bb801e2f299561178676196921628446771ae88f689246631c1867a19d99560ec87ea2dd8ae50efe78a98b92750bdc17e2ab9c7d094c7021c180f609482f60ef83da14d83baa729c32163c17e05d953d0efd66a59b85362bd817259842f71c083820bd4343a638ab260042f709487021c187ea1fe82f68928c3e00d8f221cd892e3d242f70bd87020ee8f3ea7291c50bdc7061fa8ada1c0865a19582f68a78b0a0d0a24a2d98ede3b88eb620e83750bdc7061c087fa2eb87ea5d380363a9858a148a249094c2521c187020ee8dca27080520bd42531c087061028c82280a6a603d865a195a91a0ef8b4e16382521fe458f280a6a63b687e60eea46d14dc7f24f843bf1008a029a9897613183422b987de1f483be96681f26c39af61d99acd0d0c7ea14d87f903dc7061c088ca1ad858e0d083da50588a21988e4239588a64719c327a39e927a1865e1959d7203d9e69198c7061c088ca1ad858e0d083da50588a205b83ba17e91c670c9e8e7a286621968f727a49e7e4dd8d8e46c817e473a64d229c3420ee48a30f6816e3938e5237b8f3e37888a27a18f722568aae4dd48a305b83be20d8f76283483724c87de2b943431c0a9ca1c088ca0f686b6163a24a23d9216197866a07783423c88bca21881ce0068706228891a87983220c3831a2298f3e3d188368e29275228c01a3938e564719c8680383c20c68f726cc82164d9434300680520f0831a0d08e562178f724d98aa255f43433718341147c8a60d0c8a20d085621479f61163c6b600687021c189762808402880853a1c086b63dc88be05b801a2e094da1afa24a55c88f6992858d1adc16e1ad85cd248c26a0a4424b2ee824a1d08746a4b81d23b496f91adc6b61fc94111adc7021c186b60b78bca246cb061f946b71c0a24a3c888f62f29216197886219a801a50a971a1ad88ca1c1900a0c283da00687de548826622e9f726c9847e0399ffe35d9559232c01a1c194f200687069c2455f460870238e866219e8676391852615783da76488ca6cb455f0f6891a11f855e6c89aea90ba249246db1276288cb08288c31fc93e222fc01a4d948a77dfa01611f9b31228dc82719847e00f41cb1fa88fa49d985201081c9217df9a1589c7d03cc9aa46891ae43b8fae540817e03c4857215977657f88ca5e348575dd97cd205c81621599821da99e5215c7561d49971205da7667a875e661480b1fc9365201d332006932d011c0b601147f31fc801a3dc935d1fcc80646d87f24f684a22d79352) (ReplayFast.packedGroup 6 0x72434b001a24a2d1426712b82661dd875e81542677898762786423b04980ed08bd55254788e653040070018bba82187e21f7838208b824a060823a01882665be8b763b4a9ca0ee892e18e846e70c426700688660bf98065df840e604423b1f8801a08d84c608e424b0478042099423b0f6801a1f887de08e40630998b8689280620924267006886660688725e0840e609406300681822a98266108978661088e60184267219827224f837a929424b00695fa60e879e0cc82725a1837d08bc0061f887de488824a1b6822e093c7e2131422f48883da230a9ca08b872205f8039092c3da1f887de131823b230a9ca03a86de08bdc6e0998a02196413305b8b1900eca7a54f40072eea0861f887de70d850e2a786760ae80a200e88fe05283a20c3831a8db821248881323c280062fa8ae221f41330349c361f88b6e3be8e6e3978e2a1a6855e3e59301001c7de1f88bba14386760ae9c36028a0862a7803a23f814a0e8830e8db82120c680d204988c23c28d1635a843a3d28bee04ca852001a5e24b1413335a80d214387e22198a8e38f86ae13a8512162870a1c4813214ea4b245b90b2204822d04cc8665528aba04c8a5d084c01a0108bbe6128aba3f89839052c0d21a286a2397a02e3998efa0d985a22de403b1f7850e19d812670d80a2879830e00e41273c3801a0108bbe61288ce2ae40a32fd812500ec7e21f7850e2ee88c219d80a20ae9c362a7a0868db88c61d1824e17a87420928c823258ed20ec803a009831a20d96fa2de895e06685a23ac814a08487768659d3e4fda19d084dff671e93f67fe414b6c987766ee40a30ae8dca02885be052a2ba084831a01e8c720118895084c23a19e86ba08483491aedbba1d99b8119edd3e1d99d0508edade08e9e41052c30e0c4814919dc7e2230850e1f783ba03b89020929f520899f0a37285be1d9814a0c49de119cc65e79f466b84a9ce684783fe824431f0c79baa86289aa866431f0c79ba626ba18d0c7c9a60c746673a98eb616243eb31483e9198de6a7a887627af465f77887767d4464b22d85cd14fc56a14f9c05158dc021dd9cb1147c16e58545077b8877677443fb7d69c5a7a3872e7ad42171c682166bd9aea1d89b0d0e4cf7222c95150d2e12e1d9a0f104cc01a14194f103ce1ba89283fa0d2882229fa986147813203c9cb673c9cea7399aa20e49c9503cccb6158a726808a09e6d5847e03c413373da1326de8a9a04c434f0ed834e192a759196dcde73f876670246577429c221d99d5d192cb5209f40d7255974203597c90fec34a29f87ca1d983f9191d9b265b876667341fb7109af607e9d7918ec3d613ba249182c7761d89e2d032c0ca2af43df3fd8a726af412f04b816e9c095950bcc43a3d2422f0bc9529081e24a0108aba192833e11e8262010816a2e88f323cf88663a2984a0f78f123b0825e0b48c7647a91fa62990b24828fda3a9a60209091da19188d6a3b8f6660b8dfe182863a02b8e5e39684a251b8a8e081822d192c0422ae833e11e826205a8ba28928f323cf88663a287fa87c984a3588ec20978c7647a91ee62990b23ee88ae4b281629a084ea192447b5078042520402b11e833e00a447b11e94c1192c64614491d917fc16a57f45b71e09481168c0ce26e8a6a26545937d29eaa79f9f4e6bf8cb6192415787081568b042c70b182ba43f458f09c9839155c01a05b94d63dd85cd152dbce0ee44db13687e9151d822006956d11dc3320db43fb86b9e290d2e1ba012834a0fea1ae152a49a751882274e8602a619ab61479caa11d86ca756854313389f1147c7a612682650fec04a0d2a1ba7349cda701876672e8822a6183fa27c82661e988510fec4ce12688510d2c54615e8349082d12e0828586217434b83a83fa78ca1ba8358cc2280a1ba835a9860d29b650fee1ba8358cc21d9a0aea619b660d289f2099a0e21e187a61cfa02a43a8d0611f928e9b8434b11984ce126a0e280a80f326a8d0603c8d49086c556701420b71f9d4e1559cc9003ca8e08291c67ef800e0869bf5055c15689442473ad8ea600d8589019c34a006824608f8f3e3a28256892a78603483760fe984614785ce23e82d201987d610f82860d3a31e3ad8ea625285127e24067095823e091834a0fea24a006a7863a28376611851e173984a3b080d21fea8628df93160c48942019a4ba60e868230d9b1a44e451f006984a3c4833e3cf8f32219a83291894821f5a86201984ea144881e42e90f6814983a00d88ad019c0d23cf80650fec0d2006a7863cf88660108c2e0fe8f6a3c495fe2368a0a0e28ffa3ee8b2e2ce920a45c8f663178dfe2f343fb01080d20068f3e2198e8a178984e5b78b9622a8a8e61e8e663ad8ea690a4377006a78621983de010878e0dd80ee3da92a617843df00688665e2984a8ff87161df90b90ddc04200695fe5e388564a9434b0919275019c0668b042473cf8e9e3aa8efe090c0d217f423f08f830e14389be3cf8242143806605183dd08fc50e)) (q (ReplayFast.packedGroup 6 0x30828213083c203082827e0a1ba880927620b80c20f58826006812e1fa849a9e2801a219827298b9c0e7059c021e2978d04bc01a20b80c20a08542195a9861f5a78a4c5818a09c80d26a4848e19640c3030850e06192760c2818204e87d64c583da04b830e8caa78a09c814ba729bfd04bc50e49d8186060882e04b413b49d850e061818220b83c204bc71a37e82a5031ce6e3998e9610140c300c80c214388261fa87ee031812e2af830e0c4898e3768dfa06a412f20e882e209a32a23183c624592769e2827204b91da0b682ba87983b21a092a904bc61a183861e099884a2639d6d031c83e04b80d203185ba2d6412f20b88668ca82da49d830a0daa78aa478169031c83e20b88260c38dda04b8daa3d18a6600880c6a4d852904bc55603a84ed030c032136850e20f882e00c87ea1fb80c2148806334e8d6235f8d7249d830a16292c29e28e863af8c7605a806207f40c314389e620b88261fa84b649d91da3588d72134818606080c237e88c60f1860e09940c310a8632719860e71b409300190c100cc032024a24a70d8eae30f8f4a3c680c23b6887e26d40c3001803205287e5024c09228e8033001809200c812e0108866030983a30d8236010847a0f0853638387e60cf8301030c032024812e010983a001886611e85361f68bbe08482a2030850d04bc12e04a8032001809211e85365528c262e387da54781d620c412f00c954a04a80063d6809211e828608d83c214d892203787e63fa9ace3b68d5604882b21cc40330018286006812a04c826a04b922200680060f0880a1b987e600c9dd504bc00604b8133006942a3dc942d04bc01a04a8b8e09a87da35e801a219812e3098f72549846205488323a28fea87a8a8e35590d68e681321af80d20e4891d04cce6e39a8d9e37b89325be8e8104bc7da006958e54888ba0548ece3f9a1ea8cb90d66c28aba14383d24d7412b14e9581024c12e024822e00182860ed812a14383da04e864a04c8f5a7728f9637289c27799bfa77c8a3200e413b00182860f89dca1f98dca27080321209df104bc09208b800621984ca0568af604c966a66d943d04ac09208b8006219812a132815a2bd812e30b8132a3d943d04ac092001886609f801a0f8812a2ae946a09b95d904ac006024827e006886604a984a52085ce2e7983904ac00602482860ed822e07d8032775a24a70d9df265a996209f801a00a886630b83723fe90023eea26242c90f645c8296127948a50c812a2e0a39a92c8f1203f843228990ca04e8d9249c8a4624a429730b801a2198e0e14d427f19281323d6941e55494c25bf9529024c14a8db80060ed838270da67a1f98f96024422f09f864a00182860ed87da04c84aa07d850e89287da001864a0a183b614e813250794c208ba3764af9de23a2a1ea2099176311953ea5987fd09fc0060ed814a0a183e21f6996665b81f63c8824a1438f3e3d083f20d2424b07d87920928182089e9ca6fe41f703b8902778414b0898d7a05280060f0414b315838270d8baa0018a3a8db8eae30f827e3c2a0860b1a59607d814a15d42270e080060ed82962eaa0861f68d7a0b3a36e0d1a28e86c80ee2408336089434b1228c450c0d1a62ae42cb02382890a3dd4a11c9c7d080c79617b41fb12f84c5045d0323fd86d61fb404f1f68033007a24a70d80060f080320b4804e1e88afa02883a5013c01e00c88c20b48c5600183c28929c3616f80921668ee63b68eea18982a687c8f023d08f320348b7a1c78afe0fe80ce0e786ee013864e21b820270c9c421d79bf9013c6ee07e804e79a9e8a79b9c326ba847e3419049013c75e6b39dd20139dcd033c69e0e8403300183c2007a24a70d85be024803289285be03489060578b2100cc00600783c28929c3616f80928db80ce3a2887687c87a61e8a2b200c802604580d2057820d033e24a70d85be02482a61e88672034815d024ceda00182863fd8ada2eaa67a3ab8c3e0248f0a97480c63d28cd20b28d1a10e401f131850d001c0061f887de3bf80ce3728f9633b840a8d5a7fa0a09c3600780220a383023ab8e9e0498212397864223b85f21b388fe07a835e19a43030d2828f00180ce33b87e2102850d033c28e0c09c360018efe03380d28b08e5e1448e261fd41cb7009c661d79c99033c3020018efe1f787e22ee850e0d2812623f82ba0d9a3ce03383a60c6820e07240cf0c0850e0d282ba3159c360018efe3bd8bba30383522de80ce07a85f20fa8e590d9c2ba315938a0eb8c0e0c681ca1c7820d0a3c3020a3850e0d2428f0c0850e0c083663b99c360018efe39782ba1f780062ee8eaa3a785f290a88fe0a38c7286a83290d9c3023b980063bf87de1f8831a3aa8e9e70d88ee1ce837d0c0e9ca0de83ba00187e213183660de831a0c08efe3bd87de2ee8c562de87260dfd182072437b0018f3e1f884c6499837a0018e9e3aa8f3e3d087e21318efe7b799aa09084490dec7e21318006a7283673cf866e078858615b8bc1072c45a) (ReplayFast.packedGroup 6 0xc2816a0f0a78637f80420cf984a0318ec23c4908662986060b4808a3d9889e03583a63898e1e30688ad022c8661ef9211017cc56008830a0179c361438e5e39b927605aa78637f80420cf984a42186061f59316031a78a2b68c3e2eb85a6026a2c2022871e460910a0c681428bc408b3878089031dc36008886698b92fa0f5818d022c942062405f0c2805e0ae84a2315802249da24a05d806a9e28ada2eba9ca9a08f3e8ca830e9529b4e46980c901ac16a1259275017c30a21983d629c86b5008c866008850e031800649d830a9e1833e01782ba010816a612806a0548dfe36d815642186068dea78a091830e8ca406b0318006008830a017816a49d80426128ec203e82ba0609c3616c859a34e8c761faa78a30f8bae00d8cd210e8d8601a88ae60b851236d818612891da05e8e061b49cf9017c0c600180220c2927670d859a05180da0c483260178d3a0228e662a389e2061814e9e2827226c8341053cc3e2dc408b0178146031831a008800614385b2166923a38f808a128405f008859a70d8e6e2a3815236d814601780c60c183260c4831a03e80061fa830a49d8182143828212886c60539a16067868e38a8e267c78b7a1eb86ee0b68b223a28246479a78a06e82726d485cd067c146031831a0018022143859a241815e4769d827aa86127bb414f9b086866674147008850e16c859a051815248e8125051c0221439c3616c859a0ee81aa053923a399819e0518ac235b8d5e07981ee10ea2ca14488ad051c0c600180220a0819e0c5850e16685b20ee81aa48e814603e87ea0b0878634e92760c2a7860cf9c362198fce9bfa27ea4f868a01987d23af8ee2a5aa2769e28c7661395fe07f88da16492ed067c0221669c3614385b20ee81aa48e8e6605180fa03180060a087ea0c2a78649d88665c28b7e2eb89da9e2a6fe30d8272a4f868a2218712426a55a61395fe3a288da19c418b091a329051c02203e85b21668492049c3ba06a40fb03180060c2818a00880c6001816a0ae850e70d859a13a886649da786010833e61281460498bbe10ca352963908642e8b2e9e28dfe4538c3e2eb815233580fa34e8f4a3a2825d062c0c6001802214384ea219818a9e1819e17398468f187d6181419f062802214380c6001a78613a88660678f6a178a3c61f581c5067c18a008850e03180069e184ea219984e57f8f1216b87d65e3418b0318006155418303180064c5415748e83ae1a3a221051c7d6031c022051803203185b249d830a11e826206183c295c8535051c02200c80c614382823fd8146019a2060548d3a49d830a08141530089c361668e5d051c0220a18c3e2b68ff60318c561439c360288a621fb40c7008850e0a09c3616683b60318ff60a183622b68c3e00c85561fe87ee119878605185fa144806610f8f4a3c6a27e1988b2a10b8cf63188c6e341894a3e08d727d641472418b160cb40c700c81460558e7a008850e05487a215587fa0ed9c36166927616da78603182622a39de28f0a8321734157008850e05181521e885561fe84661e987860ed828270d859a19c927605785b617e826277e9dce7759df27728cc69b1842d054c0321fb41470089c360ed850e0a086c616685020a98f423cc81563a288660518db68818032155927616da786389a7c222b98a5051c02270d83b6166803215587fa49d85b6397826213884b67739ace775829e77d412f3158905030dc4a70f861a6f6409763998f61d7991501edbde6f5875e6fa402304ba24a01e809603da24a20f883a27980c22778cee008852e32580323ae8f428858a75030c9e6892883e20e80963d0803288580c205184de909a5b606740c389280323d089e620f883a054a39e122a42614b9abe030815b17d9275054cc560ee84fd030d8e6662858665c40978928096012a9ca3cf80c2078866e161856e64340c30258f3e2098f4220f80c2056815200c8096012a9ca0308066476995a681994a1619a89056c15a025803220980c28a7804a0608b6a9b080661f4a6be2af41830258f4220f8152030415b0258f4220f80c22d9815308f8489030c0c204ec03213040c3892a9ca025804a03081ce04e9c6e3cf9bfe63d882620e883e10a89163d0848a1bc803249d8272098a78a16d8eb63a98666091824235887e904ec1ce025804aa72812e18f870d04bcf3e02540c3025804aa7280c263e991215b8f3e65140c302580c2161856a3cf9a6d030c09601299e215e8f3e6804097892807b00c812e030828220f883a20b813a27389c2275867e3d1802201e809615081521aca46e5698c1e8b189469708a1a28f415320b80c204b813a0a089ce27589c201e80963d18ce636a87ee1cd858a19182e68b1413b04e80c2130828104ec0c20a0883e3d28c3e7e0812e86e882e150813a19586fa337989d04ec0c20a09f82150883e3d28c3e04b88260958a0202382861f586f671586fa627818649d830a61398465e3a2b657f412f0308282209812e25983de14b830e0d3412f)))) (q (q (q (ReplayFast.packedGroup 6 0x3ea78a4c58c363a4a62e1f5a55a0dd8712143806a154818a3cf819d00dc00e21983ba00d804e00c92760c2804205a850ea478aba9e2833e30f83c294a84a224e82ba01c809201980623c5818501cc0320c2886601392760ee816aa47a78a30f800e0f0a52a01080361438aba6129c36008946e1f5a6820178606321879a421406700c830a0ee9276010980a0f082ba219804e05aa91e9e2800e0c8974e1288ada00d8c56007823681f80e634f805e3b99ab1018c0320c2927602b81860e5a5da60b404f0ee88c200c92760c2804205e981d00dc13a0038022013a9ca01880366ff83da0fb8032008800e7019bfe0079a924c58f3e3948e3a39384a61589c1e70a904270840631b081561618219013c3ba00380128db877a00d80f600380128db91da018804e0ee80220f092760c2a24a23084c605d984a12987d65e288e261488220e6a626072807a18a818d018c032018403700c802200d804e9a080633cf805300392760c28012098a32a16d404f0ee8c56003803249d830a89280120988f222b68c3e06085b500dc3ba00380222198c5a00d816200c92760c28f3e010816a3d1850a13c403768e853e4a8401300c8159003c0129cf80360039c36008a9ca53e403700385d203d800e38e80360039c36008803247684c218d403700380f63cf801270d81c6242804e1308719004c03e004800e70d80328928dda07c40130039c3600780328928bca0c280be37b8de223c882223d882a3cf8f4613080921fb80620c3806a9e285e601780ce394a2cd003c25600c92760c2800e143a786128803e00480360148c2e30e879d014c0320c29276143a7860cf8866008a7ba3fea2624828052173984aa0c8f5e5118ec23c48f660e38f1e1818dfe06b80d210640532e5844100dc33e0078866611984e57f8c2e2368a0a3d7838a3fe8fba4768b2e89891720348c5e0e381ae56e401300f803212892760c2800e143a7860cf816a00d801100fc30e0f040372198c3e00d401300c800e0c2850e9e1927605a84a20cf886600480379e292fa05e8185004c032003803e51b87fa0c593160249276010850e03d80d63b984a2004801e2b6827a09d80361c7805208387a20198c1a3cc843a01c82162a181da2b18525019c032003803e51b87fa2b6801202480f60c5871e49d804214380d6007931600d805208387ba42982fa00888ae0338c163708e463868396149405309d827a0088e423958cd210e8d863d288ae8d38dc228588d100fc0320c2816a49d800e143a7860cf825601780c69e28c3e00f80920dd8d6235c8e8a0bc403f00c9276003850e008a682020816209582d2014803e4848fba4b2405323e810500fc0320c2a78649d8042612816a3b091daa3b982e922a1a9004c00e1438c562a7a73e019812e2c5400f003803249d802212883c2a7281760149c59003c022003a9ca068400f0c380222f2a2f2003a68202081a5003e24a0c380320c29276010984a5c68f1e2f2a1e68bc801e00884a2a72817601a803e9e2800e09e827608281da391982e3818011007c01e0c480322c080a200780322c083120089c3601d8992156407700c8de237b8f463cd8f3e00783121fe87ee01d81161bf82e6162407322583a21ed88fd011c90605781c2185401f00c807249d84d600784a21fe831a03d8fb6061817a01189060579c49011c03201c9276128818605e84d6007830a9e1833e1fe83260c1831a03d80463d093160248fb62198c5605a8afa4be80969e2999e0538eb694a81ca02b82d699b83960a3407300880463cfa68240280723cc8f42022850e501819a8ac85021b1a1c1028d2760c280229a08162036886636985b5022c0220118f3e4029edd011c0462198032128808a13580f61fe801e476a32a0c292769e1a78a30d82723a48f5e17f408b022900a0088d4d022c03240280da008886670d80a2143a6822a7830a49d82da05885ea0718da619c85b603b815e0c987ae1e986aa38a80ba9b286a5011d00a008808a06a80a21728bca89291a6206809201184e207940a370d80229a081d602484e202881e2079c3aa0e8909e02f41e30089c3699fa681075c2d202881ba0e9844e01141ab02284d602482d21319c3602881aa0e941bb02883a1022c1ba3ed80224c482a60718089073c0c603241c71e88aed022c08a02484b200c81c5022c7a607180061f6812235d8089071dc36008830a2e485061979f027af9f5e180846a32f8ff106ec02206ea6821729c3506ec2a6135809213187a203d850e2e4815e19741ab1e882a5050dabe86a40cb15580ca050989e60887c207f419f008875e1619e31063c02271a875e701418b0089e021829e35060c97a94a415778c855270941536128ec22eb8bb6602a78a34f8c75051e2aa87d41436118006520413f0c88f021fe40bf0ae80bd03ec01a010858d032d4d605b954d011c07204f8045026c62e0ff40931f980061fa408b001940e024405f017808a89283c207c408b01784a270d850e3979276) (ReplayFast.packedGroup 6 0x96806e2ab854501bc06e5d1816a57f954e0cc825a30b80b200888ea61340b3151954e05a95fe0cc825a30b806e5d181b60e180fe3f4817a521822a1b480b203c40ff01b974605a95fe06d825a553814629685468f48b2618780fd051d57a006983101bc002051806e05bc87a49d4147052809e66e87921a4888a6e18145052cc3e0278889018c06255040670108ab9008c16e052842654e81825df80660bf80aa5cc814aa2d90168d28fba23782ae03198061719ef200890525ee8e8a1e4418302a953a01982fe21180c660187de7c3947505bc14a3dc801a558414b05b9809049c04e8ac40f311680f250f823656694e613296764c580c659a8272598a2b61f7818103cd31653984ca03c9662031807e59a902e59740f3599823656694e61328c2e0cc937e0a68aa258ba495036d742010950902ac0da35680aa049800222380f1049c1260368d5a02a818a03c41270368d7654f953a5528002031813655140f30349c360698125036c0f203480aa000802222080da48883daa7280ea6908535036c00202a80d206782ee22083461f687e212a8286036856615c8149036de061d4876e15f9e3a79480da065a3a9067cd7a03cdc3603480f102ac19e03480aa03cc1a239740ab06780aa0348d7a35680f2069c51203341a33898e1e03340ef03b80f23c2419f70d80aba61a1ba06789c29488ce62738d7a0318de21f88932008800204a888254f8f5a03a98e670698ea24f953a5bea59a02a419f00383f2030419b0948aae176419306387521da84727c5a34277b418f79a87521da9ea28d09dcd062c882000404b6e0a1428519d06812a14a28c8049060d4e2006964505fc2c20ad8749029d53e010811d012c0a601241778499b6e26aa11d05bc01a556413704d87722c440070018485059c006080415f001854d056c0060d641570018815054c0061a5414f00181dd01fc00601f4147001821d04ec006292409f001809d04bc0062684127001918d045c0060f34107001858103ec0061f140f7001816503cc00629540ef0018a51036c00644140d7001a305033c00625440cb0019b75031c00642b40c300189e902fc0064a540bb00189c902dc00680e40af0019f05028c0069424097001a371024c0063d5408b001927d020c00679e407b0019ddd01dc00621640730019f3d01ac0067464067602804254e4063006804260b405f1ca8b0d016c0060168232796405b0169e0e1d59fcd016c76a95b4053576887a530404f0018f220d58a81012c47e0164047001a96202d963a49f403702da65a07a4033001a835008c0061ea401f00183ba0f240130018415000c006000400f3d3800700c84a2003800670da1ba273801e012a2026298186948817e750800670d818605f800e86e89ce007804a880a5221b8a78a49d801205c9c2e3a49845001c032001801e003803693d805d001c0320088006173816e192801e003803693d8e5e39b85d6611850e014804e0198045014c64a17383322cc4047003803693d8045001c02201480061439276007800e00da4f63978e6e1758062019ca6e38a81860ee88c2476890605e80c1018c0220148006155850e00a9276007800e00da4f63978dfe2198046188a78a230a37a29695fd014c01e003803693d8e6e2a3802200c855649d85b6143a3c29e1403700c801e0148e5e39b800e00885d600d80620118a6e04940470188022143830a0078e5e39b83ba0118e2638788ae10e8a862b14063007805d00dc02200d4053008806200dc05200d4063018800e1338ea6064800d018c022019806200dc55600385d6007886649d80129e280361438ace30d95fe01b984e61182e23138a0a3c488da0e28ffa3ee8b3a0aaa26242c920a43291720e3881e3d98a4e92c84ba3f2406701480630038cda30fa8aa3d28b423588439014c30a00d8169013c51e60e4023013801e003854201280228928f223d28c3e03c8286001805e2f5404f21a800d00dc00e0f588660ef401f00381fa16f400f00d800e007886600c92760c2804e01982de01493165c28bae2eda78a0189c360f6a62e032406300c8066003803600780525c28bae004804e01880f601c850e0578906778406300c830a019800e00d801e014970a2eba78a0048bb60b7804e49d8022316850e00a81cd014c022119806a70d946e9a08062019803200d800e00780120148c3e2eb8f3201e832901ac0660138036003801e008a24a3c8806a01d801230f8bae0ca81a201ecbae96d890d01dc06a01cc0360038022311406b01987d6013803249d80360038f3e014a32a092406700c830a49d803600380221fe85b611982627729dd20188552089406300380360089dd2772801e6b39c3677c899e32f8145013c0320c2927600d800e008804205a804e1fe87ee0b491a68928aba70d946e0cfa682031a78a30f806206ea5f22c7406300c804e1fe80361fb91a6892946e0c292760818d3a017404f00c830a05a92760108036003801e21982ba0ca8b7e2eb8152)) (q (ReplayFast.packedGroup 6 0x18012501a60e978801602a88c2009803a029973609c83baa07895a00bc1b675a40272e08006006888a308801602a88c22ab8172554950a009807e5508a0644a8add009c02e000400700680c60058002223954a551800600e401b230801a008800205298a649d81862aa8272100401b230927601b800205298a6814913e4448fda44c911a00d809e2228bee09c801a0c280266128ec22e1818605e836e00f8bda38280da28d893aa02982e0108d3a9854043908a4461f3401b01b830a009984a3b0800205298a649d81862a380b2024809e09ca052006913e45193163f68fa631d8d3a39b88c20e586be05e829225fa42216d81ae088a2cd009c1860098aae2304027000927605298a601b8b8a2e18026317403f60e811e11d95f900dc30a9e1816e0004007001802f04d8021005c0022209c3600b80d2005830a004859e00da3d600c40370058002220802e0c280120319c3616785c2050800e056805a0ee9406049403300388fe2429406013402f0c28036000888200f802e70d803100bc02e02a80022209c36004873a111801d00fc0161f883c100dd00a005402f0c28016000815a04580aa1f787da03c802e402803600f80c60a1403f00fa12e79487a2a53403f1d6877279087a278e40371f6813e3bfa82e46098be1ec9a521c7402f0008882004401700088820568116005830a00d802e00440370008882005830a056803e00d85c2004403f00088820c280161f78012031a7d500dc0ae1e89e7e1da9de100bc7867bb87a21ec9ee67a787561d4875a7759e727c082ca16aa5224bd9efa7b09efe6bc8d92329889210d40170c28116000888200b946e005849a7a783f60a29efa34184663ba801216aa5227b09efe3648ca642d8dd100bc0160008882056811600b9eee1f987ea2ee80aa24288fe0ae9b4e004808616aa4ea1048c7e17780aa03b8e5e97991b900bc016000888217080121fa40170008882056811600f946e03487ea00d87e603c802e00580a21e49b4900bc02e3bf81927a2998e79f847e24288fe6ba82ba0d583120e880ae8ea81d2107a95100fde721db876a1d49f02775a3427b940371fa87261f980aa2ee84528f384560afa3fa3b5880d00bc18e79a876e7af402745c8d56814401f46084e603c401b51ba4c9005c01601c80821dd8079005c0167a5877277240171db876a77e40130059c360038eae02a80ba0a180120f0801a6fe9df2659801e6b3812228b899a2ec8d767728ab677b82ea773401f65980f20388bb235d9dee11f871e773401b3d683e204c826a04a401370d800e3ab8d7a14c946e0598e6e17c80be03380124bd8ac6915a955005dc3600587e22ee800e3aa8e9e02a8092009801a3bd80321f7801e3e584f6696843a1fd81660518e46370401f03c9c3600380ca02e812e022803600789fe1c78aea055401f007800a260955634d402770d80161f880f200380aa28b808a0098d7601f87de040810a58ea7224028306046a3fa00080560649e7d009dc360038a2e00b401b00887e22ee82de70d800e3aa80aa03280ba3bd80321f780160108f96104815e009871e8ea801a00f80d5006c01a1b380f21ca88fe0c781760128e46051874e0bd80e66ed9bb26aa9ba60269b45010dc361f780320038ef61f880aa022803e1ba9c3602287de00c800e3bd87e202a80f2005801e00fdc360448bea0038eaa3a7800a2ee80aa03280ba00d809624282ba2de81b2262941900de1b2010401f1ca88fe083401714d87e203c8bba70d800e3aa8e9e02a80ca02e8016022801e00880e600b80363bd80321f78042055a81a00f4043a4b884205f874aa2f80f60ca8b7a262a952152403f0549b3e6c787566b440371f8801670d801e00b80f214d8022039800e3ab8e9e02aa2ca00c87de00fa1b211481526cf9ae900bdc360038eae0748e6270d800e1f7900a8ea80ad007c53603c9c3600380aa0328d7601f87de007a722011831200b900a00081c20649d71007c07e14d80f21f78eae02a801e8d0a2ca45e84520549b3e0be803e0e881c275c401f2ee802e0ee832a37a80ad005c7e214d9c360038eaaa18841228b80320058f96966802e0ee9241005cbba70d800e1f8a86228b8eaa10480261f7a3aa00c80ba05780aa1c780f20b785363ab80ca008a2e611780e60058ac603e8e5e0008146035823a23f9ba66d7833a012400701f8536066a9ca03a8006030813a1f8808e12a83c26fe400702a800600d801e053824e02f401f02a80c614d8a663949abe00b801d00dd93264d9c7e01a8106043876e3ce9d55001c00602d402f02a80da01f806206f802e1f687de03c847a0f084aa0379d6a00d9acd00bc07e01880aa03681be05a8e062ef88e201087e203c865241d8fa2029802e95f40431f984660f0847a2ef807e35d899a0318eea12a9dee35491aa4568f7a00b80422e6a94a2bc416b5548042612414b0c2927605283e5051c4c616540ff70d80c9024cbee304809101bc30a01b93dd02cc09e70d406f) (ReplayFast.packedGroup 3 0x70d800e3a2801205888c201f95422a884faa3480f21f8941d009c00a007800670d800e3a2801a004816200580aa2308002017805200a8026554954a5428c269ac88ea550807e008402721e82722ae873288aa6b5007c01a0318016000812a21e97c5002c00670d800e03f801a00480c600580aa2308f22501800a01d804e00c801e57d87de04a981a60e973e0cc81b63f4849d007c01a00180125019c36003800a01380c6983a5e200580aa009954a09c802d002dc360038e9e3aa801214685167e0859e002894e960801e34a8e5d00bcf1e23083baa07802e57e402700680c6))) (q (ReplayFast.packedGroup 1 0x800a009800621e8065001c016002801e000954a001802204d8039001c00a00780165528b82309801a02a80260368006) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1848:=zu 35 0 [33,39,43] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  intro h16 h26 h64 h72 h78 h81 h90 h92 h96 h102 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34813 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 13 2 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z928,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u72 72) u127 127),Z928,Z928⟩,⟨Z1467,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1467,Z1467⟩,⟨bk109.2.1.1.1.2,(zp false [5,9,18] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z176,(zb 34 5 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z176⟩,⟨Z1065,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),Z1065,Z1065⟩,⟨(R (R Z1621 u96 96) u127 127),(zp false [5,18] [46] 0 1 (by decide)),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨bk49.2.1.2.1.1,(zp false [5,24,29] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z357,(m.conC 1 (by decide)),Z357,Z357⟩,⟨Z1150,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1150,Z1150⟩,⟨Z1890,(zp false [17,53] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2801,(zp false [9,17,20] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [37,47] [32] 0 1 (by decide)) u102 102) u112 112),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u120 Z1231 120),(R (R (zp true [21,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2196,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2196,Z2196⟩,⟨(R u92 Z3094 92),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 2 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z969,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z969,Z969⟩,⟨Z1503,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u96 96) u127 127),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 41 4 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1097,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1097,Z1097⟩,⟨Z1749,(zp false [5,53] [40] 1 0 (by decide)),Z1749,Z1749⟩,⟨(R Z2649 u56 56),(zp false [5,33,39] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1166,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1166,Z1166⟩,⟨Z1996,(zp false [20,54] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2873 120),(zp false [9,23,30] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u72 72) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 Z3203 126),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 2 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1001,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1001,Z1001⟩,⟨(R u26 Z1530 26),(R (R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u112 112) u127 127),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z267,(m.conC 10 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z267⟩,⟨Z1113,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1113,Z1113⟩,⟨bk107.1.1.2.2.1.2,(zp false [9,24] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2674,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2674,Z2674⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1186,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Z1186,Z1186⟩,⟨Z2046,(zp false [29,53] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z724,(R (zp true [7,19,38] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,24,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3318,(zp false [17,18,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 29 0 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1027,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1027,Z1027⟩,⟨Z1581,(zp false [3,18] [46] 0 1 (by decide)),Z1581,Z1581⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z320,(zb 53 4 (by decide)),Z320,Z320⟩,⟨Z1133,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1133,Z1133⟩,⟨Z1873,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨Z2731,(zp false [6,29,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1202,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1202,Z1202⟩,⟨(R u120 Z2081 120),(zp false [3,6,23] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u112 112),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1395 92),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3380,(zp false [17,23,53] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 14 0 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨(R (R Z933 u81 81) u90 90),(R (R (R (zp true [7,47,62] [] 0 0 (by decide)) u72 72) u112 112) u127 127),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1487,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u96 96) u127 127),Z1487,Z1487⟩,⟨bk109.1.2.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 37 3 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z187⟩,⟨Z1072,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1072,Z1072⟩,⟨(R u64 Z1629 64),(zp false [5,23] [46] 0 1 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z365,(zb 62 1 (by decide)),Z365,Z365⟩,⟨Z1154,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1154,Z1154⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2811 u56 56),(zp false [9,17,53] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1254,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1254,Z1254⟩,⟨Z2202,(zp false [3,17,18] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 0 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z983 u81 81),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1514,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1514,Z1514⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 3 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1101,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96) u127 127),Z1101,Z1101⟩,⟨Z1771,(zp false [6,20] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨(R Z2653 u56 56),(zp false [5,39,54] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z455,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨Z1173,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1173,Z1173⟩,⟨Z2018,(zp false [23,30] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2882 120),(zp false [9,23,57] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u72 72) u78 78) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u26 Z1312 26),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 25 1 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z1014 u28 28),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1543 u62 62),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z273,(zb 48 2 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),Z273⟩,⟨Z1121,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),Z1121,Z1121⟩,⟨bk107.1.2.1.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,17,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [21,37] [32] 0 0 (by decide)) u102 102),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1190,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1190,Z1190⟩,⟨Z2051,(zp false [3,5,9] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u26 Z2962 26),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1382 u28 28),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3325,(zp false [17,20,29] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1031,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1031,Z1031⟩,⟨Z1586,(zp false [3,29] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z341,(zb 54 2 (by decide)),Z341,Z341⟩,⟨Z1137,(zp true [14,26,59] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1877,(zp false [17,18] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1207,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,9,17] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1412,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1412,Z1412⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3392,(zp false [17,24,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 4 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z944,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z944,Z944⟩,⟨Z1493,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),Z1493,Z1493⟩,⟨Z2329,(zp false [5,9,51] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨(R Z192 u72 72),(zb 38 3 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),(R Z192 u72 72)⟩,⟨Z1083,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1083,Z1083⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,30] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [7,47] [32] 0 0 (by decide)) u72 72) u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1158,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1158,Z1158⟩,⟨Z1950,(zp false [20,24] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨(R u120 Z2819 120),(zp false [9,18,53] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u26 Z1261 26),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 5 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z988 u81 81),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1518,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z1518,Z1518⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z247,(zb 44 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z247⟩,⟨Z1105,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z1105,Z1105⟩,⟨(R Z1779 u102 102),(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2661 120),(zp false [5,53,54] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u26 Z471 26),(zp true [14,22] [32] 0 1 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1178,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1178,Z1178⟩,⟨Z2025,(zp false [23,51] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u120 Z2889 120),(zp false [9,30,57] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u26 Z1316 26),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3220 64),(zp false [17,18,20] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1019,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z1019,Z1019⟩,⟨Z1573,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1573,Z1573⟩,⟨Z2522,(zp false [5,18,30] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(zb 51 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1125,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1125,Z1125⟩,⟨Z1849,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1849,Z1849⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1194,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1194,Z1194⟩,⟨Z2058,(zp false [3,5,23] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2975,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2975,Z2975⟩⟩,⟨⟨Z772,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u72 72) u96 96),Z772,Z772⟩,⟨(R u92 Z1387 92),(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.2.1.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3337,(zp false [17,20,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z159,(zb 31 5 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z159⟩,⟨(R u92 Z1035 92),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1590,(zp false [3,51] [46] 0 1 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 57 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1142,(zp true [14,28,59] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z1882,(zp false [17,23] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1215,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1215,Z1215⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z896,(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u72 72) u96 96) u127 127),Z896,Z896⟩,⟨(R u92 Z1459 92),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 Z2312 45),(zp false [5,6,20] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3401,(zp false [17,29,39] [] 0 0 (by decide)),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 4 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z959,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z959,Z959⟩,⟨Z1498,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1498,Z1498⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R Z1093 u81 81),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,30,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1162,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1162,Z1162⟩,⟨Z1962,(zp false [20,33] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2867 120),(zp false [9,20,53] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u72 72) u96 96),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1292,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1292,Z1292⟩,⟨bk43.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u126 Z3191 126),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 22 2 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z993,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z993,Z993⟩,⟨Z1522,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u102 102) u127 127),Z1522,Z1522⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z258,(zb 47 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z258⟩,⟨Z1109,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102) u127 127),Z1109,Z1109⟩,⟨Z1784,(zp false [9,17] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u120 Z2667 120),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u26 Z478 26),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1182,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1182,Z1182⟩,⟨Z2035,(zp false [23,54] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨Z2893,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u72 72) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u26 Z1326 26),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3274 64),(zp false [17,18,30] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 28 0 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R u92 Z1023 92),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1577,(zp false [3,5] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.1.2.1,(zp false [5,18,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z306,(zb 51 5 (by decide)),Z306,Z306⟩,⟨Z1129,(zp true [14,22,28] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1863,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1198,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1198,Z1198⟩,⟨Z2067,(zp false [3,5,51] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2986,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩,⟨⟨Z776,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u72 72) u96 96),Z776,Z776⟩,⟨(R u92 Z1391 92),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,30,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3359,(zp false [17,23,29] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,(zb 33 2 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z164⟩,⟨Z1045,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1045,Z1045⟩,⟨Z1610,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1610,Z1610⟩,⟨bk113.1.2.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 59 2 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1146,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1146,Z1146⟩,⟨Z1886,(zp false [17,30] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2773 120),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1224 u56 56),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2176,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R Z3076 u28 28),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z906,(R (R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u102 102) u112 112),Z906,Z906⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨bk109.2.1.1.1.1,(zp false [5,6,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3437,(zp false [17,29,57] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 13 3 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R (R Z930 u81 81) u90 90),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u72 72) u112 112),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1468,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z177,(zb 35 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z177⟩,⟨Z1067,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨(R (R Z1622 u96 96) u127 127),(zp false [5,20] [40] 1 0 (by decide)),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,24,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z359,(m.conC 7 (by decide)),Z359,Z359⟩,⟨Z1151,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1151,Z1151⟩,⟨bk45.1.1.2.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2807,(zp false [9,17,23] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u120 Z1234 120),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2199,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2199,Z2199⟩,⟨(R u92 Z3098 92),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 18 4 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),(R (R u65 Z34 65) u81 81)⟩,⟨Z971,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z971,Z971⟩,⟨Z1509,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z1509,Z1509⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 41 5 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1098,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1754,(zp false [5,53] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨(R Z2650 u56 56),(zp false [5,33,53] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1167,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1167,Z1167⟩,⟨Z2000,(zp false [20,57] [40] 1 0 (by decide)),Z2000,Z2000⟩,⟨(R u120 Z2876 120),(zp false [9,23,33] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R (R Z1302 u81 81) u90 90),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 Z3204 126),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 1 (by decide)),(zp false [18,54,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1002,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1002,Z1002⟩,⟨(R u26 Z1531 26),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u127 127),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z269,(zb 47 5 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z269⟩,⟨Z1114,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1114,Z1114⟩,⟨bk107.1.1.2.2.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2678,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1187,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1187,Z1187⟩,⟨Z2047,(zp false [30,51] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2942,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1360,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3319,(zp false [17,18,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 29 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1028,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1582,(zp false [3,20] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z322,(zb 53 5 (by decide)),Z322,Z322⟩,⟨Z1134,(zp true [14,26,28] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1874,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1874,Z1874⟩,⟨Z2734,(zp false [6,29,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1203,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(zp false [3,6,29] [] 0 0 (by decide)),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u72 72) u127 127),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1397,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1397,Z1397⟩,⟨bk45.2.1.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3382,(zp false [17,23,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 14 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R (R Z934 u81 81) u90 90),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u72 72) u127 127),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1488,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),Z1488,Z1488⟩,⟨bk109.1.2.1.1.2,(zp false [5,9,30] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R Z188 u72 72),(zb 37 4 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨Z1076,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u127 127),Z1076,Z1076⟩,⟨(R u64 Z1634 64),(zp false [5,24] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.2.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z366,(zb 63 3 (by decide)),Z366,Z366⟩,⟨Z1155,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1155,Z1155⟩,⟨bk109.1.2.1.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R Z2812 u56 56),(zp false [9,18,23] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [41,62] [16] 0 0 (by decide)) u127 127),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u26 Z1255 26),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2203,(zp false [3,17,20] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 1 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z984 u81 81),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1515,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1515,Z1515⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 42 4 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1102,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1772,(zp false [6,23] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨(R Z2654 u56 56),(zp false [5,39,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z459,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z459,Z459⟩,⟨Z1175,(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),Z1175,Z1175⟩,⟨Z2020,(zp false [23,30] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2885 120),(zp false [9,24,30] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78) u102 102),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u26 Z1313 26),(R (R (zp true [22,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R u126 Z3208 126) u128 128),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 25 2 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1016,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1016,Z1016⟩,⟨(R u126 Z1554 126),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk113.1.2.1.1.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zb 48 4 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),(R (R Z294 u72 72) u78 78)⟩,⟨Z1122,(zp true [14,19,28] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1833,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1833,Z1833⟩,⟨bk49.2.2.1.2.2.1,(zp false [6,18,23] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z512,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),Z512,Z512⟩,⟨Z1191,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1191,Z1191⟩,⟨Z2053,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2053,Z2053⟩,⟨(R u26 Z2966 26),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z755,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u112 112),Z755,Z755⟩,⟨(R Z1383 u28 28),(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3326,(zp false [17,20,30] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 31 2 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u92 Z1032 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1587,(zp false [3,29] [46] 0 1 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z343,(m.conC 3 (by decide)),Z343,Z343⟩,⟨Z1138,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1138,Z1138⟩,⟨Z1879,(zp false [17,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2757 u56 56),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1209,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1209,Z1209⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,9,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z883,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u72 72) u96 96),Z883,Z883⟩,⟨(R u92 Z1447 92),(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,6,9] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3393,(zp false [17,24,54] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z945,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z945,Z945⟩,⟨Z1494,(R (R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102) u127 127),Z1494,Z1494⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 38 4 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R Z193 u72 72)⟩,⟨(R Z1089 u81 81),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [5,30] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.1.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [7,47] [32] 0 1 (by decide)) u72 72) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1159,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1159,Z1159⟩,⟨Z1955,(zp false [20,29] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2820 120),(zp false [9,18,57] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [47,62] [32] 0 1 (by decide)) u112 112) u127 127),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1266,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1266,Z1266⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,17,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 21 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z989,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z989,Z989⟩,⟨Z1519,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk49.1.1.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z249,(zb 44 4 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z249⟩,⟨Z1106,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1106,Z1106⟩,⟨(R Z1780 u102 102),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2662,(zp false [5,53,57] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z472,(zp true [14,28] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1179,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1179,Z1179⟩,⟨Z2028,(zp false [23,51] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [9,51,53] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z688,(R (R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78) u127 127),Z688,Z688⟩,⟨(R u26 Z1317 26),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3237,(zp false [17,18,23] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u92 Z1020 92),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1574,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1574,Z1574⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 51 2 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102)⟩,⟨Z1126,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1126,Z1126⟩,⟨Z1850,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1195,(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),Z1195,Z1195⟩,⟨Z2060,(zp false [3,5,29] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u126 Z2978 126),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z773,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u112 112),Z773,Z773⟩,⟨(R u92 Z1388 92),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3339,(zp false [17,20,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z160,(m.conC 11 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z160⟩,⟨Z1038,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1038,Z1038⟩,⟨Z1591,(zp false [5,9] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z348 u72 72),(m.conC 2 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1143,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1143,Z1143⟩,⟨Z1883,(zp false [17,24] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R u120 Z2764 120),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [31,62] [32] 0 1 (by decide)) u96 96) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1218,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z1218,Z1218⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,9,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3047 u127 127),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u26 Z897 26),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u72 72) u102 102),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3432,(zp false [17,29,51] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 5 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z960,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z960,Z960⟩,⟨Z1499,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u96 96) u127 127),Z1499,Z1499⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 41 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨(R Z1094 u81 81),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2626,(zp false [5,30,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1163,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1163,Z1163⟩,⟨Z1965,(zp false [20,39] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 Z2869 120),(zp false [9,20,57] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u72 72) u112 112),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1293,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1293,Z1293⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 Z3193 126),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 22 4 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z995,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z995,Z995⟩,⟨(R u26 Z1524 26),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2505 49),(zp false [5,17,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,(zb 47 2 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z261⟩,⟨Z1110,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1110,Z1110⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2671 120),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z489,(zp true [14,41] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1183,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1183,Z1183⟩,⟨Z2041,(zp false [24,29] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,14,62] [] 0 0 (by decide)) u72 72) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u26 Z1327 26),(zp true [26,28,59] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3283 64),(zp false [17,18,39] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u92 Z1024 92),(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1578,(zp false [3,5] [46] 0 1 (by decide)),Z1578,Z1578⟩,⟨bk49.1.2.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z308,(zb 53 0 (by decide)),Z308,Z308⟩,⟨Z1130,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1130,Z1130⟩,⟨Z1866,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z1866,Z1866⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1199,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1199,Z1199⟩,⟨(R Z2072 u56 56),(zp false [3,5,53] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u126 Z2989 126),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u72 72) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1392 92),(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3372,(zp false [17,23,30] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z165,(zb 33 4 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),Z165⟩,⟨Z1046,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z1046,Z1046⟩,⟨Z1612,(zp false [5,17] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨Z2575,(zp false [5,23,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z352,(m.conC 8 (by decide)),Z352,Z352⟩,⟨Z1147,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1147,Z1147⟩,⟨Z1887,(zp false [17,39] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1225 u56 56),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2177,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,⟨(R u92 Z3082 92),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z921,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u72 72) u102 102),Z921,Z921⟩,⟨(R (R u92 Z1464 92) u96 96),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk109.1.2.2.1.2,(zp false [5,6,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3439,(zp false [17,30,33] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 13 4 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R (R Z931 u81 81) u90 90),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u72 72) u127 127),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1471,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1471,Z1471⟩,⟨bk109.1.2.2.1.1,(zp false [5,9,23] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z182,(zb 36 5 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z182⟩,⟨Z1068,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1068,Z1068⟩,⟨(R (R Z1623 u96 96) u127 127),(zp false [5,20] [46] 0 1 (by decide)),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 62 0 (by decide)),Z360,Z360⟩,⟨Z1152,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1152,Z1152⟩,⟨Z1913,(zp false [18,20] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨(R Z2809 u56 56),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z602,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z602,Z602⟩,⟨(R u120 Z1240 120),(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2200,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,⟨(R Z3099 u128 128),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(zb 18 5 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),Z35⟩,⟨Z980,(zp true [11,21,41] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1510,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112) u127 127),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 42 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1099,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),Z1099,Z1099⟩,⟨Z1755,(zp false [5,54] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨(R Z2651 u56 56),(zp false [5,39,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1168,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1168,Z1168⟩,⟨Z2006,(zp false [23,29] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2878 120),(zp false [9,23,51] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 2 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1005,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1005,Z1005⟩,⟨Z1533,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1533,Z1533⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z270,(zb 48 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z270⟩,⟨Z1115,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1115,Z1115⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2681,(zp false [6,17,18] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1188,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1188,Z1188⟩,⟨Z2048,(zp false [53,54] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2946,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1371,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1371,Z1371⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3320,(zp false [17,20,23] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 5 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u92 Z1029 92),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1584,(zp false [3,23] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z323,(zb 54 0 (by decide)),Z323,Z323⟩,⟨Z1135,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1135,Z1135⟩,⟨Z1875,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1875,Z1875⟩,⟨Z2744,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2744,Z2744⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1204,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1204,Z1204⟩,⟨Z2102,(zp false [3,6,39] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1403,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1403,Z1403⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3388,(zp false [17,24,29] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 14 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z936,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1489,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),Z1489,Z1489⟩,⟨bk109.2.1.2.1.1,(zp false [5,9,33] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 38 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨Z1077,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨(R u64 Z1640 64),(zp false [5,29] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z369,(R (R (zp true [7,31] [32] 0 1 (by decide)) u72 72) u96 96),Z369,Z369⟩,⟨Z1156,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1156,Z1156⟩,⟨(R Z1939 u102 102),(zp false [20,23] [40] 1 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2816 120),(zp false [9,18,24] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [41,62] [32] 0 0 (by decide)) u127 127),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u26 Z1258 26),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2204,(zp false [3,17,23] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 2 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z985 u81 81),(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1516,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1516,Z1516⟩,⟨(R u64 Z2452 64),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 42 5 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1103,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1103,Z1103⟩,⟨Z1777,(zp false [6,23] [46] 0 1 (by decide)),Z1777,Z1777⟩,⟨(R u120 Z2659 120),(zp false [5,51,53] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z463,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),Z463,Z463⟩,⟨Z1176,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1176,Z1176⟩,⟨Z2021,(zp false [23,33] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [9,29,30] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u26 Z1314 26),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 Z3209 126),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨Z87,(zb 25 4 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z87⟩,⟨(R u92 Z1017 92),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,18,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zb 48 5 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1123,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1123,Z1123⟩,⟨Z1837,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1837,Z1837⟩,⟨bk49.2.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,47] [16] 0 0 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1192,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1192,Z1192⟩,⟨Z2054,(zp false [3,5,17] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R Z2967 u62 62),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z758,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z758,Z758⟩,⟨(R Z1384 u28 28),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,29,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3327,(zp false [17,20,39] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,(zb 31 3 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z141⟩,⟨(R u92 Z1033 92),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1588,(zp false [3,39] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z344,(zb 54 5 (by decide)),Z344,Z344⟩,⟨Z1139,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z1880,(zp false [17,20] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨(R Z2759 u62 62),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z559,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z559,Z559⟩,⟨Z1212,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1212,Z1212⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,9,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u26 Z894 26),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u72 72) u96 96) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u92 Z1448 92),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3395,(zp false [17,29,30] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 1 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z957,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z957,Z957⟩,⟨Z1496,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1496,Z1496⟩,⟨bk45.2.2.1.1.1,(zp false [5,9,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z194,(zb 39 2 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z194⟩,⟨(R Z1090 u81 81),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [5,33] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [7,62] [32] 0 1 (by decide)) u72 72) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1160,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨Z1956,(zp false [20,29] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2823 120),(zp false [9,20,23] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z613,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z613,Z613⟩,⟨Z1270,(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),Z1270,Z1270⟩,⟨bk43.2.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 21 3 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z990,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z990,Z990⟩,⟨(R u26 Z1520 26),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z251,(m.conC 4 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z251⟩,⟨Z1107,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102) u112 112),Z1107,Z1107⟩,⟨Z1781,(R (zp false [9,15] [46] 0 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨(R u120 Z2665 120),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1180,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1180,Z1180⟩,⟨Z2029,(zp false [23,53] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u26 Z1324 26),(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3270 64),(zp false [17,18,24] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 26 2 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z1021,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1021,Z1021⟩,⟨Z1575,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u127 127),Z1575,Z1575⟩,⟨bk49.1.2.2.1.1,(zp false [5,18,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zb 51 3 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1127,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1127,Z1127⟩,⟨Z1853,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1853,Z1853⟩,⟨bk113.2.2.1.1.1,(zp false [6,23,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1196,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1196,Z1196⟩,⟨Z2062,(zp false [3,5,30] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u126 Z2983 126),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z774,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u72 72) u127 127),Z774,Z774⟩,⟨(R u92 Z1389 92),(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3351,(zp false [17,20,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,(zb 33 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z161⟩,⟨Z1042,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1592,(zp false [5,9] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.1.1.1,(zp false [5,23,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 59 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1144,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1144,Z1144⟩,⟨Z1884,(zp false [17,29] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u126 Z2769 126),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1222,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1222,Z1222⟩,⟨Z2155,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,⟨Z3052,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u26 Z898 26),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u72 72) u112 112),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,6,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3433,(zp false [17,29,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 18 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z962,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),Z962,Z962⟩,⟨Z1500,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1500,Z1500⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1095,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1095,Z1095⟩,⟨Z1731,(zp false [5,51] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨Z2628,(zp false [5,30,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z429,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z429,Z429⟩,⟨Z1164,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1164,Z1164⟩,⟨Z1967,(zp false [20,51] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2870 120),(zp false [9,23,24] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u72 72) u127 127),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1296,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1296,Z1296⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,18,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z3201 126),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 0 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z996,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z996,Z996⟩,⟨(R u26 Z1525 26),(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk113.1.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z262,(zb 47 3 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z262⟩,⟨Z1111,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1807,(zp false [9,23] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨(R u120 Z2672 120),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z500,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),Z500,Z500⟩,⟨Z1184,(zp true [19,35,41] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2043,(zp false [29,30] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z696,(R (zp true [7,19,21] [] 0 0 (by decide)) u72 72),Z696,Z696⟩,⟨(R (R u26 Z1328 26) u28 28),(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2241 107),(zp false [3,23,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(zp false [17,18,51] [] 0 0 (by decide)),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 2 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1025,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1579,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1579,Z1579⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z309,(zb 53 1 (by decide)),Z309,Z309⟩,⟨Z1131,(zp true [14,22,35] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1869,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1869,Z1869⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1200,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1200,Z1200⟩,⟨(R Z2074 u56 56),(zp false [3,5,54] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R Z2996 u90 90),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u72 72) u127 127),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1393 92),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.2.1.1.1,(zp false [3,30,57] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3375,(zp false [17,23,39] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z166,(zb 33 5 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),Z166⟩,⟨Z1063,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z1063,Z1063⟩,⟨Z1615,(zp false [5,17] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z354,(zb 59 3 (by decide)),Z354,Z354⟩,⟨Z1148,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1148,Z1148⟩,⟨Z1888,(zp false [17,51] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R u126 Z2778 126),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1226 u56 56),(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2178,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,⟨(R u92 Z3087 92),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z922,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u72 72) u102 102) u127 127),Z922,Z922⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3451,(zp false [17,30,39] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 5 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z932 u81 81),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1477,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z183,(zb 37 1 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z183⟩,⟨Z1070,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),Z1070,Z1070⟩,⟨Z1627,(zp false [5,23] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk49.2.1.1.1.1,(zp false [5,24,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z363,(m.conC 6 (by decide)),Z363,Z363⟩,⟨Z1153,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1153,Z1153⟩,⟨bk109.1.1.2.2.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2810 u56 56),(zp false [9,17,30] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u92 Z603 92),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2201,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨Z3105,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 19 3 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z982,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z982,Z982⟩,⟨Z1513,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u127 127),Z1513,Z1513⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 2 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1100,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1100,Z1100⟩,⟨Z1756,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1756,Z1756⟩,⟨Z2652,(zp false [5,39,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1169,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1169,Z1169⟩,⟨Z2012,(zp false [23,29] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨(R u120 Z2879 120),(zp false [9,23,53] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u72 72) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [22,35,62] [] 0 0 (by decide)) u127 127),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨bk107.2.1.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 25 0 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1008,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1008,Z1008⟩,⟨(R u26 Z1536 26),(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk113.1.1.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z272,(zb 48 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z272⟩,⟨Z1116,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112) u127 127),Z1116,Z1116⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [21,37] [16] 0 0 (by decide)) u102 102),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1189,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1189,Z1189⟩,⟨Z2049,(zp false [3,5,6] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u26 Z2956 26),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u72 72) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1381 u28 28),(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.2.1.2.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3322,(zp false [17,20,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 31 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u92 Z1030 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1585,(zp false [3,23] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.2.1.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z340,(zb 54 1 (by decide)),Z340,Z340⟩,⟨Z1136,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1136,Z1136⟩,⟨Z1876,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z1876,Z1876⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1206,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1206,Z1206⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u96 96) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1404,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1404,Z1404⟩,⟨bk45.2.1.1.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3390,(zp false [17,24,30] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 14 3 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z941,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z941,Z941⟩,⟨Z1490,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102) u112 112),Z1490,Z1490⟩,⟨(R u109 Z2328 109),(zp false [5,9,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z190 u72 72),(zb 38 2 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨Z1082,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1082,Z1082⟩,⟨(R (R Z1646 u16 16) u28 28),(zp false [5,29] [46] 0 1 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk113.2.1.2.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z372,(R (R (zp true [7,47] [16] 0 0 (by decide)) u72 72) u112 112),Z372,Z372⟩,⟨Z1157,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1157,Z1157⟩,⟨Z1949,(zp false [20,23] [46] 0 1 (by decide)),Z1949,Z1949⟩,⟨(R u120 Z2817 120),(zp false [9,18,29] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z609,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z609,Z609⟩,⟨(R u26 Z1260 26),(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2206,(zp false [3,17,24] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 4 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Z986 u81 81),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1517,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1517,Z1517⟩,⟨(R Z2457 u16 16),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z244,(zb 44 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z244⟩,⟨Z1104,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨(R Z1778 u102 102),(zp false [6,30] [46] 0 1 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2660 120),(zp false [5,51,57] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u26 Z465 26),(zp true [14,21] [32] 0 1 (by decide)),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1177,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1177,Z1177⟩,⟨Z2022,(zp false [23,33] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [9,30,39] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u72 72) u78 78) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u26 Z1315 26),(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk107.1.2.2.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨Z88,(zb 25 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z88⟩,⟨Z1018,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1018,Z1018⟩,⟨Z1572,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [5,18,29] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(zb 51 0 (by decide)),(zp false [30,39,57] [] 0 0 (by decide)),(R (R Z296 u72 72) u102 102)⟩,⟨Z1124,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1124,Z1124⟩,⟨Z1848,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1848,Z1848⟩,⟨bk113.2.2.1.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [21,47] [32] 0 0 (by decide)) u112 112),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1193,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨Z2056,(zp false [3,5,20] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u126 Z2973 126),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z764,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u72 72) u127 127),Z764,Z764⟩,⟨(R Z1385 u28 28),(R (R (zp true [26,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3328,(zp false [17,20,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,(zb 31 4 (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),Z158⟩,⟨Z1034,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1589,(zp false [3,39] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z346,(m.conC 9 (by decide)),Z346,Z346⟩,⟨Z1140,(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),Z1140,Z1140⟩,⟨Z1881,(zp false [17,23] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z565,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z565,Z565⟩,⟨Z1213,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1213,Z1213⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,9,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z895,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u96 96),Z895,Z895⟩,⟨(R u92 Z1449 92),(R (R (zp true [28,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3399,(zp false [17,29,33] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 2 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z958,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z958,Z958⟩,⟨Z1497,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1497,Z1497⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 39 4 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R Z1091 u81 81),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,33] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1161,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1161,Z1161⟩,⟨Z1959,(zp false [20,30] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2839 u127 127),(zp false [9,20,24] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z618,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),Z618,Z618⟩,⟨Z1280,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1280,Z1280⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z3189 126),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 22 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z992,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨Z1521,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1521,Z1521⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z256,(zb 47 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z256⟩,⟨Z1108,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1108,Z1108⟩,⟨(R Z1782 u102 102),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2666 120),(zp false [6,9,54] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u26 Z476 26),(zp true [14,35] [32] 0 1 (by decide)),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1181,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1181,Z1181⟩,⟨Z2032,(zp false [23,53] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R (R u120 Z2892 120) u128 128),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u72 72) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u26 Z1325 26),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3271 64),(zp false [17,18,29] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 4 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1022,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1022,Z1022⟩,⟨Z1576,(zp false [20] [40,46] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 51 4 (by decide)),Z300,Z300⟩,⟨Z1128,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1128,Z1128⟩,⟨Z1856,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1856,Z1856⟩,⟨bk113.2.2.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1197,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1197,Z1197⟩,⟨Z2064,(zp false [3,5,39] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u126 Z2984 126),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z775,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z775,Z775⟩,⟨(R u92 Z1390 92),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.2.1.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3357,(zp false [17,23,24] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,(zb 33 1 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z162⟩,⟨Z1044,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1609,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1609,Z1609⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,23,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z350 u72 72),(zb 59 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1145,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1145,Z1145⟩,⟨Z1885,(zp false [17,29] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z589 u28 28),(zp true [35,38] [32] 0 1 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1223 u56 56),(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2175,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨(R u64 Z3063 64),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u26 Z901 26),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u72 72) u127 127),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨bk109.1.2.2.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3434,(zp false [17,29,54] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 1 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z967,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z967,Z967⟩,⟨Z1501,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1501,Z1501⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 41 3 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1096,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),Z1096,Z1096⟩,⟨Z1742,(zp false [5,51] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨Z2648,(zp false [5,30,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1165,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1165,Z1165⟩,⟨Z1968,(zp false [20,53] [40] 1 0 (by decide)),Z1968,Z1968⟩,⟨(R u120 Z2872 120),(zp false [9,23,29] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1299,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1299,Z1299⟩,⟨(R u43 Z2225 43),(zp false [3,18,24] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3202 126),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z999,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z999,Z999⟩,⟨Z1527,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u112 112),Z1527,Z1527⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z263,(zb 47 4 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z263⟩,⟨Z1112,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),Z1112,Z1112⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,23] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2673 120),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1185,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z2044,(zp false [29,53] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2242,(zp false [3,24,29] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3317,(zp false [17,18,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 4 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u92 Z1026 92),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1580,(zp false [3,17] [46] 0 1 (by decide)),Z1580,Z1580⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z310,(zb 53 2 (by decide)),Z310,Z310⟩,⟨Z1132,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1132,Z1132⟩,⟨Z1870,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1870,Z1870⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1201,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1201,Z1201⟩,⟨(R Z2075 u56 56),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2999,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z828 u72 72) u96 96) u112 112),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u96 96),(R (R (R Z828 u72 72) u96 96) u112 112),(R (R (R Z828 u72 72) u96 96) u112 112)⟩,⟨(R u92 Z1394 92),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2294 u112 112),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3378,(zp false [17,23,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z167,(zb 34 4 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z167⟩,⟨Z1064,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z1064,Z1064⟩,⟨(R (R Z1620 u96 96) u127 127),(zp false [5,18] [40] 1 0 (by decide)),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨bk49.2.1.2.1.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z356,(m.conC 0 (by decide)),Z356,Z356⟩,⟨Z1149,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1149,Z1149⟩,⟨Z1889,(zp false [17,53] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨Z2787,(zp false [9,17,18] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z596,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z596,Z596⟩,⟨(R Z1227 u56 56),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2180,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2180,Z2180⟩,⟨(R u92 Z3093 92),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z925,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u72 72) u112 112),Z925,Z925⟩,⟨Z1466,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),Z1466,Z1466⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3452,(zp false [17,30,51] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
