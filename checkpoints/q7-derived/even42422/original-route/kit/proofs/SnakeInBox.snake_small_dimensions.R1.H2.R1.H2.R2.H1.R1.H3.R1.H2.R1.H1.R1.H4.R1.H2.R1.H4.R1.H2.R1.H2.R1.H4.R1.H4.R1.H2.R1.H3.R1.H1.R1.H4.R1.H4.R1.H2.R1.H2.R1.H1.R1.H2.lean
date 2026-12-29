import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27072 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213919) (lf 3589) (lf 3589)) (node (lf 61174409) (lf 14596228294734) (lf 61174409) (lf 61174409)) (node (lf 8318658068976780) (lf 6696731814679564) (lf 8318658068976780) (lf 8318658068976780)) (lf 62772907)) (node (node (lf 13764332424324) (lf 15420594372684) (lf 13764332424324) (lf 13764332424324)) (node (lf 64317077) (lf 34156379256) (lf 64317077) (lf 64317077)) (node (lf 8600134121530564) (lf 8319474624155668) (lf 8600134121530564) (lf 8600134121530564)) (lf 33484557013)) (node (node (lf 55913093) (lf 8951419473799192) (lf 55913093) (lf 55913093)) (node (lf 17205419664538) (lf 16246159497252) (lf 17205419664538) (lf 17205419664538)) (node (lf 114379) (lf 34402760740) (lf 114379) (lf 114379)) (lf 34560930545)) (node (node (lf 29569922188) (lf 16520371018806) (lf 29569922188) (lf 29569922188)) (node (lf 20746823) (lf 7328125834763272) (lf 20746823) (lf 20746823)) (node (lf 117349) (lf 16386402865212) (lf 117349) (lf 117349)) (lf 201017))) (node (node (node (lf 6836920372497540) (lf 32263453726) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 16012837) (lf 123072) (lf 16012837) (lf 16012837)) (node (lf 32132402831) (lf 16236615333900) (lf 32132402831) (lf 32132402831)) (lf 25168269071438)) (node (node (lf 53811851) (lf 66668158) (lf 53811851) (lf 53811851)) (node (lf 5588619149531696150) (lf 28356671500) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126681) (lf 13491876431914) (lf 126681) (lf 126681)) (lf 64874167)) (node (node (lf 41758343) (lf 13769706606622) (lf 41758343) (lf 41758343)) (node (lf 25954184863) (lf 15352405205034) (lf 25954184863) (lf 25954184863)) (node (lf 115421) (lf 34403285030) (lf 115421) (lf 115421)) (lf 197891)) (node (node (lf 7824008820894862) (lf 34139077686) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 5911824443228325896) (lf 11425702497288) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 64342725) (lf 216397))) (node (node (node (lf 43330181) (lf 25818592291) (lf 43330181) (lf 43330181)) (node (lf 10562741394229260) (lf 34143796296) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 28105874121) (lf 21512091662) (lf 28105874121) (lf 28105874121)) (lf 8953355324476622)) (node (node (lf 7693) (lf 8738251655375896) (lf 7693) (lf 7693)) (node (lf 94903) (lf 34418269198) (lf 94903) (lf 94903)) (node (lf 23374361) (lf 25543343164) (lf 23374361) (lf 23374361)) (lf 34559355577)) (node (node (lf 29167530645) (lf 8952244912832542) (lf 29167530645) (lf 29167530645)) (node (lf 25954185889) (lf 28371355708) (lf 25954185889) (lf 25954185889)) (node (lf 24202299619408) (lf 8317003675764778) (lf 24202299619408) (lf 24202299619408)) (lf 206101)) (node (node (lf 26147) (lf 7895343110854714) (lf 26147) (lf 26147)) (node (lf 28088907) (lf 34395420680) (lf 28088907) (lf 28088907)) (lf 8671741968485542) (lf 207763))) (node (node (node (lf 6977933276680327) (lf 28504573524) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10774259678340642) (lf 33340059726) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 58963) (lf 15962004813838) (lf 58963) (lf 58963)) (lf 30729779)) (node (node (lf 11415071251) (lf 17068239941656) (lf 11415071251) (lf 11415071251)) (node (lf 33470902937) (lf 29982015556) (lf 33470902937) (lf 33470902937)) (node (lf 65385113) (lf 34420637800) (lf 65385113) (lf 65385113)) (lf 13449173917031518)) (node (node (lf 95899) (lf 14182029761590) (lf 95899) (lf 95899)) (node (lf 13578312261) (lf 67157564) (lf 13578312261) (lf 13578312261)) (node (lf 118501) (lf 13494536666172) (lf 118501) (lf 118501)) (lf 208165)) (node (node (lf 118439) (lf 33334816826) (lf 118439) (lf 118439)) (node (lf 31863445189) (lf 11291505739788) (lf 31863445189) (lf 31863445189)) (lf 65393381) (lf 205711)))) (node (node (node (node (lf 69253) (lf 215423) (lf 69253) (lf 69253)) (node (lf 31186832520) (lf 54100046) (lf 31186832520) (lf 31186832520)) (node (lf 14919441935) (lf 8315212942824460) (lf 14919441935) (lf 14919441935)) (lf 25028547102796)) (node (node (lf 40704651) (lf 17070121873486) (lf 40704651) (lf 40704651)) (node (lf 64309909) (lf 14527762571272) (lf 64309909) (lf 64309909)) (node (lf 8600133718083732) (lf 14315704852516) (lf 8600133718083732) (lf 8600133718083732)) (lf 17075377129684)) (node (node (lf 8139287) (lf 62992408) (lf 8139287) (lf 8139287)) (node (lf 82868794) (lf 14522670142502) (lf 82868794) (lf 82868794)) (node (lf 128723) (lf 8317002870458404) (lf 128723) (lf 128723)) (lf 34560926401)) (node (node (lf 10069194215795726) (lf 7895892329801782) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 52792967) (lf 21510518792) (lf 52792967) (lf 52792967)) (node (lf 27576869) (lf 34421659708) (lf 27576869) (lf 27576869)) (lf 199997))) (node (node (node (lf 9705989) (lf 12806267892790) (lf 9705989) (lf 9705989)) (node (lf 28604971) (lf 66683006) (lf 28604971) (lf 28604971)) (node (lf 8389164252630158) (lf 8316587332369420) (lf 8389164252630158) (lf 8389164252630158)) (lf 63299307)) (node (node (lf 8134155) (lf 13215385795608) (lf 8134155) (lf 8134155)) (node (lf 25683650215) (lf 15971275296780) (lf 25683650215) (lf 25683650215)) (node (lf 108183) (lf 34404384810) (lf 108183) (lf 108183)) (lf 8953906156129462)) (node (node (lf 78361) (lf 15418974060574) (lf 78361) (lf 78361)) (node (lf 34276212383) (lf 16385210637354) (lf 34276212383) (lf 34276212383)) (node (lf 49759) (lf 12667216490538) (lf 49759) (lf 49759)) (lf 203659)) (node (node (lf 59064991) (lf 14594347673658) (lf 59064991) (lf 59064991)) (node (lf 28104298121) (lf 8315212405953544) (lf 28104298121) (lf 28104298121)) (lf 118375) (lf 216399))) (node (node (node (lf 3936775) (lf 14181197181987) (lf 3936775) (lf 3936775)) (node (lf 50157199) (lf 8952251086848076) (lf 50157199) (lf 50157199)) (node (lf 32401366729) (lf 16789064443918) (lf 32401366729) (lf 32401366729)) (lf 34557255401)) (node (node (lf 6665) (lf 7049676660438040) (lf 6665) (lf 6665)) (node (lf 25952611993) (lf 28358768660) (lf 25952611993) (lf 25952611993)) (node (lf 31765065) (lf 31717382204) (lf 31765065) (lf 31765065)) (lf 8777846451450040)) (node (node (lf 6484940155332744) (lf 34132786206) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 25953923232) (lf 31193878588) (lf 25953923232) (lf 25953923232)) (node (lf 30255981217) (lf 8601227433662506) (lf 30255981217) (lf 30255981217)) (lf 214297)) (node (node (lf 91811) (lf 16520372067386) (lf 91811) (lf 91811)) (node (lf 53843595) (lf 8317823746088968) (lf 53843595) (lf 53843595)) (lf 24753131276360) (lf 217441))) (node (node (node (lf 6558213) (lf 63013027) (lf 6558213) (lf 6558213)) (node (lf 48064147) (lf 17074698121300) (lf 48064147) (lf 48064147)) (node (lf 108179) (lf 21513664532) (lf 108179) (lf 108179)) (lf 65923827)) (node (node (lf 18977855382532) (lf 7895063669542936) (lf 18977855382532) (lf 18977855382532)) (node (lf 8471737899) (lf 31717382227) (lf 8471737899) (lf 8471737899)) (node (lf 42571) (lf 11429460593700) (lf 42571) (lf 42571)) (lf 34560931575)) (node (node (lf 49100435) (lf 17068247806006) (lf 49100435) (lf 49100435)) (node (lf 5840189336935760900) (lf 16248990390376) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117411) (lf 34409577532) (lf 117411) (lf 117411)) (lf 204071)) (node (node (lf 48057991) (lf 14183106124872) (lf 48057991) (lf 48057991)) (node (lf 31864494789) (lf 16239308101644) (lf 31864494789) (lf 31864494789)) (lf 63296201) (lf 214387)))) (node (node (node (node (lf 99973) (lf 26222866456) (lf 99973) (lf 99973)) (node (lf 49108619) (lf 17070934782036) (lf 49108619) (lf 49108619)) (node (lf 6020685853485730830) (lf 12250873095180) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32274502884)) (node (node (lf 44899979) (lf 55658068) (lf 44899979) (lf 44899979)) (node (lf 32795871380) (lf 14518905216012) (lf 32795871380) (lf 32795871380)) (node (lf 45591) (lf 11704633152550) (lf 45591) (lf 45591)) (lf 33353319)) (node (node (lf 14433815) (lf 6556821374921758) (lf 14433815) (lf 14433815)) (node (lf 17062196767) (lf 14524550246442) (lf 17062196767) (lf 17062196767)) (node (lf 128667) (lf 8319476771639332) (lf 128667) (lf 128667)) (lf 34559345345)) (node (node (lf 5155429569463331854) (lf 8951423500331062) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8106588688450694) (lf 34401751048) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 26511909) (lf 17623922301032) (lf 26511909) (lf 26511909)) (lf 222127))) (node (node (node (lf 18106885) (lf 13770115551286) (lf 18106885) (lf 18106885)) (node (lf 55845) (lf 28506630216) (lf 55845) (lf 55845)) (node (lf 13040393805) (lf 8177086793555980) (lf 13040393805) (lf 13040393805)) (lf 34288819919)) (node (node (lf 41754251) (lf 21246262296) (lf 41754251) (lf 41754251)) (node (lf 8668024526163094) (lf 34418268172) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126663) (lf 16241729263666) (lf 126663) (lf 126663)) (lf 16267915833)) (node (node (lf 9857674860046344) (lf 17480558378014) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50165407) (lf 34418283562) (lf 50165407) (lf 50165407)) (node (lf 115423) (lf 14316489177130) (lf 115423) (lf 115423)) (lf 207763)) (node (node (lf 50676377) (lf 17480565718074) (lf 50676377) (lf 50676377)) (node (lf 8177645701663940) (lf 12662653087752) (lf 8177645701663940) (lf 8177645701663940)) (lf 29150791) (lf 217429))) (node (node (node (lf 18619911) (lf 32261097018) (lf 18619911) (lf 18619911)) (node (lf 62750351) (lf 34144844876) (lf 62750351) (lf 62750351)) (node (lf 32405562061) (lf 17614234994702) (lf 32405562061) (lf 32405562061)) (lf 32408720081)) (node (node (lf 75283) (lf 16517678789656) (lf 75283) (lf 75283)) (node (lf 33468804761) (lf 29974151206) (lf 33468804761) (lf 33468804761)) (node (lf 56994505) (lf 13494560786494) (lf 56994505) (lf 56994505)) (lf 33355323)) (node (node (lf 7612490269928584) (lf 7471893155181622) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 34410426528) (lf 31703744060) (lf 34410426528) (lf 34410426528)) (node (lf 7931769028452512) (lf 16241715607602) (lf 7931769028452512) (lf 7931769028452512)) (lf 213279)) (node (node (lf 117413) (lf 16521177376826) (lf 117413) (lf 117413)) (node (lf 105037) (lf 17623897135112) (lf 105037) (lf 105037)) (lf 63296231) (lf 200035))) (node (node (node (lf 9293625257364484) (lf 98339) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 63792787) (lf 8953901428043860) (lf 63792787) (lf 63792787)) (node (lf 6128983214411523140) (lf 8315214016566292) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 125557)) (node (node (lf 76435) (lf 16520094717976) (lf 76435) (lf 76435)) (node (lf 25684698795) (lf 32002359406) (lf 25684698795) (lf 25684698795)) (node (lf 38427) (lf 8315216164049956) (lf 38427) (lf 38427)) (lf 34560929471)) (node (node (lf 40708749) (lf 7895067696074806) (lf 40708749) (lf 40708749)) (node (lf 28641168005) (lf 5990982246471688) (lf 28641168005) (lf 28641168005)) (node (lf 118435) (lf 16381571008572) (lf 118435) (lf 118435)) (lf 211245)) (node (node (lf 43862665) (lf 17069324169288) (lf 43862665) (lf 43862665)) (node (lf 31864494733) (lf 7329638200133644) (lf 31864494733) (lf 31864494733)) (lf 29153899) (lf 211321)))) (node (node (node (node (lf 75403) (lf 51195928) (lf 75403) (lf 75403)) (node (lf 22053) (lf 17072545394784) (lf 22053) (lf 22053)) (node (lf 28105870991) (lf 13075507345420) (lf 28105870991) (lf 28105870991)) (lf 32274499788)) (node (node (lf 72205) (lf 123075) (lf 72205) (lf 72205)) (node (lf 7664854567) (lf 14522663326732) (lf 7664854567) (lf 7664854567)) (node (lf 6165082517612825622) (lf 12254925841450) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66974455)) (node (node (lf 40185479) (lf 13219145479198) (lf 40185479) (lf 40185479)) (node (lf 50691771) (lf 15349989276714) (lf 50691771) (lf 50691771)) (node (lf 25475661) (lf 13491315439654) (lf 25475661) (lf 25475661)) (lf 17695061950656)) (node (node (lf 25677346447) (lf 63007798) (lf 25677346447) (lf 25677346447)) (node (lf 14114132549) (lf 7329637663262728) (lf 14114132549) (lf 14114132549)) (lf 61196965) (lf 206151))) (node (node (node (lf 51712645) (lf 47793718) (lf 51712645) (lf 51712645)) (node (lf 16009741) (lf 63017032) (lf 16009741) (lf 16009741)) (node (lf 13040392777) (lf 17623361310732) (lf 13040392777) (lf 13040392777)) (lf 62772943)) (node (node (lf 27824823943) (lf 7260508016634904) (lf 27824823943) (lf 27824823943)) (node (lf 41890901016) (lf 28357195790) (lf 41890901016) (lf 41890901016)) (node (lf 111193) (lf 13493755480120) (lf 111193) (lf 111193)) (lf 34559356661)) (node (node (lf 21649239701) (lf 8740314044999710) (lf 21649239701) (lf 21649239701)) (node (lf 66944695) (lf 16246164740152) (lf 66944695) (lf 66944695)) (node (lf 115297) (lf 16790399776810) (lf 115297) (lf 115297)) (lf 220433)) (node (node (lf 15418974878872) (lf 16519566757946) (lf 15418974878872) (lf 15418974878872)) (node (lf 8177645701663880) (lf 14311925774344) (lf 8177645701663880) (lf 8177645701663880)) (lf 61198023) (lf 214359))) (node (node (node (lf 52236935) (lf 26893960776) (lf 52236935) (lf 52236935)) (node (lf 31993713806) (lf 30118821966) (lf 31993713806) (lf 31993713806)) (node (lf 16522794081484) (lf 17616114050062) (lf 16522794081484) (lf 16522794081484)) (lf 16593399697616)) (node (node (lf 47000211) (lf 14044582942744) (lf 47000211) (lf 47000211)) (node (lf 94873) (lf 29978869816) (lf 94873) (lf 94873)) (node (lf 65389273) (lf 34411200580) (lf 65389273) (lf 65389273)) (lf 65922747)) (node (node (lf 15482395) (lf 25012237366) (lf 15482395) (lf 15482395)) (node (lf 102083) (lf 32804497468) (lf 102083) (lf 102083)) (node (lf 58981) (lf 13081412925496) (lf 58981) (lf 58981)) (lf 220447)) (node (node (lf 20217226609670) (lf 8741142436823098) (lf 20217226609670) (lf 20217226609670)) (node (lf 5984586550283110412) (lf 17611281669132) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 33483510501) (lf 204137))) (node (node (node (lf 40178309) (lf 34142519422) (lf 40178309) (lf 40178309)) (node (lf 48588437) (lf 8953903038656608) (lf 48588437) (lf 48588437)) (node (lf 29181184661) (lf 15962810120212) (lf 29181184661) (lf 29181184661)) (lf 25579782195284)) (node (node (lf 55915157) (lf 7895888303269912) (lf 55915157) (lf 55915157)) (node (lf 25145726619) (lf 28362962980) (lf 25145726619) (lf 25145726619)) (node (lf 113363) (lf 14315683870756) (lf 113363) (lf 113363)) (lf 9024756340341950)) (node (node (lf 58010253) (lf 8950598866604086) (lf 58010253) (lf 58010253)) (node (lf 8036082504795268) (lf 17611012184072) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124611) (lf 16383181627452) (lf 124611) (lf 124611)) (lf 210231)) (node (node (lf 61165193) (lf 32265830476) (lf 61165193) (lf 61165193)) (node (lf 31867640461) (lf 11426239368204) (lf 31867640461) (lf 31867640461)) (lf 62248651) (lf 219513))))) (node (node (node (node (node (lf 9733) (lf 210303) (lf 9733) (lf 9733)) (node (lf 24739661960) (lf 15420862021710) (lf 24739661960) (lf 24739661960)) (node (lf 8318657665534092) (lf 6907838048785420) (lf 8318657665534092) (lf 8318657665534092)) (lf 65918635)) (node (node (lf 71179) (lf 53577292) (lf 71179) (lf 71179)) (node (lf 48581269) (lf 14522662278152) (lf 48581269) (lf 48581269)) (node (lf 7755433910044820) (lf 11704364717092) (lf 7755433910044820) (lf 7755433910044820)) (lf 65399525)) (node (node (lf 109205) (lf 8741137873420312) (lf 109205) (lf 109205)) (node (lf 17205419660442) (lf 16247770109988) (lf 17205419660442) (lf 17205419660442)) (node (lf 128735) (lf 8316590553594916) (lf 128735) (lf 128735)) (lf 34560930529)) (node (node (lf 29568346252) (lf 8739904949361718) (lf 29568346252) (lf 29568346252)) (node (lf 5876288089845695494) (lf 17611280620552) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 28627557) (lf 34420609084) (lf 28627557) (lf 28627557)) (lf 205113))) (node (node (node (lf 5509637) (lf 42810398) (lf 5509637) (lf 5509637)) (node (lf 11291149) (lf 34154315902) (lf 11291149) (lf 11291149)) (node (lf 8389164252632262) (lf 16374054811660) (lf 8389164252632262) (lf 8389164252632262)) (lf 25168269069390)) (node (node (lf 53811845) (lf 66649155) (lf 53811845) (lf 53811845)) (node (lf 5588619561984085014) (lf 29967284236) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111255) (lf 14316510158890) (lf 111255) (lf 111255)) (lf 66973415)) (node (node (lf 48053911) (lf 14044584515614) (lf 48053911) (lf 48053911)) (node (lf 34276212407) (lf 15971283161130) (lf 34276212407) (lf 34276212407)) (node (lf 58043085) (lf 12254899627050) (lf 58043085) (lf 58043085)) (lf 199555)) (node (node (lf 7824008685366414) (lf 13769713946682) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5912387943877872648) (lf 7329775102217224) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 64342693) (lf 210255))) (node (node (node (lf 51718789) (lf 25818596922) (lf 51718789) (lf 51718789)) (node (lf 50157223) (lf 16520376785996) (lf 50157223) (lf 50157223)) (node (lf 30253883085) (lf 13490529536014) (lf 30253883085) (lf 30253883085)) (lf 32409246441)) (node (node (lf 7689) (lf 24467500056) (lf 7689) (lf 7689)) (node (lf 48590489) (lf 29972572180) (lf 48590489) (lf 48590489)) (node (lf 25473609) (lf 26348652604) (lf 25473609) (lf 25473609)) (lf 9024343486091480)) (node (node (lf 24872563337) (lf 62995486) (lf 24872563337) (lf 24872563337)) (node (lf 34544647865) (lf 29981968444) (lf 34544647865) (lf 34544647865)) (node (lf 24202299617360) (lf 17618537318442) (lf 24202299617360) (lf 24202299617360)) (lf 205079)) (node (node (lf 84643) (lf 16520103630906) (lf 84643) (lf 84643)) (node (lf 20747787) (lf 7331424369671176) (lf 20747787) (lf 20747787)) (lf 119401) (lf 211297))) (node (node (node (lf 70153) (lf 28505374804) (lf 70153) (lf 70153)) (node (lf 10774259140674578) (lf 34145369166) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 109267) (lf 16236883769358) (lf 109267) (lf 109267)) (lf 31254067)) (node (node (lf 11415071237) (lf 50409496) (lf 11415071237) (lf 11415071237)) (node (lf 65368729) (lf 28374548560) (lf 65368729) (lf 65368729)) (node (lf 47691) (lf 16386952846444) (lf 47691) (lf 47691)) (lf 13449173917023294)) (node (node (lf 41760403) (lf 14594346625078) (lf 41760403) (lf 41760403)) (node (lf 11428727301) (lf 67223100) (lf 11428727301) (lf 11428727301)) (node (lf 120549) (lf 14319173532732) (lf 120549) (lf 120549)) (lf 197927)) (node (node (lf 48057991) (lf 8953897938382906) (lf 48057991) (lf 48057991)) (node (lf 27567950477) (lf 11703822603276) (lf 27567950477) (lf 27567950477)) (lf 61197001) (lf 207215)))) (node (node (node (node (lf 71301) (lf 217471) (lf 71301) (lf 71301)) (node (lf 31186831496) (lf 17482446339150) (lf 31186831496) (lf 31186831496)) (node (lf 14918915599) (lf 8385581687526412) (lf 14918915599) (lf 14918915599)) (lf 32408721101)) (node (node (lf 44898955) (lf 17070130262094) (lf 44898955) (lf 44898955)) (node (lf 24742807700) (lf 15352396292104) (lf 24742807700) (lf 24742807700)) (node (lf 45651) (lf 15964972306468) (lf 45651) (lf 45651)) (lf 126583)) (node (node (lf 14430743) (lf 33325903896) (lf 14430743) (lf 14430743)) (node (lf 97855) (lf 28363487270) (lf 97855) (lf 97855)) (node (lf 108187) (lf 8177090014781476) (lf 108187) (lf 108187)) (lf 34560918209)) (node (node (lf 10069198377858070) (lf 16521176328246) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 60661447) (lf 14315161690120) (lf 60661447) (lf 60661447)) (node (lf 28625477) (lf 34422185020) (lf 28625477) (lf 28625477)) (lf 197951))) (node (node (node (lf 18094597) (lf 13425310200886) (lf 18094597) (lf 18094597)) (node (lf 28595725) (lf 16520107300936) (lf 28595725) (lf 28595725)) (node (lf 8389164117101710) (lf 17617724144652) (lf 8389164117101710) (lf 8389164117101710)) (lf 34288819943)) (node (node (lf 20717067) (lf 7469964983286808) (lf 20717067) (lf 20717067)) (node (lf 6697699689188502) (lf 16246153205772) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 114375) (lf 23932729394) (lf 114375) (lf 114375)) (lf 127609)) (node (node (lf 3361483273) (lf 32262667294) (lf 3361483273) (lf 3361483273)) (node (lf 50165431) (lf 16795916888106) (lf 50165431) (lf 50165431)) (node (lf 48719) (lf 8316179042037802) (lf 48719) (lf 48719)) (lf 204035)) (node (node (lf 25946308249) (lf 32262681658) (lf 25946308249) (lf 25946308249)) (node (lf 31327621829) (lf 17615038731272) (lf 31327621829) (lf 31327621829)) (lf 29151847) (lf 221519))) (node (node (node (lf 10228231) (lf 14181197186618) (lf 10228231) (lf 10228231)) (node (lf 62750379) (lf 17074696024140) (lf 62750379) (lf 62750379)) (node (lf 32405562063) (lf 34401754126) (lf 32405562063) (lf 32405562063)) (lf 32409244369)) (node (node (lf 41485) (lf 7260782894543896) (lf 41485) (lf 41485)) (node (lf 33470902967) (lf 29969381396) (lf 33470902967) (lf 33470902967)) (node (lf 23368217) (lf 31985818684) (lf 23368217) (lf 23368217)) (lf 9024343482937528)) (node (node (lf 7610840062175368) (lf 13219151770678) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 34410429624) (lf 31197024316) (lf 34410429624) (lf 34410429624)) (node (lf 34553049761) (lf 17623906048042) (lf 34553049761) (lf 34553049761)) (lf 218393)) (node (node (lf 84517) (lf 27697650746) (lf 84517) (lf 84517)) (node (lf 61710027) (lf 8388192490790920) (lf 61710027) (lf 61710027)) (lf 24755145329736) (lf 218465))) (node (node (node (lf 19141125) (lf 63012931) (lf 19141125) (lf 19141125)) (node (lf 63794867) (lf 63023188) (lf 63794867) (lf 63794867)) (node (lf 109141) (lf 16239310198804) (lf 109141) (lf 109141)) (lf 64349875)) (node (node (lf 18977856170500) (lf 8739488605966360) (lf 18977856170500) (lf 18977856170500)) (node (lf 8202774059) (lf 31730778220) (lf 8202774059) (lf 8202774059)) (node (lf 63059) (lf 11704338502692) (lf 63059) (lf 63059)) (lf 34560931567)) (node (node (lf 49100427) (lf 50424886) (lf 49100427) (lf 49100427)) (node (lf 28642218693) (lf 34421712492) (lf 28642218693) (lf 28642218693)) (node (lf 120551) (lf 14319978842172) (lf 120551) (lf 120551)) (lf 207143)) (node (node (lf 60640903) (lf 14595422988360) (lf 60640903) (lf 60640903)) (node (lf 28105345677) (lf 5992632050796556) (lf 28105345677) (lf 28105345677)) (lf 65393353) (lf 199029)))) (node (node (node (node (lf 71303) (lf 14044985595928) (lf 71303) (lf 71303)) (node (lf 61699755) (lf 55672916) (lf 61699755) (lf 61699755)) (node (lf 32132931275) (lf 17616113525772) (lf 32132931275) (lf 32132931275)) (lf 16524545476812)) (node (node (lf 44906123) (lf 55674452) (lf 44906123) (lf 44906123)) (node (lf 32797444244) (lf 14521858017292) (lf 32797444244) (lf 32797444244)) (node (lf 60999) (lf 22322116646) (lf 60999) (lf 60999)) (lf 33353271)) (node (node (lf 5009904806540354566) (lf 13218608606238) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 17062194719) (lf 28364535850) (lf 17062194719) (lf 17062194719)) (node (lf 8811378329097370) (lf 8390120394250276) (lf 8811378329097370) (lf 8811378329097370)) (lf 34557248193)) (node (node (lf 21650814607) (lf 8741141899952182) (lf 21650814607) (lf 21650814607)) (node (lf 102985) (lf 5992631513925640) (lf 102985) (lf 102985)) (lf 62247653) (lf 200005))) (node (node (node (lf 37032581) (lf 14594749278262) (lf 37032581) (lf 37032581)) (node (lf 31245) (lf 16522791665736) (lf 31245) (lf 31245)) (node (lf 21274189) (lf 8317824282959884) (lf 21274189) (lf 21274189)) (lf 66970351)) (node (node (lf 27824823947) (lf 8947708622027800) (lf 27824823947) (lf 27824823947)) (node (lf 8668436978551958) (lf 29972569102) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 102039) (lf 16379168218162) (lf 102039) (lf 102039)) (lf 13237654830239832)) (node (node (lf 9857679021583380) (lf 26885001246) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 66944699) (lf 28366633010) (lf 66944699) (lf 66944699)) (node (lf 114383) (lf 15965762910250) (lf 114383) (lf 114383)) (lf 222127)) (node (node (lf 59064985) (lf 7261749530628154) (lf 59064985) (lf 59064985)) (node (lf 7614145052117128) (lf 7331012052807688) (lf 7614145052117128) (lf 7614145052117128)) (lf 29150759) (lf 221525))) (node (node (node (lf 37556871) (lf 32263468090) (lf 37556871) (lf 37556871)) (node (lf 25546017934) (lf 28508203086) (lf 25546017934) (lf 25546017934)) (node (lf 32405562057) (lf 7329775907523598) (lf 32405562057) (lf 32405562057)) (lf 34557254353)) (node (node (lf 13380115) (lf 8738526533284888) (lf 13380115) (lf 13380115)) (node (lf 99001) (lf 28364587050) (lf 99001) (lf 99001)) (node (lf 65385173) (lf 34409627710) (lf 65385173) (lf 65385173)) (lf 66975475)) (node (node (lf 7612490269927560) (lf 7894105623393334) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 35395) (lf 31733897276) (lf 35395) (lf 35395)) (node (lf 9022690991124640) (lf 34406430770) (lf 9022690991124640) (lf 9022690991124640)) (lf 215327)) (node (node (lf 85543) (lf 8740317803096122) (lf 85543) (lf 85543)) (node (lf 10891856397) (lf 11014211902476) (lf 10891856397) (lf 10891856397)) (lf 33481412297) (lf 207203))) (node (node (node (lf 40178311) (lf 98467) (lf 40178311) (lf 40178311)) (node (lf 25146779283) (lf 34146942036) (lf 25146779283) (lf 25146779283)) (node (lf 6128138514200037396) (lf 13076581087252) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 16271074901)) (node (node (lf 55913107) (lf 27420301336) (lf 55913107) (lf 55913107)) (node (lf 33738815155) (lf 32807665780) (lf 33738815155) (lf 33738815155)) (node (lf 63003) (lf 17615046071332) (lf 63003) (lf 63003)) (lf 34291445439)) (node (node (lf 42281613) (lf 16519565709366) (lf 42281613) (lf 42281613)) (node (lf 30791801541) (lf 9638996088840) (lf 30791801541) (lf 30791801541)) (node (lf 124651) (lf 34411153468) (lf 124651) (lf 124651)) (lf 197939)) (node (node (lf 61165221) (lf 52527176) (lf 61165221) (lf 61165221)) (node (lf 31867640517) (lf 8314800625960972) (lf 31867640517) (lf 31867640517)) (lf 29152811) (lf 213369)))) (node (node (node (node (lf 83595) (lf 12528863702046) (lf 83595) (lf 83595)) (node (lf 31275) (lf 58818656) (lf 31275) (lf 31275)) (node (lf 32132931215) (lf 13487825778700) (lf 32132931215) (lf 32132931215)) (lf 122479)) (node (node (lf 20191755) (lf 65095288) (lf 20191755) (lf 20191755)) (node (lf 8470687271) (lf 15347297047564) (lf 8470687271) (lf 8470687271)) (node (lf 111315) (lf 12667242704938) (lf 111315) (lf 111315)) (lf 65400551)) (node (node (lf 48050839) (lf 7894102402167838) (lf 48050839) (lf 48050839)) (node (lf 25954186911) (lf 14526160865322) (lf 25954186911) (lf 25954186911)) (node (lf 24422989) (lf 14315952306214) (lf 24422989) (lf 24422989)) (lf 17695059853504)) (node (node (lf 7821947101064334) (lf 17487007120438) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 10890807817) (lf 8174062599686152) (lf 10890807817) (lf 10890807817)) (lf 64346853) (lf 213321))) (node (node (node (lf 39131781) (lf 47744566) (lf 39131781) (lf 39131781)) (node (lf 28604965) (lf 17487011839048) (lf 28604965) (lf 28604965)) (node (lf 21273161) (lf 8601223407130636) (lf 21273161) (lf 21273161)) (lf 66969319)) (node (node (lf 54337159) (lf 7471614250740760) (lf 54337159) (lf 54337159)) (node (lf 41907417654) (lf 29967808526) (lf 41907417654) (lf 41907417654)) (node (lf 25473621) (lf 15967656661048) (lf 25473621) (lf 25473621)) (lf 33485089513)) (node (node (lf 24872563351) (lf 28495620126) (lf 24872563351) (lf 24872563351)) (node (lf 34275683999) (lf 16247775352888) (lf 34275683999) (lf 34275683999)) (node (lf 12391577405141072) (lf 34404333610) (lf 12391577405141072) (lf 12391577405141072)) (lf 198933)) (node (node (lf 18979) (lf 8739493169369146) (lf 18979) (lf 18979)) (node (lf 8177645701662856) (lf 15961199507464) (lf 8177645701662856) (lf 8177645701662856)) (lf 61197991) (lf 218455))) (node (node (node (lf 39657095) (lf 26894762056) (lf 39657095) (lf 39657095)) (node (lf 31993711758) (lf 17074696548430) (lf 31993711758) (lf 31993711758)) (node (lf 16522794081480) (lf 7331012858114062) (lf 16522794081480) (lf 16522794081480)) (lf 17624595028176)) (node (node (lf 47003283) (lf 14182021897240) (lf 47003283) (lf 47003283)) (node (lf 127673) (lf 55394364) (lf 127673) (lf 127673)) (node (lf 59093657) (lf 16245755795536) (lf 59093657) (lf 59093657)) (lf 65918651)) (node (node (lf 81563) (lf 8949636793922614) (lf 81563) (lf 81563)) (node (lf 104131) (lf 32807643196) (lf 104131) (lf 104131)) (node (lf 54887) (lf 14318368225336) (lf 54887) (lf 54887)) (lf 198949)) (node (node (lf 10351222038742022) (lf 30113579066) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 28105348805) (lf 5991532539160588) (lf 28105348805) (lf 28105348805)) (lf 32407669449) (lf 209257))) (node (node (node (lf 27017941637) (lf 14045667956808) (lf 27017941637) (lf 27017941637)) (node (lf 64320179) (lf 34150087776) (lf 64320179) (lf 64320179)) (node (lf 32941386437) (lf 16237689075732) (lf 32941386437) (lf 32941386437)) (lf 33484564181)) (node (node (lf 40184453) (lf 16521168463896) (lf 40184453) (lf 40184453)) (node (lf 33737762475) (lf 29973575716) (lf 33737762475) (lf 33737762475)) (node (lf 113355) (lf 15964957603876) (lf 113355) (lf 113355)) (lf 9024756338244798)) (node (node (lf 21515282572) (lf 7895342573983798) (lf 21515282572) (lf 21515282572)) (node (lf 8036632260609156) (lf 11014210853896) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124579) (lf 16795500060732) (lf 124579) (lf 124579)) (lf 214327)) (node (node (lf 48581257) (lf 17069861040204) (lf 48581257) (lf 48581257)) (node (lf 8318658068976836) (lf 6274519346467852) (lf 8318658068976836) (lf 8318658068976836)) (lf 62248619) (lf 221561))))) (node (node (node (node (node (lf 17925) (lf 211867) (lf 17925) (lf 17925)) (node (lf 31186832548) (lf 32266354766) (lf 31186832548) (lf 31186832548)) (node (lf 8318658068973708) (lf 7330050516997132) (lf 8318658068973708) (lf 8318658068973708)) (lf 61707947)) (node (node (lf 11279883) (lf 32266339918) (lf 11279883) (lf 11279883)) (node (lf 64320165) (lf 28355622920) (lf 64320165) (lf 64320165)) (node (lf 8600134121530516) (lf 22053681188) (lf 8600134121530516) (lf 8600134121530516)) (lf 65399509)) (node (node (lf 55913093) (lf 30104666136) (lf 55913093) (lf 55913093)) (node (lf 17205014647962) (lf 34415134756) (lf 17205014647962) (lf 17205014647962)) (node (lf 114331) (lf 7331840444631076) (lf 114331) (lf 114331)) (lf 34560930497)) (node (node (lf 29569919116) (lf 27696602166) (lf 29569919116) (lf 29569919116)) (node (lf 54366919) (lf 7328538151626760) (lf 54366919) (lf 54366919)) (node (lf 30724709) (lf 16386939738172) (lf 30724709) (lf 30724709)) (lf 208185))) (node (node (node (lf 9703941) (lf 51199006) (lf 9703941) (lf 9703941)) (node (lf 28595749) (lf 65110136) (lf 28595749) (lf 28595749)) (node (lf 7825252091006094) (lf 16786373244940) (lf 7825252091006094) (lf 7825252091006094)) (lf 34288819947)) (node (node (lf 27417449604) (lf 66684542) (lf 27417449604) (lf 27417449604)) (node (lf 5588619561848556566) (lf 15349981412364) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 108231) (lf 15965777612842) (lf 108231) (lf 108231)) (lf 66973367)) (node (node (lf 48049799) (lf 14182023470110) (lf 48049799) (lf 48049799)) (node (lf 50691743) (lf 16246161070122) (lf 50691743) (lf 50691743)) (node (lf 113365) (lf 8315766725174314) (lf 113365) (lf 113365)) (lf 199939)) (node (node (lf 42286745) (lf 14044591855674) (lf 42286745) (lf 42286745)) (node (lf 5912387943877871624) (lf 11700580406280) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 60132005) (lf 213327))) (node (node (node (lf 51726981) (lf 26222883898) (lf 51726981) (lf 51726981)) (node (lf 44912271) (lf 28507678796) (lf 44912271) (lf 44912271)) (node (lf 32401366733) (lf 14315163262990) (lf 32401366733) (lf 32401366733)) (lf 34557255405)) (node (node (lf 21241353) (lf 8949357889481752) (lf 21241353) (lf 21241353)) (node (lf 65368759) (lf 14522665423892) (lf 65368759) (lf 65368759)) (node (lf 31769177) (lf 27959271484) (lf 31769177) (lf 31769177)) (lf 9024343486091448)) (node (node (lf 29167530633) (lf 17487000828958) (lf 29167530633) (lf 29167530633)) (node (lf 34544647841) (lf 28374507580) (lf 34544647841) (lf 34544647841)) (node (lf 34553051809) (lf 17620147937322) (lf 34553051809) (lf 34553051809)) (lf 211225)) (node (node (lf 85667) (lf 27429214266) (lf 85667) (lf 85667)) (node (lf 54368971) (lf 7331836686534664) (lf 54368971) (lf 54368971)) (lf 12674634408839240) (lf 213345))) (node (node (node (lf 6558215) (lf 30115987552) (lf 6558215) (lf 6558215)) (node (lf 10774259677545490) (lf 8741145926484052) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108227) (lf 34396993550) (lf 108227) (lf 108227)) (lf 6669628066400871474)) (node (node (lf 18969802318852) (lf 17480556805144) (lf 18969802318852) (lf 18969802318852)) (node (lf 95803) (lf 29985161296) (lf 95803) (lf 95803)) (node (lf 63069) (lf 34421686380) (lf 63069) (lf 63069)) (lf 13449173914926142)) (node (node (lf 41760395) (lf 15418980352054) (lf 41760395) (lf 41760395)) (node (lf 5840188786643076100) (lf 16247776925758) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124645) (lf 16243326221372) (lf 124645) (lf 124645)) (lf 200999)) (node (node (lf 60649127) (lf 34140126266) (lf 60649127) (lf 60649127)) (node (lf 31863445133) (lf 21511567372) (lf 31863445133) (lf 31863445133)) (lf 33483510473) (lf 209263)))) (node (node (node (node (lf 75397) (lf 219519) (lf 75397) (lf 75397)) (node (lf 87595) (lf 15421667328084) (lf 87595) (lf 87595)) (node (lf 6020121941324106766) (lf 8596687921632268) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32408718029)) (node (node (lf 53287563) (lf 54085198) (lf 53287563) (lf 53287563)) (node (lf 32797451428) (lf 16246152157192) (lf 32797451428) (lf 32797451428)) (node (lf 45639) (lf 16239850215460) (lf 45639) (lf 45639)) (lf 33354359)) (node (node (lf 8138259) (lf 8953893374980120) (lf 8138259) (lf 8138259)) (node (lf 8471211551) (lf 16246160021542) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 8317827504185380) (lf 128715) (lf 128715)) (lf 34559353569)) (node (node (lf 10069198377858062) (lf 8740317266225206) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 54365831) (lf 15964429144072) (lf 54365831) (lf 54365831)) (node (lf 30722629) (lf 34423760956) (lf 30722629) (lf 30722629)) (lf 201023))) (node (node (node (lf 9710085) (lf 25817597494) (lf 9710085) (lf 9710085)) (node (lf 31269) (lf 16520375737416) (lf 31269) (lf 31269)) (node (lf 107089) (lf 8316999649232908) (lf 107089) (lf 107089)) (lf 32409243343)) (node (node (lf 8134151) (lf 7892177451498520) (lf 8134151) (lf 8134151)) (node (lf 8668436978558118) (lf 16795909023756) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126687) (lf 13080633310258) (lf 126687) (lf 126687)) (lf 16271594041)) (node (node (lf 7656975893) (lf 17068241514526) (lf 7656975893) (lf 7656975893)) (node (lf 25684700831) (lf 16797527500842) (lf 25684700831) (lf 25684700831)) (node (lf 65119) (lf 13079533877290) (lf 65119) (lf 65119)) (lf 205711)) (node (node (lf 30241275545) (lf 17068248854586) (lf 30241275545) (lf 30241275545)) (node (lf 28104297097) (lf 12250336224264) (lf 28104297097) (lf 28104297097)) (lf 27577927) (lf 211285))) (node (node (node (lf 18616839) (lf 14593536337978) (lf 18616839) (lf 18616839)) (node (lf 62740111) (lf 63019084) (lf 62740111) (lf 62740111)) (node (lf 30253882057) (lf 11289068849166) (lf 30253882057) (lf 30253882057)) (lf 34557255377)) (node (node (lf 41481) (lf 7471889128649752) (lf 41481) (lf 41481)) (node (lf 48590489) (lf 28363014180) (lf 48590489) (lf 48590489)) (node (lf 31765017) (lf 32791128124) (lf 31765017) (lf 31765017)) (lf 9024343214502072)) (node (node (lf 7612490269928596) (lf 7049680686969910) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 34410429600) (lf 31703737916) (lf 34410429600) (lf 34410429600)) (node (lf 34553045665) (lf 13080607619122) (lf 34553045665) (lf 34553045665)) (lf 220441)) (node (node (lf 20079518696452) (lf 8951011720338490) (lf 20079518696452) (lf 20079518696452)) (node (lf 54367883) (lf 8599298724896776) (lf 54367883) (lf 54367883)) (lf 24755145328712) (lf 220075))) (node (node (node (lf 9804452357) (lf 63014592) (lf 9804452357) (lf 9804452357)) (node (lf 49112723) (lf 17487014984788) (lf 49112723) (lf 49112723)) (node (lf 12504566293) (lf 11427313110036) (lf 12504566293) (lf 12504566293)) (lf 65922739)) (node (node (lf 40184467) (lf 26883428376) (lf 40184467) (lf 40184467)) (node (lf 8471209515) (lf 31717382239) (lf 8471209515) (lf 8471209515)) (node (lf 42523) (lf 7330053738222628) (lf 42523) (lf 42523)) (lf 34560931519)) (node (node (lf 42284693) (lf 17480564669494) (lf 42284693) (lf 42284693)) (node (lf 30789702341) (lf 34421718636) (lf 30789702341) (lf 30789702341)) (node (lf 124647) (lf 15969252575292) (lf 124647) (lf 124647)) (lf 208167)) (node (node (lf 31052353159) (lf 15420056715336) (lf 31052353159) (lf 31052353159)) (node (lf 31867642573) (lf 11288800413708) (lf 31867642573) (lf 31867642573)) (lf 8742248285587656) (lf 205173)))) (node (node (node (node (lf 75399) (lf 32263450648) (lf 75399) (lf 75399)) (node (lf 61691531) (lf 17483251645524) (lf 61691531) (lf 61691531)) (node (lf 28105873039) (lf 12663189958668) (lf 28105873039) (lf 28105873039)) (lf 32274502860)) (node (node (lf 53302923) (lf 58803808) (lf 53302923) (lf 53302923)) (node (lf 93751) (lf 15346491738124) (lf 93751) (lf 93751)) (node (lf 36375) (lf 15965240741926) (lf 36375) (lf 36375)) (lf 31247927)) (node (node (lf 40185491) (lf 7893827524258846) (lf 40185491) (lf 40185491)) (node (lf 21861264550942) (lf 29975148586) (lf 21861264550942) (lf 21861264550942)) (node (lf 113245) (lf 17623904475172) (lf 113245) (lf 113245)) (lf 17695061958880)) (node (node (lf 21650812559) (lf 30112530486) (lf 21650812559) (lf 21650812559)) (node (lf 14112034373) (lf 11288263542792) (lf 14112034373) (lf 14112034373)) (lf 64344805) (lf 204101))) (node (node (node (lf 39129733) (lf 15419383005238) (lf 39129733) (lf 39129733)) (node (lf 55869) (lf 30117249096) (lf 55869) (lf 55869)) (node (lf 21274185) (lf 17620140072972) (lf 21274185) (lf 21274185)) (lf 63299279)) (node (node (lf 54337163) (lf 6556820569615384) (lf 54337163) (lf 54337163)) (node (lf 94777) (lf 15346492262414) (lf 94777) (lf 94777)) (node (lf 126615) (lf 34406481970) (lf 126615) (lf 126615)) (lf 13237654830231608)) (node (node (lf 5047131659050690568) (lf 8950595645378590) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 34275686047) (lf 16246163167282) (lf 34275686047) (lf 34275686047)) (node (lf 130783) (lf 16240641865770) (lf 130783) (lf 130783)) (lf 206089)) (node (node (lf 59081377) (lf 7472855764734010) (lf 59081377) (lf 59081377)) (node (lf 8177095005538440) (lf 13074970474504) (lf 8177095005538440) (lf 8177095005538440)) (lf 62771943) (lf 210263))) (node (node (node (lf 39654023) (lf 48842298) (lf 39654023) (lf 39654023)) (node (lf 31993713830) (lf 8951426721556558) (lf 31993713830) (lf 31993713830)) (node (lf 15421268400328) (lf 11701385712654) (lf 15421268400328) (lf 15421268400328)) (lf 34557252305)) (node (node (lf 39660179) (lf 25004373016) (lf 39660179) (lf 39660179)) (node (lf 50688665) (lf 29975199786) (lf 50688665) (lf 50688665)) (node (lf 56994457) (lf 14319999819844) (lf 56994457) (lf 56994457)) (lf 66975467)) (node (node (lf 79387) (lf 16517686654006) (lf 79387) (lf 79387)) (node (lf 36419) (lf 31999188028) (lf 36419) (lf 36419)) (node (lf 9022690991120544) (lf 8316592432643122) (lf 9022690991120544) (lf 9022690991120544)) (lf 217375)) (node (node (lf 20210784158726) (lf 28502960186) (lf 20210784158726) (lf 20210784158726)) (node (lf 5984022775292528652) (lf 9776971914252) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 65393383) (lf 199017))) (node (node (node (lf 27017941639) (lf 98371) (lf 27017941639) (lf 27017941639)) (node (lf 8527424342803602) (lf 63029344) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128983214411523092) (lf 13488899520532) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 16271067733)) (node (node (lf 40184453) (lf 16520363154456) (lf 40184453) (lf 40184453)) (node (lf 25684694683) (lf 14522669618212) (lf 25684694683) (lf 25684694683)) (node (lf 6237280849675981850) (lf 13078728570916) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34291441343)) (node (node (lf 58016405) (lf 8739492632498230) (lf 58016405) (lf 58016405)) (node (lf 8036632798268098) (lf 7327988395808776) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120515) (lf 15970863194172) (lf 120515) (lf 120515)) (lf 199987)) (node (node (lf 48582281) (lf 14183642995788) (lf 48582281) (lf 48582281)) (node (lf 29715958413) (lf 17614234470412) (lf 29715958413) (lf 29715958413)) (lf 62773995) (lf 214393)))) (node (node (node (node (lf 99979) (lf 13424767036446) (lf 99979) (lf 99979)) (node (lf 22029) (lf 17484862258272) (lf 22029) (lf 22029)) (node (lf 27836386959) (lf 14312462645260) (lf 27836386959) (lf 27836386959)) (lf 25168269071462)) (node (node (lf 20191749) (lf 65111672) (lf 20191749) (lf 20191749)) (node (lf 8470160935) (lf 14523737072652) (lf 8470160935) (lf 8470160935)) (node (lf 114393) (lf 22858987562) (lf 114393) (lf 114393)) (lf 65400503)) (node (node (lf 41758355) (lf 16517680362526) (lf 41758355) (lf 41758355)) (node (lf 34276212411) (lf 15350794586154) (lf 34276212411) (lf 34276212411)) (node (lf 59095765) (lf 15965226039334) (lf 59095765) (lf 59095765)) (lf 9059871722946752)) (node (node (lf 7824008820896918) (lf 33333768246) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 14112033289) (lf 8314800089090056) (lf 14112033289) (lf 14112033289)) (lf 62245573) (lf 214345))) (node (node (node (lf 43326085) (lf 51211318) (lf 43326085) (lf 43326085)) (node (lf 28592653) (lf 33338486856) (lf 28592653) (lf 28592653)) (node (lf 25469517) (lf 17623898183692) (lf 25469517) (lf 25469517)) (lf 62770895)) (node (node (lf 54345359) (lf 7893826718952472) (lf 54345359) (lf 54345359)) (node (lf 41907417624) (lf 14312731877390) (lf 41907417624) (lf 41907417624)) (node (lf 23374409) (lf 16242534570040) (lf 23374409) (lf 23374409)) (lf 34559355625)) (node (node (lf 21649238665) (lf 8741138678726686) (lf 21649238665) (lf 21649238665)) (node (lf 66944671) (lf 28369779772) (lf 66944671) (lf 66944671)) (node (lf 12391577405141072) (lf 8316591358901290) (lf 12391577405141072) (lf 12391577405141072)) (lf 199957)) (node (node (lf 20003) (lf 26892341306) (lf 20003) (lf 20003)) (node (lf 104011) (lf 16236078462984) (lf 104011) (lf 104011)) (lf 64868007) (lf 212315))) (node (node (node (lf 43851399) (lf 27431632972) (lf 43851399) (lf 43851399)) (node (lf 91699) (lf 63020110) (lf 91699) (lf 91699)) (node (lf 16522794080456) (lf 13488094214158) (lf 16522794080456) (lf 16522794080456)) (lf 17624595026128)) (node (node (lf 7400970914441363) (lf 14594338760728) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 65368729) (lf 58540092) (lf 65368729) (lf 65368729)) (node (lf 65385161) (lf 34414346320) (lf 65385161) (lf 65385161)) (lf 17488499299514)) (node (node (lf 79507) (lf 13769712898102) (lf 79507) (lf 79507)) (node (lf 100933) (lf 67151420) (lf 100933) (lf 100933)) (node (lf 58987) (lf 16242520913976) (lf 58987) (lf 58987)) (lf 199973)) (node (node (lf 93863) (lf 8952248670928954) (lf 93863) (lf 93863)) (node (lf 31864494795) (lf 10189288777740) (lf 31864494795) (lf 31864494795)) (lf 63296229) (lf 200045))) (node (node (node (lf 52761221) (lf 52512328) (lf 52761221) (lf 52761221)) (node (lf 47008405) (lf 65134712) (lf 47008405) (lf 47008405)) (node (lf 32941386389) (lf 34398566420) (lf 32941386389) (lf 32941386389)) (lf 65399539)) (node (node (lf 55915157) (lf 8740313239693336) (lf 55915157) (lf 55915157)) (node (lf 13081846043802) (lf 15349987703844) (lf 13081846043802) (lf 13081846043802)) (node (lf 128733) (lf 16239836559396) (lf 128733) (lf 128733)) (lf 9024755801373886)) (node (node (lf 15139800164492) (lf 16520102582326) (lf 15139800164492) (lf 15139800164492)) (node (lf 8036632797480068) (lf 5780013451320328) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 100003) (lf 34414305340) (lf 100003) (lf 100003)) (lf 219447)) (node (node (lf 61174437) (lf 53575756) (lf 61174437) (lf 61174437)) (node (lf 7754883078391948) (lf 6485625580573708) (lf 7754883078391948) (lf 7754883078391948)) (lf 65920747) (lf 199555))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213375) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31182112904) (lf 17070129475662) (lf 31182112904) (lf 31182112904)) (node (lf 106063) (lf 8174475453420556) (lf 106063) (lf 106063)) (lf 8812479994762410)) (node (node (lf 37558923) (lf 32266356302) (lf 37558923) (lf 37558923)) (node (lf 64320149) (lf 29966235656) (lf 64320149) (lf 64320149)) (node (lf 8599858840176788) (lf 13491071125540) (lf 8599858840176788) (lf 8599858840176788)) (lf 64342741)) (node (node (lf 77335) (lf 17074682392600) (lf 77335) (lf 77335)) (node (lf 8809174868251802) (lf 34418280484) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108235) (lf 8176265381054500) (lf 108235) (lf 108235)) (lf 34560926433)) (node (node (lf 81439) (lf 8951011183467574) (lf 81439) (lf 81439)) (node (lf 60658375) (lf 11703821554696) (lf 60658375) (lf 60658375)) (node (lf 27576901) (lf 16799258171452) (lf 27576901) (lf 27576901)) (lf 212283))) (node (node (node (lf 18092549) (lf 12806265531427) (lf 18092549) (lf 18092549)) (node (lf 16012813) (lf 17488083483768) (lf 16012813) (lf 16012813)) (node (lf 8389164252632206) (lf 34396469260) (lf 8389164252632206) (lf 8389164252632206)) (lf 32409245391)) (node (node (lf 73231) (lf 6555171302161432) (lf 73231) (lf 73231)) (node (lf 25684176563) (lf 14526153000972) (lf 25684176563) (lf 25684176563)) (node (lf 126675) (lf 16240655521834) (lf 126675) (lf 126675)) (lf 64868023)) (node (node (lf 6414433838244998) (lf 14594340333598) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 66945727) (lf 16247771682858) (lf 66945727) (lf 66945727)) (node (lf 113357) (lf 17616121390122) (lf 113357) (lf 113357)) (lf 201607)) (node (node (lf 50676383) (lf 14182030810170) (lf 50676383) (lf 50676383)) (node (lf 27030030985) (lf 7330049980126216) (lf 27030030985) (lf 27030030985)) (lf 8601235784829092) (lf 215375))) (node (node (node (lf 69127) (lf 13770116599866) (lf 69127) (lf 69127)) (node (lf 62740135) (lf 16522792714316) (lf 62740135) (lf 62740135)) (node (lf 30253883081) (lf 16239308625934) (lf 30253883081) (lf 30253883081)) (lf 32409246417)) (node (node (lf 41487) (lf 13219143906328) (lf 41487) (lf 41487)) (node (lf 50688695) (lf 15347299144724) (lf 50688695) (lf 50688695)) (node (lf 25473561) (lf 31180509244) (lf 25473561) (lf 25473561)) (lf 9024343486083256)) (node (node (lf 29173826201) (lf 33327476766) (lf 29173826201) (lf 29173826201)) (node (lf 34544644769) (lf 29985120316) (lf 34544644769) (lf 34544644769)) (node (lf 34553049809) (lf 8319477576945706) (lf 34553049809) (lf 34553049809)) (lf 213273)) (node (node (lf 87715) (lf 7473268081597498) (lf 87715) (lf 87715)) (node (lf 61709003) (lf 8177086256685064) (lf 61709003) (lf 61709003)) (lf 24755145329764) (lf 215393))) (node (node (node (lf 19141127) (lf 63012899) (lf 19141127) (lf 19141127)) (node (lf 49114803) (lf 30120394836) (lf 49114803) (lf 49114803)) (node (lf 124627) (lf 17617724668942) (lf 124627) (lf 124627)) (lf 64875251)) (node (node (lf 9716662359303172) (lf 7261744967225368) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8471737907) (lf 31193907304) (lf 8471737907) (lf 8471737907)) (node (lf 47643) (lf 34423783540) (lf 47643) (lf 47643)) (lf 13449173378055230)) (node (node (lf 49102491) (lf 32262679606) (lf 49102491) (lf 49102491)) (node (lf 5840189336398889988) (lf 16246167885892) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117443) (lf 16793084132412) (lf 117443) (lf 117443)) (lf 202023)) (node (node (lf 60640903) (lf 14045667170376) (lf 60640903) (lf 60640903)) (node (lf 29717011141) (lf 14315162738700) (lf 29717011141) (lf 29717011141)) (lf 65397481) (lf 218023)))) (node (node (node (node (lf 83589) (lf 13425302336536) (lf 83589) (lf 83589)) (node (lf 10492234942923786) (lf 32267927636) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 6020685853485732878) (lf 17615039779852) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 16524545476812)) (node (node (lf 40705675) (lf 54101582) (lf 40705675) (lf 40705675)) (node (lf 32797451412) (lf 34418266120) (lf 32797451412) (lf 32797451412)) (node (lf 61017) (lf 34402811940) (lf 61017) (lf 61017)) (lf 31780407)) (node (node (lf 8138247) (lf 34131213336) (lf 8138247) (lf 8138247)) (node (lf 17062196791) (lf 14523744937002) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 17620146364452) (lf 104091) (lf 104091)) (lf 34559353537)) (node (node (lf 10069198377856014) (lf 28501911606) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 60657287) (lf 16239307053064) (lf 60657287) (lf 60657287)) (node (lf 30722597) (lf 17623912863812) (lf 30722597) (lf 30722597)) (lf 209815))) (node (node (node (lf 18098693) (lf 26222881846) (lf 18098693) (lf 18098693)) (node (lf 18957) (lf 27701320776) (lf 18957) (lf 18957)) (node (lf 10892384841) (lf 17618529454092) (lf 10892384841) (lf 10892384841)) (lf 63299303)) (node (node (lf 20725263) (lf 8736602387921944) (lf 20725263) (lf 20725263)) (node (lf 8668436978558102) (lf 34415122444) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 114327) (lf 15966851354674) (lf 114327) (lf 114327)) (lf 16271069753)) (node (node (lf 7656974857) (lf 50412574) (lf 7656974857) (lf 7656974857)) (node (lf 34275686071) (lf 34415137834) (lf 34275686071) (lf 34275686071)) (node (lf 48671) (lf 13491852310570) (lf 48671) (lf 48671)) (lf 206083)) (node (node (lf 30249665183) (lf 50426938) (lf 30249665183) (lf 30249665183)) (node (lf 31325522569) (lf 7330599735944200) (lf 31325522569) (lf 31325522569)) (lf 27577895) (lf 212309))) (node (node (node (lf 10231303) (lf 14594750326842) (lf 10231303) (lf 10231303)) (node (lf 62738063) (lf 17487012887628) (lf 62738063) (lf 62738063)) (node (lf 32401365705) (lf 7329638468569102) (lf 32401365705) (lf 32401365705)) (lf 34557254377)) (node (node (lf 18702438766600) (lf 7894101596861464) (lf 18702438766600) (lf 18702438766600)) (node (lf 65368759) (lf 29973626916) (lf 65368759) (lf 65368759)) (node (lf 59093717) (lf 67190844) (lf 59093717) (lf 59093717)) (lf 33355379)) (node (node (lf 7612489329617032) (lf 7260786921075766) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17618139967648) (lf 31730751548) (lf 17618139967648) (lf 17618139967648)) (node (lf 9022690991124688) (lf 15966836652082) (lf 9022690991124688) (lf 9022690991124688)) (lf 210207)) (node (node (lf 84613) (lf 7895892866672698) (lf 84613) (lf 84613)) (node (lf 8247326714725514) (lf 17620139024392) (lf 8247326714725514) (lf 8247326714725514)) (lf 33483510503) (lf 221537))) (node (node (node (lf 19149321) (lf 33337213048) (lf 19149321) (lf 19149321)) (node (lf 63796915) (lf 33341632596) (lf 63796915) (lf 63796915)) (node (lf 15725791765) (lf 11702191019028) (lf 15725791765) (lf 15725791765)) (lf 8813030826419378)) (node (node (lf 40184467) (lf 7895338547451928) (lf 40184467) (lf 40184467)) (node (lf 5660817894048289818) (lf 31733923948) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 63051) (lf 8174478674646052) (lf 63051) (lf 63051)) (lf 34560929519)) (node (node (lf 42284685) (lf 7472855227863094) (lf 42284685) (lf 42284685)) (node (lf 27567426181) (lf 5005819820644360) (lf 27567426181) (lf 27567426181)) (node (lf 118467) (lf 16244131530812) (lf 118467) (lf 118467)) (lf 199979)) (node (node (lf 48582309) (lf 32264781896) (lf 48582309) (lf 48582309)) (node (lf 29717011085) (lf 6696319497816076) (lf 29717011085) (lf 29717011085)) (lf 120427) (lf 207221)))) (node (node (node (node (lf 99975) (lf 42807320) (lf 99975) (lf 99975)) (node (lf 16105366963338) (lf 32271073376) (lf 16105366963338) (lf 16105366963338)) (node (lf 32132931271) (lf 8316175015505932) (lf 32132931271) (lf 32132931271)) (lf 31871060172)) (node (node (lf 7118946179815563) (lf 58820192) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8470687283) (lf 14522126453772) (lf 8470687283) (lf 8470687283)) (node (lf 60951) (lf 16240118650918) (lf 60951) (lf 60951)) (lf 65400563)) (node (node (lf 41759383) (lf 24469072926) (lf 41759383) (lf 41759383)) (node (lf 25954186935) (lf 14525355555882) (lf 25954186935) (lf 25954186935)) (node (lf 25475669) (lf 11704606938150) (lf 25475669) (lf 25475669)) (lf 17695061958848)) (node (node (lf 25677872783) (lf 8952248134058038) (lf 25677872783) (lf 25677872783)) (node (lf 14112034313) (lf 6907425195051016) (lf 14112034313) (lf 14112034313)) (lf 61196997) (lf 197959))) (node (node (node (lf 43324037) (lf 47737891) (lf 43324037) (lf 43324037)) (node (lf 55821) (lf 17074694975560) (lf 55821) (lf 55821)) (node (lf 25469519) (lf 8319473550413836) (lf 25469519) (lf 25469519)) (lf 66969323)) (node (node (lf 41754247) (lf 13218607033368) (lf 41754247) (lf 41754247)) (node (lf 16255315481) (lf 14522663851022) (lf 16255315481) (lf 16255315481)) (node (lf 8670640303869078) (lf 24738035768) (lf 8670640303869078) (lf 8670640303869078)) (lf 13237654827085880)) (node (node (lf 9857679021583368) (lf 16520364727326) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50163359) (lf 28368205880) (lf 50163359) (lf 50163359)) (node (lf 114335) (lf 16378081343530) (lf 114335) (lf 114335)) (lf 216337)) (node (node (lf 30249665177) (lf 7895068232945722) (lf 30249665177) (lf 30249665177)) (node (lf 8177644761352328) (lf 13487288907784) (lf 8177644761352328) (lf 8177644761352328)) (lf 64869095) (lf 213335))) (node (node (node (lf 43848327) (lf 51213370) (lf 43848327) (lf 43848327)) (node (lf 31988468878) (lf 16522793238606) (lf 31988468878) (lf 31988468878)) (node (lf 16520780028104) (lf 7330600541250574) (lf 16520780028104) (lf 16520780028104)) (lf 17624595028200)) (node (node (lf 40708755) (lf 8949632767390744) (lf 40708755) (lf 40708755)) (node (lf 65372857) (lf 29977296946) (lf 65372857) (lf 65372857)) (node (lf 59093705) (lf 16244145182788) (lf 59093705) (lf 59093705)) (lf 66975419)) (node (node (lf 8140299) (lf 8738530559816758) (lf 8140299) (lf 8140299)) (node (lf 101059) (lf 32002333756) (lf 101059) (lf 101059)) (node (lf 52837) (lf 17617734106162) (lf 52837) (lf 52837)) (lf 218399)) (node (node (lf 20217230544418) (lf 8951424037201978) (lf 20217230544418) (lf 20217230544418)) (node (lf 5984586550283113484) (lf 7328126371634188) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 61198025) (lf 201065))) (node (node (node (lf 52761223) (lf 100032) (lf 52761223) (lf 52761223)) (node (lf 48588453) (lf 33344778336) (lf 48588453) (lf 48588453)) (node (lf 32940337861) (lf 14313536387092) (lf 32940337861) (lf 32940337861)) (lf 25579378755668)) (node (node (lf 78485) (lf 27688737816) (lf 78485) (lf 78485)) (node (lf 33738815147) (lf 15347303339044) (lf 33738815147) (lf 33738815147)) (node (lf 114397) (lf 13491047004196) (lf 114397) (lf 114397)) (lf 9024756340350174)) (node (node (lf 58016397) (lf 26891292726) (lf 58016397) (lf 58016397)) (node (lf 7473132551373956) (lf 8313150821636104) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120483) (lf 16245742149692) (lf 120483) (lf 120483)) (lf 205107)) (node (node (lf 61174439) (lf 15420593586252) (lf 61174439) (lf 61174439)) (node (lf 31863442061) (lf 5992769489751052) (lf 31863442061) (lf 31863442061)) (lf 65919723) (lf 215971)))) (node (node (node (node (lf 99987) (lf 26222869534) (lf 99987) (lf 99987)) (node (lf 55851) (lf 33349009528) (lf 55851) (lf 55851)) (node (lf 32132404879) (lf 15961736378380) (lf 32132404879) (lf 32132404879)) (lf 25166254492750)) (node (node (lf 39437) (lf 66649123) (lf 39437) (lf 39437)) (node (lf 5588619561984091158) (lf 14524542382092) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 13079559568426) (lf 111303) (lf 111303)) (lf 66973427)) (node (node (lf 48049811) (lf 25005945886) (lf 48049811) (lf 48049811)) (node (lf 50691767) (lf 14527771484202) (lf 50691767) (lf 50691767)) (node (lf 59095757) (lf 16240104994854) (lf 59095757) (lf 59095757)) (lf 17694254547136)) (node (node (lf 7824008820896910) (lf 8953897401511990) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 14114132489) (lf 17614233421832) (lf 14114132489) (lf 14114132489)) (lf 62245541) (lf 212301))) (node (node (node (lf 51714693) (lf 17480967322678) (lf 51714693) (lf 51714693)) (node (lf 28604941) (lf 8953899817431112) (lf 28604941) (lf 28604941)) (node (lf 25469513) (lf 11703823127566) (lf 25469513) (lf 25469513)) (lf 66969295)) (node (node (lf 14177456166022) (lf 16517141916696) (lf 14177456166022) (lf 14177456166022)) (node (lf 50688695) (lf 16247764342798) (lf 50688695) (lf 50688695)) (node (lf 31765077) (lf 34408054840) (lf 31765077) (lf 31765077)) (lf 34559355609)) (node (node (lf 24872563349) (lf 30106239006) (lf 24872563349) (lf 24872563349)) (node (lf 8950050334534814) (lf 29980392508) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 24202299619416) (lf 17617732009002) (lf 24202299619416) (lf 24202299619416)) (lf 205077)) (node (node (lf 22051) (lf 8950599403475002) (lf 22051) (lf 22051)) (node (lf 20748875) (lf 16373517940744) (lf 20748875) (lf 20748875)) (lf 60657319) (lf 215387))) (node (node (node (lf 52240007) (lf 27700068430) (lf 52240007) (lf 52240007)) (node (lf 10770410849977362) (lf 17487013411918) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 43603) (lf 14312731080718) (lf 43603) (lf 43603)) (lf 17624594501840)) (node (node (lf 76309) (lf 15418972487704) (lf 76309) (lf 76309)) (node (lf 65372857) (lf 28371402820) (lf 65372857) (lf 65372857)) (node (lf 56988313) (lf 16248977021032) (lf 56988313) (lf 56988313)) (lf 130687)) (node (node (lf 79499) (lf 14044590807094) (lf 79499) (lf 79499)) (node (lf 11428729413) (lf 67216956) (lf 11428729413) (lf 11428729413)) (node (lf 6381115388755739682) (lf 34408003640) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 204069)) (node (node (lf 85639) (lf 63009850) (lf 85639) (lf 85639)) (node (lf 28105348749) (lf 8313701114325004) (lf 28105348749) (lf 28105348749)) (lf 33481411273) (lf 203119))) (node (node (node (lf 52769417) (lf 52528712) (lf 52769417) (lf 52769417)) (node (lf 64317093) (lf 66707582) (lf 64317093) (lf 64317093)) (node (lf 32939281045) (lf 8177087867297812) (lf 32939281045) (lf 32939281045)) (lf 64349909)) (node (node (lf 76421) (lf 28494047256) (lf 76421) (lf 76421)) (node (lf 17205419664554) (lf 15352403632164) (lf 17205419664554) (lf 17205419664554)) (node (lf 113307) (lf 16377276037156) (lf 113307) (lf 113307)) (lf 8989227831901374)) (node (node (lf 29569922196) (lf 27428165686) (lf 29569922196) (lf 29569922196)) (node (lf 101959) (lf 9776435043336) (lf 101959) (lf 101959)) (node (lf 8530729332999330) (lf 16248963387452) (lf 8530729332999330) (lf 8530729332999330)) (lf 198969)) (node (node (lf 61164169) (lf 17482177903692) (lf 61164169) (lf 61164169)) (node (lf 8317833031813260) (lf 11701117277196) (lf 8317833031813260) (lf 8317833031813260)) (lf 62772939) (lf 201607))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c3d0023c35d1722f86be2385d1301981493bcd00a3bc5c4f2929c4d743c64e6695d0b1c08f6b4028f6a24c5d0734f8d462bf5bef2319bed740c9e67115cff23181f226a890973eca6222989ae2a74f533f38f5173dc0de09b5cf316a82916d4ca6e19a9b51738ca620d49ce173bc62e1a45c730ad9c715d7c6565d75ceb2338a25739db260105ce3091866e6cd5cdf07b8299736ca3e2288a9d735c92a0985cd30378261701dc060848f9e0c58eb33c88eb1733c4ce34e86561574ef73fb8ef5732c266731cf8e3a4cfee3a45cc334d8d2e2bf5cbf2909c9d72ec1e60105cb729b86626d45cb329a86520ce8a2237c5c7729a86526cd4e9f71d8e9d72bcdaa3698afd72ac8ce3698cdd729ca6a36b866a37f5ca32318a462425c9f2318909240c6d62405c9b2c98c21725c8c62404f973e68f956d8db62099578729a867a3198df92eccbb25e15c932e1856a3655c8f31b8c762bf5c8b33e8d062bf5c873198ded720c4ce1805c7f3128c562bf5c7b27082995e4ca5a5e45c774028f8571cca6e19082460ce579329f8f864028e9e401979171bc9c25d95c6b0d98a420bf5c6726e8bca365579f29889b25e75c633e19c5f4029005716cf866ce5c5707b82fd714c69a3608691713c1f20bf5c472968d261898dc5703c4262bf579f0da979d701c98e29f5be707a81da0105bb72988a422a95ba31c287715e7ca423888aa53cdd0023cd579b22f897623a97972e69b393d7cf5e4008e8d5e4c31624b8dc55e3c66637c578b36b8d3229a8e0a18e8df15e1cd3229a8b9e2bf8daa3128ded5d9c2360a6575f133855d5d3c8c63409b9e2bf4eaf3e68ead30cca6230c57472688a4a2414b7f29186d62414b7b2df8b7a25b570b36b8d4a37c4e4b0018e4a5cc57033fc8e973e68e955bacb26309439b0e396e90ddc3760e656eb045842d0ebc5362d983ad545c12628955132fb8ee53f7c93e2509bb53c6ce7e3f08ebd3bbc9ba2f58d910ebc3760eb4eeb3b38eb53b9c7ca1fc8a253b1c70e1dc4e771f18a25396c1167014e4f1c480411b3c6a623786cd392c45a5dc4d9b0219ba1362cd8a2508d99391cbea30842d70b582d20104e43390800d132c2d218044c30de853213041d3392800d002cb3e308400739d83865dc846610d846a5ba974e5e481162fd842e1729c4a5e280061a9800a5e6851214284fe5c297665d7838206981d25d1848612297865c0852e12f8eea3bb8e4e3968f1a395862a054815a00341d30e0853212f8eea3938eca5e383ae5e18b663f7400b5dc846a5e484365d38bf60e184665ba811610b85ca712978a001800a5d983de0fe84ee14197461da975e5c2837a70381d1002d5120458bf60e1842e172807a545800a3918ec63b984ca5d785f617c84da17897865e397460ef80421ad8a261fc8c2d5e3c37a14d83ae0ea8b6602797961269701132c3823309c46130400b2fd9c4a5e28b1a5e34007001800a017970a14484fa141979a5d797662c68cc21328ee6391978f3ea8c225e78c8a32797965e38d5e6f95c4b1fb8c2d711c52e14c97861219745710cc062895c3f3538c2d70ecbee30b46fb1ab87ee1be5c371a98b1a23786d170cc7e61f08a25074ccc206981d139dcb3e5e4846a5dc41d307484ca39d8e9b3fe8ee5399ce663a64fdf1259795398ca1a2004cef33b81d23988fdd70bc0be25b5c2b1ab86f93f6cf2a3f08fd93b3cffa3b14e533948ecd353cbee2fc8a250f6cafe01083da2bf80423539c2709285653b7cffe3b75c2306984bd707ce5a3bb5c1b0b08601705c6ae0228b4a1bc5c132b98c21703c8d6237978a702c6ae0228b4a1bd5c072fd842d3a0c37a0eb4e633988e81700cbf63085bff3b29bfb3ff8ee9202c94615947ff20289f61ff5bf76e583056fcc9a26fbca4a2425beb302812a10b5be72d58b8d30cca3a2678aa130acc2a2b18c316f8c37e02783b16f7d00a3a75bdb2cb8bd96f5c9323a98fee3dc5bd36f4945621994596f4c87621a94856f3c0962d783b16f2c2be6f1c12a2895bc33358b2a3445bbf0da9bbb16986a16edca622a58a9237b8a1a2115bb329889b23868aa56ebca62221878a2125bab0ad83356dfca666df5ba736d8db22bf47776d683460b2c2ca010476b1dd893e1da5ba31ab88fe2d086f96e7cbfe2fe8a256e6c9be0a75b970ae82be0104b9b3e28b974008f5d2abcb9a2ab8b956e4c2ca04b5b8f1df87a96e2c79a2155b8729a896e3748a2507ec5b207e829d6e0ca661c2878a22088496dfc70a2145b7b1c28a6222388496ddcdae37d5b73298889a28f8a9d6dbc78a1fd5b6b12686056d9c26e6d8ce9e4028e8917fca5e0ac8da20c682a73718eae3e690190a4c2a6251829117ec5fe28885f96d7cb562f98c3d6d6c23a0b183456d5cb2a2f65b530b383396d3c9622509b4b03f876d6d1c99a15b8d696d0c96a25080fe07b9b3f16c829d6ceca5225d8a2e29f5b370ad83396ccc2220c55b2f28c887a1ea5b2b28c8a5221e8a772638a756c9c1120468a25) (ReplayFast.packedGroup 6 0x3d48f917aec92a2065eb718682b27655eb3208881e24a9eaf27883117aac70a22c5ea72fa8c257a8c0ae1025e9f25888557a6c8c628989060be807e1f19e397a5dcca29e5e9330d8dc17a3c6224025e8b01f86f17a1c78a31a88457a0ca4a0818582727890634386f27059e7f3f0841579ec212057826279dce927885e730438149735ca420c0433b25a83393d7c8a629089ae2a847471c0815e1d19e2123acf5e23a47473ce87451d2c74a1d188de7354feb054815a3fa450f14382fd79bc24635286761575e6b01c8101774c1363904f0b7748f09770c2b27705e670298101798c212797c15e3e65e5b3d48ea9795c9a20818b7d794c14e0675e4f2588d95792c5827605e4719b9d81350cd421358cdd790c9de3705d771ae9d7578fc4221815e3b6c98149740dbde717970b74097093e9c99e3e95e371e58c4e2115e3304585f93a1c8be1dc876a1bf86ba3a18b962385e2f0b3834578ac06a0405e2701987f9775cada344423f08f9dd5782c1427825e233a98f4e3e65dfb1899dfa7115e1f019814a0098101786cda2785cd1a3715d5715b9d55784c70a2125e0f0508041782c7921fe5e07085856e09b5e031c0881977fcb363084fa30928fa177ed01a3ab831d77dc9b23868a9d77ccc6a2134b9b2e688e177bc8e62e58f8a29e5deb0818d11747ca427475de708e8041778c98e2a15ddf2519ba9776c0c60985dd713481b9774cf722e35dcf2d086f1772c78a2115dc72908aa1770cda218682a576fc9e22065dbb29e8b9a23a5db708e81b976cc912705852576bce5e2af472f35b872e3da5dab2cb86f1769cbd21da4f5f3d78261768c3ba12d5d830ee8565709c3c67095d5b0ee8411708cc0210b579b09b8e923e38a855d3c3126f790033e18a853ffc4fa0f985613fec3ba3fbc4ce1554feb3908efd3f4c3ba1554fcf0e8839e70a4fcb1c287613f0c06a01c89053eec0b225b4fb71b99c953e9ca3a2a74fa308f804133dccf65d34f9b2959d811ddca6e1dd4f830ac9d592ecce022ec4f7f28b979917fc62217f43830e09c2107ec9aa07e431b29783190eac37a0ea4a872948a85131c38213144bf0e084bd0ecc37a0ec441f0df841d1b2c6a61b246d31a986d1206ca5620648eb22f88e9238c8be2384a832948a81371ca5a371432329783210c4ca5e0c4431f297831d372ca5a3724dc32968dc1208ca56208481f295881d3cbcf9a3cb4f6f3ff8f6d074cffe0744f273ff8f253c4cffe3c44e7b3ff8e793aecffe3ae4f7b3ff8fb93d0cfce3d04e6f3f38e6d332cfee33249333fb89313ddcfee3fa4f334008f313cfd0023cf4f1f3c78fc93dccf1e3ed4e573e08e5539acf8239a42273f082253c1cfc23c14e7f3f08e7d1c1cffa1c14e433fe8e413c5cffa3c54ccb3f48cc92afcfa62af4f6f3e88abd27acf7e27a4f333de89e924ccf7224c4f2f3dd89313a1cf6e24c47073cb8705395cf321c142273a18225003ce560035d9f3469cbb36882b272e5d9b2d783b70de83b5765c2220c5ca5e0c55d932638a7b2948a79240c9a2291890175cc2b60d2822e0ce4dcf2968dcd6d1cd1e6d15d270d99d2571dc34e71d5c6f1689c6d5d1c8c65d15c370179c356eaca6e6ea5b7729a9b756e2ca666e246eb1ab86e91bdc6ae1bd4cdf2338cdd06ec8d206e4aab2988aa92a9ca622a94aa32988aa12a7ca622a749132318911241c8c6241490f231890d1e7c6b61e746ef1ab86ed1bcc6ae1bc484b29988491c8c6b21c8442f0e3842d213ca6621348472998845214ca662144857299885537fca6a37f4def29a8ded37dca6a37d5733001973113ac39213a434329b83416cdca6e6cd433729b83350ceca6e0ce433f29b833d37cca6a37c4dfb29a8df9750c9ae75c465b1969d4171cc34e71c5cab34f9ca9396c38e3965beb0e39be96dcc9ae6dc5b5b29b9b59763c6de1fe5d8b091866e0d1ca6e0d1490b2698a4a23182062425d871af8741760c3122788819242cd0a2424a772638a5209b9cc629d5d7f1e2880175ec0c61ae876575dcb861d85d732988a3e2268aa1736ca627364f371c09b8e1d08f363cf5d6f34c8e025e35ccf16e8236733578f29a8dae5e34a7f2948a7d75ac78a28f88861fd5d671619d2d402ca5e08483153cecfee3ce50074028a5a4018dc5721ca6a7215d633688a5a1878d2637157935e4891f248891e0a95d5f16e8d89756c98a36886225e45d573478d6d239c8be2395d530e18519753cd323634e5f0038f823975c072979c056ccc212099570b29786266cc4f2329a970939ccf2239c4f474028f45240c8c62404b7f2318b7d752c0c61dc5d472249b7d74dcdae74d5cbb18882a729682a5156c99a156420b0829cb9750ca6e09182ce0d15d3f1e28a2574eca1e2015d370b09c8174ccc6638f57030518305156c2665c08d69155c55625a85590a9c2a60c55d2f07c823626a829974ac9fa27f86015c2c65e5c25d2726d9cdd748c2c20bf5cdf08d85867375d1f6e582f96fcc8c66fc5d1b1938691)) (q (ReplayFast.packedGroup 6 0x86dca6629887e222a61b32d58b9186bc5e219f61ab027a199869c86240161a302783b1867cb6a2998a6a2fa8c86320619b2d983b1865c10e05f5f971609f95864c09e2d783b1863c57e159618b1418305861ca0a27b8305860c10e859617f3e19fbd85eca0a281a1797efc9767ef617b133860985dc86e2a161730eca16f2e4a16b3dc8ed9859c0a605f4efb26d8aa5152c2221898efa15261632708d95857c51a23f8515856cb3e30b61571d69c15854c3620bd5b9305e8659316cc5a1c588451b9ca461e2888a30686e61fd41670599b91853c75e2cb80721bd5f5b2199f59852cb262cd8d8506bc1ae0478041851c9862a14e9f246892a29e8e9e0c5614333084c184fcbf62cf8c2584ec1f2241613784d9a02117984d84dc45a11997e9677d9de699843267d59df10d845a6776123149845706c84e9111c44611597fe11297d9115c456848444761099fa1119a6984ce1321138472678613360484425f95a0784c9a0611a99e984cc45a1189ac969fc5d669f5dbb25d9db984bc5a61a5602b25da02984ac8862a7612767c845e60e612311e99d5847c5da654611b0398041845c87a4785c430d39c41844c98a29f610f207a10b2718a79841c64a6cd610328c8a7983fc172059804183ec0c682560f7122840d83cc98e21f80de2a19cc678160ef0e2838610360eb0208911839c0820228905838ca4a72560470888d1e2628626811a0038008a7d2dfc2c20c1455b26889022df8ce206f85591ebc7ae3e260df2929d21836cba23178cb9835ceaa3d48ea6297815e1c089322748819834c99a09960cf0b08301156cd1e15660cb27e89fe18160c72f48771830c3c22e060bf22da0ba22c5b5b6d6a0be0d18776287871a21260bf2598242212879a01060bb2688b7d82dcbf21e760b3268877182bce12194869971dc07601f8905710c2b60c043432c9840d0c2c42e6fa9c410b2e08a0d0833e09082c90bdc2f627f83092afe09671d409b274877e1e08f6a2af809a39560ab2638a7d829c2b629382fd828cbd232e609f28687f5826c2ce0cf609725189661db60933a79d917a5ca2e25d9e95823c3a61515db70b19db5822c23a6cd60870ad82fd820c83622c5e9721e9e957cec9ae7ce607f2868df5779c2427795cb318c86990cece160ce8aa6250894672c433b27f89fa194833a1948df1742ca56742604328fa04181ec99a0379e0581dc0c61d9607330d9d971938df96d8c2226d89d9579ec70279e606f10b849a36a8dfd81acd1e3469341818e06210c845e11697fd818e0625f58466675606710c84621169a69818c43a10d97d92dcc98a2dc5e7b0379e79817cdce7188a792dcc97e26691f12dbcb722db896d815e05621251d3817a05a262899a26491d1817c976260897a474605b47e898e532605712888451ebcf3e1eb50074018a79732dcca6ca60534c7927618994e5813c6be239604b2258aa9811c9ce27282a5156c21615660432288aa980fc9ae2a9603b1ce99b180dc2c27db46e315584fa10142031b882025d16033214893e2a75ffb7fe876180bc59634e9fcd401d0063e1602b3a79fbd809c01604060230488041807c17a2154643190857e19684ce155848a17e601b2fd8009805c89631a8cb9804cd4a7f9600f3198df5802c9f62a760073388f766d160037408f857ffc88a2135ffb01c9c297fdc6b62895ff32d18d117fbc5a61045feb16386957f9cc6637e5fe33849fdf18e9fdb3199b757f5c6ba1fe5fd33879f4b1659f497f3ce1e7195fcb16b86957f1c5ae7f0c6321a55fbf28b8a797eecc622115fb738a86957ecc64e31f8df97ebc96a0d15fab10883d20105fa716583ba155869613f8d7a1025fa31478526134839e7da80417dec57e7de5f9f6ce861a0ac8f866f79d953becefa3bd8eae7e6d0125c257930ac862236897917e5c3ba1025f930e884097e3cbae2f18afd7e2c3be1015f873f385257e0cb362fa8afd7dfc6161a55f7b18b86957ddcc7e12d5f730059f697dbcdae1805f6b29381426fd5eaf0579eae2075f67067831204c82aa0c15f6327887ad7d7c4261815f5b057819d7d5c15e0c45f532938a257d3cf8e3a48f863bc8216099826e06f80c6147841212e83a61505e8f0ac9e8d544c78e29387fa1fd82de5445f4b18f86957d1cbce3625f432ce86f1770c2227705e030579e013cbcf2e3fc5ebb7ae83117cfc71a05d9bad7cecbd22298771753ce067535f371e488057ccc5b20a45f2f36b8dfd7cac9621dc5f271c288457c8c0e608c82957c7c0e608c9ec97c6c94225a82957c5c07e1bb5f1325a82997c3c1460105f0b28788017c1c07e2d086f57c0c15e0c65eff2708bce1718d957beca2e25d88721af9ded757cbce7575ef71bd8b3a2005ef30d19eef058816e0105eeb0539ee7222878a77c5ee32939b960bf5e5f1c09e5d6dbc88a6db5edf1978dfd7b6ce0234c8d957b5c3be0305ed334c8ded7b3cbc22bf5ecb27085c60a75ec72d29c297b0c5166f085257afc96a0a84f93) (ReplayFast.packedGroup 6 0xf24d47384869534fcd4634f9cae71f8df5867c5261458cd634461871ab8a4a85ec206241613b23286b22708d3225b602b0b0863a7db5f6b16a869158eca4a58e5f032678a3a7255ecf1708d32382a161720c6ae58e5c4b36e8a25701c1ee0bd5bd328882fd6d2ca2e401492f1888dc60c5c92e0c556b70e5844611da13117ac5ea289565b26f86ae1ac8bd26d255fb35295f9593c6227c0563b26aa1391ebca32218877e1eb9fbd58cc2b257b5607292890557fc9c223286b234e95fb08d896d57dc5c271e55ef80a8315579c24615943cb15583c60f282d6578dba618055c33809ed156cdea63078bee37b55ab28e8905568c8fe1bd558f2ea9ecd2fecb6a2fe8afd561ca423be556b2e19f95559c9ca2799c05422c3ba8634d8f1bd87f527bd08a0a88a0a28189ee24e952a11390de2fd8e5a42f869618084de3638ace1ab956614089063088e1e3445567113952a43782a242f908a552e22e1a44d8f437952a045844e42282a242fa1e2877848e0ef8e5a2818a0a18084de1368bf60e38d8e57050df437962a11695ed437c43688d50bf18c8e59422e2460a8868e5674d8f2828a06019a1be12c8116010842e13686011bec012130c026052444f88c845a11a96050a8c44e54a84c20a8454b01f8b3a1be44c3113952a15295f610d846a57b84c2581454b113952a116843288c962a130ce5a1959c810a8c44e567958e11390be0a880fe130803a005802656884ba0e48a66298a1d67da88aa154908a43795666f4854a36393ee21d93d9152cbce10283a615242a3257893a88682a142fca6229b95e1130c44e56c95a256185e213683925638a0a298895e29b89ee24e90be10584060ef84c201080760a7a24142fc3921138a662988a6e019a1be56a804242f90ca40fa1fa21b815e0dc954a55a80fe86da06556ac44e2988a6e579558711395b256884de13683925638a0a2818a6229b958618195aa0458426570806601095e703995e30dc959d570c4161018b760ef8afe0108b2a01d852556cca6a29b867e87c9585130d0da2f384c156aca6a29b90f240f862641755a3563844e145844e875959d563c44e888959d561d5fa116967d559ca6629892c24b288624af50df2998a6229b924a4948862491508b2998a6a298943a50588624ff4d8f811940e21893f5154e24a57f44c329a8a6229b90dd113ca6229b84c288784c20e783a20e1895a24e956686195a211384fe879855285ea24e561908a58a843e5a986fa5ad8d8d422c386256893a10d965a563846a59386fa58e88de363d0c68988042364810e0f9a19e12b455356884c25598552363a1f259f843658c4d8f2568a622578a6e24e85660f895a9154d5a2113a1e613f84c2559a1860e783a20e18a0a281895a29a8a6e24e867e561855208f8d42422804204384ae56ba25e363a1c236455af3178c522bf55a31309566861839e2828a6a29b811656895ae19f958608fa23956bd5a21309566861811610b8c02298895e29b893a0dc829e0f8a20d56ac29e0dc50df43c90ca40f905e81190dd568c4c2559a1860e78386893811656190ee0105587298895e29b893a0dc80e60a7556787584c1113ca0a281895a257860a5599586157a1f259f844e58c55872568a6a2578a6e19f83ba15855672818a0a182895a29a895e29ba26a89b856219f44c30e895ba884843611a95aa5778bf63969c4a172958656ca22a13e851256ba26a5798486125849233095a257895661309bfe86a558757089ee24e858216d8506142958624195e6237a26189aca0a281860289a626f2828a0629a8a6e182a26a0ee867d89ac95a257855e87c96ca59f626756e846a57756b756596b62379685898ca6a2988a6e50a941a49392c68119421897ca6a2988e3a88f554b57f9642110968d113c44e552625b13e8601895c3920e38609152cd26152559f56e845a5675bcf0de9bcd894c9562579ed5893ca0a25784da06e624b116968d891d60e11696c5890c3720bf623f5b1966310d966188ec38e10b8aea010623710c95f588cd6a611895f588bc2e6149622b28289ee0bf56cb11a84365b24f1b3c681c95b2d6ca3969631889c492182552b88995461169529889c45e11995f5888ca6229ba21f16c8371886e1d60a762170ac9009884ca0a27b8301883e1be12d620b29a8a6e88292b24f2862648f620b29a8a6e88293421869291882c622187922d422ca6a2988a6e42290f2432903e87390c5870cc92870620702b80a612b620329a8a6e42290f2188903d87fd24e1af924187ec15e55961f329a8a6e87c923287de1ca49861f329a8a6e48992da4a5c6224a561ef2ac84c587ac4ee180618f256895e8635c832828a0672061e3048a1e1770cd2677061e727b893a13e84fe72761e32998a6e122a16610161df102a19e12d4eeb3baa1a9876c3c210261d72988a6e874c1ee0dc61cf28b979148cc6261879231866c09686661cb1869361871c5363a061c329a8a6238d61bf2998a6e86061bb3b38e81))) (q (q (ReplayFast.packedGroup 6 0x29f8f866f790766398b5a33a50772628a7e3e38e924b7932245d80de084826e15a86c51aad9ea4bc8dbe02686aa41d8a325e48ce64de59eb02687a2639918633992ed4bcc09a4bc8b5a4878ce652052f302892f24628ce70378749026cce602659038a09a8d63fcd1a785a2aa36891a9339c57e339920152ac622786520318f869133ad2024eb821288582b21858312053815e0ee8cea52a4ce721e8ce5639c57e18b906d339cb5a3398b5a18f8a322628a7e3e78e723e19c5e15f87a241b929234691f748f813e3688dc230d8bd20ee9d5a12d80c67944ce7339907728c87a218f857e41b8f8346a8f824874ce728c898a29f8f8a3cf8f866f7857e33990761a59afa185846611a9f62402507728c898a29f8f9e39c8f866f7857e1e8868a41b8f125e490ae42a813e2f483ba7e59d5a15583a203184d656b819e05384b53c4c2124f282b20c4814e05783ba5318ceb31a84b5339c21228c898a29f8f867179bde15f88923399f7a1a58616559a2160c79e160579399339ca322628a7e3e78e7215f8caa33a97923398f1141bc2c21339d2a17e85160c18f1704591f53c4d3963a6c3ba3fb4ceb5318ce704f9f5a0319d592d6c646384a011026c09a3468a770289341026c87a026931d1b1c64e351409b02686ab28c80a218ad2b248b8f824d040a319385a6351409b22f8a322628a7e3e38e923dd8f8a3cf8f861c98a520288d6a35b8cea339918648b906e41d82126cc8a7624c88de07181c20328b5a2e4809a3ea9dd21ea40a328c898a29f8f8a3cf872615a80a23578bd27f086aa23786291aad8fe63c8ca611a990118aca3204f9b2e6e3877a4c28613224a231028c5ca18c918628c898a29f8f8a2e588e21b086c61ae9dba3e38f7635988be3e78e72294825a09789322d68b923ea8fae3a68eba3c483820dd861202898e667a84fe6a640a33c5813e06780a21aa815e18a4abf384863a1a545431508abe51081ee1e8834a08b9baa73ca1520199e711d2c98a28c887229e8f8e3a48f3a2e686be1d28742357892a29d4abf1508abe51051f701e81492afcabe47d94e94c5cd1a4cd51f771c933251ca0f24844abf53a9e962af931606f898a08191f615b8216732531771c82064c54abf7a5a2ce3389c726fc91f64c5821615b8ce26fc834e28c87a2355887a6ca8a763e380c63dd85a6332852665f8b863f38abe38a5e977e181be8b4921215b82167a562d371c933181bc2b681b9b357e1e2ce71c834e4cc921215b82162358ce21e89e9623785a67e1997181bc33e043a06d8b3dc7248493326d18ff23e59b29150c5425105eab1db9eaa1da5cf30d881ee73c62cb07ba2c92e6c8721af8b9a29e62cb26aa24e713a2226e562c731f9d2f37f8a1a737c84e215870a22e5bc729a8dae6f186051b8c3ba1b85aab7b09f9566ac56e6cc45932e19f4d150d4ea4a18542484a2c60d8859274b94d653a87a273789be51c9aaa21c86be22e99a98b1ca324cc898a29fa0463e194fe6f79eb64ef863a3bcc3627da454353a8a326ca8f863e39bde3bc8f763a485424cc94ea084a2c64ef97920aca21653f8312185814e05794ba7ddc3ba7dd62c715f8d5674d862e7ed45430848d1e15ba0467ad94fe4ef863a80d84ba15083a6169a2b18b0dc1624462bf0e18515884c9aa8845d5b1639d598aee1e201e806610562b708481be0979f658acc99a09b8d6e0318b8610462af0e89f958aad56637162a70e885258a8c3c6104575f25089465d7629f0849cb96aadf166aa86ed6e8c9ae2239ba16b1d9822a69ac58a6c77e05783127968819711c2160999b623a289e67179c458a4e292664629778589e640262936c48a9a6bb4fef1958fed85eca42267a1798a3cba22ee9cad8a2cc6619c84b58a1cd1e34692d9886c1ee8865aab07f82f5692da4a69e9aaa1759ac9692e28669a85ce692628717685d26a862836958d5e6a4627f057924d89ec6b2232896d89dd63a26a9dce8846273136a26f08a81b989ac93625482997c4c9427c4626308c80c1897c7127b55acf27e8a220be5ac30e4838a15858e76399ac22379acd893c1ee58e8a4a26aa2122d086f271d82f574cc2be07b85b274482915e3c6665e39d327cb624b0ae839213a8af26e562432a98aa22298e2d88dc8be28d8f3188ccc6a7c9459b19c8d4a08d859a760503b149851633584e940dd03640e804188ad0464128041888c23203a8295887c2c2715621b03f9f31884c1f26fb620f07b85b20a661f329282c2879c2060bf5b7f31a9b7d878c42205261d7290a1d5877c93e2a861d7267820672761c328da04d81bc24206a8041816c12281b5dfb0889df9422c63e4225dbb28b9db9781cbf68565d572dca059332c99a75548c32669e051c1c8c233246ab1aa8705395c6aa395613b29aa139568cb42568612b28fa129059c79a0595e0b2939e0974dc65e74d5d4f26c9d4d77bc97628b9ded56ac99e56a55870d995850cec35e0ce61bf1379ca986dc2b60d282fd0f2c4ce0e8839e) (ReplayFast.packedGroup 6 0x7ca0de2929c8226a963a1e89c4e1e89daa7115c4f080a22271385aa759a2ca89283868575dab0d8a24d711dc4676a46eb1bb86ea70580722cb8415711dc463519211711c5a67115cbb0849cba4ea49eb24c89e9711c99a290836a7d88dbe76e9cee74886921a881be1858e26711933176ec36a76e8e261a85f637d89f7b3859bbd7d8cd4653f5f4f01d8f117a8e1221465e972b18aca36e5e9301f83057a0c9e203b8415794cac23545e330af842d785c99e72f9dce56a4fc31d68fc21bc5dd30b88a2576ed4fe48491764ef5db32fd842d76ac30e026532f76a8622186932d76ad3ba18992a5732c9422518561711c56e7115c7f1d59da96dfc5a61a45b330b08dae1815b2f3348db96aac71203b876d6a6c15e20659eb67a9979692cac62b98d114c5cd1e4c559eb635825e5c755e30198f1155acb4201f9c294adc2127d551671169a2944aca4a14298fd427c93a289509b13f9a493feca6a6fa81162898daa10b4f830ee84a5351c36a3899bb918ac7121dc409b02681be150862a3518f823fe9fe2811921d3fec09a18a8d4606f8f82081909d218c8628404f830889b2a15b9cc68344d474828542026862a06f899a15b8f827f88d4653d4f8318a809a06f856e088a0d23a29bde7ad93b5351c626711462b0268542426862a4618542026909a18a8d4615f862e07881fe13385fa155903240b9fa93c4c1160524d4718a8b5a28c8f8118ac98a06f82126ca8f863e39c5e3a49b32098856a031862a0b08f123518d1a8aa861641e90723398bd2105841213e83a20f095e1351cd4618e9341351cd464d04f136ca898a06f8f8e3a49b3215a862e3fe462b26281be6ca8f8e3a49b323e19c5e6f78a323c4862a18595668859e1619392b518ac56a35186293c4c21226281be6ca8f8e3a482620319b3215a8f86717912a2d6863e6ca8f866f78f1144acd1a8aa86161b8509b4828542026909a07881fe4ca857e133862e17e855644b912a7ea509b4598b5a4ca409b026927e426809a150956a4829fe208894f61899632169853d679ca4a63fdbf28b058e71699fc15d1cb36344556b482956a4ed56333a99f9914fc56e3478f763bd9b4614f8ce212e851d55ac61a15b822234785a67ad8ea63dd8e923bda08e8ac532369d845a67952f31939ad14b7c71a215526b1a0999d426c09a426927d499d56a35951f72928a25426c09a426920945dcd1a8a7517321d87028a6509b02685424269329459d3b60849d9e53d509b4268212767857e1cb94f5426c7a263993b541dc12212d500705d8041026c09a150916645c90062628a3221e8a7a3e1909a41d5173401898a28c9fe221e8a7a3e19bde7ad91a9459d006458509f08891fe46a887a186963141ddbde8009075426c98a28c9fe2800921d41ddeb646b50076ca8f8e3dd8cca6d1898a347856e395cb8633885a67d349e32788415370c3ba12a4d3f5209e8e4de4ceb71da1e1339c0de4bb4a77037929921cc62263f480b2249b7d1b1cbd275646ab34f9fe5026c6aa45885421aa86c60268a4a2628a321e8922e15f9db23388d0e33f880a3468a76368926621c9b2a4018f8e1858f760ee8d661558b8613f840929dc7a2639923d202d292411904a1918ce51b1c7a248b98e62d6929248f8da234687a2639898a28c887a6ca90063e18f9e1859c5e39c91f51aac54202686aa1b1880a29d87a26398a325e491a929dc63e29d4ce73848d4a71f8df929dc57e1a58e12487480b6ca8f8e3dd898a1e88a4a15f9db23388a763468d662e198e63e19c5e63f86161e8857e2024a7718f9b2a3e19bde1e8857e63986963848f11202de820ee878325088091b1ca3229d8dbe18a8d1a2628a3221e8a7a3e28f3e3e19c5e29287a20b0a0de0c181321b19e8a2449186346898a28c887a29e8f86717a2aa1858d1a2628a3221e8a7a3e38f763388d6a359856a2e18781278dea204047831e89e1e105839e13f874b78c81491b1c7a23439db2244868e1ae8b3a2cb87aa32b89de7a446ab0269bf25d186ba1aa8b5a1d287a26398a325e491aa346898a3388a3229f8f8e3dd8d661c9813e1b1474b1d2921d1dec2ba08f474b28c898a29f8f866f787a263993ca885861628c898a29f8f866f787a26398f111cbc64635146ab02697461ae9bf23388a4a2628a3229f8f8e3dd86aa36f8d1a359862a28c898a29f8f8a3cf87260b0830604c872e21e9b2e6e3877a18491711cbc132346898a1b1ca3229f8f8671782123e28f3e6f78a5221e9b2e6e389e227789d21e083123708f6a0568b563958fc630f46ab28c898a29f8f8e3dd8ce24d086c615a8d6a3458e12095c64e7f9409b1aa927602686aa339916228c898a29f8f8e3dd8f8634688be29492667be874a095825e1cb4ce748b8b5a49a8ce645946ab02686aa33a9076346898a28c8d5629f97923e1919a42692a24da909e6f78f46717821221e857e797a2aa4e386160ee8c6a15584b6134816a05d80420e79aa941dc7a2639931d33ac98a28c87a2)) (q (ReplayFast.packedGroup 6 0x3183a5765cc6276543a70e98bd27fb62d746a861a8b55fbb1e2888a7ee62db258894e2508a4e29a82de289878e1f19d062ed87618b5d1aa47f91ee0ac886e57b62cf0818b7d7f8dfe21fe52fb4bea046527500f0c3809a52645df177900d7eac5b27ea5ce725482327395ebf0e98c3612b5e3f2509ebd3c3c2d678f8041177cf0e17762cb15093f18b0c2c289561cb4a5a1ca4b662ab11299397b7cd4a7b755a302195a18a5ccaa667627f3c78ed9773c9067739c9d7f6c1de7f6420b0829bf189cc3920e385f9890c44265462371c0885e1d062233d58eb20c461e72ce8c21877c56e00392bd851cad6308604f07ba1516d9c2126d98311350cafe33f8d414d2d34a76793fd812c0a60105ffb08482224615fdb0b4a2717bddef61fe5fab03c81f60a45b7b27d9b797e6c4f280d5f3b293a21d7a4ca4a8795e0327e82fd75dccfe3375d6736b906d72fdcbe56a5d4b28f88a22a857671619765734c2b25935cbf1f582f56f1db261e74fdf3f78c6222589f627e88462588ded618c3ba352867215953d77239f2d3c8cf863c882a54d1c6d658e52cf2528a254aec66680d50c328f88868779dc942cc87e85150872bf8c16420c78e1098c0d3c8c9ce29f421b3c8821a38f506f319a2813f0ce0e810450f3d19ead04dc2120c4411b3229f2d003c1367ea800e0d987a2046a24e26d81f20d987a258e8a422a89cbe2d08fc20a582320a486ae080850e4399b95003c11a00381367ea8366290a21e4d482b274992c6186822234789b62a895861e88d5641b93d6264908238b81ee43090c626d8a420d98aa25618a6222b85b28839f2289a8292259822a03c8042747879a78e810e3758855420c85a0c38896500a27e8358321003c1367ea89b629083662a89586094811a35590b2749a21e4ae8e2e8a1889651492964b390864d1934e420800d4b3ca5e0ac8da2371900e88d877e504529718992954aec1367ea836629090b226d811a355a2413d0c6be3d050b37ea81365618e0e046944141bc3668864f6329083668874f4325f8a362384e977e69d051ead0b2289465f3d68f627178f427598dc5195d63a89d8a4a07c9e91087c65641b421b38c8c9a04ecd4a1979f2d04dc11a3a59fa9003ca3625f88be219877e29787021af8e863d28f4e3cf8b9624c87aa813821a087813a04d800d45cc9ae2238a9d42dcd4a19ca22142ccdae6f1905b1818fe7302879d3f8dba62894f2f1aea1793a5c74a4714e8f0319f393a1c8761df9e0117fcd1a17f4e4f1999fd935bc9ae1c2888e1d948eb15283051ecc6b2393474b1ec874a290a0491d2c7b245c874a15b92d635589ae290a24215a856e3a3a2961e884ce5148d1a51088a62f488ea3388d5e147851a0b983a275e813e504886661848eb28d89ae084899a2978d6e3a181be03188e935bc4ce145839e35b4e8f08082064b58d6f0b08a4242c83051d2c7b245c8e9650988be26b82122668a5e1d2a28651494424b588a658c8f763a48fe224c474b26b8a425098a361e894521d288a6510474b34688be084899a2978f2e338874a06fa0d23a28e8e3998f6a2e58ff61bf88e675d8d6d1d2c4ce0b08306148807a1d24f2f22f899a3f98d6a1bf8f2d3f8c6fe35b826e2e19d493a5c7b226b91720b082122668a421e88202861a1d60819f9a338830642da28635a8fe23fc8f763a5826e03194527d8963218592ce416a1e21819ba61c39f3942dc2c229082060c1820242cc7a23d9c4ce1d2c6561d247b31ec856e15a91721e882c27fe8f6606f9cd242d90b24ae84ce14586560f25cd345c82c229087a27fe87b215a856e3d981be0c18132097a29628d899a1af92d621d84ce3cd85165048396787944222597313d9c21226693e68a58a368138f663999cd18a5ce9a4b147b345c87a20b09ffa084899a1ec81be4f9a0d23a38b968a55f171608e991ecc7a20b09ffa084899a290830604c9f164f9944250986be21d80de28d826e3cd8e8e5048f3e22587b211a9ad57fec2067fe62978709425709c5827095ffb2909ff98a2c7027985ffb0c19e172679c767855d7b223870a26b9ffa6e84fe72668d6a3f98ff22e58e962389d7a09b6283352867237f623335286727f962233839fe5867c896857cc6a32c51730848a424d782b2767945245ca04a4f951730848a4245c94123f79441812e1025104fdf3838c62225a04a3f78a9d848c3ba8a261033839cf9837cbd232c608f10c9a01003c00e39f81c9711c9fa71160131498b368675fe328783057eac11a50d5f9b3439bed7e1c71e2e05f636f79c5e8a55d1b0af8a256f4c9fa6f45c472888305046c7a2711836204681ee71a9d328545c4f2838855712caf22ba86b671254b32b38ade2f6546b2b48ae20e283862f68409046dc460d8811a16a86a1046dc460d885aa7469c4607ba15273c80660319c4e533897e0d88d5638a813228d87a2886946a05286be21d810e0468f3652c9daa24f9dbb259a20d76ac8563268849759c9de1ea5c4f7118362) (ReplayFast.packedGroup 6 0xf48fed1d3c3928af40f733981ee02680f66ce93e682e942503dcf8671780a2339858607b877a0268e5652a823629394424f990ee439945222789be6e680ea03d906e88c80426e58a122869b861d39e09395c0a233981ee293809a3958f2b2df935d395c58608d81ee1de814205193e643b90e66e680ea01040a3028809a5104ce70268a720c38371239ce7e3ca48e328b88e121cc8d223384e90e9e2564f540a302680a234792d5028c30e29c809a0dc81ee26283a64b5935e0289eb682e9bde4f98f8615643a70c38a72026837207b8a4e2df82a20b0830e29c809a0dc8a4e2628d5629792d643990ee088a0465148dae0e9942622f9b3a3e18f6a1bf9fba5e39412253870228993e61efa2d90e9ca4e2318e7658e40a34b594267e7935d026ca720c3836202683a602891e5156c87e2a140a30e980a20d8855a21c91aa87391fd21ccdbe262820682e8872476901a21f8f962a1455b0d880a20e99f1681191850e9c0a20d883a60849d9e29c830e026938a29c830e0269f1681192fd0e9ca4e028855a0e982c239588e6084a046262907241e8ef64c2886e0578a863e19bde3d19e5e3e692ee1bf889e1b589a22f48761239c212346898a293a046297931e22f8a2e6ce8f863e28f8e3e79bde3da8b963dd8e9239c86fe16988e606f8b7e0508fe233991424c2888a7a14fe341e90720b08a4e084898a0c3889e843930a21b815e8ada2b23fc83be05f48e709888e60318ce61ae889e7694e57028855a7c583a70849d9e81183a64ac46e31e29ffd0e9c21276783a618f90ae42a8a4e084898a15f82061a5a0ba4de887e0378a863e18f9e3959bde39c814e7d943a70848d1a2629d9e18f90ae42a8dbe2979cba22f9b3a15f8f863e386966f78f6a3dd8e920ee86e239585564999fa205d80a64e59d5a1c08bd234f40a30288a720d8830e02691e602883620e9921d3bdc8c6299878a2228c5a3f849df2999d3d191c86e0578f466f789e62779eb90e9c55a3849fde19183621568e124ea83a6081a0ba262918646a91ee7fe8ef64768d1e8359eb50e9c6460d8855a38493aa46191ee7fe886e0e953377ba8311164c78a18440a30288a720d8830e026859252852fb299878a2228c5a6db8c1a3059ce9450c86e0579f65164d142028898a4d092fa3e38f766d18ce216451437c580a229c83620c3809a528857e18f855a1a580a2084898a450914a4f282b24be8f866f783120538e554bedb3a2a195ee5394e570ee855612d84d6324a2ae56b40a30288559191cb5a156c55a0d89211156ca720d8830e02686460849ede4be855a8119d9e4aa863229c8d5638aa12d156d316262933683c856e51d855a5369b3a3e38f766d18e56332526733884fe499545f1e28882517579b21f80de5e65fd70178f261b245933e38f764d0a06a15b8591776c7e21f28845401c16a40146e306f9dda1b85edf3558a721918e2a8b74873487887246a5d3729381be0b99fd62395af73c98fad191c3621919211403c15e7ac46470d88a72191900d3fce2f662d46470849af6191933283c856e6d194723fc855a3e58f936ce94d5191c64636b898a7b78c3631f94ba21b815e1519eae3e48a856bdc98a3389af64cca0f2347856e51c855a5359b3a3e38f76164ccca169859174bca4a8b3491329382c2231a2ce0818e762445af774d86455d3cfa215951e313f9af5191c3622628a7219191e25d382b28b8a1162a18f866f79eb6193918631f8d4a74b8dfa053868e8b983118b8d74e0ac91e21918a72084a2e28858312185814e31f84b274b89626fa88558b8dbde3e19b2a526477b07887795d3ca720d886468b851e319183622628a720c3a2f20ac809a52191e221b815e084974d8bdc18609b62f329ca2e30c3809a4e158638ad82614b9ccca15b859145fc57e6184647191886e21f94ba31f930251c4647191917e0d891a21938c7e4c0937283ca2ee4aa517f2628a863e19bde7ad82b2191878a3e38e9229383621938c7e4c0a2e24b9917e0378212098831206f814e21584b2258894a37f8a223fe83058b8cc7e19382b23528dfa1a38c7e8b983120539da14c0c78a2209f25191c98a2a18f863d19bde0d89302191a2e246893920849eae30da2ef35283ba12da2eb81684a98b8c98a2a18f866f782b28b891ea057831215fa2e708398618b8c2b23e19bde084831205794b94c0cf866f793be0ac9eb645f92b64c062df18f9fe9842ceaa6f78f523e1a10a20662d72998c5a73a5d9721b8a3229e8f866f78f467654fe31b98fe1843c88a1e28c5a299870a78d9cea30686da6db5ceb2bf9ba673a5fef2738a79765c77e0579eb96d8c14e77c545f293945d57bca4e216886e21f94c6520878a517c6d682e82e61fe4ef721b8ef54eadfba2589d953bdc98a4e591ee21f82b2517a0ba4c2861a15b81be6d845473aa9bde3d48f8684343a7203a2d60e993aa0579fbe3e19bde1699f7e0c743a715b8d1e26282b27ad861a57b8ea63a48ef683588c21519462)))) (q (q (q (ReplayFast.packedGroup 6 0x24491ae0c38a724658371244cbca3d19bde38782122449d024e6886e5eb9ead244c98e3e28b9616f89ba2f28e1e7f38d8a2588d3a338876224492a145ad3c60e9916a6ce90b24da516b0e9830e29c83721b191d246b8e1e7409f4a45a51d30e9830e29c83721b191d2222878a293898e0848e1e4dd887e037979a499856a053884a2f3893e79351d3475920e4659d024758e1e4749fd24a753c724286c54dfc9a6387889e2f286d61d8896216f8d954ddd37e7408e1e7d29299464d0b22a1898e464520f3d19bde46b937e8a29399475c86e21f9365465dd02387916a46585967df9565474c2123d19bde5599e5e1859fea4a64d672638a8624bc86e52d46e70ac9c5e6f78da224b46c702886c647492fe1b98f8682a920d1b9c0a20e986c61b994c26f78d666e0814e74f93c1359c0a235951d302883a61b186e6530945e359cd6629c8e2a0c3a2de0dc46e721b91da3e19bde76793c11b1c3a629380a21b1878a22286e618492fe29c91d229f8f866f791d621f9da64699b426d89265475d47e4759e8e4dd46e702883a61b1945e359830e29c83724f186e5769db6274fc2b20c683121889d3d4f1ca662318a4e2889c4a222857e1de82061d383060508146010871a78d933f6cb8dba350ccda14746e71b988c61e2888a3168a4e27782da0b787fa20086ae305857e1d38d41359d3c63599bde3e190b251e4d677ad91827a3933d1b1c30e29c83720e98a4e0288d66530886e4768f866f79d9e469898e21b815e49980c61b19b41767c15e0ac964e0c49d3f08492196d0d37603791a5359c3a602894c221b91da3e19bde35992fe4f197927ad933d4f1d1a64ab82a64f14d6702883a608188d6530886e4768f865598f466f7a0ba35982221869e5e4dd52eb08892e96a6c86e559a17d246c15e21b9b422a189ce271891a0c69e5a6a65ccf8898601448c9224485cbb2738a81448c15e888881d0e9c3a60d891225105c8331f978971dc1ee2df512344883a60d880a275b9449448c3a60d8912251054df74094dd6f0c70284251230e98362028944a0e983627339121559c86e47951230b08a4e24294525599bc23e19b3a4489126529a10e42c9461559c30e6f08f866ce931e81495656f0dd024b55b4321b8a824798f85618ccaa32787fd5f6ca4e0c187d624157af30d8cb95e2c6667cb4dcf2f38d950c5dbde7178dca37389e60c5570b1678d914b3c59e4b355ef11b97d9559c15e21b9dfa47989ca537cf862a054ab0f08411528cdb236d958e6e98d3636453d71ad86ae201538b2f59d594d0cbce105531b06497ad3d0d5020a99339359d31a21ba0ba3594d0f2f58771244c6ba238463b1e292dd0e9cf420c38a720dc80a20e9978a48543a726382120c38a720dc863a80d84da0b08dae181a2562938a6a42a8426108900a2448f923e38e920e9830606f81fe13e84f209880420319f890e9c30e29c837218e82c236ba03613784da8958a4e29a90aa0b981460e98d0e01052ff28b94dd343c30e29c837218ea0365e28d0e4bbc5a68a943a736ba25674183a5343c4f613f9bc27a049130b08dae18e8606109a036137a2562938a6a42a820612e891234383a5402ce128034f973e58eae82a89ce40242a726382121898d26800956627382a54bacd260a952cf34e8bce5d78d914acc9a67284f437c58f41036c0da07182613d0cf4202892b23e4890a53e52b33d08f867179bde4cc970a53f52670848f9e39c8f8e3a48f866f7986209b4f437c5830e29c83720288f413a5cdb63138e95479cf466f7815e450c31e0c6892a76f4f4329382c218ca2724508f663d08f22476514331a91423a551db2a1898e4855143286888a7728c5a1ac9ba630687f62cb8cb13d0c6323e18f423d9ce1e7f24f434ce9c5e6f7970a5404f2321b94c13a5ca661e2888a4b39dc9359cf466f792ea460a28a4c14ceb55982122628d1a7d88f211c1c07a79c40a302680a229c830e87444bb250a1863a5421f12e8705028c30e29c809a0dc80a2087898a3d98f866f79eb633a859a4b54ceb2628f663e19c5e52a9451087c09a028821e29ca2c9087c21e02680a20c38a720dc8cea4d7898a02680a23d98f8a2e5830e29c837235582c25e38dae199a25618184264fe90ee5099d063599b424f94d673d08ce216ca2a5087c09a4d7809a028830e29c837235985860874d67514a0464b54ceb26a8d664d78a4a0b08dae2df866633a8605359c98a3598f6729f8a324fe4d674d789aa2928b7e71d8f6629289aa2df9c763e38f760a8a21233f8ce23439c82231898a8a18d6a15a874e56b9e3a36d898a3e38f768a18d662e18d5629c8e3230b8cad04bc79204b50ab2329ff541cc27a104506f6ce94e53fcdff21454fe351791ed3e6c86e4f44f2b58e86d64f94e5721f93dd339c86e500455b20187fe1e288b503ddb0e10f9a71028c98a03d855a0288ce60268f867178e5652a859a5144e5733981ee293809a3ca80a233985860268142051877a43b90e64d78042) (ReplayFast.packedGroup 6 0x3d18c761b18b960c48c36380820e248892a37fa13a2068a122868a222719b862429426159870e4b585a26b0855e2469cae36486da1408b360a787521fd4567185861a0d88a7222d9d364b58d3229a89c216885660a780ae2de872129ec3620e9935d247c3a609b83624d7491b2ef8ba672b431f09b83620e9831e2468a7a7ef8d0e53182b2368891e2a14d0f4e3934642c936529ec26e0d8831e3e18a7a33dc6e65054a7b0e9831e4e5491b4d38622505431f09b83620568a7a7ef831e246862224294290c7ca7a7ef826e0d8815a0e9890a4d4431b0c7831a2489fed29ec15e09b83620568f866f791e61858a7a0ac9eb673483124b6820e34e85a27604a7b0e9815a09b83623e191e629e85a234e861608d9d8131dcf466f7900d29ed2964d8426f056815229c830e0dc80da29e886e21f91ce09b91e929ec15205691ee0368a720c383723828d321b18f860548a4e2469fbe34c861637c8dfa36991fe40b903229e9c8d31cca822a189c644846c70579bde3d191e61858dfa30d9eb1056c0a23c880a25308d021b18c720568362028861a16692d131cc15a0d883a6028935a31c80a205683625034c73028836231d8c7233d4d034798cf73e1891931dc6225134c736f79cd2513415b05480a2485415309480da29c830e0dc81523828d327ec815929ecd022698fb5054c2520544a7703ba25d261c2c2892492f1939009238c976238491325ea1c1240c74e7e8485f2929e990f2c3860f2459718f9fa5151c86a835450f0fe8ffd12ec85e3cd415b03681520c38a720dc898e29384ba0569bde3e1854614389ba34c8e0a29a864e37e8df231d8a1a2888da6165885a443910a72386da85287f5165dfbe529911a4478cf6240450f34c8e0a14345470569bde3e184ba036815234c830e29c8372382898e14385967ef890a529450f057886e81c8545056c4ba036815234c830e29c837238282120e9815a0ac9eb60c4815e143459721f9459143e2de4c2415b3fa815a4e544bb0c38a720dc80da095815109bcd3216b9fcd095cd323828255056c21205783120c789ce1859d9237e8f8630d850d054c212036830e29c83721b182b2054815a5179b8209b814e0c49bde3e18f91056c1521b180a212e815a24b9bde3e19d9279592fd056c0a203686c616584ba6f78f863a98e92054898e084830e29c8372227815a29e886e4459112193900a3199fe636a8cb63069d05056c98e4bf913605644bb0ac821212e45971b182b208480da0c38a720dc80a23848d663e19bde12ec31205794c1054c6c62638212036830e29c83720288912054826e26185963a99bde3a48f8676492fe44d947a037826206f864e31f8df637e8daa12e45971e282b2084a2160c486160538595054c2b208481520c48a7605794b5054d4c2263815251e4a770ac9eb60c4815e88c9305244c6c60ac8212036830e29c83720288e1226191da3e19bde7ad8312053815e24494b5261c87e51b49131a29f764ce46c70e980a24f0459731f83177a78df909bce124ea420318882b2057886e5938e9e842416b2618151056c6d6080a0ba2689e0a06f81e61eca076098415321f815e6f040db244816a036815248786c6244816a03681520ac821224294da6ce8f866f78312053815e6e094bd054d79236886221b98a2e3e1891a0548fe247f41533e5901a3728c364c094b9036c16a244831648780a21b1891205a8316165890a0ac82122638a863e19bde0c4815a0549eb63e38e920e98a7609b8262520914644f80da5394a770378d3d165c87e51d43171b98f8642c947105ac9121b183a629d93ca0e991a231c830e29c83720e98a4e0a98d0e2168fea42990a24aa93a21e29b824c0859634e9b3a30d8f860c5861605a849e1598fa20519d8d343c98e0c38a720dc8a864139b8205388821c2898e26e8a4e49980c6343504f0e982a62638a864aa8a4e26393920579266031938931cc30e29c83720e9945e82e890206f8fea31c91a93fac86e4e44c730a9898e0848a863e392aa3a48262031a2de35e9d5929dc3a64f283a629d89124684a771b180a229383a60c38a720dc891245a91924f18f867408a7634e8596084906e4248c724de40db03681c24254c73293898e0e9916a037926605380a23e19d0229d863e29383ba155856612984b6135895231c8dba78c89dd29dc98e0848f8e3a4916a4a8929a29d904e41480da3fa50970748f0215d5093263821245a91923e38e924e39366424909603680de3fad79a09881c215d8fea499516b21f937141bcf466f79e5e4dc49131b1830e29c83722448f8645a918a4dfa02e6ce931e770906d462c9123e190b26ce86c6242946145ac9123e19b3a1b1830e29c83720e9916a4dfa02e4eb919a0a992a145ad0b24de49131b1830e29c83726f789121b982b246282124cd9169462deb63879f4a462516b7ad82b238782128858312185815e4c385961a549134f186c60e9916a16489126ce919a4e3898e85d4913227830e29c8372)) (q (ReplayFast.packedGroup 6 0x344537b085856e8349cc684453772278cb94dccbce32b491b251864a24646df1dc876a1b787b14dac17a7b94f0f8b08f0d4d9ca261ef9e39167cd3a16793614bbca1e1fd52b30d385a64bba0a60bd92b265c4fdf3838fdd18bc62e78b536326c8e1a373535326c9bb546ac22e46a534f15f9ced3a7c24634e9e45151c54624c89da7d54747057886a1c0821279d8e9d102c99603787450c6c38a0e1840905ac15e05a95660c64d2f34d8d2e4d34d9b25a9b4e03f8d9a6e6534f32f9f8232e534770384b11c8c04e1c8424f00b803e093a2794cdc1ee1d34ef72918ef54c7cb263218c212e2cb0e1cc86ca6bd8b894c3c7d671f40e30978046038530b2d78b9285a9be139dc07e39d9e394c1c5323a052ff2d7873a2c5a16e6f34fd73b38fd5075dc3601788de07552d32d7809e85c51a32d7809e46852c3641991a11499094acc07e1bc9bf270a4f2b3ca84768aa52ab2d791a14a8c2066794e4367399c2357997d024c092239c8e6119843a64e48e75f284365f141072b98c2d024c092041843631d41d723981d50dfc726040410702499061169939024d14230a809201e814a043987e450818e6518ca6654409301e814a45080920bc84362cf95b656e9c3a6c940930df807a052810e0af81064508b3e30a8c2e2fa92a213f82fe292956a6928d562f392aa1a9843663498826659956663805e0698b0e2d58b8e3ea8ece390a1aa02499260f897114a8d14201e814a30a99e67b192a24aac43666152a304392a210d98d2620995613b996e66688de061818e5c4998a0ff8ca641b86a236294214a8c436634999a330cb1a3305143450994e10d9991450c46a10f9939330c8de0178cc1402cd3a76046ef89d86ed3d2c3664024ea33d28ea2450529f022a0e94a6c0de21a819d499dde625b431781f8315483cd0a4ac51ef2f591d547ac0f20a74fff0d28ffd479c3e612b4bff0819bed1e7cbfe1e751db56188ae38b51d726e8771474c3920e285551c8cb0e1c851cf0b38dae19a860546ac34a6ea51a30eca16a2e3519b028800d465c67a05e8dfe2868a2221589660d151937bb849282250f384e90f1462c3ba8488c668ba50a76fa8bf6545842d403c416104839e0ef8f0d385c5b67d1460f0e4838e18348af5618e1638383664038a6a07b88ae6b390a5444d3f2495800e50f50a707b836626d85b2886a20e7ea946a43690a522bc1ee26d83667c889b60d995864028a4238388ae07b9d26887900e16ca21a8839faa45a946a08a9112010963a46248af886810e050803a00d80320058a6a22b9dba6e28dd6739a20d462caf213a826d460c0ba12a516b07b9f31451c42e2b984e944fc17e12b51373448521448ca6a57e51176f18a25444c7d61d6a24e1bb510f2b0a145442da4a77f50a7290836608c909674750a31f88c29425c22a73950936e788261e7507781999fa10f99d541bdb1a3579b05414c96a3fc4c4f3139f253eccb8e15e828f3c18fb109dc28e09d896d413c1ee09b501b1928699404ce268104d0f07f8d0d2a9ca420d48aa5403ce06561500b26d9dc53ffc22e3fcc1ee16e9c793fac6621804e5719b8e553f8c64a75c4267085856e0994fdb7eb8dfd3edc95224d9b3d3e8cc1a2bf4f973418b263624f9318c842d1b3cb1a1b34cef2cb86f51b3c8de1b38fda33c4cc333081a633b4f5f647a2426674f37175998217385da64e4f2b664844265345d717385d664f4eeb3ba83753c8d3da21a94053abc42e12b4447111a13211f84525f54b1f2c7805a0dd4ea72c483753a7c99673d433731a8cb50b1c2c60cd4e57091817a37ec2b60d1436f0db8ef937dd9a68479969072c1a60724dcb3599eaa22e4da75e0873a6b9401f00d801e0524d6726e89b222e4d3f36b8e291a7c64a1a74d0f0b9a06d33dcb0e6f386ca3c98ec9339c8ba0da93dd31dd90a29ec43264e49c729e89c51eac66a0b38dae29a87a931cd07610b462f0b38dae6da9ca50f2c62e0f24bcb301842d2efca6e0ad90a9207cf46717881d2e9ca422a74b972fd8bee1814a830ad833d29ec462116845e61049c7271846a57b49c75f9846667e492b28c887a2a0481f208881e2499e410c8c92a371901240689323ab89da0c8492b27989d66f58321248c3523d7491f21b8c763e19cba31c431b3e18319246c3526cd475336b8ded1c8c73a1b246c716f86a1159ce5650b455f170a1610c4c9b23818aa509bcff214740db09b80da0d89b3a0c4426f159826e1668f866f7855e7ad826e0d892d5168c17618e45673e1855e09b83621b99451157ca7a09b431f34c8e027bf426f3e19bde05681520e980a229c830e0dc80da09b9eb6083864e4608c7e8bb426f0368a720c3837205681520e980a2469820f3828d327ec415b083815a09b886e21f83620e9934e4f4940a4d18bca3399c5a2709bde7ad92c21689eda33d420f083826e0d89411083cd0209b83620839fbe0c4d0b23ca9425083c15a0c78616247861a0ac815e34c826e27083622938f863e29bde) (ReplayFast.packedGroup 6 0x541901a55b818e58f82521f883fe78796461c98d5e1b3457b56285a6588904240a95ea0e188ce231961e40d826e355857a3bf8f023b38e7a0728046541901a0f883fe55b9612864964540dc5a65889042589902a57a83860979506569901a0f883fe55b961259185328648eca6fe90360e0504b11a9649410d626119953140dc5ce40d962d013c73a013503f28589f20c150371a2965d40ac45a58950271408305408cb36391501f0b995a5406c06623288d2043a049114d01a580845257a501b11d8442592500b564825e5424fe724d909d3f6ca4e2004f632d9a1aa89f8c3d3abdaee06398c5074c1a60744ea310d9841390c87e5154d0323191f525ec97a7454cf72939ef520eca66252883a289455b15688b917ac5ee17a4ceb290a03d313c2ce7db46cf01786cd013c04e33d42672668265246c996246416b21a8169311ce1e1b1491728c891500dc03a00d4adf2fa931d2a9c5aa4cd47971e58c4d04ac12a3f9453f085853d240c58224043db47483d928ec2de74c40130049e8100dc0367dc498b28e9e15218c20644a46432938a4a70a433b26d89c238f431701f854a1fba0b27d0424f6d4896a729420319e8c7e05e83164658dd23f6409b43b8cea080830e340911e00e802e0938642218817e44b8a4e0ce809a74881be2628d5640c815e21b891a622989643f889e38a486333a82023408aa6026a1f22bc8d023558ace34482022a9809a0c3911e00e802e05f8eae080864200b830e00e817e3408aa6026898a33a911e1ab934e44188623e38e92449903241e815e66a88de6214aa709382023118d01190c642008803a052a04d190ccea0d89f39093ccea3d882023408a7200382020c38d023558cea42a8dae2bc8ade0da8a424d38d52298824e26b897274881be447864240990f6246c86a79e46430c38d5642a8dae2bc8ade2b3836a290934e3548a6209386ae1ad8aea4048c221fd8a8e2464203080864242b469f2329c49190c64244b9132412869e2518aa638990ed1a7d04a0d49cb6412464341290ee3f88d0208086421a7901e4239c7283c9055332cd1e0858f691a7c34e1a74a877258512241469f18d9b7d190c69e33886ae3a8911e21b8cea19090321a78636340898a1ab8a863e38f763a48e424198cca230834e6cd8b8683e4e43340898a2a18f8e3a48642338898a41e856e09981be23792b11a7c69e40c91263409c726ce8f8e3dd9b4641e4df71618fed340d13a080913242b8d0243b4d4726e876d340ce1e7f14ceb08090ad0cecdae29a86b623282c27d4420334090ee44c8d4644b833a02891320808e4233a85ca00f8af213a90ee2ba803a384900a185842e37d500b74390ed390c33a44c820243b8b5a33ad032452862233a491b1118af22b38d120da8a4280f94b21698e41080d0ee080891a18f8ef13abc15e624491b172803e2bc84ea413433b412833a43b911e3ab891a0d3a0ae71c82b629b85ca2329c4a4f48a2a2928a4e2dc914a346907a44b9106187a1a53ccda6211699d92e6c34e406491b43b8653389891a2a9433b43b85ca23286522988a42412833a2e6465341290ee0d38f321949b7d3ccd0ee080834e38a869a19290ed3abcfe243b4ea3268a0e1340c20244e4c4700391012efc8b67bd4b9b0ad9c49267c67235291891dfda7610f9b111a7c9a286145bf56a85127c04447267a18508dc2b2084a299080d0ee0808e0a16f864e1a5420308d9032080911e1a7886e45285ca2638a863e186e64128aea2bc8dba1119105080c69e447886e28c82361df90227648f86717914a263820240f9d623a7905d1dfc69e44782364528a3221b877e40a898e76482023e190427179d628b4491725d8b991dfd11e452869e38785ae1a8834e368a12e185877e412469f505912d175d9821759959157c2b24ad44472938bbd0d5d6b611142370d5823615781ee0d885c2172803e2bc852a13a82920ff8515157c35617085ca00f8af208d852a13a8aea00e8ade00b9ece1578c821a7822e05f9cf207b85162ba803a0f88ead1a7c3560d88ff1157c3623879052157435708d941644786ae432886e0d5903e08b90f23688d26187963a43189766d24357432886e1868d0108dc9c250585ca44788ca1ac803a00b8356432905e08d912257f8c4643ca20240f817e368a1fa1df80da42e4357505835618f8616447802200f803a00b906a21b94290d5c5c2505911e008803e00e802e1a7906a21b8916387831e596835641f906240d862205a49174cc869f170823640243570d5869d1dfca321df886e29582b20578ea276589163cc542b340864a40d54175e790ed4f4cda245253cb26c8e1a73653c780e99c14ebcd3238097854eac9b23818aa542aca6229082c242a4e9f1628e9d4e8c2c219f52c326a8905413c6ae2bc85aa58e904d3cacf2a4b04c4734e8a6e091a279310d28a05794bd2adcc422ad8c45102c212102539b34e8d4a38e539712486951bbc7d61bb538f29383014e2c182632537f3339e52))) (q (ReplayFast.packedGroup 3 0x407904115ed626412958a410902a57a88c6152963615e84ee142961e330965515ed02a57a857a253895258886ce13f961e33c83e2584856214c92d533cd58a15e96222548936541829e09791c51b3d62241088c6152963615e958a254893659586ce2378b1a46e8cf20a7457b562902a57a88c62548936169962215e84fe59586ce3bf96362378b1a33c829e47f4cf3410902a57a838640683fe0f8956e5919612357a1923f58cf13bfd04258988c615290491b3d622410902a57a8386231825e541901a55b86ce58d9c0a1d6818e58f46cf5959626412902a57a8386410825e) (ReplayFast.packedGroup 1 0xf030e388ce2328bf62cf8afd3bfcf063b44b0b2d58b0a3578b8d33cc532330cb663a046cf2a68e3115ec57a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14315832778760),(2,32274502821),(3,16265550367),(4,15967657734279),(7,53560973),(13,27553502854),(19,7225763712521),(36,53564576),(38,105667),(40,21640823327),(54,17482303980063),(56,9293629689696774),(61,16799272331324),(65,32677152972),(70,4638689369219497147),(74,27702433451),(75,7224499296082059),(77,19657937924622),(78,34288006839),(84,14109127228953),(86,14183769096735),(89,14247790450827),(90,6676411612191),(107,3500503850672786564),(110,12252775786643),(114,18973426985476),(116,3625975957527812639748),(117,8050397425685),(126,28628561032),(128,34279866010),(130,4403021346264126598),(131,34290900673),(134,4602412765460657847),(135,14824937841289331),(137,7189647026187674630),(141,1443936746964008473),(143,24602290323),(147,17555459489951),(149,34290918081),(153,19257708261908),(155,8742382893884564),(157,4439367421650092697),(163,185145),(164,12665898739848),(168,114368),(169,8740407098905),(177,11016496293518),(178,3501489495608204420),(181,6838640511356036),(189,42018956),(194,4006951487064061066),(196,17556945877152),(197,4277589541349825160),(198,60911779),(199,34290918041),(200,600830597679297133816846),(205,17624594489551),(206,17693174759577),(207,13078217176206),(208,16317295446152),(209,13078081645710),(213,31720032396),(219,17622442803865),(221,39217809924),(223,10463783487561),(224,21035958691349),(230,31455794829),(233,14112633700895),(234,39474187782),(235,10351841726713381),(236,39486770694),(237,20217230544390),(242,6839056191286949),(246,586227236880787430946968708),(258,3664682877730329),(263,20492646372874),(267,31455794826),(273,59091651),(275,61980324),(276,16246161098813),(277,16655125669525),(302,850138279326084241416),(303,21035958691346),(304,27417448068),(305,21043474884114),(306,17205419664531),(314,16655125669522),(323,8671391777107093),(335,7590545883695443481),(336,32271037005),(337,1989206343643592788557334),(338,31865277069),(340,29985163344),(341,13081444705446),(342,2217868583339120756876),(343,19664389029401),(345,16522791714897),(350,55399466),(356,32400841417),(357,33484538551),(358,66940569),(359,33483506359),(360,31998188167),(367,30254925989),(373,6697285622725691),(375,6903811391202546714),(378,4006951489216804523),(382,25550480554),(383,8743629372942),(387,17205419656858),(388,32400839881),(394,8177645701632135),(395,8988945424400022),(398,16383072345223),(400,30659676804),(401,28397678140959),(404,32405553823),(405,14664681469081),(406,25146769038),(407,1611500467848723836206092),(423,8952115813512346),(426,4620674625356528802),(433,34425111200),(434,11406618723912196),(435,9059871714803873),(436,11406619798702596),(439,1097585026607238968054920),(440,16593392081550),(441,55465244191),(442,14595962014392),(443,7367304142985860),(444,15695473642116),(445,15696547383940),(446,53549703),(449,27423743629),(456,22279223282185),(459,17555863728311),(465,5438651252249),(466,4060005525695512089),(467,48318100),(468,17626476174523),(474,15970888681608),(477,1792762621681473227908),(478,93843),(479,34421691452),(480,14937676148390),(485,16592989691593),(487,16451657373322),(490,4601426640569988767),(491,3806589404092940),(492,7085755747341444),(511,16245767637132),(514,32400839310),(518,11757088458443790),(519,14539887831195150),(520,11759150178274318),(526,8811239142405263),(529,16383207118022),(530,14321487285390),(531,16383207117966),(532,16383207115918),(533,16383071587470),(535,4511425430011589780),(536,28641948325),(540,28368792755),(555,66962073),(560,19257708261896),(568,23380216818244),(569,44646540),(570,8353842975814804),(576,8599100368693382),(577,15147331848340),(578,127701),(579,16796599290004),(580,23376050819604),(581,7984500742729),(582,5438644695572),(583,14789418527),(584,32405557919),(586,92324429),(587,34291180225),(588,7588219999861902358),(606,11970670339856969),(609,12531010440324),(610,7931148401453197),(615,34288792759),(625,61950092),(631,8811239547181722),(632,8176542959087748),(634,295536007888346133676176406),(635,114340),(654,27421127309),(669,27017157767),(670,22858987557),(671,47270115416),(672,25543392910),(673,15147331848357),(679,17622442815696),(680,15491466895520),(681,50677401),(682,17622442811552),(683,48349893192),(685,49156775502),(687,17555863729848),(695,62773993),(706,24754744250937),(711,39222266389),(726,34288796343),(731,8213862748890262),(732,15421656855129),(734,8142874722520726),(735,29576997004),(738,2165429200485386756),(741,16318107055770),(742,67207839),(745,34418831568),(748,4602449191089046690),(751,581344236475347491755202692),(754,33737496202),(766,4530145099213014178),(767,64073941),(778,63036108),(780,30254932128),(784,8953350875315215),(785,33483489952),(787,17549017048223),(790,16592452820682),(796,8389986464913062),(797,22860087356),(816,39489137703),(818,3811435706829984263705),(823,17212950832818),(825,8458639104885320),(826,34418823840),(827,16040144767620),(828,20218439296551),(829,3826384948061870212),(832,17209721459866),(835,6838846670842509),(843,1211226897445001604727970),(847,9059665564516539),(848,17281401581716),(849,8776878598490248),(851,8354875116201114),(857,17143418954444),(859,15489718126728),(866,17625670340792),(867,1116585389422719347036292),(870,4458192573355618457),(873,9020686553354812),(880,31993720490),(881,26267917806654),(882,2300951271014707333256),(883,9024343485296824),(891,17626477227246),(892,17626477227198),(893,25146772633),(894,25543126158),(895,17557085609150),(901,34425137393),(912,8458294943588940),(913,32275028708),(914,27952979976),(915,34426708667),(916,203559),(917,54357663),(918,31858448013),(919,7298155903778819076),(920,8847524773337740),(921,221977),(922,207625),(923,217873),(924,221969),(925,4511425704496542861),(926,201493),(927,204565),(928,39486778407),(929,22962928652831),(931,16591645674505),(932,215833),(933,4349753514347820698),(934,49115319),(935,65367711),(936,16236615325196),(937,39219120644),(939,16245751076924),(940,221983),(942,201509),(945,8178677569393288),(947,199463),(951,201515),(953,4511953607518925965),(954,3912342493732356),(955,17144231334584),(956,50691225),(957,2226677025043123094682),(958,17622442786969),(959,160551),(960,16317441463973),(961,204601),(962,21525329923172),(963,4510438477393366148),(964,27425315460),(965,27425327757),(966,20138033423364),(967,208751),(968,7895482454032465),(969,201541),(970,31720032416),(971,59091525),(972,14316511207466),(973,13079559566899),(974,215881),(975,213837),(976,4584395468762791449),(977,211791),(978,59089049),(980,217935),(983,34404386976),(984,7642109464079),(985,33483489982),(986,7444104811786046486),(987,7083676930625537058),(988,208745),(989,215929),(990,201581),(991,15594727956),(992,25549427854),(996,16106311734922),(997,17625668504248),(998,7261750340919880),(1000,2236405857767107429538),(1001,34418830032),(1004,4229353912168984),(1005,28360124552),(1006,4439367835568378503),(1008,17555872127648),(1010,8177645703238340),(1011,28507736741),(1012,25549696690),(1014,16245767640204),(1015,34288812751),(1016,50675353),(1017,17209454072986),(1018,17205014642330),(1019,25147043494),(1020,33462235798),(1022,4601426637876966541),(1023,65355417),(1024,55323177040),(1025,7296518382493316),(1026,7434091262669337),(1027,1182734944521178428548232),(1028,16591646720672),(1030,14521590422153),(1032,32946380525),(1033,16865846703244),(1038,6556962062936210),(1039,55388300),(1046,2309561166894157608074),(1051,9023997977327673),(1052,8175441030754965),(1053,31720032316),(1056,8812479994763963),(1057,605607949624364869939197602),(1058,58557111),(1060,1130697148568806995342474),(1061,1182643179314186465122948),(1062,4421844226196953147),(1064,32274489997),(1065,4511953608862430379),(1068,92324425),(1069,34288812727),(1071,16312470165133),(1072,16385488820896),(1079,58545316),(1090,17075376610004),(1091,63036135),(1092,8742244383276128),(1093,1182753896725525078029453),(1096,8986886527348377),(1101,4476101144938629268),(1103,4294686530539689094),(1104,61953184),(1105,6556824223163530),(1113,17623904475197),(1114,42021512),(1116,17622442811081),(1117,8743629372953),(1119,34276208278),(1120,16380781469319),(1124,3500820992538517124),(1126,21640813087),(1128,8260456304143),(1130,41759374),(1139,34274628767),(1140,25549696675),(1141,8776879538801800),(1142,17074701566105),(1144,7330672357187644),(1145,16386552842894),(1146,7612489329617029),(1147,17139119787144),(1152,25952349856),(1155,33476156052),(1164,6768202503454263),(1177,595841864647958121852769412),(1178,17618140230204),(1189,6768205724679711),(1190,9575587851279372),(1191,16797136145029),(1192,32805066917),(1194,8260456304134),(1197,19664381686809),(1198,66942642),(1200,15146924716692),(1203,17143962105527),(1204,7228985724431),(1207,16383071558791),(1209,1778870049883488031632921),(1210,4476807367376410),(1211,8318658068973723),(1212,17626462190652),(1214,1140123200426475392943258),(1215,7504533933577),(1216,31998188233),(1217,20217231336999),(1218,3701240691969551),(1219,16039741299332),(1221,17487007117943),(1222,7328126371634185),(1224,34404386858),(1227,4583551327031819807),(1229,48318105),(1231,8954110555025556),(1232,17143544498312),(1233,1145012002746276724425870),(1234,2346418202854571392534),(1236,34425127584),(1240,17144230560440),(1241,2309849960703840557700),(1242,32400841375),(1244,17625669557484),(1245,9023792653376201),(1246,4263987174453780),(1247,8953906156906678),(1250,34396993549),(1251,27556656268),(1253,17618138388111),(1254,9059389608657079),(1256,8950050333473947),(1258,34290909855),(1259,34290918047),(1265,9023168521998857),(1266,33483506381),(1269,16247378249356),(1320,1187615010387600432001186),(1322,31199162504),(1335,4475093413555743),(1348,4241209039393228961),(1349,4511425704497862283),(1354,58542220),(1362,8598275198371981),(1370,16864779537037),(1377,67224217),(1379,8777570231616674),(1383,58542240),(1384,32935873173),(1386,30254925972),(1387,8531211577296034),(1388,4620674970575816908),(1392,17557086397166),(1400,27425315465),(1401,8668436978551967),(1405,8774193024150676),(1409,29046966420),(1420,56404766239),(1422,55937177),(1432,34418283581),(1458,7859196677880893),(1466,16524545479372),(1472,15145839962245),(1474,8777846451450039),(1484,14311925762056),(1489,17075377134292),(1491,1163494918183321801921668),(1495,29174362295),(1497,14868010840724),(1506,34290130107),(1507,8989090389262523),(1508,8740416812575),(1509,89440853),(1511,65389249),(1526,7614489725056148),(1560,9058976347293836),(1593,67207867),(1599,8600133716494996),(1600,2254762350482360162346),(1655,31183161448),(1657,16796194261652),(1658,4257882987718301721),(1665,31725275198),(1682,33350342356),(1695,4618382739772831283),(1702,6677218491423),(1706,15971962423431),(1713,9057871031467068),(1725,185157),(1738,47270107673),(1739,17488500085946),(1740,34275423914),(1741,25543392918),(1742,92324437),(1745,25854794034713),(1749,8742592823282888),(1750,1922197203003926977668),(1751,25166254218283),(1753,1587239527471389704),(1755,8495681052187332),(1756,34418825929),(1757,17626474052795),(1758,15491598750350),(1759,50691232),(1762,16383070510219),(1763,5984022775561750540),(1764,27832184479),(1765,13353362459780),(1767,8425243860378778),(1768,15973171958408),(1769,8847113526539938),(1770,21516594318),(1771,15489719176334),(1772,17143555274912),(1774,67207840),(1775,67224257),(1777,1182753896725525078054541),(1778,8811378329081483),(1779,39487557129),(1780,65880212),(1782,8742248285573317),(1783,211743),(1785,6836921314907270),(1786,53310635),(1789,3970004592727493764),(1790,201523),(1791,157479),(1792,32274499755),(1793,42021516),(1794,28506688165),(1796,32677944036),(1797,27432946341),(1798,33604335282),(1799,204595),(1800,32126883466),(1801,33067462279),(1803,4439367835568381575),(1804,4511953607518947994),(1805,22280833894933),(1807,4277449768890374298),(1808,29578575500),(1809,65874060),(1811,16383609769102),(1812,17144083741856),(1813,29569922201),(1815,211839),(1816,196449),(1817,9024343485289144),(1818,30239437460),(1819,17135753573012),(1820,50687647),(1821,29576999564),(1824,34290114235),(1825,17626477227249),(1826,8777776389260450),(1827,8988677133927586),(1828,9024343478686265),(1830,32274502889),(1831,16797136956052),(1832,16796599294612),(1833,17556546614943),(1834,34289608370),(1835,8989294401258658),(1836,34410428064),(1839,7931149073858708),(1840,8777913827689634),(1842,14936870577318),(1843,17205014639759),(1844,19670836737567),(1845,30241010828),(1846,17624591610061),(1847,4331844943832257678),(1848,59076255),(1850,566865534806481813436712090),(1854,17624591612105),(1855,32806906521),(1856,55465242143),(1857,8989020060222626),(1858,7444104398663094806),(1860,27417449609),(1862,8811378329097355),(1864,29577003156),(1866,29712021170),(1867,55932556),(1870,8318657663940236),(1872,30252831392),(1873,16593392079502),(1874,16591649610400),(1875,17556950860472),(1876,32797451427),(1877,8741145934869076),(1879,17625670345369),(1880,51304494647),(1881,34288793271),(1882,16248049867460),(1883,34290918075),(1884,49888921),(1885,17212950555314),(1886,4187377981426866377),(1887,8318658069502604),(1889,3026854291336740506632),(1890,24603604110),(1894,20217633197574),(1896,31993720462),(1898,9058972856847502),(1899,276136600307031751799606276),(1900,31858448010),(1901,23932512403),(1904,17061146143),(1905,30255718560),(1906,16383207119558),(1907,3970782161138690180),(1908,4511425704497851021),(1909,17075374246100),(1910,8390194910039181),(1911,29167271566),(1912,47270109209),(1913,6836922120737924),(1914,17075377129621),(1915,6677218756628),(1916,16589365548174),(1917,17143555274960),(1918,8743762542094),(1919,32946379498),(1920,33730671764),(1921,31863166629),(1922,27971127435),(1923,3699788614817090692),(1924,14321487286926),(1926,26267917515835),(1927,14045656717961),(1928,7568867561991580686),(1929,3970500136136675973),(1930,13764335571590),(1933,16592989691590),(1934,4511425704498371204),(1935,16998448837256),(1938,33067462294),(1942,171807),(1944,6026877340764093977),(1945,13764333998724),(1946,13770376155782),(1947,17548210693279),(1948,27417975428),(1951,4187095888103032965),(1954,15695473642125),(1955,19670831480345),(1956,55918746),(1957,34157218490),(1960,8601641915870372),(1961,16524814698700),(1965,38401764895),(1967,22854295079),(1968,8741764418586772),(1970,17131724417160),(1972,17626477228782),(1973,13626626347143),(1974,8989158439760056),(1976,3699788616697973892),(1977,32400841358),(1979,6836922119429764),(1980,1792762621682012202116),(1981,2032968233056112547972),(1982,6677217972756),(1983,17625670869657),(1985,16864778488461),(1986,8318658068952716),(1987,3699788614817092742),(1988,16998448837268),(1989,95927),(1990,16995225774216),(1991,33460398215),(1993,16383207118025),(1994,8706511870202504),(1995,17556546616507),(1997,8318657663932555),(1999,30253357703),(2001,17625670345400),(2002,34425111223),(2003,27425319565),(2005,19664381686806),(2006,9575588389722120),(2007,17211460253338),(2010,25953910937),(2014,66962113),(2017,8671741968469127),(2018,24739123335),(2019,8530729728574626),(2020,31198638246),(2021,60911268),(2022,17549017051797),(2026,42021509),(2029,4584399468476333240),(2032,34410428088),(2033,34425111227),(2037,13834340398041621),(2038,49099411),(2040,7754883076794508),(2049,28963814796825),(2050,17622441763019),(2052,8742039296493716),(2053,17624593449679),(2054,32274470565),(2055,16383071587487),(2056,3500820990655270020),(2057,13764332950150),(2058,34276210354),(2060,4620075390449327758),(2061,34275423922),(2065,8743639346719),(2067,50672268),(2068,8951423508719679),(2069,14321487285439),(2070,8988945424144015),(2071,1173497824663765557310),(2072,44648588),(2073,61953061),(2078,19257712995865),(2080,8460703375923343),(2081,29569924756),(2082,25543392915),(2083,34402760747),(2084,19735533101081),(2085,15969947823752),(2086,13081841319566),(2087,8847524773337796),(2088,17624595013833),(2089,27556658836),(2093,16314218419850),(2094,28642218644),(2095,8459671107378324),(2096,16936996032198),(2097,8494305050463368),(2098,29712021162),(2099,29577003148),(2102,34423033552),(2103,16593399685321),(2105,15147331832453),(2107,60901000),(2108,8328094969369),(2109,15965912899208),(2111,3735817413582200452),(2112,17555872135369),(2113,25946046102),(2115,1140123200426818990326938),(2118,3500503712829870724),(2120,34288791182),(2121,14315699609660),(2122,17622441762509),(2123,67207870),(2125,67192972),(2127,16524537583269),(2128,10774465837557287),(2130,9024343484254936),(2131,31328406153),(2132,25944205452),(2133,14389802781321),(2134,31871047845),(2135,16593130201295),(2137,14177456166025),(2142,59091652),(2144,14177456167561),(2145,56732355),(2146,15143158494348),(2147,15350397234854),(2148,39487557135),(2149,14177456167558),(2150,39489129993),(2151,16593130209999),(2152,39486770703),(2155,4582425770744174238),(2156,24753937369160),(2157,29569659540),(2158,52237462567),(2159,34289608379),(2161,20217232912935),(2162,8950049662336543),(2165,64078549),(2166,31199162532),(2167,1885033071915871518233),(2168,14043916868228),(2169,32274502853),(2170,8809174870084250),(2171,21041730053650),(2172,55932576),(2173,4582425423911616055),(2175,3826102573794101790),(2177,31988454023),(2178,29979405375),(2182,52773017),(2186,5569182390880286),(2187,16792291459725),(2189,5911824375046506504),(2190,6556063871077508),(2191,67223210),(2193,67223204),(2196,29967847559),(2197,33603536538),(2198,8809174864835733),(2200,6977933679333511),(2201,61980320),(2202,14524547674772),(2203,12252776573075),(2204,49903267),(2207,188199),(2208,34291178679),(2211,8989295878964386),(2212,16248023851068),(2213,16592721494076),(2215,8743226719769),(2216,15967662706823),(2222,8176818244900493),(2224,65631907),(2225,2356399871101601152142),(2228,32262929974),(2229,298910405483810527054027113626),(2231,67207863),(2235,17555460289719)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27072,get4 s27072 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27072 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53a915a63996ea0b082621719d5e7bf80fe19586ea25e9ae5456d8e649450b701983053d6d8ca0608186613978201983ea87884a525ed3ee50686be4f6425750e86264b2423708d825625e4ccb4fb94062199afa22a83ba2f4813e613814a01e956525ec236667834e50d459f3699b05095c35266742030ad820108dd706095943625e8cca3d6859e2909cfa56191c2084934a4fd935a4f8823621d88966be4f5b2909cfa56191524919242037978204f9e1e6134ccb25e90b650d497b25e93b2498497b50d897a2d6cd3216d936125ed4363f78a4273e958625e91c22d6a1de4d682374fd93e208d940d2d6cb5a00393ce1d193e92d6d3e21d1940d25ed6c25ae95862909cfa3f7915249692264928cca49042634fb800e50c42371c08235095c2565c18b5a456999e0d89f4a5e7932e47b8bce7d18ce247782624ee93824a9936e7408f5a25e890a4e7426353d86e67708e8a3d692f64b8917a25e899603782124c4826229289a650b9459477dc6634593b653d9dc28a79179456d79e49f4b5b5bd82562d692060ac999e0d8949253c862236892ea5e64b5b09592364a0927a6678362456a2de48a861e49a42575c182565bd970651597ae47792062d697864bc93255e1c00e5e157af515915a49e8b5a48a856e1699abd4ecc67e8729ad14d2c00e4d25263498867e48992326b451c346c800e47052074e0800e4ec51df48191dd524d19a524938245d91dd5e6dad218f93255e1d2f6186926b15b92695c1d706510570b49594fe18893555c1d4ea5bdc36a66756eb0dc999d481c00e48156b72c192a948fd23e758922d2b2caca704565f3018db9596e1fe49156573f49331593c78e6fa8f9251f564b1179909278c0662784ccb81e87023328e89041caca041526b59291ef47b868649a564b65b9abe1a29ab1591c6264ba51ef47b9ad118bc952253862d41ccb660eca27e30e427f09f9071005c0165914efb7289c150d6c35a26d8ef9505c3c250556471e49ef558fcb220dd558b3e887f53beca3e7528e2e3be46ef01f86ed30fcb6630f509328390910f2c5820f2508336d90814c3c49281651f71ac91f514fcdb214f50532cd9051408cc8a40840370098035318c07e4c347972248795315cc563128c620268afd403d58a4034fb32d58fb10c8ca5a0c850972579095424c9f6424474b0948749332c99a332423721982354b4cb124b451930e39191102c86a10255af1ec8771421dba656b9085204c8123d856370609705584dde6584562f1369db556cc182633545b06f9dcd25bc83225b51f72b38af256c460f72b8dfd0f1c60e5168bba47d424b09283c6158562b7cf82d64f453474629345589e1be588d4e65e256130b38662584561f72a94e5584c60e7bc55ff34e970957ec84a02655ef2e78cb957ac38a0e384a5579cd4e30855bb31a95a5366c4926b240ff2588bce03f8d9956cd18a1ada01e02651736de9171569c886772558b0e2838610150bb3839cd907dc1f642e556f28f888675f556703e840d19dcd4a19d95e5551d8d266188de666553719e84b554cc67a12c55071ef87de2894b8b2d58b89539cc7e0269c8d536dcae7b454c734c8d0633e9c8e37f84b60f09cad530ccb22a68cad52dce867969cd13aad7b2063986939bceaa39b819d52ccd3285295b1529dcde22c548360a868e613547f2868a1e18052f318692f151ec9fa28687f947bc68e6604fa33058fa103fc89e03f91ed51dcb322d18d9151bc89e837546b34c8dfd517c96a25185b62f38d91516c41287a840d515c362667544f04a85e950be0e679f53d328f89dd4d3c36a4044f3356a87d63e944433cc93d2110934d4f4d3d267c4d533338d5150ac93e2508b81447d11e69d8466607541746284a94f4c4363cc534f10c9a6131dcc764c8c45a10d99054c7d32210da08d4c6c6b21ad8846026507741da06610d846a67852b34ac846611a982d4acd82a11b9ab9132c4da13251ff4cb922a48d861e4a051f72e88afd47ad83211697dd25eca3625e51970e391893bac0622c88ee9462cc6a02695ad44ad12a612843a69c512b1198436606511f10e84366135103440962a1199535440c43a10d95453a8d102447843a3a8511f4409a6a1199811440c46a11b843e5ff50f7045a23943ccbca28950cb06681864c650c766f99ae1cc99b5419cac2775503b31f88b53cdc2c21814df30a6822a40e4987145903a0bf802a26145d71758f3641985d264c4aab34c8df114fc4de33742972a88aaa26c8e2d08bc22e0d28295099ce9214f81be09950bb16c91e942ac24619b9ef1361cd862a68769313c66a313509f42380060619889423c18e06696f541fc4e2337506b269896d2dcca4675f49837558b7225d898248150673cd9955417dad24179aa5418c38a0e384a9417c5da69d4efb0d68ef90d0cb3e0d0505732c8e35414c8ce2318d11413cbf630b504b11996bd410c5324cc5037806857940acbf65ba501f11b969d3f5ca0e23189f23f39c0a1d58801) (ReplayFast.packedGroup 6 0x118261297d6365bc499326580de21d9d85151c7022648a5e0888d1e1519e2150bc7467248409506ca1a721540f512941249794071c0886a295899a084815e1d1840a7888d5a15152db79a9e254a5c0b26eb4da303793dd177cda2177521b486a1f64b6523349786264b5521b4a59231463d18e1889151457d21a45753e3126a09948cd232489521b486862246953db4a1800e52653cf06381965b751c347091514e7ca420d49dde2a84eff3bf857149ad26a4e753b32b093b14eec8ce0fc4f973e59cc271953b32b58c2d4e8c86621e9405494c22a7b2425709592514e7daea5dc873a6b5539710e98390b1ca4e7f8423b08e82c54e0c2b64e846b31ac86b657e52ef2c992ed4dbc026809536357c845e55052f74bd82f54d6d7ba60d88de612534b0d382f54cbc0b221552ef74192ed4c9c9520a753134c0817d4c2c1426f99ee14bdc3060ad83714bcd8c610f98a91b5c6d66f652ef8a38ded3eec0aa3ee52eb36f90714b8c9fe4bb52d326989ba7024e6327e8e614a9c9fe7c252837c187f518ec8b618e88b9402d00a59b527b0d89c5549ad26a6b6873e5db526b1cc87365dd506b23190692dcdc162dc9c0941bd24a41b523b187862648e526729b9265498dde66ea43477798345496c2ee6f183f1492c19a0649839139c4e65dc818e5bf4da73699881262c2e6262524317d8cda13a49e3278841548dccd217b965d48ad5a624fa129481c07a022880547bc122477c17e02d9c2d45ec94e2848ded43cc94e0fc50db0da82f541bd6e60658005413d04e5b981825bf504f06181925ea40b702d817d3dec19a662432f0cb83713d6d6b25a088de5644da706197110f4c3d23d64ccb1189afd25ed90a11899911bcc28666446eb1c986f1139c19a06198bd11ec5ea43c43f30bb82de28943b30e39ba62f2426309781c903fc47a613406303f87a209884e61ba9afa01883f26c183e269083b26b987ee065984d0eccb5e2c387320ec46cb2d783b32e48faa3eb8ece3c983b2000c0021b2406301886ea6be84e603f9a020fc9b0684d931e123849a1fb9a426329ae61cc92d10fcc4e62b780631ba9afa139826203f87a26c5931a018838601b83fe6c18cba0f89a428069a764478be61fb88126b998ca2c38732029810e86c80420788fae7f598f9018db161e896be5b19a0284d931e1fb9ae60188b220fc9b0622ac73230486c90fcc7f21f28e5a17a8bf60e380662c983f212d80a60b59cea2e89c991bac4e603f87e2613938a09888aa139806e0fd9abe0f89a4203f87e244787da0489db21249f166b485364cc889e1ba48ab13980fe1f8a135139db1222a84e66be897a1df849a06398c925ec97a1398cbe6be9b1233282626c5931a2f8877e04583e2690881263283f66af806e0e180a612480426b485361de9331139db1225e8cca09880fe22a9b126c18b0601b87a25af96c61f787d61ef9ae6139877e045848e1268c0269098ca125842e86491a20b08eca4d98f2636c85f6369850a1419b1a70d98f9369dad26909aa614e83866af855641b93322d19189139db126c18b066c58cae2f883e21df83f60459b166909b0601b83865af96c66af84e663284b64688f6217a8d5641b880e10b851269285be82f44e76af81165af96c602984924e59ad243685366e580424cc96564d984e62f2497b33283fe098d782098897a03f87e22c5c19261342636c4826222ac46e61342636c482625e0877e25e978203f87d622a9b16126818663248ab6b98b165e080fe1e888aa6c18da61c88c136bda1b122acbe22c580fe1e883e6690a19a3b28f7a30442635e080fe332a1361f8897903fc0fe22a904e09891de0ff9b060f89a422cf806629c8f120529a760438c2a632a1923b68f1e45e83fe6c18b3e8558c8e6b99b162c39b5e4c2880e17151df09880663c4931d098d1de0984c8f3239ea5477c07a052810e309cc26632517b32e915b2fa8c2d309c1865e042635e0826225ec19a6be42635e09a020128a720989b062c48c261c983762c48ec23dc818686c98ca25e9b15309da022c4978222e8c8e6c58656369a1b23ea8ece061931e30998c9098cb263288261390c87a390504f22a8cca01e8f121df4f5b1de8041332db121189a01309e19a1229a412e6c07e3c4497b323a08122ac65a84d8b3e413911d1bacbf661381960609afa6328c8e1249e6671d8c71196d84e11b9b11195cb3a7a242633098bf64c7423714d9d9903fc0fe29082360b096be5b18262195877e4c78d4e8564657109865a6c48656856a135195c65a6c496c65af8a42195842673e95867878c2e2ee83428ae848a3d6465b118846e680984e01ea1e1195c492125944e225a031098c0fe08d94420da9cb103fd4ea03f8236098865a71c9b920588cc9098d4ea03f82361988b9a09893ee04f984e2f38e1616da2ba17e84fe4c745c71c988a9098c66275c8b9a4fb92ca46f943215b9abe3d6817a058940604f88666139afa05288aa019807a2f4840e122931d03fc236)) (q (ReplayFast.packedGroup 6 0x217c64a343460b31c84a9170d5fa49842fb1708e0a3888ffe0d881ee57d9f120a482322a982fa0b09d22854930a27e806630a8f1218290760ff84fe39b42fb2a9836257d82321708292813806643f9e0217083620a495f608ca04e019822a43d89662579c6e4cc9f12270830e43f9096010885e0be89f628a810e35d83fe39ba21a0f89f6a13f88ba390861681593c212b94ea5358c4230d89753ffd2863ff8fe34a18fe24768e3d4c2c1464c24b8b0178b895edd58e364443315e843610c95f15ecc46a61b48cb0b082ba23257af01d82e23b99e395eace7a072579b11a97d1469c46610d97f5467d1a646757875e196e311984365b8578711984365fe825e5ed575f6ae8d5e6bf56bb10d846a6a348df5d7846611a985a61d88de5ef535b44a96ba4d6843a63788de69756bb11996b9534c542534575f4d6846e63d9ade2379b0d5d3c2f277457276bb846267c45df0ac85dd5bacc022bf402300896e9584c02258451d300891d1401c022401477700887755c1c02283f41f700881f5183c02218352ef00892ed3e5c0223e5530b00893090f4c0220f443b300883b1499c022499526300892610d1c0220d154db00894d9562c022562534700893450f1c0220f15087008908558ac02258a4df30088df13e8c0223e8558f0089cc142ac02242a55470089ef11aac0221aa4d2f0088d2d403c02240354f30089de5464c022464420b0088209425c0224254f0f0088f0d0f2c0220f252fb00892f9528c02252854af008a10d523c02273a5487008a2d53bdc0223bd4d0f0088d0d4f5c0228a34bfb0088bf94c6c02256341af00881ad0b5c0220b542cb00882c9240c022240517f0089f8d452c0227b8513b0089c8944cc0226f94bb30088bb144bc02274151270089cad0f6c0220f651070089bf543fc0226e550ef0089ba52bfc0222bf4043008804142cc43664050af2cb8039332d0ae33299f542bc45a11a9a2141ec4365c950336dd8d3238f4e6f2708d912bec94e2568ee52bcc1420518aeb0089de66cd4acf008910e3088aee2fa94d903fc0fe68097ea11f9a2903fcace03f9b112b3c47611c9879219cace219886e5234acf52b887a52146e7603846669946b776d95f91abcdae8b046130b98445163cd8238c44470e3820f0e1a061026c15e39b92b500fca420d4a08500ec9fa827402f008838e808402343b8022026844644b4023026a18626890fe42c809a8618946008803e00e802e3e1820e41e9c7288a858e184917e45246131b9975e42b420f026a18626890fe1ab963a40ca0f20839139026d1322ba91324f59106449820e44e912e2bc8ace344809a1ab80221ad803e00e802e2be861231aa22a43f931a46686be7be99b206f8ca6551846a66b53d75d391312bac09a2259705232c57e13a46c70ad8352735420f43b80222ba803a5e6820e0528ea23e48f6644c420f5e6809a29980221ad8aea2bc88ca00f803a00b8a4e4f5820e38286c688e8dba0fc91411b1c6c60838e0a1ab809a293979a6db979e18c94f11b1d79e0d39785083dfc65e68a4e4f5809a29986b62ba8af2232820e36e83f21b1420f08380995e6caea2b38c2e5d38c215e1c02200f803a00ba22a0e9912d5ddc67e38d921a669576713a851d5d3c09a222970731a93195bdd47651556eb7f681ee29380367c39c7551dcd0651d8525519d4661358fd15b7c7d66aa564f0e8964d400e08a57e8a812f0c5b62f09f91177c6221779e19207c86e263881e40056131089611473dcbe30c466b19a91cd5b0c46a10f9a6669c8d5e694477f1df843611a9a954f7c86a4f756bb10d97b623798055acc68e25ec97a116846a64654ab5f2845a5f05467539813907ec4fe07e4c6f41d89c6045842e2f28c6e8a0497734989768174bab2ea94a94f0d8b662b853262949cb2729645390ce4251951d347493c1519d46621d948d4f0c3d25d3526f21b926d297ca5e06181925ec528f028922d099c626099490f243928d4b9d3c25ac9339099c26658c462b03b8629347c52606c8519215cd1e3e3a0064b9477721589661c68775215db8a2158a1e0d14f434828f4249f51a746980a245351af453862646b56b34a39dc2540565708182f53d0d17653b4efb69f9aad26ac50663f490f3d0921507ec4fa3be890d07dc9aa07e81f6846564f341852558dc8de6e34f9b21f8f99589dc0a5688519588c86e502543b0e49d514f8c8921da462f19a862d183c3c2123860d473c24e4f891cd4b9cf8e3dd92e504ec13a50e54c71e4964d1acc6b26d650932c1a1b1267dd662674a032809091422d08a0a851f786382a1195c7ee1954afb2be91f54d1d5ea4d14df357a94c5261dd222614d8726b8d8535dd76637c4d2f35d8d2d57ec17a0269eed36dcdb67d755a78189db227154f31a4869a16b8e29524c89e828469f21b93e90beca4e0be869e7834e173878e15516c9fe74e545734c962233e9625513c3c2103543b19ca2ed12ec0de12e540f4f9940e47154336fa84922154263) (ReplayFast.packedGroup 6 0x197c4ca40343d30e283d1194cd7234b44bb12e89da275964512eca5a349893258c435b2b483862bb8c2e41d426b19482690c8d192498426b29083526ec944a0ad835209a9e92509426b1b1813224881ae25f826a4f994524fe8fde22b8a361af941212e91c509ac9224f98d1a1b1813200f81be24881ae4b693fa4398a3624486be343861619741af4f28cf606b83220d691c61b89d4a25c88a24f28cf606b832275093e60378c3200f939e1b18076514944a346826a73892d509ad42622f90e651281be15b821609a8e8a0789d0a5c194111b8c35206b45ff15e843610f969d164c07a01b906d0d7cada2b094150c8c35e40441af0c888a231a922a3d28592228878a3168a3e06b9d7e1fe84461e68fa28189c0a33fa1d506bc8a21e29df2228859217f878a3168a3e29895ba31a896625290c206b8c9e19581460b982de0fca0ee562900633681b906bca3e6db88a21e2880201f86e221190c2043893e259871a0b982de06ba19e41d8cee0e181fa47a45ff1e28a3e4a5454786e8fa90c8c3224d394110c8d34e49785464d3815e17f93e608888a23d28cf64f2944a4719452346899a15b9dfa189832227986fe3a39b6517fd34e33d93ca51294524b585fe7c5935d151c5464d3925d151c8a23d293ca2288cf61d09216057886a1c98546461940e389a2dd1d0c15e1c0886a1c98a560849406265840a037874678895023928f3a4dba1661d0957a2c389323488d263c2857533dd0ba25088a23838fa63f08a3e84093ca4f5941a33d81464bb8ac61bd4cf752b8cf60219c4672154af1f089c5506d3d62288a3e3838fa63f090ba25089364f28a62544941a4bbc2e64bb83922b491372bd91354bbcc6632d92ee32e54ab03080414f5c8a228fa1023838fa63f090ba25089362989c0a50682de0e193d63198cb54f5cc1a3b986aa4f58dea32e541b50687f9521c2e684d4d8f0e69bea2b18d8d518c5f65974453114960211a95f1114c45a118969d112c45215e969e11295f11b6c7c61b6948d4f6dbea0fc53d30ec8e754b6d3fa21d93e54a7d3da06381965e950cb423988a0619715202d0ca4b68e491e6c1ae202889631a88521c6884e27d8a1e3d290b61e686e20e38fca0c18f164a78e4a139818e11696f94a7c18606684e6116989d42dde2a42d81013f2c1fe07880412a5ca96118846a5ca4a975ce845a5de41af31a81ae2908a962258492048838e2e88bba0ec8fca20e884678d9bea4a7947d3f2ca422988a1628782c221195a624f83f22a84a972258c6a06b848a05d81222a54e671e28c1a5214a9732ca01676c840e2fd88963d28a9679a8b3a4c08c2d2a5c2c229088963d2838e4be95e20c19cd678a8a963f24d6f1169a0d2f9c45a5cb4b731169a091e5d4aa11996491c5cb2630b42d707881fe00b41af2258c6a04882d676c8cb63868cb2122849205d860a2f283fe1e59e3625283fa06b8f1643082de4f441af0489db22dc85be6928a420489db255b8bca0e3883a35b81ae00b81b614742d72258c6a2f9817604884260b5871630b84262258c6a2f984920e38e6627d9d2a316929f1378afd399cc6a2258cb20ff812205d82d61c584262f984920e38e66286947e13f8d6e132802d35bc082022929e2378d6e522906e04f8ef621d94613bdc46a6194e6722582c25214be72cf8e651c5c38e7728a3e55b878a25287162cf87fa0ec808a58a42d70e3807a3c582d628f8ef652b9c0a4be441f214884e24fa009042cbe6042841d4f3c10e02e8041001d2da43280054c9c9364c94a0332f8a0232b52db43293cd209cb6a5ba45871338586145479f209879d4a5d2964b681014a5c0a64a555f729a9b9e7b454bf64c853264d54bb44b811b04686a9526ccda36e4c873218c9e4bb54731c690fd4f6d7ce06098894f0cc8a37f45674f693c215953db21e94e94f0d4ea58893024fc539344b978909dc2760dc53874019ee54c5cd4e2ce8c2d40cd0327cb51eb06e804145dd17611a843669e51776b2843e6964ff710b82ce0d14fe32cf8e453a6ccb232d8bce38c4e672cc8cb1388cb822bf4d6b60c843a6964c4338c911d22acb0e22a4af34f58cad238d79623849770ad8af24e3458b1628e990dbc03e0db86c518dca4e0d39c4218d8af1007c01e29c8e29217d3f2150943d16ac9a6342851e1498bd607e436f1988d0d007d4ea290979e16a801e4848fe20db401f25d928600f86c6007885d25dc36a750947225d928626580de0da9c728b4803e1b19316085856e06f8146050826a3998ff635a8ce2169943a53ca10516ad4ea0da8a425e7830e16a8aa224f89ae31094fa4f6947250194ba1e2a0566df4c4353a85aa3d2921116ad4ea25d800e3109212526836a07b85aa0519c0516aca420da82fe28882f626d8aa616a90960a64c4353a89760038c42526889a51c4c4353a8976501836a310888652f91764e48d7718c9b7d310c00e53a836a290949e45d9386748a0ce01d8f1202449775e794f9257d83247a846a84f9851))) (q (q (ReplayFast.packedGroup 6 0x1d8876e32385e615e808217688d20e89aaa0f8802e1e9850e2c68f01143c466407442b32385e615e84ae13e851214180821768386233894a253895224d83fe2cc88261d988aa3bb83e61438bd245f85e615e8a16284894e27c897e35a8cf21b18a9a37b895e10a8e0d257c5e615e8a162848492733921a257846659e4d6b28589f225f8a0e234836a22c90065294c8f12b85da0b98f160244b1b3238b8122acca284f44af40f8b1a0e1894a24d84ae1d9968a406818e55c44af22a807a17685fe79c8b3e323957206184ae0f895092c6d03e24e88ab3c585db28589f222a8306176889a227838628488ce253807a1f88b1a0ff8b320fe83e62f585fe0458826383849237f8d69385d326402921135adfb633c4b1b17687e201e8386234893617f81166aa804122ac50602085da226889e0e18a0e27c88aa20182e605085fe2c683fe0f98bd63838cf2124869133cce3e2e3d6d611a96bd2c6c93628389f222a88060e181426aa8fc924bc5e615e48ab17687e222785e640d47a7556954e54f952e55495222c68d5e46845e710e843655045db25289361d983fe1d8428f41e9361015c28e0158bf60418c2e2cf8b262cd85da1a483621799f967a845e72fd8c2e2cf8b362c98526347838e1058012108806a01045db18f88a912fc3c231c428f0a385e684d85e60a3868e1e5428f7818057179a062015850a179a0622cf915a179a062015851213f828e46984be30a839e33b8b3e1118d6a176910629286420418d1248a8d562f391862d58b0e2e38fb23ea97863b383e233c90b9176cc2a179a062015851271184fe0a391a60bd836a4d2a152447868a38785ae3cd85ce467a2065e144bf119828f0a385e65ff9a7630a8ca606590110a3c5e681880561449c4613f82f60da934a854843a49884365ee9482069911e408868a35a8c2a16b8f363878c9e14b85da467918612f825e2d59c1e5b98ed20f8a1c642e405730a85e681892a23f3828e4b0911e0158ca63278c8a10e84664049a661e99a6d1b9c43a1b9428f1798092447892e179a0621418cee13e926244a868a3278c8a16b918635a852e0a3492f17982f643085e644aa0624a88fce4d6948a0bd813e0da934a8549c4633b8c2a385915647c92725329b2a24b8f865389bde7a393a618c8f3547ccd5e4478c9e461515747c915602891f94b0c43a1199a5d4a5c5ce469526346998210a3cd5e2c2828e15d50bb42e97ed48ac4366014d6b35a9815461d80e10d983d430c68e44750bb10d97f135ac43661145af16b8d69423d60a5838a2541ec45a54948ab14685e27a847a71e988a9404d3966984c47311968e5a28d4d373d65210d96ad278c45a41e45e716985e630a4687253895a42d45e71a185e678190be55245e73738c8a1a180921a285e601e89e1373cdce7f08e59373c68650e86fa373807a85690fe6ee8fdf0bb8bee2fc8fde5af96c63534fdf5988f5f24e83f1373c68614982e63d74c4724e8d4e10d964124ec43615e46872cd810630a86860b99dea38786a11a1cb3630b8bea2fb8bf61a19a4a2318a4a24e82fa01e8c460bf8a0a78e4c471a289e379c84b124ecb3630b868669288c62fb8bf22fd9bba88f83f11a1cbee2fc8c2a387868624e83f2311493b24e895a373468724d894e37345af119843660042fb1a185ae0be9076329a06217993b21fb8ae232784423849022278a1f21a282e617e81420519606136804224f894233dc3d62e049e381893b21fb87f22b88ada2b584324378dba3b997ae24182de051914a24f89422e080ba02b908d1a1d0760be8e1e1798b3610ca0624378d1233d8cd21fc97ae169a01116bd0760be85e610c90de16b8b361a1898730b8a4a3534687081868516bd0760be85e610ca06243789fe28897ae16b86872cd8c161c685a614545af81882de02442fb81890761798c2a1fb9dfe2fb910e3f7902210c90de5eb82fa16b910a56aa0ba2418e2a6d5894237f868627845af41d85e68189dfe2fb84324378fde5eb8c2a2cd90b616b82de051869218f89850bee06230a87ee3f792c20be9109179c5a641da0624048fde10c90de42e869214997ae2888dda42d9e96179851942ec5a688ba06142dcfde5795013384843281890de41d85a6552852614682f20b897ae35385e6526500f0ef84a93f7c7f230a4eff05181420104aa72a98d19219ce42784886508dc5363bf82353f0c05e22a4f0b61b8d5e61d4e971e095fd3a3ca4e4e3a0ce0af9db13a2c2c20ae9765399c08201e82f5383c95225288d252a4d3f24f89460304d2f0b08d3e2894d1b293930a3464d23343803d346d0fe0c04cf7041974533bd7fa10d9829316c0320068149296c7f27484a5701980760a44a3f0b989c528ddd7e3a58e65276c12a82d9075275c0a642d497f0bf9f4e0c049733819ed112ed43a528422308884b924ccdaa57d492350e97b5244c38e584435f2b8835d22bccda51848a30e293cd209c38e209474316d964d1c6c3923358afd1b8c07a1fb8149) (ReplayFast.packedGroup 6 0xbe811604e8cd6113845200f85f6101814627784da3c388ca85980ae12d80122ca8825232c406051844e11582fa114803e1a285f61368f0e1a39f89101c452115844e0be803e109868e04e95e22328b2a1c68b7610148cb115845211382fa00f868e8ae44f306d85f2232920213a445704e82fa25e8cd60158b361fc8bc642f82fe7149de904ec2fa299805613c85f62f288ae3368036375813a11544f32998bc60158a4e13c830606c8c0913cca660158a4e39684de36184f23484d871a3a22d302c9ee2998bc62fd8056293828e4e3830670c90a61a281fe3c38ce62998bc6015938e1a38c0a0044d6739685f63b94d231a485e218f9ea1302ca660158a4e3024ce76189c99302ca6649e82fa2f1ca222828a1627f85f242944f313c9d220bf839a2b988c92a0db362a0866a25a930d299d6b22994a9f36b8bc9299d0762718a6617895492a1c90e53b4a6741d89c604584521139bea0e68bca2b99ea218f83f21a4496f299896d28fc94a2338e21276d3a24fb49cf58894e9272d4de27389c9223c4f27c6479f1e7987a11a984d1e7c46e1199b111a0c54e86b45b30b386621328912181401f114907611389c60bb803e510836a0d3863253a801e0e985a61a58d2e1ef878a49b8d6900fc1166fa8bca0fc401f00f89c641d8f125788a960668d6a16c807e007a0965598416121848a1698dfa50f93f2466925500fc9c641d95e22a5819a35a85b20078f1201f8d663518dca2588a9a3618d9613d803d007c9c641d95e22a585b22f589c641d95e22a585b2114844e0458bae2f183b20fc9bea1e789da22a888e217907611389c60fc8c0a04585a63e4801d16cc2e60b788ba3399c6a0379211107ca86118846a67f403f41d8da212584921a0845228f844e27182de0bb8a5614885b648d8e2e16c83f26fa8fea0dc841e00f8a7214885b648d9506444441f35a8a9e10789ae3484da31148a3e41d89c6045844e36882de0bb8a563c88a1a1698e6e14885b216d837238b8f022a78fa605289ae4a04f230b786024f64da316989c6681845228f9076045844e0b782ee2958e6e14885b216d85820dc86ce4868a921098f020528f32226a12a4df90664778c8212d83ea4848da22a54f0329c89c6051911139bc35238d8e47018846a4594e0753c95452a1db0a1169a25295d2ba3fe49b72508a850d5c1220438355046cb3644b8a6a77f90a61998119143cb3639690224e4436702980ae1299c2212d42934cd81ee0d989b62908a620bd82fe89a9f120a48a561434def0e1838e41d4dab4168a2528ec36636a91da06b8a3936ac36629081ee7159c0616e8ff21d38a22295909528eca427158a3a7014d6b5c9846a1169a19348d3de5024cf3050938d33aca4e5c04c8f40192de01041eb4c28d1a07a82f52e6d2c248a4b5b2908b7d2c6c6666cc4acf4fa815e49149b334e89b2365415b533815a49d497f25f9d222938f16832497f0b084fa0bca25a17e803a25f4aab48c945129dd22e056932925cc2ee4d9495f497944a028943524cd502028929123ad28e4ce48ab0e384264e442870a1852511dc6660b08db64e4418b11d9a1e628818a5cf47a76be98ca06297811d9c7d62e647530e4913518adeca25a8e6d186c47255745e73e68f21013dafe0139add176d3be4cc861a4a1431329085e6176831233e8d06539431318a831241d89c60458e0634c87522f289710c4ce0626c85e634c83121428d950c4c5e62d18e0617687660c4862a33e931a29a8ad636a89325368a1e20983f23a8476718a85e638188ce45e87662ca882617f47671798e0634c89b2365850a381917a18a907628484962aa462b38189b234ca14a2d68acd0a3c28e1199361179c5b675345db0e3838626c8b5a38185da6dc94b20d585e633a45db4ea838e0e18b5a38189b22908312176a12a52c8356179c2e616d874d176ce0626c958634c911a411902e50b90f915ecd221b145630298041143cfba43f442b0398041092c24a143842a231a14e142851215e84fe2f48e1611a85d9143c24a10a808a2318fce0e18512143424b09283fa10a808a09288c63f38386141850d092c24a158824a231842a28589f213e88ea179457b10a857a2eb8f01179c8d209285e6133842a022894e2548fd617f90f629d849279245e7092842a18a88d223384ea2d2894e3bb8bd215e85e22099f2e510801f007869515ec8c615e85fe15285e518ac24a158c4fa10a808a2318fce0e1850f28588d227c89360c180361f5862a01044af4b5856e471424b10a808a2318fce0e188d2253893612b85fe14385da11a966e59995421f58116010824a18a8bd20f9933214c961512bc42a2538eee2318fce2d2894a254893615287d2179857a3c08bae1dc83e21588b821d984ae391476759b846654f44af322904a12b45db10a808a2318fce0e188d2253893659c966a17f850e55587d60458042092862a2f483e6410961912bd55a54e955254b8532357933910ac94e24d84ae141851210a894a)) (q (ReplayFast.packedGroup 6 0x4fe474b236881629c826a06b8a3a470925e1d29449236c9c641d8116236844e114897e3c48a4e24182e20b99cb20c2497f01d89071698525236c68e88b80011a3c68e0004817271867e204c5b6149454f15385e2451472b00f89791b4c3f225e46a70bb897919fc2e625e46732f38bd616a9c0a197c8de5354563019810e15845772b48aee3078ded15cc9427ca454763a98da63c92fe63d453f10b9b2e6fa951513ac1ae31644172cd9c010eac4120f084160e890ee197437b14f8afd0d6c46661c42a7119985d0a5c38e0d6405f471925e4b594360a99451004d5e229380120bf82c2396805e0fd8979017c06604595e229380120bf82c200082960e68bde2b98ac67088e5a0e3914a02980ae023a0a625e83fe017999265b9926620998e66596b620490723558d5e6628dbe66687d619f84fe7328906344405f01981165788a4e00482fe0b0839a39680020a59c222f78ae60e3914a02b808e00a854625f805e14a85324e084ea4ba9965017d5e201981160e3801245280ae29382fe0b08e5a25f839a25e9c220ff8bde0aa80a602387a219c8cb21f583aa3b28ed23b68f063dc8f1e3c9837a11a857615c95d257699ae635988e66f99c6356899a1a98b0e017825a2d78b923d88c3a3db86d21ca881636788da27a497f11a992d19cd5e201981160e380124528a4e0bf82c239680020a580ee7088a0a16880b202a92124cc867225f88b64e68e3a41a8d8d25fca4e0bf82c23968a0a285a0a60e3806645280024738d8e2a38fba34592564d5a29e511454711a99790a5c06604595e229382fe0b0838e0d99149004c0020048546899897a0ff800200485460b895e225f84fa0ed81ae293811611e8a561ef829525fd5e200083b62938116125847a6fa87be1999055151c1160b895e2293838e2fd87ca39685ee1258afa15180b221283fe2cfa0c20a8948d212d59e5d3959a11695b5151c38e3f24013045838e3f280a602c80ae04595e20d984b6109854625f87ca1f88c8a2128ade44380127e68c8125fc97a151c116029836602b84b610985463228009151c51204595e20e380a60d980ae12d83f60ff80ee109800289983b62e581ae1519c0a0e884fa25f961e2a3892238b4b970458366578806629380a602b84b603b82e20008b762e59ee617999b611a99892e5c00238d84fa80d4b7704593663268a9e38d4aa70398aa529ecba238a4a6751f9be9296c4665bb4a4755d846a55f4903546846a54248cb5b4846a5a446e75b3846a5a0469310d975116fc43663844f313c96c242c975d151cc321f585bd13cc0f611a84366a444d33898c21074c6e646141570ef84d1000c8ca0008546074897a3c588ca0008546074811629382fe748842e2b984f225e807a2b185a614781560e3914a0ef841235e9b7e1248d3e34496061f5909d151c8ca0b882f20558002045838e3f28d766fa9db22f2897a0ed85062898692124a2510edd5d611a95b5055c00223281560ed8979074ce5a2968055055c00223285a60ed83fe01981161a48f922b98bde3018c020f8854611a99be57799c6575992e0de8492623a19202788123d881563b299b63c487d654199ae13c82e21a9996207498d5151c1161a48f920f883fe0ed8c020198bde664998e65b99966498b060de849262091a2864809e2048f620558d5e3b2998a6668f121f5851213f998663499561a981d301781d10edd0be6df4003232914201581b61fb87e20008a7a642998a6559986169996e3de97120ff83e266399262c387322d785321518b91000d14201587a223287e21fb81b64c885a610d99466508002066970d000c3fe0f8994a6488b0e1cc8b5e52f8b923ea8fae3b38f2600083b5232c8e61c68e8e015471b1c6999211997d11c6c71a11f97991c6c46e5f2468743f8cf23f244e3455815249d43cf3f39d4270241b704e83ce06d839210181120b785a61a482c201e80422f1863e0ef84ea2b28c9e32284d388184110f6cc9e3229f863e843cf04e805613f84fa0f3890204e805613e840616983ce13487f201e8b3e00982fe1a2836a0f643cf04e840601587ca1fc85a613e84fe2cf82fe1a2836a0d383ce1a184e22b98bea2fb8bf62e58dfe3f9887213a8e2a277802a364a19647944e304e800a0f3c13a13e805610187f20bf868a050807a2cf83923278c8a30583ce1c6895a255a0c23e884de1388e5a18288a212c43cf305894e23488ce28f80420f38fa11c6c13a13e805610187f20bf868a1f2839235983f2336835e3e8445702292d24839c0a03b8bd656b440704e840602280561f984fa13b8b3e0e482f600d90da2df8306441868a76c81b60f684ea2b28c8a40343db13583da7098c1634e8d4a38a440704e84fa0158a4e0bd80362df82c60c1868a76c8ca606d8fe22b28dc213a413b04e82fa81889c62fd8bc60158b3677f871a387906629190250bec13a0be84560b784060158b361f28bf63968c221c685f627b8e1e3409065101c4560bb83620d3868e1a282de) (ReplayFast.packedGroup 6 0x6bf8b5602798c60f89a3e8688eca3b68ede3dc99926c4868e1a29aba0128b0a106810a4269b0d069c3620009b11027cc3600480520ff9afe01b80726109b1200083620f89e6668f87261d69ade04f8b0e1b2407301b8386043870601c9302859864a0d38ae901cde660d88aa5014c0120e180523a88072158806e0699e6608a8c360fd809e04380a65a796a61c190fe0a481da1f78d1a4d99b1286d828a859896e12a888a3798e35069c0120ff9afe0279a3e01c80523a887261d69ade2c386ca1e88705027c3e2004407301480127af83e268f405310680120ff9afe2d583f60f89aba68f804a63180526c38b0a3ea8ece8718d99014c01201b841a0ff9afe0fd9aba0f89a3e01298c604880a600b8b5614498f613f9aa276d930614ca1663b28eda124880e6fe8f1e6b28fd22ad83821889225012cb5600483965a696a2864809e3b28ed23b69bfa3dc8f1e2c29b0e14498f613f9aa214c81a60e084c62ac8aba33191a286c8f6230e8d621c085de0128f6a3b88182120404b0968225004d6a65a7801201490762718356664804a5de8dee15880660b995e20b782ee00f897217d9db689ba16622089d5012c1b268f8012271805267e804a01c41cf0fc85f600f41b30048103122907503ac85a8a440738668eca3ae80ea016c7d601f9e71014c1025de80520cd8012040977a0148c36271907610099fa6bf8b1237b85620198356029969e5a986f2799872605290fe1e89302293830a12486ca8599ade3439db617d8e75014c012040977a6ae80a667e969e5a9805263d805a41d812206c81ce2c783766c38b022c89ade1d7a14e01c9e6a23d88ee00b822a2db829a27182de4f441cf004848a68f99fa3ad8ece0c641b341d99fa01498f60168012040977a0299aee6bf8b122d58ea63af8ec21498e7e3dc8b921c987326b780722d086f679a802e235825206881cd014daba0eb8eb641d81025de806a00480a6122802e68f81a206c9aa214c8cc23b280526fea1ed0ebc0126ae99fa3b390761229a3e0c6c3ae366405302999fa0dd805261082e60b58f29040c19a6bb40136318012061977903ad63e6b740af09798f60b99991004c9c630d8eae04080ae03a806641d81165a796a605287de1ef84b66c4847a0b7801103ad9fa04080ae68f8eae27198c603a86ee0fb41033ab8406271806641d831a6bf84d210c8101134c89e578443337b806667e90760458042068825244c98f60168ea60168f19101d8c6101818e6bb4407271806610180ae0fa9aba41d811637b969e5a9814a43f8a4e12183ba541830a6b2933217d852e6a84407271907663199fa68f87660fbceea6b743db1c995a10f5d39210b43370fa9a3d0c6ccaa6c4428778181ae806426775b978d08ec31a849415b056869614194861a6415b01585fa2fda27204680021a3851a2cfa01a0f284d252e8f6632982e618d82c20d88a36056898229d823a0e99b3a2438856458423b49f94ee482826653d411b2cd85120a18446818952a0a38bf677f8c2e046833608e850253183d617a8f6641990ee70643d71448286046823a84d8406000868a74a423b0cd811a14482868188bf62cd8c2e0a3952a1118a4e2fd9dfe2cd823a14f864e1aa433714482868188bf677f8b3630b811a23f88fa84d8ca610194c61fe423b2fd9dfe2cd90a614f91263809065046c5120a1a0622fd8b3630b8a4e77fa1360a3952a111811a3808d7214f842233e8fa208e8fc9046cbf62cd8c2e2939dfe06b9dea38c8cd2046431b11684665f842870c685120a18c2a77f90de10c87ca2fb974d0c6c31a14482864c7431b144828643784320f583360c643d72fb8bf25d3431b144828610c90de3278b3630b87ca0c6974e3349de90c6cd825d38cd20c68afd0cdcca601d8ae24ec83d619482e60cd43d72b68b3677a42870e38bf62cd841630b87e21f287f20a1850e32787ee06b839a01d85120b882e64be800238c865235f83365238956154876217943372b6823a1a142870a18ada31795ee77a42870b9811614483b2212423b0f583d9062c94e28f402b213884620e893e0b78aa1006c9c61a9881623689c61d2801a41d844e114818a38c82c20458a9e39d8c6622a8bba2d3401b41d89c604588da062874a2058e322a784521138dee00f9bea31b974e148914600a801a4528c59062c9c641d8452113818a3938729062c9c641d8116114844e37b823a0cd818a22b80665788a4e0a1836643f83090a1d07627195e20198116114844e37b874a23682c2109950632d849a3fd897a0b982860dc423b2719076045845211388da124849632d823a0b085ee17895061488076052423b0458bca00f9bea241974e149868208e854d062c9c641d8452113833606287290cdc9c619f8521062c9c619f84520b0907617d89c611386d227d85260bf833625c8cb612687a606291650cdc9f617d82c2045814636a8a020cd8c6a20a83ee12d46d341d85f6271845211386d1241c52227b974d1d2c74a06b88da)))) (q (q (q (ReplayFast.packedGroup 6 0x10a80020a682fa3848e1e0d8834e0b983ae45d80ba0c6848212c825e08d84c711a869112cc46a16f448345780a245842370f884aa1298c6a86040bb00483d2169842a00082fa0d383ae0b9843e69498de0a680ba12c84a632683e213940bb0a691761c180ba31a888a12a83e632c40bb043a196859848202380ba5d28c9268b825e08d9a65127c4b2120d18286543af0f4842a0be807a00082e60bb82de387829a1699bea0e681162f29c223c583ae2b98fe651b849e5f6826e21c8482073449f00082ee0b79bea0458bca3638d02120e20a0e5c29a00096ca0e5442b16983d21a586a20b782ee0b9877e6fa839a0458bca708849218f8ae63f98cae32d8766581842a09b9ec221c81ce0ff951e061958110ac11670893710f4c3d21a3879d0f4c79e000834e3a883d20a69bea2718dee07683a20e7842a12784c65198fd20ee8e2a13f84fa1e08bfe44180260d9841232a8bd23f69c0a12044c7076a04e271879e3a880020f4834e12792b21318e12134d2124cc856e53e44c74ac89324b988ea187856e46b44a34ab80a2488449f0a68e1e382849e3f485960ee84fa128442b1e780020d38ea20f4829a27182ea10a8e1e382849e16583ba128c6723a5449f4cc923a53f442b1e780020ba89c60e8839e1908a4a29389fa0d3829a81381da120849e3448cce1288e1210a8dfd128ca2a292898229f8f8671789324b988ea811923d127c79e000834e3a883d2237948a5348e128144483271839e0e88ea237b877a5198fd20ee8e2a13f84d646588de768948a00b80a621e841232a840111fc39e0e886423f382064414433390840110ac9c60e8839e3a89bea37b8c021269c22106885a10a8a4e20180361ae81be144820677b86f6138958e3bb442b22c88ba31f8c7a38a8afe5638cfa3bb441b1008fda2194403100841a11b9839106c47e3bd4403004846661942fb00082e61a382fa14543ef00086a10f4c29a0e5846610141db53a83d284b81da0fb8cae125877d0fbcbce53b41db10083d20fba12e16986a20d8877e6fa84961218cae0ff8062482932a15b92b201e81160b782ee076846a59d431b10d83190f4c0023848e1e0d8834e0f4440760c846a614440327b8406000840241d440716989ee41d86a2100c9c6114803d0fbc63e71c8ef215f8f661cb83d34ed8f4253d43970e580110ebc07a04583d2474855647d894e073439759f967a11b803e60c438311b983d0ddc46e60843574e2984d0d0c00a2fb8fe20a68e0a37f89b644243373f491fd0c6c46a69542cb0c1910628780ee2ef429b1a280010a4c2ce19886050a2c79274642630508146170412f0af812d096e08a0e288a20b241b34c78bf606c871508fe1364c78bf60e3811606c823e12283be30b8b363f285260fa8c26116973e06198a108fcbf6578834230b41b384d931e39687ca89187f23068c160e387e206c42272f18d6506ce0da06c41db0e3847a1248e0d06cc2c252341a70fd911e1a58bf6813936e3e4418f06381a61cd84365d541a710d9a85063c4366a240173058a4e169842e1a5803612182061048ca2005410b4498e3103acd1277a960502bcdee3768af1027c1162a7805329a90f237f404f7f68429012d13289b4013013809e63181865de80126c280ae0ff9afe0149b12326804a0f89a3e8648eda3dc80ea22e93f21c985422ab40eb02b809e63181865de804a0049b0a01380526c48c9a0f89a3e0ff9afe06098421e887d66b78b0e46886ca355872640e8e3902bc09e631818261081865de806666480526c4804e01280126c2969e5a99076045814a29382de2dd409f0049b0a12680126c280520139b12326a08220d814e012969e5a98ea253a940a24792563ff82b648495062078dd6511405303a804f0128dee0049b0a5a796a66bb8196063819a61098c65de999204380661289aca0138a3a0b782ee0d49e666e7a16626b849a31e883e2108c6a31f90760ff87622d2948e5c2404f0049b0a6bb818e631819a5de84a201383f61269075013daba6bb999206598420b99b1206398c637b819a5de8562029804a0049b0a5a796a66b2804e3249afe31aa1961799db6126849e1c9907668f85362d78e823b68f722ab84fe13c404f273883e0fc8dd638d404b37b80126c2804a12690763a8810e664834e0b782e60139b126bb868e1a2819a6ae9aca5de83e2158a16668f8c6a14d823e4cc404f0049b0a20d810e069834e6c4a166326868e5de921202b9ab9012c1a60049b0a5a796a6631818606381825de99926bb9842019836a0d382de25c9b123268dd61a2921253a9aca4a194fe18981524cc95e23e040130129aee0048c36065818e066859261098c65de9992043870602983fe01c8cb21598f4a0d49312799404b004804e68f83e66bf804a5de81866318192610870601687a26b787222c3873a304404f012977a064984206198c600499928668eca39e8f261c1805a0b987a26b798f60139c360fe9b0e6ae84fe0989aa1012c01201483fe) (ReplayFast.packedGroup 6 0xe1843212881162f283b236c8ba20f0918a50a44a311292d22d2838610c87ee06b84a20008ba2042877d128c00211292d22d2838610c87ee1f581ae32f8cb23178109127c002512444b10c87ee1f5801a2d0801a33481ae37b90760458bca0ec82ca4628b9e32c44331fb87c61f5807e1fa8fe610c894a23488c6120844a0e3811600680427c180ee8314483231824a70244331f187ea289842b00082a1106ccd235042830a084171da8365101c00238f911e1e7a01a84d43ef2b483861d443d367099ba1cc99b10f2c5b602843a71e29f260d94397715916a7ea80e643f43777189de10dac43e004436700093e50d8c00238f80610d3c00212b4213084886e8249f550d0c06601b89c5005c0160cdc52236085150b2c00236b8e32002429b16d9ed90a0c442677873e2789269041c1062cd89865d1427f271839a41d42731c78cf508aca4e0c141df0ad8345076d0fe47a41b700089da21e869d069cd325bd415708a81de0a74153054a06210589c5054c0021118512142839e05481563a88fe238f8d7a0f44157293800205481560e7850a2d1844638f8e368068d7235e94564c39bea37c880620084861bd875a104417710483be43f41532d1815244741570008d0a38f911e806879d054dc021e7413b27e8a220c040170468519002c23e3914003002801604e80021a38151005c5a6005836a0fb40177f08015054c51614682e604689c5028cd8a3658d3644e40731ee9bea3a8400b0028632005829a6ef400b84b8002002836a005400b002807a0e183a201c8f121c181523cd40730b08db6000836a0d383a2028800a1a3838605081a613f9c1a36c90ee05583c20ea807231e817501cc07212d41778598175069c00a0b08db600082e60da834e0e880a21a3838614784de1368afe05583c20ea856205dc4b631794ea0e99285056c46a3d641574c68a79054d0ee02ec3c212940a336b8f3680a84260e183a213794e64e4400b0029f7a028a02a005400b000836a1a3838600580ba05483a217e9d2a51f8c060558f66563800a711851212e8eee4b488061568431055c01602e9d2a05585122df41570e880160e1815243b8e2a2e88b5202e8a062849d2a0f285ca05580021a3851e05d9d2e05692b20f081a600484663c28a85069c46a11b837661284065fca1426ffa1c505dc28209f82722de41570d38001054c01670680bb028801613b9fc1028c4fe13b84fa00584ce0a681b63a885f20288abe74b83064d28a4e3f388de522813e8148405028c0a238a80ba37781b63a8849a00581b63a885f20a684fa0c18a4e27da2c622c841902ec0a238a801606d8ea20e184260e89391028c4fe13b84fa00580a206d8ea20e880ba16a89a6109892102ec4fa13f80a206d80163a885f20e783a23878306190865d028d8e60054057119846e00440372719076114844e1ca401702880ba2cf805616983ee00d81561a5815244781a670084965248015054cb3e0e18e5a1f282de0b9a23e3f7800a054933e3d7415700d85a60fb80ba02881b60558e5a0b9851e408893a0fb82e60b78e5a0a6834e0158a4e05d89de12741772cf8a062fb90b6384933d055c17616980a20158ca63228c1605581b60a6803602e81da76c8c7204883e200141db387829a0fb834e46985ae17383363f484a214b846633b417705580a206d829a00d85a60fb836202e839e0e180562938fe2002a01a38a82fa2fc85ae24282da43f8176076415702881b60a6803616983ee0d3836202e839e0e180562938e0a384a01a0be91a616b82be0b690fe173919e0d9978500dc5a60fb80ba0e7838602880562938036018829a06d8e0a3848fe2002a01a4438aca2fb8bf201482fa0b690fe147826e0d086d6055403700d8061069c3fe2cf805644781a670084964dd403716983ee02e839e0288b3e0e1805629381b60b280361479db240884823558e1e35e800a0e58a4e1e887ee1f882de311842a57995925aa96822e2969110ad59610a8dcd120d02200d9db21e88e2a4148c163298c9e6cb83d21fb87ca0fc9596373968e10ad6963f096850f4ca4e0e5c15644142cb16983ee02e80a20158a4e0b982da0be8e1e0b242fb002a01a2fb8bf2440892e28942cb16983ee0b9829a02e80a20158e2a3058c8a329906e0f88609076ca4e71097864a5920a036914d05dc2ca029932d054ca6a1f887ca3058c8632e8c5637a93b902ec0ba81882fa4c740bb028805676c803604680ba1a381b614640bb0288e5a84d40a30f481da16980ba0fb834e0b782ee054817600f8ffa10a844e3c596c64ef908a1e883964cc80a248e928905dc11670888d22318452092807a3c58d8e43d88b605d863910ac3d205485a60fb803e422846a88283965b6423712c801210f98dd054c3d216980ba08d81d9028c36248480a218881525258e0a52742371df83ee0d382364a143af10f9a5108dc3ee0d880a20a691760d393be188823641d807a0549e723e085d908dd216382921d02ec5a60f481da)) (q (ReplayFast.packedGroup 6 0x2878a220af82b60ae82c243f9c2210b8c8e2b5916a02f80fe05a82f631883ce78e801611586d6484810a13a81f653a8a2e08440ff03f816b0b8871903fc0be0fe916a03f83662f4921267a846a14140ff0bd82be0b0842e2b180be0fe8e6645a8a0a37b8ae62b58a1e0ae9c2232382b62888a1627f80fe0cc99ea78e9212169812613881ae05a83c90cccdee39989fe2858a0a2878a220ad82ba0b082be7088c8e10b8ac62b58ae645a80be0fe80fe36f87260bd846a78e8da61fd8492216a2962f688b61659ac64d440ff1c982f60cc846a03f450765b98d2097971103fde3a36987f6124a2962f6946a03f43331c999ea48483322ec85dd0efc3120cc40bf0af8e660b0916a2828dee43f83be28782ba7088c8e0ad8a2228589fe104850602f82f516ad77e6b8873a6c045835d09a321ce9a3902fc41216d85827088dee78e863602f85aa25085de5b7877118dcd3e17796de1b745ab47b930e17789ae51b85a9160c5828a846331da926a0d946272e88afd0f3cc320f34623080862e1ea40ef03b83650eac5b62f383a9187c5b64d045671c28365099c9ae0d9403317c856500ac79a00c802a41d40030008265186c0022dd460b0008aa9095c002095405f000805d17cc00228e45e70008acd163c00216345e3000895d177c00250345db0008e99170c00240c45bf000885d16bc0023104567000856509dc00209d45ab0009775169c00246345a300091c1165c0025c2432f000832d164c002596457f00086cd0cec0020ce421b000821915cc0025e3456f00090e5156c00243a455700090e1154c002434454f00090cd150c0024354373000837114fc0024b5453700093fd14bc0024fa451f0009245146c0024fd450f00092bd140c0024fb44f3000940113ac00250244e300091b5136c00246e44d700092c512fc00250844bb0008e3d12bc00250444a3000944111cc00250d444b000942510cc0024fe43df00091b10f5c00247143cb00091bd0d7c00245b433300091c90a8c00238c428f0008e2d0a0c00238d41fb000945107dc00249541d3000924d05dc00249741270009151044c00250f410b000941d03fc00251140af000935d022c0024b2403300c889600aa15d00cc79a31a91e606b802a1e687063a8402b225802a3278b2606b8c2e78d893e2e9402b805802a02b802a06b889600c9ba285683662fda0620749c1649a96e21ce8b9900acc8a00c9ba222581ae195879a0a0a15a2fc8bee290802900cc0fe0228c8a225806606b803279c9d45022c0fe02288962b484ea158917200c40ff03fa0162a280ae111889606b8a622cf806e0a18c2e24b9e3651c8d4d03fc0fe2cf80ad03fc89606b8c2e78d893e77140af1e6a061022c8963e981ae75e803306b8f4a787401700589fe2858a0a288808a1fb803203fa06100cc08a3058b3a1f480ae00c8bce4b483ca56384b23228d0a44e9c0a1c38ec60f88b8100cc00202287ee00c80162888a0a28589fe06b8c4203fc2c2429408b000803200581ae03092a6271889e2d2808a1bd890a38c879d030c00200581121f5803206b82c20b791427088e9900cc03202bcdee1fb844500cc01600c8c16312946e02b89c601f87d635a800206b85e60ae938502bc00200c8c4a30580162888a1e3038126570946e0229c0a0ae82b643f85a2503823207d403300c8c1a2d28b42006403300580ae00c911e1fb877d00ccc66000801602b80321fb907604487d601f8e0244b8a2228789fe32c946e37f83fe0f98ba27028afe33f9d7641f9cfe07e804224f894603088460cc940d02bc12631983d500cd12e00581ae3a8a0623218c8a022803205da062000808a2828a1627f90fe03b80e63ee92f623c9c0900cc7d200589fe14183f60f784ee1429caa3e8942a1299c9e702401700081ae10c80ae2ce8c161f980fe322844600582a20a3810a38c8dda00c835d0a3d2d211284b100ccdae3768dd21838c71005c1ae02b8b3a30580fe10c84460a3a06200c82ca17d801500cc0023278c8a76c9f9600c9242005810a38c83c23768c71005c5b600540ff02b847203f82a300084820a89c3103fc0ae11c843203f447302b823e02b87e62ce87d210c8472702a18a2f483863058f9632e84a20008cba06b8c4212683561198ea9129d42a3b1447310c8206711444b144830502bc002112847222781ae10c87ce12082a21ed8a2602b879d128cdea1aa40af7028b4a3268ea224280020e1810a38c8c0602b8dae12f447311c84321e744730008432398844a0a884820228b4a0e181ae29383063f6828a078820613e85061448fca589878e1ec80ee2f485724758cde38c8c5633d8afd112c43227140ff03f956258384725b140ff1f080fd0a3d52a271828e70c40ff03f87e670c908e18696bd06ccc9e06c443310c87ee1f587ea06b844a0e18b4a12884a612b90ee44980022818a123a69b9e6cb84b238c877d12ccbce16d892112bcc5e2e887d61fb8cb1129c0020458a9e0ec8c5e3a644a31128b4a) (ReplayFast.packedGroup 6 0x1169a11025c01651e405b3518365013c0f20134047121860d00cc032028805a15288c619587ee01f8c2a0a580960118bd20c54047028803201687ee01140972ce8642255871243f9315024c76e0d9405b016863200c8b26024803202880b600c80a2542950e025971102dc19a3de968e5a280970b790b5024c0323279afa0669781016c03202887e201180a24288031011cca60794033028809610a80b601183e600c809201687d61d992f2061810102dc09600480a224d88c62338902092848202483660ed83fa2cc82e60378fb638584da2f380ea0564047030914203080a2025807a00c82e60bb82de4d980120e08236011809600c8dee028843e0619a2e4bc805a1c19a5e02487a20fe8b3202d841a2fe81d669b80f686684fe3b297aa69140c3028809601e803237b81161d98f1629387be02f84260b085ea4d98a9e36c85f603083fa2cc931a0ec8ba2068828e85e826e0b9999d030c092028409700c80120288a9641d87661188186024897a626849a1078be212299d2025907236f8e4632a8a9a0a0403303380320668a9500cc0ce030801210a80320668381030c19a5c4403303080a2139870612682de1228a4e09280ce37b80be109803218c84a61b6403306683fa2f48bd65d88fee00c84d1033c0c21c980a213980125dc8d6a662843e0b99a6263b849a6bc848a68d80968668ed63b68e6a3dc80e24249ab60fe9ae9030c0a213980120d9843e034968e5a2977235a998a69880ce1c182e612687a263b9af212284922f89a3686690723b28dbe3c99afa030803a6b58f2270d91e1030c0c2702890a0a340d3004843e02884e6066886a542950e2a581025d29712126977e12284922f897425da8b6630f8fbe3948cc2871853a5d8975a0fe81ce1f1863102dc0120e0823609783ad028c0b62c580b604280d204481961f680a2064904e057a0622cf88e644081521118fe20a083620be910e2b2912634c946a04783260cb82da0ce91de20c82764488e89057cbf6048849a10b849205741932a681925f2411341381963a8820a1c68a9a07682821248196082871a2a6904e3a8849a0488a9e51a848a04484b9034d04e06580d23a881f61c6865a12681222a684060a08a9e1249469076cea2076904d082cb1602d41f741380d23a881db02d8b1612281130658caa08240d30348c29042c19255040d302d81963298b1502dc1965b9846e117843a004972a5d29e0680680a31f48ca232981d9024c63202d8552034950a543810a1f787e21ef80122a5843e01e974a02f82c210985ea068836e17c889a75a81f6484836613a94061d19712024811215a8a9202841a3018861a057c5c20a040bf045830a00f80bd042cc2a040c0122a5843e3c5974902dc63204080b65db81ae00a88a609a86fa0d9a19636996fe26285e616486be05784f102dc632040950a543978202d8ca60e280122a5843e01e974a3c481161ef848a1218da607782e60b7897207383722a7a26e0a89f1e010410318c818601880b63298012118843e04281a21c18101068c89e12284e20d9410b62e98c24bc989a1ce8f16035c89e0d940d3018818618c855202482e21f787e21ef801211880d24bc989a3698a4655c98ba630811601e82e600f81ce1ce8d2e0428365034c63201880920b8814612e86320b887e200494ea1548186034836622d80de035900648482e649440d30438a521538542154885a22089ba35184ea6aa86fe1eca196068830e3a78ffe4cc921208580d20329de22638f863d188222068be227487863da8e5e3498d2a3f18c390b8cdca16f409318c8a9a36980d60d9889a1c1a0f602441e75e0800a061870663241db227859e0d941cb375828102dc20a0798ca602d907625e8a9a0b981ca1ef844e00d84520b883f1072c1e602d820a329897a2a69076004844e00d84521d984260cc93e20d9846207640b707980b606b8a9a229836670580d502dc20a07980b610487d62278366035d712663873a66140b70798c9a08284121f5889e0d985aa160888a1ef87de01e8ca637b836a035950a543974a04582e607382de295847a12d857e1ad837202d9ec9035c0122f880ce03780d686690723b28dbe39e84e20b985460f396965a481ce0729a9d0f3c3ce5ad44e3699873a697436b0798ca60da4413082807a0798ca60048f160e0843e0619e7262a438310f9749082c1e63298012104836611b8ca600483821ce819260d8016082441300483822c187261048b5e2e48faa3b39bce11bc46e5b944135d081925fc420b2718fce2188411079c632139819601f810e10386e20e18b4a32c84e27058fce268877256b89661c482ba07981ba0828cd646244e30058631065d24a5dc81965b9445714289a90f3cd560a843cb32982810cdd46a0a043330b9812a49682e307383360b242ab3279029084d12e0a841db2a58cca1ce99ed05ad98a6618732663410b2f58d46825871207640ff0bd8e6604580be0bf8a4e05240bf3998dee27f82aa2858a0a))) (q (q (ReplayFast.packedGroup 6 0x36481123268405018c80a17188b23298caa271847e0244047089824209181aa2548a6e011839225d832a3f2828a490812d011c22625a89662548946011826634389760ca80620218a5e046818201a85ce499827310880ad060d5b2615411b62c8182609408709c8331011c22625a896625489460ad8a6e0a7833e0b98352184811a02192660a2812e30180160a08dd654da1e62718b4a011411b0ad829e0cf83520b98a4e089896a25989522518a6e0b2828a04b9f367828c0632983ca12e82d237595360468ce636483ea02442cb0ad829e0cf861208982423f2429f089832a25d838e0db422707881fe6cd822637e42870cd84b909dc08a180427309c8ef9099c3920e3a27202b905e099827317485ce69342670e4838e89c80ae3be905d089c61257e41eb031841505fc66602b402b00a84a105acb4a0b24123178834a19d8121056c066130837d048c34e127411f32b84a1044c946259829d043c87621f8501030c5b60a8408b36b82a100bc08a030802e31d879625e8bf61fb8116043849a047838204480ee03e817d047c566776410f00b897a31d87960e380c202290ca03b80fa047402f030808a0e1810e00b88e601e87f21fb81ea0488032105843606e827612e9951048c0ee0c5402f0e1a01a09d801610580ee01b811e4a7809600b411f1fc87ca0458e5a04880420789bd1043c386030808a1c6914201e810e126849643280ee1288a4e45280161fd84fa299410f0de810b09d84a1030c08a04280c21c68f1645040c3022810a0309e062cf88e630b807a2fa8bf2052810e099884e06d410b31d879625e81162fd8c2a30b82762ce9d12044408b02280c20428c7625e8bf630a8c2e2ee8159042c08a030810a1c6822601e83a21ba410b02280c27818b3e239807a1ba810a10d8169042d9421cc873665283fe5c340c3662810a11a843666d9e06651408b02295ca66295c6042846a10d84660e199b665197ce2cf8bf68068e5a0a1807a1fc87ca17a82fa66e82a23278c8a56380c209c8315022c11e0228226095c0161284227089846a05ac16a0ff8031089d0c666b83fe1cd971d022c4a20228e8e239408b047807a10a87ca1fb87f22cf838606b838a05a83d210d8c8a022994256f8e5a22a85ea7c59002668887e095408b1cc87365c695ce65283f60f88226396997664a995e3fb853221f80890e2c3fe32797221cd99b1047cc761e5897a2fd87ee0e0811d056cb3a047c11e05a8732056426729082662a8417f464817d0e0c1b2726437b32c84a10dbc5d60ccc5fa02b420729282060c141eb09981a22a841e706b84a103cc0f20398a4e07981e907cc1f20cc436b29383250d9c2b60dc436315988520d6cc6a128429b0a684a10cec99e12843332928305082d4f2010820a7b5432f16d84b90c9c2b60d29c550c5c31645241870e18185047c11e663410b0429989012c2ba012431707f86850c3c5ba18a42fb89c94b901cc7be01c42ef13180310a2ca4e0a242e31ab84750a4c9120a4415f27c815d0a6cbce0a6412f050812d0b7c88e78f42db0b38fe90b4c72622d42cb1c986f50a9c7720d9429f1d883650a5c8920d9428f1d5836509dcbd20d940fb03e836509bcbae0d9424b2ed8365082c7120d941f726e8365011c38a01141e709e9105076ca1a287812a18141d72529c4d06ecbd60d941a72298365068c89a0d940135ae801210f9a65066d0121198436602415f28384821fd40bf10a80bd048c422057804100bcbf6048802e12484ca10b418f0638031044c76a0d98032066811235b87361169735066c76a0d9803206681a21cf8b71068cbe600c419b1cc873a392419300c82a61ce8191065c35a6c1419311996f103dc0f600c41872cc8625057c42a23482d211e84c9056c45a643411f1169915044c45a685410b1169911040db225e8873a6c7405701597b260f40f711a8a5903ac056616846a60d40e329c85a1034c00a781879d033c9be0d940c344e958e0de407f4f19721007c73a1cd8cca32a8d69006c07e0078452271842a03381ee00d82c2161897a0bb80d200680e20b280c239d894225a963a0a7937e13d92b9038c01e03381ee00d80d201f861d034cdee02d8e4612e833a16e81a5033c03637b89c641d801e03380d20ad807e109866203885f613384de03a80b600683aa0f180c20f08d5103ac6622a082ee18840e341d89c60458dee00780ce03486fa3f28516148a0361638e45034c2b60458146034407f0079076271811637b834200d82c201f80ce034d4f219885b25518d0e17d81b9033c37225e407f00d90762718116013cdee013401f25e842a41d89c6114803e10980ce03480e2007802a06b8f12496807e36ca17a3448b2a530848e10340e3034801a00740d327182e620480ce10a9076271845200f842637b913a33e931a51340cf10a9076271845200f842637b80ce034913a33e931a16da1d9034c2e620440cf41d89c657881ae00740a311a80a1030c5720a88e4502dc28239140a3) (ReplayFast.packedGroup 6 0x2b424b09284a1061c186128409702584a1098c58a02b425f172827d002c00a128425b12c84a1093c62e02b400302b800212841b306c84a100dc5ca00d403f172803d091c2da02b424319a80ad08fcb1a02b423709a84a108cc5da12842271728399086d62e02b42134ae80ad083c29202b420b36d80ad081c5ca50c41ff37d80ad078c0ae4d184a1072c0ae42184a106bd18a12841a34da84a1065e0ce02b41931729db1062d3ae128416b0c784a1059c0ae39384a1055dc7602b415302b92ce128414752380ad050e122128413b74880ad047c21a02b410389580ad03cc57202b40eb87c80ad039ddf612840d774a80ad030dca602b40bf1729be902dd0ee02b40a736b80ad028cc16128409b38684a1023ccaa128408b32984a1020cc9a128407f32484a101ccc66128406f31484a1015cbce12840530b380ad013cba2128404b32d84a1009cc9e12840230b080ad007c4de02b401719880ad004c012293801e07980224e3830601280260058806015807209e83721988045009c04a004801e2718a4e008830602081e61e782820b4878a08088060598169008c01200781e61e789c63a88a4e1118a1e28882be0b0945a4819c22005813a0a18406054828216d82d237892d20a38d91007c4a21f4801211181ae0358ca6328823e44781963a3819201b80f20df837200980a607c9db1004c7e237b87d60508012079801e00880360ff842a0139c2200f811e234901a1b988ca0f88efe2c384b602380e60dc867a0a88d5607f404f10a80121f8802200d801e079814605087be1f785fe1df83f201382120728dda0f884a9013c88a0358c9a881837e0c983e244f402300780c6004814605087e237b87de216802209881e2829402302b842a37b813205d83b645082b2708830a04e839612b809a0f5401f07980121f88dee1f7801a00780220ed80be45040230b985e20dc85ba2709eca05582323bf401f1f8801210a81e6051814237b87de0ad83260f5801e0b980220c288d224080de03a402300c82ee1df8236037825e035832e0c6401f37b83224504013079804a0b0802201f80120009c820b440130b0802201387e223380120a88b8d004c2c2008807e01487be1f78fe600787e237b801212584a28969c1a46284ee51d407f2538205004c05210982c2008801200783fe1f88dee10a95060f88bc206240530b080221f885fe013c42a5414023004814605087e236b8022084877e0358c9a881804e0df4023008804b03584a1008c7e20508146004801e36b88ae37b802217b8db237b83e212884b60e89189008c562029804a0df401f1f88019004c2c21f887d600c80122a5844e11480a25418dae00881e6391801e02d402303581a202d40130b0814605087e237b87be0088a6e07c86620118e0640086b623481ce004402301f82e608287be1f880c22b08ac62d180220478a9a0dc830e15f808a1998051008c01200c814605087e237b87be1f5849a1238e0e083802232080d6326846a0404023221882e0dca262008401300c87e200482ed030c42a08282c21f88dee1ef87de030822631784a1030c42a0b087e237b87be1f790820b8811e5238a9a15f80c22ea420b0b087e237b87be1f78209089d48e30085fe6e7407f0b087e237b87be1f7807e082cb3210a84a23258ba2420948d01fc7de0b082fe1f88dee1ef87d6079842a13e84a203591420ed807e17a92ba0ea82a103ad5fa082405703d80ea1e7873a32a8055004cea21f5843611a84a26a080d61ce877e32a8011084c2821df420f29a8dae0fc4207256950507fd2aa586846a58541f319882ce57a834506acb5a02b41a709380ad060d6560d98205059ca4a07c83720c0413b28782ba323406329b806104bc296128411331380ad034d58e084406b06984a1018ca620dc4047089896601180620e3857a03480ae044806a0468c4e51f9daa0a0411b0ad81120cf82ea018838e089824209181aa2548a6e4909bca3f2406b03480ae018838e089896a2598952251806a108926501ac0620e38112343806a297411305e8045034c04605e8112018838e343811a27184fa034411b011822625989520ad833e0ba8112018838e343857a25a89460e38a6e271808249986b21dd9bca32681c9044c0620e38d0e0118226090896675c817a044811a2978c8a3298851046c06a0df82961ac411301180620e3857a343a01a080828284d40d30d5811a1738181018c06208981fe011816608394f1018c2e634383920db4047018804608989520ad8a6e03482e601d8d0e0bc825a2bb8af689c911612a85763198db9034c0620118ea230a80628188ea22cf804608989520ad8a6e03482ea70f40d381886c63a8822625a813a144945e44793c216b406308982420b5838e343804601880870348c2a1e740630ad833e0ba838e343857a01182260908966254894675c8a6e018806a0df808627182aa30a93163298111021c06a75c8226090837e15e8d0e25a89460f883f60ff847e14484b6)) (q (ReplayFast.packedGroup 6 0x18176094800e0dc802a07e979203a400b00a892a3e38f762428019001c006002802a0008ce2242801210c81fa112891601b4013001800a0008cfa341890a0048056008802a263805229f8f862948ce2007856e10c844a14f891622f8f7e23882163498f6a06f86ba1bf821a01680ee03e8042058827200580ba078401f004802200a898e0148a7e3e19c5e758853d004ce9e002c02a0029b3a3e38f76004801b0008ce2008849e6d1853d004c002338800a00a806a245810a2358f7e06f83ee0ad877a7e5839e42a400b002844a00182b6000800e00882520608a4a231802a06d9de23e38f7629b8ce2041801a12784fe0e784566d1814a14f811679b82a21df400b0018432008802a0008ce2094800e24a8f8e3dd800a06084be6d18e56135400b0018002008800a03180de04b8566004956a23b810a0a940130428415002c13200a892a3e78e7221e819e053801200a800a01f4013008802a04c892a3e78e7221e819e0538252013807d000c00e11c8002001800e0438022094800a013802601280120dc808202285c60d08ea20df80aa05c80b237e8206005400b008898e0148a7e3e78e72001800e0438022037801e00c846a1168436119973206785c6053803a00297a2781975500ec02209480620038372020808a07580f60bb8a96045803e01e80ad007c03200b9722022846a5c74003001800221e8431000c00214f833a0074037008817615784ad000c006007803a080867a01c800200b801200d812a02740370018012110953201e8075000c03a007867a01182020628002017800a0228035017c006008898e0148a7e3e38f763e28f3e679849e10c844a12b937a6d1813e58d4003001801e19e8046080818a0ad8a6a008898e0148a7e3e38e9200380a6059824208f800204481da093808e02281ce250896234089c63f3809223780c623084bd00ec0060078a6a008898e0148a7e3e19bde094800e0dc802e04b81767ad80a6059823e000808a04a894e009897a5d395e203f401f00e8022263805229f8f86717825200381fa017853e0ad9d620058046082801e07d8742096403b00e82b67628086058816e07d8066127403b07e8022263805229f8f866f78252003837205d9e8e0548039021c2b6762816205b8066021849d019c56e0038d560a8877a019408706e95fd01fc12e0d84077058814901bc1f60a64067010839e002402300180660f580ce00891aa0d2800e00b817a17140670f581ee001802208b834a0bd806679c91a9008c0220f5402b0038471008c00e11c802205d401f001800e00782a2002807a856814a09c877d008c02a008806a24a8f866f79eb614f859a07e402300a8006008800e07e816a05980f205f823e178826600995e20b7402b014979201a887a272802a14f406b0018431014c00628c843100ac3ba07f400f0018a72014802a003843100aca4200a80e6127405308d817500ac00601a85f208d802a014851e14b83de1c089961d19406102856a1468b860c4809a14d89b2088850d014c02a12b823601a80523a18175014c00601a85f208d8a723d58eb239c805201d806e0ef85a101bc0de157806d01dcf4e3ce806a1c085f208d807d014cf4e3ce806a1c085f208d805201d807f0498996037899288d8f2e07440770018f5617c823601d80e20d794b6098407739c8eb20379e8e01bc91a7d681be04c81a9014cf563ac85f208d805227983d64ad8175014cf524058d2614a8dbe08d860a371404f0018159012c006021911d00ec2a20028006667843611a995278199c9009c0061c688e67818795007c00616b82a20214013001819a08e9e061004007079800611c886e21f84ae004835a0e94007079801e001847219e801619b836a07e853e0f58376758401f079801200b8372178817611c816a03640070ad804609580120b1813233a9d7278281e6001856e0f5847206881de77884ae0538f9e39c929a07a819d001c01e00183fa006401f00183fa06c400700180120798a4e007802609580564b887f60a8878e02f825e0ff83e600c82ee042831a037812271583d5007c012007804a1e7806e089877d007c01209581b278281920ff818e0424007001801e009807e006801229382561fd878e079818607c8231007ca4e079800a007842a00e8196055837100ec0a22cc8386008804d007c00a2cc8256004877e1fd804a209801e1258a65001c05200481ca00183861d3943a04083da06c8039001c07602d81ca0148a6e0048256030804a00280a20ff818e001804f1fc87ca0138145001c00a0148012001809612482460468229030c0b601d802600682560098a6e0798012057805608c80c254481a501dc0122cc8b2a2c98b2e347852600e87fe01d820d02dc0122da8ade37b80d242b80b5034c07e0348b3200240d32b781ad030c2a203480c1072c24a09b826a005906202d8212072426b092826e2b78dee02d81af37b81ae084c01e09141f3007821102bc1f202b41db07680ad099c276) (ReplayFast.packedGroup 2 0x3e18f8e3e7802e6f78f4639c855615681761128f7e23881c224581be07186c204b82f612b803604c9a9a7d692b6247864679887ae04e861603282ae2f88b6224980d60879dad002c002342800a00a802224a8f866f7825200380060dc802e28c8176004811e0ac81360538141004c022))))) (ReplayFast.packedGroup 1 0x8825200380060dc802a0008ce201a892a21e800a))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2477:=zu 47 1 [45,63,15] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h8 h16 h22 h24 h62 h64 h78 h84 h87 h88 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u32 := (R u24 (R u22 (R u8 (zu 23 0 [21,31,7] (by decide)) 8) 22) 24)
  have u56 := (R u24 (R u22 (R u8 (zu 23 0 [21,7,55] (by decide)) 8) 22) 24)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27072 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 7 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z1035 84),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1993,(zp false [5,20,30] [] 0 0 (by decide)),Z1993,Z1993⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R Z189 u72 72),(zp true [37,47] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1343 90),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2202,(zp false [9,51,53] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R u78 Z503 78),(zp true [11,41,62] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1515 u94 94),(zp false [17,53] [40] 1 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (zp true [26,38,55] [] 0 0 (by decide)) u56 56),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2522,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1100 22),(R (R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u56 56) u62 62) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2041,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2041,Z2041⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨(R u78 Z282 78),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1384,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1384,Z1384⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1604,(zp false [20,39] [46] 0 1 (by decide)),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 0 0 (by decide))⟩,⟨⟨Z775,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z775,Z775⟩,⟨Z1859,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1859,Z1859⟩,bk113.2.1.1.1.1,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [28,31] [16] 0 0 (by decide)) u32 32),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1120 22),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z2076,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2076,Z2076⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(zp true [11,26,59] [] 0 0 (by decide)),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 59 1 [57,63,27] (by decide))⟩,⟨⟨Z604,(zp true [14,47,62] [] 0 0 (by decide)),Z604,Z604⟩,⟨Z1657,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1657,Z1657⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [20,33,53] [] 0 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [28,37,47] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),Z139,Z139⟩,⟨(R Z1276 u26 26),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk49.2.2.2.1.1⟩,⟨⟨Z463,(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),Z463,Z463⟩,⟨Z1458,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1458,Z1458⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1748,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),Z1748,Z1748⟩,⟨bk113.1.1.1.2.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1975,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1975,Z1975⟩,(R u84 (zu 51 1 [49,59,19] (by decide)) 84),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 62 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2006,(zp false [5,20,53] [] 0 0 (by decide)),Z2006,Z2006⟩,(R (R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56) u62 62)⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [38,59] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u90 Z1353 90),(zp false [3,39] [40] 1 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2206,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62),(zp false [18,20] [40] 1 0 (by decide)),(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62),(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62)⟩,⟨bk109.1.2.2.1.1,(zp false [17,33,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [26,41,47] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [26,28] [32] 0 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u22 Z1104 22),(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2047,(zp false [5,30,53] [] 0 0 (by decide)),Z2047,Z2047⟩,(R u87 (zu 54 1 [55,52,22] (by decide)) 87)⟩,⟨⟨(R u8 Z302 8),(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1397,(zp false [5,51] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z565,(R (zp true [14,31,47] [] 0 0 (by decide)) u32 32),Z565,Z565⟩,⟨Z1608,(zp false [20,54] [46] 0 1 (by decide)),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u78 Z807 78),(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1870,(zp false [3,20,53] [] 0 0 (by decide)),Z1870,Z1870⟩,(m.sepC 50 (by decide)),(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [28,38] [16] 0 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1188 87),(zp true [37,47,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2081,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2081,Z2081⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(zp true [11,28,35] [] 0 0 (by decide)),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1445,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1445,Z1445⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z612,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z612,Z612⟩,⟨(R (R Z1672 u88 88) u94 94),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨Z2479,(zp false [20,53,57] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [28,38,55] [] 0 0 (by decide)) u56 56),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk109.1.1.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20) u56 56),(zb 47 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u56 56),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1283 90),(R (zp true [41,55,59] [] 0 0 (by decide)) u56 56),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [11,35,47] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1468,(R (zp false [15,53] [40] 0 0 (by decide)) u16 16),Z1468,Z1468⟩,⟨bk45.1.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1756,(zp false [51,53] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R u87 Z979 87),(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1981,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1981,Z1981⟩,(R u84 (zu 51 1 [55,35,19] (by decide)) 84),(zb 56 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u87 Z1082 87),(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2021,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2021,Z2021⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86) u126 126)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R u90 Z1358 90) u94 94),(zp false [5,6] [40] 1 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk43.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,26,28] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1588,(zp false [20,27] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z750,(zp true [26,41,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1833,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z1833,Z1833⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z2051,(zp false [5,39,51] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R u87 Z340 87),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1410,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z1410,Z1410⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 0 [51,43,27] (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [14,31,62] [] 0 0 (by decide)) u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1612 87),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u78 Z815 78),(R (zp true [28,31,62] [] 0 0 (by decide)) u32 32),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1884,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,bk49.2.1.1.1.2.2,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (zp true [28,55] [16] 1 0 (by decide)) u56 56),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R u87 Z1194 87),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2089,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2089,Z2089⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z406,(R (zp true [11,28,55] [] 0 0 (by decide)) u56 56),Z406,Z406⟩,⟨Z1449,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1449,Z1449⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z616,(zp true [26,28,41] [] 0 0 (by decide)),Z616,Z616⟩,⟨(R (R Z1677 u88 88) u94 94),(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨Z2483,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2483,Z2483⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1943,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z1943,Z1943⟩,(R u84 (zu 51 1 [50,55,19] (by decide)) 84),(zb 48 1 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (zp true [31,61] [16] 0 0 (by decide)) u32 32) u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1290 90),(zp true [41,59,62] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2176,(zp false [9,20,53] [] 0 0 (by decide)),Z2176,Z2176⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [11,37,55] [] 0 0 (by decide)) u56 56),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1503,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1503,Z1503⟩,⟨bk45.1.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R u78 Z702 78),(zp true [26,35,47] [] 0 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1772,(zp false [3,5,20] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.1.2.1.1,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 21 0 (by decide))⟩,⟨⟨(R u84 Z1018 84),(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1985,(zp false [5,17,39] [] 0 0 (by decide)),Z1985,Z1985⟩,bk49.2.2.1.1.2.2,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u24 (R u22 Z1096 22) 24),(R (zp true [31,47,59] [] 0 0 (by decide)) u32 32),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z2029,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2029,Z2029⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨Z247,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u62 62) u126 126),Z247,Z247⟩,⟨Z1362,(zp false [5,20] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u87 Z1600 87),(zp false [20,30] [46] 0 1 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.2.2.1.1.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u126 126)⟩,⟨⟨Z764,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),Z764,Z764⟩,⟨Z1849,(zp false [3,17,39] [] 0 0 (by decide)),Z1849,Z1849⟩,bk113.1.2.1.2.2.1,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1112 22),(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2060,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2060,Z2060⟩,(R u87 (zu 54 1 [52,38,22] (by decide)) 87)⟩,⟨⟨Z344,(zp true [11,26,38] [] 0 0 (by decide)),Z344,Z344⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨Z2242,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨Z592,(zp true [14,41,59] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R u87 Z1616 87),(zp false [27,53] [40] 1 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2435,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Z828 u72 72),(R (zp true [28,35,55] [] 0 0 (by decide)) u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1888,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,bk113.2.1.2.1.2.1,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2099 u72 72),(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R (R Z959 u20 20) u23 23),(zp true [28,47,59] [] 0 0 (by decide)),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1969,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),Z1969,Z1969⟩,(zu 51 1 [49,55,59] (by decide)),(zb 51 3 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1336 90),(zp true [47,59,62] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2196,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2196,Z2196⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨(R u78 Z498 78),(zp true [11,41,47] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1509,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1509,Z1509⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u78 Z715 78),(zp true [26,35,62] [] 0 0 (by decide)),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1780,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z1780,Z1780⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u84 Z1025 84),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u56 56),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1989,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z1989,Z1989⟩,bk113.2.2.1.1.2.1,(zb 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 62 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R (R u84 Z1036 84) u88 88),(R (zp true [31,38,47] [] 0 0 (by decide)) u32 32),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1994,(zp false [5,20,33] [] 0 0 (by decide)),Z1994,Z1994⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z194,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z194,Z194⟩,⟨(R u90 Z1347 90),(zp false [3,20] [40] 1 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [11,47,59] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1516 u94 94),(zp false [17,53] [46] 0 1 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨(R (R u78 Z722 78) u94 94),(zp true [26,38,59] [] 0 0 (by decide)),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1807,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z1807,Z1807⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1101 22),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u56 56),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2043,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2043,Z2043⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨(R u78 Z291 78),(R (R (zp true [61,62] [32] 0 0 (by decide)) u62 62) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1385,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1605,(zp false [20,51] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨bk109.2.1.2.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z776,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),Z776,Z776⟩,⟨Z1862,(zp false [3,18,39] [] 0 0 (by decide)),Z1862,Z1862⟩,bk113.1.2.2.2.2.2,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [28,31] [32] 0 0 (by decide)) u32 32),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1185 87),(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2077,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z2077,Z2077⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u90 Z1442 90),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z608,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),Z608,Z608⟩,⟨Z1658,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z1658,Z1658⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(zb 10 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [28,37,55] [] 0 0 (by decide)) u56 56),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk45.1.2.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(m.sepC 51 (by decide)),(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z141,Z141⟩,⟨(R Z1278 u26 26),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk49.2.2.2.2.1⟩,⟨⟨Z474,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),Z474,Z474⟩,⟨(R u84 Z1459 84),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1749,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Z1749,Z1749⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u84 Z970 84),(zp true [28,59,62] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1976,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1976,Z1976⟩,(R u84 (zu 51 1 [49,35,19] (by decide)) 84),(zb 54 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 62 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R u84 Z1041 84) u88 88),(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2012,(zp false [5,20,54] [] 0 0 (by decide)),Z2012,Z2012⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [38,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R (R u90 Z1354 90) u94 94),(zp false [3,39] [46] 0 1 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1572,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [26,41,55] [] 0 0 (by decide)) u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [26,28] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u22 Z1105 22),(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2048,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),Z2048,Z2048⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R u8 Z304 8),(zp true [11,14,41] [] 0 0 (by decide)),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1407,(zp false [5,53] [40] 1 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z567,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u56 56),Z567,Z567⟩,⟨(R u87 Z1609 87),(zp false [20,57] [40] 1 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,27,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 3 (by decide))⟩,⟨⟨Z809,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u56 56),Z809,Z809⟩,⟨Z1875,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z1875,Z1875⟩,bk49.2.1.2.1.2.1,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [28,38] [32] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u87 Z1189 87),(R (zp true [37,55,59] [] 0 0 (by decide)) u56 56),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2083,(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2083,Z2083⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(zp true [11,28,38] [] 0 0 (by decide)),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1446,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1446,Z1446⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨Z613,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z613,Z613⟩,⟨(R (R Z1673 u88 88) u94 94),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨Z2480,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z2480,Z2480⟩,(zb 11 4 (by decide))⟩,⟨⟨Z883,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (R (zl 51 0 [50,55,59,35,19] (by decide)) u20 20) u56 56),(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R (zp true [31,55] [32] 0 0 (by decide)) u32 32) u56 56),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u90 Z1284 90),(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2155,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,35,59] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1471,Z1471⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1768,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u87 Z981 87),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1982,(zp false [5,17,20] [] 0 0 (by decide)),Z1982,Z1982⟩,(R u84 (zu 51 1 [59,35,19] (by decide)) 84),(zb 57 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,37] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u87 Z1083 87),(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2025,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),Z2025,Z2025⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86)⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R u90 Z1359 90) u94 94),(zp false [5,17] [40] 1 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z533,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z533,Z533⟩,⟨Z1591,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1591,Z1591⟩,⟨(R u109 Z2328 109),(zp false [17,53,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z752,(zp true [26,47,59] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1837,(zp false [3,17,20] [] 0 0 (by decide)),Z1837,Z1837⟩,bk113.1.2.2.1.1,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [26,41] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u24 (R u22 Z1109 22) 24),(R (zp true [35,47,55] [] 0 0 (by decide)) u56 56),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u8 Z2053 8),(zp false [5,39,53] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 (zu 54 1 [55,62,22] (by decide)) 87)⟩,⟨⟨Z341,(zp true [11,14,62] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1411,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1411,Z1411⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1613 87),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u78 Z816 78),(zp true [28,35,38] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1885,(zp false [3,27,39] [] 0 0 (by decide)),Z1885,Z1885⟩,bk49.2.1.1.1.2.1,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2092,(zp false [6,18,39] [] 0 0 (by decide)),Z2092,Z2092⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,28,59] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z617,(zp true [26,28,47] [] 0 0 (by decide)),Z617,Z617⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2484,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2484,Z2484⟩,(zb 14 2 (by decide))⟩,⟨⟨Z936,(zp true [28,41,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1956,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1956,Z1956⟩,(zu 51 1 [50,59,35] (by decide)),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1292,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1292,Z1292⟩,⟨Z2177,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1505,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z1505,Z1505⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u78 Z708 78),(R (zp true [26,35,55] [] 0 0 (by decide)) u56 56),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1774,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1774,Z1774⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u84 Z1019 84),(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1986,(zp false [5,17,53] [] 0 0 (by decide)),Z1986,Z1986⟩,bk49.2.2.1.2.1,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u24 (R u22 Z1097 22) 24),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z2032,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R u8 Z251 8),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1365,(zp false [5,20] [46] 0 1 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,28,47] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1601,(zp false [20,33] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨bk45.2.1.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩,⟨⟨Z772,(R (zp true [26,55,62] [] 0 0 (by decide)) u56 56),Z772,Z772⟩,⟨Z1850,(zp false [3,17,51] [] 0 0 (by decide)),Z1850,Z1850⟩,bk113.1.2.2.2.2.1,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [26,61] [32] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1113 22),(R (zp true [35,55,62] [] 0 0 (by decide)) u56 56),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u8 Z2062 8),(zp false [5,53,57] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨(R u87 Z345 87),(zp true [11,26,41] [] 0 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z597,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z597,Z597⟩,⟨Z1617,(zp false [27,53] [46] 0 1 (by decide)),Z1617,Z1617⟩,⟨(R Z2456 u64 64),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,35,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1889,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1889,Z1889⟩,bk113.2.1.2.1.1,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R u87 Z1199 87) u88 88),(R (zp true [38,55,59] [] 0 0 (by decide)) u56 56),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2100 u72 72),(zp false [6,27,39] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [26,28,62] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z960 u20 20),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1970,(zp false [5,9,20] [] 0 0 (by decide)),Z1970,Z1970⟩,(zu 51 1 [49,55,35] (by decide)),(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [35,37] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R u90 Z1337 90),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2198,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2198,Z2198⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R u90 Z499 90),(R (zp true [11,41,55] [] 0 0 (by decide)) u56 56),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1510,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1510,Z1510⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R u78 Z718 78) u94 94),(zp true [26,37,47] [] 0 0 (by decide)),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1781,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u84 Z1029 84),(R (zp true [31,37,59] [] 0 0 (by decide)) u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1990,(zp false [5,20,24] [] 0 0 (by decide)),Z1990,Z1990⟩,bk113.2.2.1.1.1,(zb 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(m.conC 6 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u56 56),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1995,(zp false [5,20,39] [] 0 0 (by decide)),Z1995,Z1995⟩,bk113.2.1.2.2.2.1⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [38,55] [16] 1 0 (by decide)) u56 56),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1348 90),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z2204,Z2204⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1517 u94 94),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.1.2,(zp false [17,33,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 27 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1102 22),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2044,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2044,Z2044⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1386,(zp false [5,30] [46] 0 1 (by decide)),Z1386,Z1386⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u87 Z1606 87),(zp false [20,53] [40] 1 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [20,24,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u78 Z804 78),(R (zp true [28,31,37] [] 0 0 (by decide)) u32 32),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1863,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1863,Z1863⟩,bk113.1.2.1.2.1,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1186 87),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2078,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2078,Z2078⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R u8 Z360 8),(zp true [11,26,62] [] 0 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1443 90),(zp false [9,20] [40] 1 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨Z609,(R (zp true [14,55,62] [] 0 0 (by decide)) u56 56),Z609,Z609⟩,⟨Z1661,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1661,Z1661⟩,⟨Z2477,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2477,Z2477⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk109.1.1.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u56 56),(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (zp true [31,47] [32] 0 1 (by decide)) u32 32),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1279 u26 26),(zp true [41,47,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [11,31,62] [] 0 0 (by decide)) u32 32),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1466,Z1466⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [26,31,47] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1754,(zp false [30,53] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u84 Z971 84),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1979,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1979,Z1979⟩,(zu 51 1 [55,59,35] (by decide)),(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 62 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1042,(R (zp true [31,41,47] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨Z2018,(zp false [5,20,57] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R u90 Z1355 90) u94 94),(zp false [3,53] [40] 1 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk43.1.1.2.1.1,(zp true [11,59,62] [] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1584,(zp false [18,53] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [26,41,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 30 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u24 (R u22 Z1106 22) 24),(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z2049,(zp false [5,33,53] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u8 Z305 8),(zp true [11,14,47] [] 0 0 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1408,(zp false [5,57] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨Z568,(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),Z568,Z568⟩,⟨Z1610,(zp false [20,57] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 3 (by decide))⟩,⟨⟨Z810,(R (zp true [28,31,59] [] 0 0 (by decide)) u32 32),Z810,Z810⟩,⟨Z1876,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1876,Z1876⟩,bk49.2.1.2.1.1,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [28,41] [16] 1 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1190 87),(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2086,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2086,Z2086⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(zp true [11,28,41] [] 0 0 (by decide)),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u84 Z1447 84),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨Z614,(zp true [26,28,35] [] 0 0 (by decide)),Z614,Z614⟩,⟨(R (R Z1675 u88 88) u94 94),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2481,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z2481,Z2481⟩,(zb 11 5 (by decide))⟩,⟨⟨(R (R Z907 u20 20) u26 26),(zp true [28,38,62] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R (R (zl 51 0 [49,55,59,35,19] (by decide)) u20 20) u56 56),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z156,(R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u56 56),Z156,Z156⟩,⟨(R u90 Z1286 90),(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2173,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2173,Z2173⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1477,(R (zp false [15,53] [46] 0 0 (by decide)) u16 16),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u78 Z698 78),(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1769,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z1769,Z1769⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z982,(R (zp true [31,35,47] [] 0 0 (by decide)) u32 32),Z982,Z982⟩,⟨Z1983,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z1983,Z1983⟩,(zl 51 1 [50,49,55,59,35] (by decide)),(zb 57 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [11,55] [32] 0 1 (by decide)) u56 56),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u87 Z1084 87),(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2026,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1360,(zp false [5,17] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk43.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,26,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1593 u23 23) u32 32),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,⟨Z2329,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z2329,Z2329⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u126 126)⟩,⟨⟨Z755,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z755,Z755⟩,⟨Z1840,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1840,Z1840⟩,bk113.1.2.2.1.2.1,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u8 Z2056 8),(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 (zu 54 1 [55,38,22] (by decide)) 87)⟩,⟨⟨(R u87 Z342 87),(zp true [11,26,28] [] 0 0 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1413,(zp false [6,17] [46] 0 1 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z589,(zp true [14,35,62] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1614,(zp false [24,53] [40] 1 0 (by decide)),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u78 Z819 78),(zp true [28,35,41] [] 0 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1886,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,bk113.2.1.2.1.2.2,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [38,41,62] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2097 u72 72),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1451 90),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z618,(R (zp true [26,28,55] [] 0 0 (by decide)) u56 56),Z618,Z618⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2485,(zp false [24,30,53] [] 0 0 (by decide)),Z2485,Z2485⟩,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1965,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1965,Z1965⟩,(R u84 (zu 51 1 [50,59,19] (by decide)) 84),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (R (zp true [31,61] [32] 0 0 (by decide)) u32 32) u62 62) u126 126),Z176,Z176⟩,⟨Z1306,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),Z1306,Z1306⟩,⟨Z2178,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R u78 Z496 78),(R (zp true [11,38,55] [] 0 0 (by decide)) u56 56),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1506,(zp false [17,20] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u78 Z710 78),(zp true [26,35,59] [] 0 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1778,(zp false [3,5,39] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨(R u84 Z1023 84),(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1987,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z1987,Z1987⟩,bk113.2.2.1.2.1,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u24 (R u22 Z1098 22) 24),(R (zp true [31,47,62] [] 0 0 (by decide)) u32 32),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2035,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2035,Z2035⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨(R u8 Z260 8),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1371,(zp false [5,24] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1602,(zp false [20,33] [46] 0 1 (by decide)),Z1602,Z1602⟩,⟨bk109.2.2.1.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zl 63 1 [62,59,55,47,31] (by decide))⟩,⟨⟨Z773,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z773,Z773⟩,⟨Z1853,(zp false [3,17,53] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.1.2.2.2.1,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1114 22),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u8 Z2064 8),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨(R u87 Z346 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),(zp false [6,39] [40] 0 0 (by decide)),(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨Z602,(zp true [14,47,59] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u87 Z1618 87),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 9 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1890,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1890,Z1890⟩,bk113.2.1.1.2.2.2,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1254,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),Z1254,Z1254⟩,⟨(R Z2101 u72 72),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z455,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z455,Z455⟩,⟨(R u90 Z1455 90),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1731,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),Z1731,Z1731⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(zp true [28,47,62] [] 0 0 (by decide)),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1972,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z1972,Z1972⟩,(R u84 (zu 51 1 [49,55,19] (by decide)) 84),(zb 53 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1341 90),(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2200,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2200,Z2200⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨(R u90 Z501 90),(zp true [11,41,59] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1513 u94 94),(zp false [17,30] [46] 0 1 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.1.1.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u78 Z719 78),(R (zp true [26,37,55] [] 0 0 (by decide)) u56 56),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1782,(zp false [3,6,17] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 26 4 (by decide))⟩,⟨⟨(R u84 Z1030 84),(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1991,(zp false [5,20,27] [] 0 0 (by decide)),Z1991,Z1991⟩,bk113.2.2.2.1.1,(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 62 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1996,(zp false [5,20,51] [] 0 0 (by decide)),Z1996,Z1996⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [38,55] [32] 0 1 (by decide)) u56 56),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u90 Z1349 90),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨Z512,(R (zp true [11,55,59] [] 0 0 (by decide)) u56 56),Z512,Z512⟩,⟨Z1518,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z724,(zp true [26,38,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [26,28] [16] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1103 22),(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2046,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2046,Z2046⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z300,(zp true [11,14,28] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1387,(zp false [5,33] [40] 1 0 (by decide)),Z1387,Z1387⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z559,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z559,Z559⟩,⟨(R u87 Z1607 87),(zp false [20,53] [46] 0 1 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u78 Z806 78),(R (zp true [28,31,38] [] 0 0 (by decide)) u32 32),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1867,(zp false [3,20,39] [] 0 0 (by decide)),Z1867,Z1867⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [28,35] [32] 0 1 (by decide)),Z88,Z88⟩,⟨(R u87 Z1187 87),(R (zp true [37,47,55] [] 0 0 (by decide)) u56 56),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2080,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2080,Z2080⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u84 Z1444 84),(zp false [9,20] [46] 0 1 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z610,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z610,Z610⟩,⟨Z1670,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1670,Z1670⟩,⟨Z2478,(zp false [20,51,53] [] 0 0 (by decide)),Z2478,Z2478⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,38,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk109.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u20 20) u56 56),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R (zp true [31,55] [16] 0 0 (by decide)) u32 32) u56 56),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u90 Z1281 90),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z483 u26 26),(zp true [11,35,38] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1467,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1467,Z1467⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u56 56),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1755,(zp false [33,53] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u84 Z972 84),(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1980,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1980,Z1980⟩,(R u84 (zu 51 1 [55,59,19] (by decide)) 84),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z1068 u23 23),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u56 56),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2020,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2020,Z2020⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1585,(zp false [20,24] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u24 (R u22 Z1107 22) 24),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2050,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2050,Z2050⟩,(R u87 (zu 54 1 [55,50,22] (by decide)) 87)⟩,⟨⟨(R u8 Z309 8),(zp true [11,14,59] [] 0 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1409,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z1409,Z1409⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z579,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),Z579,Z579⟩,⟨Z1611,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1611,Z1611⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z813,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),Z813,Z813⟩,⟨Z1879,(zp false [3,24,39] [] 0 0 (by decide)),Z1879,Z1879⟩,bk49.2.1.1.2.2.2,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [28,41] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1193 87),(R (zp true [37,55,62] [] 0 0 (by decide)) u56 56),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2087,(zp false [6,17,39] [] 0 0 (by decide)),Z2087,Z2087⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [11,28,47] [] 0 0 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1448 84),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk107.2.1.2.1.2.2,(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z615,(zp true [26,28,38] [] 0 0 (by decide)),Z615,Z615⟩,⟨(R Z1676 u88 88),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2482,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z2482,Z2482⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(zp true [28,41,47] [] 0 0 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1939,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1939,Z1939⟩,(zu 51 1 [50,55,59] (by decide)),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1287 90),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u90 Z488 90),(zp true [11,37,47] [] 0 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1490,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1490,Z1490⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R u78 Z699 78),(zp true [26,35,41] [] 0 0 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1770,(zp false [3,5,6] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u84 Z1017 84),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u56 56),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1984,(zp false [5,17,30] [] 0 0 (by decide)),Z1984,Z1984⟩,(m.sepC 52 (by decide)),(zb 57 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1093 u86 86),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u56 56),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2028,(zp false [5,27,53] [] 0 0 (by decide)),Z2028,Z2028⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨Z244,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z244,Z244⟩,⟨Z1361,(zp false [5,18] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1599,(zp false [20,30] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u126 126)⟩,⟨⟨Z758,(zp true [26,47,62] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1847,(zp false [3,17,33] [] 0 0 (by decide)),Z1847,Z1847⟩,bk113.1.2.1.2.2.2,(zb 34 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [26,61] [16] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u24 (R u22 Z1111 22) 24),(R (zp true [35,55,59] [] 0 0 (by decide)) u56 56),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u8 Z2058 8),(zp false [5,51,53] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨(R u87 Z343 87),(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1423,(zp false [6,20] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (zp true [14,38,55] [] 0 0 (by decide)) u56 56),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 7 3 (by decide))⟩,⟨⟨Z822,(zp true [28,35,47] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1887,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,bk113.2.1.2.2.1,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R u87 Z1197 87) u88 88),(R (zp true [38,47,55] [] 0 0 (by decide)) u56 56),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2098 u72 72),(zp false [6,24,39] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,28,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1452 90),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [26,28,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R (R Z958 u20 20) u23 23),(zp true [28,41,62] [] 0 0 (by decide)),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1967,(zp false [5,6,39] [] 0 0 (by decide)),Z1967,Z1967⟩,(R u84 (zu 51 1 [50,35,19] (by decide)) 84),(zb 51 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u62 62) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1335 90),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2195,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2195,Z2195⟩,(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1507,(zp false [17,20] [46] 0 1 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u78 Z712 78),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1779,(zp false [3,5,53] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u84 Z1024 84),(R (zp true [31,37,47] [] 0 0 (by decide)) u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1988,(zp false [5,18,20] [] 0 0 (by decide)),Z1988,Z1988⟩,bk113.2.2.1.1.2.2,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u24 (R u22 Z1099 22) 24),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u32 32) u56 56),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z2038,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2038,Z2038⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R (zp true [61,62] [16] 0 0 (by decide)) u62 62) u126 126),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1383,(zp false [5,27] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.2.1.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u87 Z1603 87),(zp false [20,39] [40] 1 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u126 126)⟩,⟨⟨Z774,(zp true [26,59,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1856,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1856,Z1856⟩,bk113.1.2.2.1.2.2,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u22 Z1115 22),(zp true [35,59,62] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u8 Z2067 8),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨(R Z348 u72 72),(R (zp true [11,26,55] [] 0 0 (by decide)) u56 56),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1440 90),(zp false [6,53] [46] 0 1 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 59 1 [57,63,43] (by decide))⟩,⟨⟨Z603,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z603,Z603⟩,⟨Z1621,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z1621,Z1621⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [28,35,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.1.1.1.2.1,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1275 u26 26),(R (zp true [38,55,62] [] 0 0 (by decide)) u56 56),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z459,(R (zp true [11,31,47] [] 0 0 (by decide)) u32 32),Z459,Z459⟩,⟨(R u84 Z1457 84),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1742,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u62 62) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1973,(zp false [5,9,53] [] 0 0 (by decide)),Z1973,Z1973⟩,(zu 51 1 [49,59,35] (by decide)),(zb 54 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1342 90),(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u62 62) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2201,(zp false [9,39,51] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1514 u94 94),(zp false [17,39] [46] 0 1 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.1.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1784,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 27 0 (by decide))⟩,⟨⟨(R u84 Z1031 84),(R (zp true [31,37,62] [] 0 0 (by decide)) u32 32),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1992,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z1992,Z1992⟩,bk113.2.2.1.2.2.2,(m.conC 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
