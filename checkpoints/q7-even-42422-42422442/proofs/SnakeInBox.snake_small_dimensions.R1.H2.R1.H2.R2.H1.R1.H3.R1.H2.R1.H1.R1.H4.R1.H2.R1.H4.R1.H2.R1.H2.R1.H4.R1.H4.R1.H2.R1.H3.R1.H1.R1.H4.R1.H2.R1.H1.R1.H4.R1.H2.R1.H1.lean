import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s36016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 140750240546878) (lf 57349)) (node (lf 128104984289447) (lf 9371954882630858309662) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311039013001) (lf 140751649669156) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 1153019370671587342) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111941) (lf 1080971123154092056) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176731369638) (lf 105565330604086) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 5239505895649074839560) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541573198) (lf 6494019616045590200356) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 5704425491) (lf 15033983072) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897432) (lf 8855337980866691924032) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023641) (lf 140749837500424) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8855446074954330406990) (lf 106115691389105) (lf 106115691389105)) (node (lf 794719) (lf 828759097855049740) (lf 794719) (lf 794719)) (node (lf 1157564758318907584) (lf 8707664940288851722288) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1089541) (lf 3375457) (lf 936853181466918972) (lf 1089541)) (node (lf 8560081976655523119240) (lf 7527136365566029725736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772278987) (lf 122607358148656) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 8707800029585975410702) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 1144021518340046878) (lf 11476885643) (lf 11476885643)) (node (lf 16174817457) (lf 116560447045686) (lf 16174817457) (lf 16174817457)) (node (lf 7583965257) (lf 7010402333927667777544) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017742) (lf 8781442902787499622436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 8264852997332330070040) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 9371900858127027437632) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1153035862943596552) (lf 5973385241) (lf 5973385241)) (node (lf 8121147495) (lf 1153051258119880742) (lf 8121147495) (lf 8121147495))) (node (node (lf 303139) (lf 139648178307096) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 936849886958714892) (lf 17248821465) (lf 17248821465)) (node (lf 3375385) (lf 1098975073886765104) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 1071986461069115452) (lf 13221601413)) (node (lf 4093992973) (lf 8265060171711282511912) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323589) (lf 14161477692) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 8707628896098669903892) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671480971) (lf 1008908582051905594) (lf 10671480971) (lf 10671480971)) (node (lf 3422855189) (lf 105565599039546) (lf 3422855189) (lf 3422855189)) (node (lf 1080987069898670280) (lf 1153011673687425032) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363565) (lf 936838887815741476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893321) (lf 7527091320773662916632) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211743) (lf 9371864833728054919240) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 828743704692031500) (lf 680011) (lf 680011)) (node (lf 8523833459) (lf 1153019372550635562) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368103) (lf 7379535385880762466334) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 116007604027400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1153025967607234572) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 9003056039848619868208) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3473785) (lf 8707908152260916215888) (lf 11208417415)) (node (lf 11879669903) (lf 11275272232) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806735) (lf 950373883738456132) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 936830091722719252) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5436219401) (lf 1144024269602144328) (lf 5436219401) (lf 5436219401)) (node (lf 101717107957911) (lf 113262180548666) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 828759097586614280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 1153049058962374692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269907) (lf 8265006119719660945432) (lf 1269907) (lf 1269907)) (node (lf 140200551866551) (lf 8265069198701746569292) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056403) (lf 828753600296828940) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 1153025969620500522) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727112241189) (lf 900806794946347038) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 140751649472524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 738668408241160206) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 9002866889763781591090) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1044949475108126800) (lf 1204357)) (node (lf 101716705222821) (lf 1144001175227400222) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 140752454991910) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 1098979473678565390) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812293645844612) (lf 13087473688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176328683662) (lf 900819989085880374) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412361) (lf 828739306377019400) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 7674611236765148987428) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408787) (lf 16107724912) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 8265060184905422045248) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1044909887320457224) (lf 1728663) (lf 1728663)) (node (lf 66528306045013) (lf 1062950678270148646) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777367054) (lf 113259898847256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197744817) (lf 1080977168320561230) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843423) (lf 7674638245168773726220) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 936849889374634032) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 1044942872669356092) (lf 4630585349)) (node (lf 1400875) (lf 8855301938875533361192) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 950373882396278832) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388457) (lf 1153051256509267982) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 106507) (lf 1008898686447255592) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 9371954895824997842998) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 666607515668217864) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 801730897652367396) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 6862945483724127797272) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 9371954901322555981888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901705) (lf 1153055654153191432) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 792726996932493354) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 8264898036627138740254) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 131956428636256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 1098979473544347660) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 1153025970023153712) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 140753863868476) (lf 1006706695)) (node (lf 3288637453) (lf 9371864816135868874792) (lf 3288637453) (lf 3288637453)) (node (lf 130306155323533) (lf 122609505796156) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 8707655917696434176020) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706439) (lf 12482797626) (lf 13892706439) (lf 13892706439)) (node (lf 7852236837) (lf 900822188109135930) (lf 7852236837) (lf 7852236837)) (node (lf 679955) (lf 7674593206973476683784) (lf 679955) (lf 679955)) (node (lf 132507192074449) (lf 1098968476816998436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393365) (lf 100065759117336) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 9371873840927309676616) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 6272631652368769122316) (lf 614427) (lf 614427)) (node (lf 17114816699) (lf 1062950678538584106) (lf 17114816699) (lf 17114816699))) (node (node (lf 10847144912192639614982) (lf 102265185058846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302181895) (lf 140752454746120) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 8560226075896518934540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 1153051258790969392) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4899020807) (lf 3219847) (lf 8781713142954398154832) (lf 4899020807)) (node (lf 16040468647) (lf 7379535399074901999670) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 1098994321514725456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152652) (lf 140747420958740) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1225023082331226120) (lf 113260637388878) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7010591510958326464662) (lf 1008908579166224442) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 8560081958509419560968) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 1153052357497307172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579275) (lf 7527172385566955733016) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 116561923440716) (lf 12819292319) (lf 12819292319)) (node (lf 2056347) (lf 6567806579146423091212) (lf 2056347) (lf 2056347)) (node (lf 9445881521099734106334) (lf 1153029268155433002) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 26940786647049) (lf 8265060166213724373022) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527523827993837576) (lf 140752454844436) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 747675607495917582) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 1153052358436831282) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1062977067757174888) (lf 1204359)) (node (lf 128105521160357) (lf 7084387486198430908456) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 116010826154026) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 1044913185855340558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885787659) (lf 864780749256523806) (lf 2885787659) (lf 2885787659)) (node (lf 532529) (lf 8855355989767643299894) (lf 532529) (lf 532529)) (node (lf 7583965263) (lf 7674476113383164837896) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 1153014974101405732) (lf 16175194343) (lf 16175194343))) (node (node (lf 954846693886673028) (lf 17046986878) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 9371864829330008408128) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 140746615652360) (lf 2023623) (lf 2023623)) (node (lf 16443654372) (lf 1044926379994873894) (lf 16443654372) (lf 16443654372))) (node (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 1144027563506466894) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 9002803818478277361676) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1098979475960266800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 1044949469739221052) (lf 4630683653)) (node (lf 1053944578863022218) (lf 7527172394363048755240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 1044957720908464176) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461608) (lf 7674584206371291693076) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472325) (lf 837769597188259894) (lf 13758472325) (lf 13758472325)) (node (lf 837769598262853778) (lf 1144014369366933558) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353743) (lf 6493992579054663139336) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 101166076100644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 7822176175558769311768) (lf 1253401) (lf 1253401)) (node (lf 4362575931) (lf 12885884992) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 828740406157099020) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 8560081977201117233194) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 6863008537417445982238) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 16107110512) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 936825693676208140) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 1153029268558086192) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 1153052359242137662) (lf 2617368583)) (node (lf 7315267597) (lf 8265096200508301541416) (lf 7315267597) (lf 7315267597)) (node (lf 130306960629901) (lf 129757338239036) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 7674647256766074994708) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457229) (lf 12886237248) (lf 3288457229) (lf 3288457229)) (node (lf 1387172460931465236) (lf 8265060181606887161914) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1728659) (lf 6494019600652427411464) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 7674728330355460833316) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14564139161) (lf 7527109335172172431384) (lf 14564139161) (lf 14564139161)) (node (lf 106115691405495) (lf 8855446071655795523656) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810643) (lf 7010501415318493364236) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 882798990016872490) (lf 2089087) (lf 2089087))) (node (node (lf 100616656707719) (lf 7600923336363444011038) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 950356287794053132) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 8707908114877520871436) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 1062950679075455026) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899151881) (lf 3408255) (lf 1153055658985029712) (lf 4899151881)) (node (lf 12819194023) (lf 8855274924974350483510) (lf 12819194023) (lf 12819194023)) (node (lf 113813078204559) (lf 1071986467847127148) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 6272640672762163413028) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1080980471888609364) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9372026955618059157562) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778263) (lf 801715504489578504) (lf 778263) (lf 778263)) (node (lf 1990771) (lf 765703200144965670) (lf 1990771) (lf 1990771))) (node (node (lf 1269909) (lf 8855337958876459368472) (lf 1269909) (lf 1269909)) (node (lf 9371810785588751548574) (lf 131955086458956) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 7231889365801174908940) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 8707908131370195288106) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10920940892388331929608) (lf 8855364983772758523934) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 110514274869385) (lf 950356289404665892) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 8707628892800135020558) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 114361557975100) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1099008063799459948) (lf 1335435)) (node (lf 128104984289417) (lf 837761897721184296) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302214667) (lf 1098994318964588586) (lf 5302214667) (lf 5302214667)) (node (lf 108807456308923179341512744) (lf 7674701296663068655630) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 927841586850152502) (lf 7583703081) (lf 7583703081)) (node (lf 6510223437) (lf 6124958618387998687240) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 7231916400593078714404) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563219) (lf 7084261376612771282968) (lf 2080563219) (lf 2080563219)) (node (lf 105015911276699) (lf 927847084408291392) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 8560226073697495678984) (lf 1777753) (lf 1777753)) (node (lf 16443539668) (lf 140748628918310) (lf 16443539668) (lf 16443539668))) (node (node (lf 1581209) (lf 1080947481506611224) (lf 1581209) (lf 1581209)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1153019370537369612) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375377) (lf 936845484885508144) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 140751447654460) (lf 11074084997)) (node (lf 7315267627) (lf 8855337967672552390696) (lf 7315267627) (lf 7315267627)) (node (lf 114912724082829) (lf 1098994319367241776) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992018976014504) (lf 6494001592850987663380) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2080497671) (lf 107214598504502) (lf 2080497671) (lf 2080497671)) (node (lf 8929061901273685835922) (lf 7822284280641524072506) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 7674584199774221926408) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 1098979475154960420) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573011789929414664) (lf 92369177608216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 8265060189303468556360) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 8707502790911056789516) (lf 14564270233) (lf 14564270233)) (node (lf 1693419988264583256) (lf 1153018273038991402) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 125355601207458) (lf 8264961087021922041886) (lf 125355601207458) (lf 125355601207458)) (node (lf 8412670172896167502018) (lf 1004392885984198664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1098955282677465100) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 9002947953457562779696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 9002947964452679057476) (lf 13355786375)) (node (lf 7315365901) (lf 123156577386536) (lf 7315365901) (lf 7315365901)) (node (lf 8707854109071898132620) (lf 17181597756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 936849887495585812) (lf 1941613) (lf 1941613))) (node (node (lf 5436219407) (lf 13423108168) (lf 5436219407) (lf 5436219407)) (node (lf 11437512780695877238806) (lf 9371864826031473524794) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762089264516544363790356) (lf 7674611221371986198536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347121) (lf 8560226089090658467876) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080595987) (lf 102264782405656) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117047) (lf 9372026963314640552008) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 8707601870102859120652) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 1071950177185005610) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8486322021408760414342) (lf 105563719991326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 122604942229516) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1153051256375050252) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1062947375842558002) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 1153055660595642472) (lf 92919001325703)) (node (lf 16040583339) (lf 7527136373262611120182) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 140753327874156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 7674593222366639472676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 7527172407557188288576) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038938879508502) (lf 936849886690279432) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 7674638259462424887334) (lf 16846332147) (lf 16846332147))) (node (node (lf 1810581) (lf 7600977376260437671960) (lf 1810581) (lf 1810581)) (node (lf 175926223028284) (lf 8265096221399022469198) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843421) (lf 8781415867995595816972) (lf 1843421) (lf 1843421)) (node (lf 141304291786976) (lf 1153051258388316202) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 92919941079177) (lf 116558836432926) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 1004417077119418404) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 8560081961807954444302) (lf 7047274535) (lf 7047274535)) (node (lf 3408201) (lf 134152767569980) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 936856486981271620) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 131951999451166) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 140752454975524) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 101164599705614) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261243017) (lf 10200834072) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071953479747289230) (lf 9371810780636921724982) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 6051162634893771505672) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541540430) (lf 828755800930730020) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1677893637) (lf 1144037461594194016) (lf 1677893637) (lf 1677893637)) (node (lf 101717040758936) (lf 900825486644019264) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777815) (lf 855758700152324104) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 101166210318374) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960965571011592206) (lf 9371864807339775852568) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575609) (lf 1008919574282502222) (lf 12953575609) (lf 12953575609)) (node (lf 778319) (lf 792710504258076684) (lf 778319) (lf 778319)) (node (lf 141303352131776) (lf 1153019372953288752) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 872488965) (lf 3408225) (lf 1062953972912341052) (lf 872488965)) (node (lf 8560118005452542083208) (lf 7600923341861002149928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893197963) (lf 950363986791481392) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 8781587005880947834894) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 878301994170105896) (lf 13624500363) (lf 13624500363)) (node (lf 132504104607913) (lf 9371900852629469298742) (lf 132504104607913) (lf 132504104607913)) (node (lf 7584096337) (lf 7674485120582419595272) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 9002803831672416895012) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 711652312061558808) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 8855446067257749012544) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 8707908112678497615880) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 1153055656166457382) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 6862945487022662680606) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 14228062292) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1044936278015803404) (lf 17248821457) (lf 17248821457)) (node (lf 3408153) (lf 140749300006960) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 1099008059235991612) (lf 11074183301)) (node (lf 7315365931) (lf 8855355982071061905448) (lf 7315365931) (lf 7315365931)) (node (lf 114912724033677) (lf 129756533555308) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 828759098391920660) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 102265521111098) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852154917) (lf 9371810782835944980538) (lf 7852154917) (lf 7852154917)) (node (lf 1080987069898653896) (lf 6272640657369000624136) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 1044925280483246116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393367) (lf 8264961083723387158552) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956087) (lf 8855365006862502707272) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 666609714691473420) (lf 1007699) (lf 1007699)) (node (lf 8523833403) (lf 101166478753834) (lf 8523833403) (lf 8523833403))) (node (node (lf 10847144912192706764834) (lf 8264979101420431556638) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630279) (lf 122604673794056) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 7674728317161321299980) (lf 1990851) (lf 1990851)) (node (lf 3457321) (lf 1153049059767681072) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 8781695128555888640080) (lf 13356032135)) (node (lf 16040468651) (lf 1144006672785539112) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465414) (lf 1062965523690389572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 1044916484390223892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225005487863463944) (lf 1080976073842098252) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135802102669491) (lf 9371873833230728282170) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 792708305234821128) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419117745) (lf 8781713118765142343716) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269899) (lf 864774699392434200) (lf 1269899) (lf 1269899)) (node (lf 12819325087) (lf 8855365009061525962828) (lf 12819325087) (lf 12819325087)) (node (lf 1728667) (lf 747674507984289804) (lf 1728667) (lf 1728667)) (node (lf 141304358953151) (lf 7674728333653995716650) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 26940786663433) (lf 109961766567966) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 140752454778892) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 7674584203072756809742) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 1153025970157371442) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1062963873617641552) (lf 1335429)) (node (lf 97318121808009) (lf 139648580960286) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 950356289807319082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 140749837549582) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812294652502150) (lf 819744752982736926) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 630578718649188360) (lf 5436465225) (lf 5436465225)) (node (lf 16175194347) (lf 8560054952304818077732) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876933) (lf 1144046259834699888) (lf 10268876933) (lf 10268876933)) (node (lf 34638710399027) (lf 8855355995265201438784) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 1062924286098374664) (lf 1827015) (lf 1827015)) (node (lf 8121131109) (lf 140749837746214) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572064459407374) (lf 9371873814539030609944) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559295) (lf 131955220676686) (lf 17248559295) (lf 17248559295)) (node (lf 1827023) (lf 8560081960708442816524) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 1044936280431722544) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1062957271447273532) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 864783495485456424) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 936845485892304944) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 6567779561946705330196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5167489035) (lf 1008913530189774888) (lf 5167489035) (lf 5167489035)) (node (lf 102816619585683) (lf 131953610063926) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595533) (lf 7674512142180183867400) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 7674647265562168016932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 7084306412609045069848) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998013082) (lf 1080969471739166784) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 6051171644292049518604) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 7010555475006696325162) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 8855193846986918133790) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 15033368672) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 140749837533196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 7674728336952530599984) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1153035866567475262) (lf 1543577607)) (node (lf 7315267621) (lf 8265069178910537269288) (lf 7315267621) (lf 7315267621)) (node (lf 130306960629957) (lf 127557509644348) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1153018271562596372) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892837519) (lf 13087752250) (lf 13892837519) (lf 13892837519)) (node (lf 7852236821) (lf 109963645616186) (lf 7852236821) (lf 7852236821)) (node (lf 1745107) (lf 8560036922513145774088) (lf 1745107) (lf 1745107)) (node (lf 141303419363537) (lf 140748494700580) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094446217) (lf 9371765728147973521432) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705567) (lf 8265096218100487585864) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 6493992581253686394892) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 1098979475557613610) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282306727) (lf 9371783745845017919518) (lf 12282306727) (lf 12282306727)) (node (lf 98531217785703672605851654) (lf 950349690724188172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 8707800028486463782924) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 1153052358302613552) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133852209159) (lf 3416479) (lf 9003074071839315427408) (lf 40133852209159)) (node (lf 12819243151) (lf 7527109351664846848054) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967755) (lf 140752455336016) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957302051020) (lf 8707800032884510294036) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1225023082331209736) (lf 113262784872526) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9076653869361651925158) (lf 123157785346106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 8707655911099364409352) (lf 974937) (lf 974937)) (node (lf 9445818464107209818288) (lf 1153055656032239652) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550660251) (lf 7600959361861928157208) (lf 12550660251) (lf 12550660251)) (node (lf 17114325175) (lf 8855446073854818779212) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 828755799320117260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 8560226092389193351210) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128485) (lf 112160789856286) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 1004393987374891044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 828755799454334990) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 1153055656971763762) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1099005864776204392) (lf 1335431)) (node (lf 128104447385737) (lf 7379535391378320605224) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 116009885728810) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1062927584633257998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 1008913529518686238) (lf 2885804043) (lf 2885804043)) (node (lf 7583834161) (lf 112162400469046) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 8707493781512778776584) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735759) (lf 828759099465662500) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 7822347334334842257472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 7674701293364533772296) (lf 1630359) (lf 1630359)) (node (lf 16443654356) (lf 1062940778772791334) (lf 16443654356) (lf 16443654356))) (node (node (lf 1302681) (lf 1008889887468552216) (lf 1302681) (lf 1302681)) (node (lf 17248559281) (lf 139651802185806) (lf 17248559281) (lf 17248559281)) (node (lf 12986944728738600517712) (lf 1153018271025725452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 140749837828144) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 1062963868517138492) (lf 4630814725)) (node (lf 3288686629) (lf 7600959370658021179432) (lf 3288686629) (lf 3288686629)) (node (lf 100344237589254090412032012) (lf 1062965522348212272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 8560027921910960783380) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112159649513604) (lf 954870335600754742) (lf 112159649513604) (lf 112159649513604)) (node (lf 1089973376620322978) (lf 139650191573046) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556937) (lf 828752500516749320) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695729) (lf 936849888569327652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261021641035644936) (lf 8264898033328603856920) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575931) (lf 1144019866925072448) (lf 4362575931) (lf 4362575931)) (node (lf 14564368537) (lf 639588116927201292) (lf 14564368537) (lf 14564368537)) (node (lf 1144050111280365750) (lf 8707655929791062081578) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 335909) (lf 7084369466302363254814) (lf 335909) (lf 335909)) (node (lf 117111478853765) (lf 1144046255204139120) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1044912086343712780) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 8560226095687728234544) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 1153055657777070142) (lf 9597689991)) (node (lf 4093943821) (lf 8855392010868080934952) (lf 4093943821) (lf 4093943821)) (node (lf 8707854109071898132676) (lf 134154579509308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 9002812830075578630164) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435940877) (lf 13087801408) (lf 5435940877) (lf 5435940877)) (node (lf 1499191) (lf 8855355991966666555450) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 828755799051681800) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 8560172045895129923620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007049) (lf 8264979098121896673304) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575611) (lf 123158724870216) (lf 12953575611) (lf 12953575611)) (node (lf 1810635) (lf 7231862344203410636812) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 936842186350624810) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282290311) (lf 7822284265248361283614) (lf 12282290311) (lf 12282290311)) (node (lf 15503843527) (lf 1004399483322499084) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 1153049057351761932) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 1098979476094484530) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899282953) (lf 3441023) (lf 8781713156148537688168) (lf 4899282953)) (node (lf 11476983951) (lf 837769594302578742) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 1099008065611399276) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929871) (lf 6494001601647080685604) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013707411) (lf 116561319755860) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 12483231802) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974919) (lf 7674647250169005228040) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 828759099599880230) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269901) (lf 900803496411463704) (lf 1269901) (lf 1269901)) (node (lf 1581121) (lf 9372026965513663807564) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 7674611223571009454092) (lf 6241820749) (lf 6241820749)) (node (lf 141304358904033) (lf 1153049059365027882) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10920940892388331913224) (lf 113260301500446) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107132035271) (lf 1004399484933111844) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 828759097989267470) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 127555697705020) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 140753327554668) (lf 1597579)) (node (lf 128105521160329) (lf 102265856147496) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893214411) (lf 140751649718314) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1153025967741452302) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 7583834161) (lf 113261912113206) (lf 7583834161) (lf 7583834161)) (node (lf 7583965261) (lf 6493893499862860808200) (lf 7583965261) (lf 7583965261)) (node (lf 17114718439) (lf 7674638258362913259556) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080563207) (lf 7379409281792660979736) (lf 2080563207) (lf 2080563207)) (node (lf 138001528610995) (lf 113262583201856) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288981) (lf 8707800026287440527368) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 8560226090190170095654) (lf 2023543) (lf 2023543))) (node (node (lf 1843353) (lf 131951596797976) (lf 1843353) (lf 1843353)) (node (lf 1614019) (lf 9371954912317672259668) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 101164465487884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440913) (lf 1044931877553012784) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 1062977062656868412) (lf 13221568645)) (node (lf 4093992997) (lf 900812292504485928) (lf 4093992997) (lf 4093992997)) (node (lf 130305886871749) (lf 1099000916437008432) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 6494019607249497178132) (lf 1925227) (lf 1925227))) (node (node (lf 5301723143) (lf 12215148598) (lf 5301723143) (lf 5301723143)) (node (lf 4094058533) (lf 8265006138411358617658) (lf 4094058533) (lf 4094058533)) (node (lf 1008921229322191048) (lf 8560027915313891016712) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488242360368) (lf 140749837729828) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1261056275853262856) (lf 9371702677753190219800) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356244535) (lf 8855355999663247949896) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 1152999579327774732) (lf 761931) (lf 761931)) (node (lf 1693419988264484952) (lf 828760199379959850) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1026913085091496068) (lf 100066161770526) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7822338331541218279556) (lf 1004393985495842824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 140746884087820) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1153035865627951152) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 1153035866970128452) (lf 10134610055)) (node (lf 11068532865974057385996) (lf 9371954888128416448552) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 8707854107422429315212) (lf 17180647484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712141) (lf 1062950677062189076) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3288440841) (lf 13422362691) (lf 3288440841) (lf 3288440841)) (node (lf 11437512784544503480342) (lf 8265069188806141919290) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632852) (lf 8560054936911655288840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 8707800041680603316260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080595979) (lf 9371783742546483036184) (lf 2080595979) (lf 2080595979)) (node (lf 17114341567) (lf 13422755912) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 8781388846397831544844) (lf 2056415) (lf 2056415)) (node (lf 141304358985975) (lf 1098971775351881770) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1384489) (lf 9371810767442782191646) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 950367282910494732) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 1153055654421626892) (lf 7852564517) (lf 7852564517)) (node (lf 3244351) (lf 1098976173398392882) (lf 3244351) (lf 3244351)))) (node (node (node (lf 110511187370119) (lf 878288798956634136) (lf 1153052362329145452) (lf 110511187370119)) (node (lf 16040419471) (lf 7822284278442500816950) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 140753462091886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567834702) (lf 8560036937906308562980) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 7600959383852160712768) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777875) (lf 1044936277747367944) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515))) (node (node (lf 1810573) (lf 8265060162915189489688) (lf 1810573) (lf 1810573)) (node (lf 1441187619047702576) (lf 8855392031758801862734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 9002776796880513089548) (lf 14832804045) (lf 14832804045)) (node (lf 141304291786944) (lf 1153055656434892842) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 128104447402149) (lf 9371900839435329765406) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 1044957720103157796) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 8707655914397899292686) (lf 7449927751) (lf 7449927751)) (node (lf 3424585) (lf 17181376572) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1106053) (lf 3539277) (lf 1062957276547874884) (lf 1106053)) (node (lf 128105521160359) (lf 9372026940224896368670) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 1004399485067329574) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 936849887092932622) (lf 15638257831) (lf 15638257831))) (node (node (lf 756688309476966532) (lf 10939990040) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176731369614) (lf 8265042165009354391606) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 6272523563778688778248) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584176538450182222) (lf 765702100633337892) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5704458261) (lf 1144037463741677664) (lf 5704458261) (lf 5704458261)) (node (lf 864792845495894168) (lf 109964048269376) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728711) (lf 882780298319200264) (lf 1728711) (lf 1728711)) (node (lf 8121131123) (lf 936849888703545382) (lf 8121131123) (lf 8121131123))) (node (node (lf 10551960982613777399830) (lf 8855364980474223640600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744825) (lf 123159127523406) (lf 141300197744825) (lf 141300197744825)) (node (lf 1040479) (lf 7010555458514021908492) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 101166881407024) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 140750239547452) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 7822284270745919422504) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634004080183119200394) (lf 950367285326413872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 1153035863346249742) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7453250302387237781643) (lf 837761900606865448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685160) (lf 1008906380142968886) (lf 131954281685160) (lf 131954281685160)) (node (lf 101553901350691461298487368) (lf 8559928836122088685576) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 1153018272636338212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282175639) (lf 86871619387416) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 1008911877701107776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 1153049057083326472) (lf 8120967257) (lf 8120967257)) (node (lf 8523800691) (lf 6567833617236861780010) (lf 8523800691) (lf 8523800691))) (node (node (lf 352291) (lf 7084306415907579953182) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1144030862041350228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 1062950676525318156) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424537) (lf 7674701315354766327856) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 140753326932028) (lf 13221666949)) (node (lf 7315218445) (lf 918826691014000680) (lf 7315218445) (lf 7315218445)) (node (lf 130306960662733) (lf 116011630624828) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 792714902304587796) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706443) (lf 12482723875) (lf 13892706443) (lf 13892706443)) (node (lf 7852154901) (lf 7527172404258653405242) (lf 7852154901) (lf 7852154901)) (node (lf 696403) (lf 6494001586253917896712) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 1062939679261163556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094462601) (lf 8855256894083166552088) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956063) (lf 927851482454802504) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 8707529812508821061644) (lf 679963) (lf 679963)) (node (lf 17114816755) (lf 882806693443436586) (lf 17114816755) (lf 17114816755))) (node (node (lf 10847144904496058220550) (lf 8855274911780210950174) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302198343) (lf 1044957718224109576) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 8707745985290935238668) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 8781713125362212110384) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 9003056057440805912656) (lf 7305658333200028598407)) (node (lf 12819243175) (lf 139649252048936) (lf 12819243175) (lf 12819243175)) (node (lf 100948774286038799349235726) (lf 140751649931332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 1062930883168141332) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1225023080049508360) (lf 13691543628) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135802102669479) (lf 8265096210403906191418) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 7231916385199915925512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107210014928) (lf 9003074047650059616292) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1532059) (lf 105563317338136) (lf 1532059) (lf 1532059)) (node (lf 17114325179) (lf 113263388508236) (lf 17114325179) (lf 17114325179)) (node (lf 2056395) (lf 1153012773467504652) (lf 2056395) (lf 2056395)) (node (lf 140204578889967) (lf 8560172049193664806954) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727649128487) (lf 9371846796239801221150) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 116008409333780) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 8707601871202370748430) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 1153035865762168882) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 1098992670636671056) (lf 1597573)) (node (lf 128104984289445) (lf 8264961092519480180776) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 1004399485335765034) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 882783596854083598) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812294652502148) (lf 878301993499017246) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362477609) (lf 7600977392753112088630) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192783) (lf 7010393326728413020168) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 8707628904894762926116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 1335416) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399019) (lf 918839885153534016) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023647) (lf 1071931485487333384) (lf 2023647) (lf 2023647)) (node (lf 8121131093) (lf 882796790993616934) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546511) (lf 8265096191712208519192) (lf 10671546511) (lf 10671546511)) (node (lf 12953526449) (lf 9372026966613175435342) (lf 12953526449) (lf 12953526449)) (node (lf 2089183) (lf 8707655913298387664908) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 1062950678941237296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 1071964470836232252) (lf 4630618117)) (node (lf 12550758539) (lf 105564391079976) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1004417077924724784) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 828752501322055700) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 630797) (lf 13087604776) (lf 630797) (lf 630797)) (node (lf 133603213631667) (lf 9372026953419035902006) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 6125057697579801018376) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 9002812838871671652388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 7379454317788934766616) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 131954281152576) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901657) (lf 6272532573176966791180) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 7231916403891613597738) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400995) (lf 92369580261406) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 1144037459111116896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 855760899175579660) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 8560172052492199690288) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 1153049060707205182) (lf 2617319431)) (node (lf 4094042125) (lf 8855364989270316662824) (lf 4094042125) (lf 4094042125)) (node (lf 121509793800333) (lf 127558314950716) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 828760197903564820) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394254614662) (lf 1144016570873266234) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852040213) (lf 9371846811632964010042) (lf 7852040213) (lf 7852040213)) (node (lf 1728707) (lf 8707610875103090622472) (lf 1728707) (lf 1728707)) (node (lf 141303419363505) (lf 8707718976887310499876) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393353) (lf 7084387477402337886232) (lf 12416393353) (lf 12416393353)) (node (lf 69823216672799) (lf 954873080219074632) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 828752500785184780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846250171) (lf 140749837778986) (lf 16846250171) (lf 16846250171))) (node (node (lf 11342766215) (lf 7379562407478526738462) (lf 11342766215) (lf 11342766215)) (node (lf 13893181639) (lf 1004392886252634124) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 8781587004781436207116) (lf 7315726437) (lf 7315726437)) (node (lf 3391797) (lf 1153055656837546032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1677795333) (lf 3359103) (lf 1153051260938453072) (lf 1677795333)) (node (lf 16040583345) (lf 7600896327959819272246) (lf 16040583345) (lf 16040583345)) (node (lf 114912858300559) (lf 1062977069569114216) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307833233612) (lf 1153035863748902932) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1204243) (lf 13826023502) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 9371954898024021098554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 8781442887394336833544) (lf 729111) (lf 729111)) (node (lf 9445818464106941382832) (lf 6494019617145101828134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627475) (lf 7822320290746845429784) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 123158993305676) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810525) (lf 765688906493804556) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 8707800044979138199594) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112224777) (lf 7822347315643144585246) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 950352990869733412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 765690006005432334) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 104465953177660) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 140753059119208) (lf 1597575)) (node (lf 101716705222793) (lf 8264979106917989695528) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302231115) (lf 122606955495466) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1071934784022216718) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 1080971123556745246) (lf 9597722763) (lf 9597722763)) (node (lf 925745) (lf 8265069186607118663734) (lf 925745) (lf 925745)) (node (lf 62127843418185) (lf 1152998479547695112) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 792723698397610020) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080579607) (lf 6198817661073102192664) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550600218) (lf 8265069192104676802624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 1153025967338799112) (lf 2023575) (lf 2023575)) (node (lf 134706416615636) (lf 1071947978161750054) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1581215) (lf 123155503644696) (lf 1581215) (lf 1581215)) (node (lf 1153027620231119024) (lf 8855446078252865290324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 828760197366693900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 855780690384879664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 1071971067906097212) (lf 9463472261)) (node (lf 4094042155) (lf 7822320299542938452008) (lf 4094042155) (lf 4094042155)) (node (lf 100344827939109294114947084) (lf 1062972119417978928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 9002749779680795328532) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 1008906378532012067) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 7527136375461634375738) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 738665109706276872) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 1044936279626416164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573011789929414664) (lf 8855193843688383250456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499771) (lf 139650862661696) (lf 499771) (lf 499771)) (node (lf 15101272265) (lf 7010402336126691033100) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 8781442906086034505770) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 303109) (lf 7600878300367170224158) (lf 303109) (lf 303109)) (node (lf 125908377247941) (lf 139654083887216) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1062926485121630220) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 8707800048277673082928) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3391859) (lf 8560226106682844512324) (lf 10134560903)) (node (lf 7315365925) (lf 116559507521576) (lf 7315365925) (lf 7315365925)) (node (lf 8117504253868195217548) (lf 134155384815676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 1153019371074240532) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288457225) (lf 1144019869408149568) (lf 3288457225) (lf 3288457225)) (node (lf 34638307680295) (lf 918836586618650682) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 765686707470549000) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 8707745998485074772004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822186296669536392) (lf 8855274908481676066840) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117051) (lf 1080973869785677896) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 7674584201973245181964) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 1044928579018129450) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503646887) (lf 8265006123018195828766) (lf 15503646887) (lf 15503646887)) (node (lf 13893165191) (lf 116010825908236) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 8781713105571002810380) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 140749837844530) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 1153051262549065832) (lf 40134926082057)) (node (lf 16040419495) (lf 102266795671606) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 1099008066416705644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 828753601907441700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719529) (lf 1144016568390189114) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 1153019370268934152) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 792724797909237798) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10403094669) (lf 109961363914776) (lf 10403094669) (lf 10403094669)) (node (lf 35738356260913) (lf 13691191372) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 8560054939110678544396) (lf 15101305045) (lf 15101305045)) (node (lf 141304358904001) (lf 8781713122063677227050) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 97318121824421) (lf 9371873817837565493278) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614601) (lf 116009483075620) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 792711603769704462) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 129754720993340) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3539291) (lf 140753461772398) (lf 1597587)) (node (lf 6789194545579406164104) (lf 9371783751342576058408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772262603) (lf 140752455024682) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 9002893891570336563214) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 12953460905) (lf 8265096208204882935862) (lf 12953460905) (lf 12953460905)) (node (lf 62128917192777) (lf 828740405888663560) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 8560081973902582349860) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691241495) (lf 7526983234382605828120) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 8855392024062220468288) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 8781587002582412951560) (lf 5973385289) (lf 5973385289)) (node (lf 8121147507) (lf 8707908129171172032550) (lf 8121147507) (lf 8121147507))) (node (node (lf 1843393) (lf 10201530392) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 1080980466855444564) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 855785093665898508) (lf 17248821469) (lf 17248821469)) (node (lf 3457297) (lf 1062946276330930224) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 1071984262045827132) (lf 10000375941)) (node (lf 2885984269) (lf 109962437656616) (lf 2885984269) (lf 2885984269)) (node (lf 112713566560397) (lf 140751649767472) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 828755799856988180) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 13087719478) (lf 5301854223) (lf 5301854223)) (node (lf 4094058517) (lf 8855301948771138011194) (lf 4094058517) (lf 4094058517)) (node (lf 1080978823360118984) (lf 8707601867903835865096) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312604388730732592) (lf 855774093315112996) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1261056275853246472) (lf 6863008534118911098904) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738356244511) (lf 918844283200045128) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 6272559594774731063308) (lf 1007709) (lf 1007709)) (node (lf 1693419988130267224) (lf 801734196187250730) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1026913085091496068) (lf 9371765731446508404766) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 950356287525617672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 7674701295563557027852) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8707908134668730171440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 1153049061109858372) (lf 11208351879)) (node (lf 11879669927) (lf 1080956277599633448) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898083468) (lf 17181696060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 1098979474081218580) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435924489) (lf 13423370312) (lf 5435924489) (lf 5435924489)) (node (lf 105015777091763) (lf 8855364999165921312826) (lf 105015777091763) (lf 105015777091763)) (node (lf 134705007206549) (lf 8707628889501600137224) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419314385) (lf 1153035864822644772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959676955) (lf 7379562404179991855128) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 1144024264971583560) (lf 12819325111) (lf 12819325111)) (node (lf 1826971) (lf 1153011673955860492) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 140748897353770) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 26940786663461) (lf 8265042151815214858270) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 950373879980359692) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 6272631653468280750094) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 140749434224690) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 837759151089598488) (lf 1153055660864077932) (lf 110512261111943)) (node (lf 16040583311) (lf 8265006136212335362102) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 140753864646772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541573222) (lf 8707610890496253411364) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1677893651) (lf 1080987068958376032) (lf 1677893651) (lf 1677893651)) (node (lf 864792845495894168) (lf 7822320312737077985344) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827033) (lf 1062950676256882696) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 8707655927592038826022) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832279693) (lf 8855355973274968883224) (lf 14832279693) (lf 14832279693)) (node (lf 175926223028272) (lf 954876378753957966) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810645) (lf 1153014972490792972) (lf 1810645) (lf 1810645)) (node (lf 141304291655872) (lf 828760199782613040) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 101716705222823) (lf 1008893186003435550) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595131529) (lf 1062965521542905892) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1153018271159943182) (lf 7449927719) (lf 7449927719)) (node (lf 3457353) (lf 936853188446388286) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1138821) (lf 3359055) (lf 140750643200068) (lf 1138821)) (node (lf 128104447402121) (lf 10604183582) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 1044957720237375526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1062950676659535886) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 10201096216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731336846) (lf 8855337975369133785142) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436465229) (lf 6493884492663606050824) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 7010528450110397169700) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876947) (lf 131954482544752) (lf 10268876947) (lf 10268876947)) (node (lf 105565532782744) (lf 7600977398250670227520) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023635) (lf 936823494652952584) (lf 2023635) (lf 2023635)) (node (lf 7852679253) (lf 1044936279760633894) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960982613777399822) (lf 927825094175735832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575601) (lf 9371954909019137376334) (lf 12953575601) (lf 12953575601)) (node (lf 778271) (lf 7231916387398939181068) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 855785096081817648) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 936856480001851452) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 8265006128515753967656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 936845485086998576) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 9003056021156922195982) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 900812295390167080) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1152999579059339272) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 828760198977306660) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546515) (lf 9371657641756916432920) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078634) (lf 123158187999296) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 1153051256106614792) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 828759099868315690) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 7379454321087469649950) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 139652204838996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1071957875780075532) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 8707718983484380266544) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 140753461166140) (lf 13221798021)) (node (lf 4094042149) (lf 112161460944936) (lf 4094042149) (lf 4094042149)) (node (lf 121510062301325) (lf 116012436029500) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 7674638249566820237332) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480967) (lf 12483584058) (lf 10671480967) (lf 10671480967)) (node (lf 4093943829) (lf 8855337977568157040698) (lf 4093943829) (lf 4093943829)) (node (lf 680003) (lf 747672308961034248) (lf 680003) (lf 680003)) (node (lf 141303419363561) (lf 1071946878650122276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876937) (lf 819738703118647320) (lf 10268876937) (lf 10268876937)) (node (lf 34638576148511) (lf 113263120072776) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 6125057699778824273932) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 1044936280029069354) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811120682653817520134) (lf 837756400163045406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 1062965519663857672) (lf 6912860231) (lf 6912860231)) (node (lf 1597603) (lf 1153029266142167052) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 9003074054247129382960) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1153049061915164752) (lf 1122313)) (node (lf 11879637135) (lf 7084387493895012302902) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 1062965524495695952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051044) (lf 1098959680723976212) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1225023082331226124) (lf 13691805772) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015642841255) (lf 116560715481146) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 7674638242969750470664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014896) (lf 1153051257985663012) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671579283) (lf 9371810764144247308312) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 9371873843126332932172) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 6494019602851450667020) (lf 1663131) (lf 1663131)) (node (lf 140204578824383) (lf 8707746001783609655338) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241161) (lf 7600977379558972555294) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 1062965520469164052) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 1153011674090078222) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 1153049059901898802) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 140751448506448) (lf 1138823)) (node (lf 101716168319113) (lf 100066832859176) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 950357389318963242) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 936826793187835918) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 837759151492251678) (lf 1006739467) (lf 1006739467)) (node (lf 401449) (lf 8265060179407863906358) (lf 401449) (lf 401449)) (node (lf 6510223439) (lf 7231754255613330292744) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058063) (lf 8781415881189735350308) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 1597560) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 112163071557696) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 1098953083654209544) (lf 1826967) (lf 1826967)) (node (lf 134706416615636) (lf 936839987327369254) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12819095695) (lf 954846691940007960) (lf 12819095695) (lf 12819095695)) (node (lf 141300197695665) (lf 13825409102) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 8781442889593360089100) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 1071957878195994672) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 140750642249788) (lf 2483200005)) (node (lf 15772115115) (lf 9371810772940340330536) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162573) (lf 1044951123838697520) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 738671706776043540) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758472331) (lf 1144021519011135528) (lf 13758472331) (lf 13758472331)) (node (lf 133602945163411) (lf 12214796342) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595529) (lf 6272631650169745866760) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 1153019372147982372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159239) (lf 7527028270378879615000) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 9372026958916594040896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 6493893502061884063756) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 7674638261661448142890) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 9371702681051725103134) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 139653010145376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 882782497342455820) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 8707746005082144538672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 1153051259730493502) (lf 4764803079)) (node (lf 7315365937) (lf 113260972589096) (lf 7315365937) (lf 7315365937)) (node (lf 130305886822541) (lf 129756532932668) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 801722101559345172) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739465) (lf 1080971125838446656) (lf 1006739465) (lf 1006739465)) (node (lf 1387141673934684180) (lf 7600977394952135344186) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1990867) (lf 1153012773199069192) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 1153025969217847332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877001) (lf 7379535382582227583000) (lf 14563877001) (lf 14563877001)) (node (lf 11732696719620923932726) (lf 116561655005256) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1827037) (lf 738667308729532428) (lf 1827037) (lf 1827037)) (node (lf 1144052310303654074) (lf 855777391849996330) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 15503532199) (lf 7527136360068471586846) (lf 15503532199) (lf 15503532199)) (node (lf 15503794375) (lf 1004396184787566604) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1153035863212032012) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 101167015624754) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751668233) (lf 3383707) (lf 1153052360450097232) (lf 2751668233)) (node (lf 16040468623) (lf 8264979114614571089974) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967695) (lf 1071984268823871592) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957302001868) (lf 1153055654958497812) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3422724115) (lf 1008922877850550356) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 131953878499386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679959) (lf 1153018270757289992) (lf 679959) (lf 679959)) (node (lf 9445818463007429755056) (lf 828755801064947750) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 8265042148516679974936) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 9371954907919625748556) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 7010528436916257636364) (lf 6510321749) (lf 6510321749)) (node (lf 9445881518900173848766) (lf 1153035865225297962) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727649128457) (lf 8265069173412979130398) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 1004396186398179364) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 7674611224670521081870) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 107764488110140) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1071986466035187820) (lf 1204363)) (node (lf 128105521225897) (lf 8855274917277769089064) (lf 128105521225897) (lf 128105521225897)) (node (lf 7181279307) (lf 1062965521945559082) (lf 7181279307) (lf 7181279307)) (node (lf 66527500509225) (lf 140747018305550) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403029131) (lf 10603487262) (lf 10403029131) (lf 10403029131)) (node (lf 4362477609) (lf 8855364996966898057270) (lf 4362477609) (lf 4362477609)) (node (lf 5436448841) (lf 6051171642093026263048) (lf 5436448841) (lf 5436448841)) (node (lf 16175194319) (lf 7010555471708161441828) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691192343) (lf 6862900447727854010392) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276715) (lf 8855365002464456196160) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 7674728314962298044424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706416615636) (lf 1098969576328626214) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1843359) (lf 9371954879332323426328) (lf 1843359) (lf 1843359)) (node (lf 565315) (lf 1008922872817385556) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 801717703512834060) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293455) (lf 882802288551755824) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 1098992666072973372) (lf 10000343173)) (node (lf 3288686605) (lf 8265042157312772997160) (lf 3288686605) (lf 3288686605)) (node (lf 130306155323595) (lf 1071972721602969648) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110232232) (lf 1153011674492731412) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5301723147) (lf 1008913531129298998) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376418857106) (lf 7600923351756606799930) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353741) (lf 7231862342004387381256) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 1062950678135930916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261056275853262868) (lf 756688308335345688) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 532541) (lf 7600977402648716738632) (lf 532541) (lf 532541)) (node (lf 15101272217) (lf 7674485122781442850828) (lf 15101272217) (lf 15101272217)) (node (lf 1693419988264583272) (lf 9002803834970951778346) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 92370051022980) (lf 7822239229252087496734) (lf 92370051022980) (lf 92370051022980)) (node (lf 117111747289221) (lf 17046683768) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1071933684510588940) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 8781587024572645507120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 8707800059272789360708) (lf 11208302727)) (node (lf 7315169293) (lf 1008898683561574440) (lf 7315169293) (lf 7315169293)) (node (lf 8707800064226900869260) (lf 17180549180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 101165002358804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940873) (lf 13422362659) (lf 5435940873) (lf 5435940873)) (node (lf 11437512784544503578646) (lf 112162668904506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632900) (lf 7231889363602151653384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 1153029267752779812) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 837753101628162072) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 131954818023496) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 8560027917512914272268) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 1062942977796046890) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875298439) (lf 8855301933377975222302) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 116007872462860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 9003074034455920082956) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 936846584397135922) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 1153052362060709992) (lf 79791760605869319544422404)) (node (lf 12819193999) (lf 9371783759039157452854) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 140753327775852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 747687702123823140) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 14228414548) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719513) (lf 139650460008506) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 101164197052424) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 7231916401692590342182) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220749) (lf 9371846792941266337816) (lf 1220749) (lf 1220749)) (node (lf 1441187619047702576) (lf 139651667968076) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 8707628891700623392780) (lf 15101305037) (lf 15101305037)) (node (lf 141303419248833) (lf 9003074050948594499626) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101716168335525) (lf 8265096195010743402526) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 122606552842276) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 7674638246268285353998) (lf 7047274567) (lf 7047274567)) (node (lf 3375433) (lf 130854232637500) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 140753864425588) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 7379562412976084877352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 116010288382000) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 8560226076996030562318) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624270987) (lf 1144003926154002462) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 8855392018564662329398) (lf 16174686377) (lf 16174686377)) (node (lf 6510223433) (lf 639585917903945736) (lf 6510223433) (lf 6510223433)) (node (lf 17114718415) (lf 8707655926492527198244) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893331) (lf 7600770210677578252312) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 116561118134336) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 9002947931467330224136) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 9003074048749571244070) (lf 8523817079) (lf 8523817079))) (node (node (lf 123158188507288) (lf 1143997876692516888) (lf 123158188507288) (lf 123158188507288)) (node (lf 1663171) (lf 131955623329876) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 882806691430170636) (lf 15101272273) (lf 15101272273)) (node (lf 3522833) (lf 1071953475719888944) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 140753058463804) (lf 11074117765)) (node (lf 7315218469) (lf 9371846801737359360040) (lf 7315218469) (lf 7315218469)) (node (lf 130305886871693) (lf 140752455073840) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 765693304540315668) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067773902854) (lf 864793393975787578) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7852236851) (lf 864793391090106426) (lf 7852236851) (lf 7852236851)) (node (lf 1080987069898670284) (lf 8781388844198808289288) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107241) (lf 882795691481989156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462613) (lf 7379517368183718068248) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956091) (lf 112163608428616) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 6493920523659648335884) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 8707664936990316838954) (lf 2056315) (lf 2056315))) (node (node (lf 125355399856260) (lf 7084387480700872769566) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670170696942895236) (lf 1004399483054063624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8707718963693170966540) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 8781695110963702595632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 1153051260133146692) (lf 13355835527)) (node (lf 12819243179) (lf 131952670539816) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 950373883335802942) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 140749837598740) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5436219405) (lf 1144024267454660680) (lf 5436219405) (lf 5436219405)) (node (lf 101717107957927) (lf 927843785873408058) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1153014972222357512) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314353) (lf 8707908128071660404772) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1302683) (lf 7527136356769936703512) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 139651399532616) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 6494001588452941152268) (lf 1728715) (lf 1728715)) (node (lf 141304358985919) (lf 8707718980185845383210) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 22542605918217) (lf 8855337962174994251806) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 1062965519932293132) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 828752500919402510) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 8707718984583891894322) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325701) (lf 1008913529116033048) (lf 92919001325701) (lf 92919001325701)) (node (lf 855780697633505422) (lf 864791192066850870) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 140753864745076) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 1153012775078117412) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46730922074131) (lf 15033720928) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565532897448) (lf 8265042170506912530496) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777863) (lf 1098979473275912200) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 9002803832771928522790) (lf 16846315699) (lf 16846315699))) (node (node (lf 120956615032972) (lf 918817894920978456) (lf 120956615032972) (lf 120956615032972)) (node (lf 175926223011888) (lf 116562057658446) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810637) (lf 6567833600744187363340) (lf 1810637) (lf 1810637)) (node (lf 1157564758318907584) (lf 801737494722134064) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 97318121824393) (lf 123155906297886) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668971721) (lf 1062972118612672548) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 7674647253467540111374) (lf 16040927463) (lf 16040927463)) (node (lf 3539273) (lf 1098982775032021054) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p36016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425e3919096a373184439d5179882245e28dbc0a701cd164e291849d0b2546d6267856aa2f30d74194832b055a45e28d9c4f307d5462e2bb84b70b4920a63ef87e710de20ac3d68829231606128bad175022a20b40c287b78fd61eda8d8c2c91d5d46be16b87d390be1f4a8d6c137235720948d4c85f0f49469e2bc919ca2cb0de43a1815d0fbe21bc8b25157a2ae06128d2c7df0fce21bc41587ad1052061429f8596a2e30d0c8b8917ca2a7454c43651a38d2611d28d0c117068e149c2c0815d232206128c1c7470e8a17223dac7b523060dea8cfc58d0e920d9c3b844e5899615ec272519d899613928cdc3ab09c146662ef8666a32f132c2705195905620a28c9c0f3056146468518136a31f04548b5518d8b1a0dbc34a876e811b0f4428b408b81160014046518b89da165a34dc6990d3617228c4c6950ed11a36343868d0b91461e2c29186a2cb16148b251878b2e208443791658f5a21b48b251678a4213148b351859052460e41587e6a30320848bfc86f10d945f62c2872706861d528bdc5850e4e0d343aa5179845e17228bbc1d505e545d62938596a2e71d548b8c86d10de1f7c1bc410b8216041c00f516f879a103a8b4c521098a15bc8b4516d8c3e136a8b5c587067a05740c25169820a45a23fcc86b0ff145a626d861f2115459e26d81371027204c43587a2a2cb061427b8754a2c70d943b551618bfe1da28afc0bd01d1457641587b4a2b71ce48acc8291056218a8abc37922ab1eb48a9c86f0fbd4546092872f05d9453e298857d09c545362bd83ab09c5182e296813a8c13182c3048516a2971d24397876aa29344e437d801d0b91215e0d5860b10ad03de2de85c101ee0ada8a3c863228b20ac3d451438bbe18c28a0c5e10c6144fe050856aa27b191c89950eb8b7a199a86cc6d50bbe18141008630997313fc28090d888bb06fc8758cb908b944ee0a482fca27306bc37d82b4a26f06bc37f82b48fe3207c3f84cb9837e32e41298d06a26b06bc2d882b4a26710fc228856aa2630f3c207512f8bce1c42896c43d0ad544ae2fc861a9a33026468c5129889a15aa893c3d1003d44961cb84d5074d448e2f09102a2431a8c318511f8a62145a42bc06303b120ee42b883a82df1914333416d82de05b400f511d86a60c9288dc86f10b11e163c280028f131e2400151198bd6199a1e0c39b089e0f0288bc3970bb213541d4507f835241fa88ac44b087615aa3d5c13b0f231e443d551138aca1162888c5eb037b06a40de405f80be145a883c39b078143ce0318516836f06a401f81b69a3717bc0dcc1a903711ef60d490f28cdf06a433747b990ce1ee23c5c5ff0c611bce3c587bc837f1bcc67381a9220e06fc2f58d1b049e341a887c665221b191c324856a83af172400f81d70b92007c398910b825e0bc2884c57d02fd441e01f8c910de6339c1268d06a20b06a42f786fb037e002415a51038df61c42379c6f319f11f1e43487c6a2031b6433350ff82ca0ca287ec5ef21f306a487c50fb835206fa87cc03f037d347e1cd80470be20ef268ec39b008e17c41df4d198c9608c20e1c1a3038533ce0d485e503711f1643387c488bb05dc648445788ba154c22b4cc9a18605fa655c531194715f427247878df60ada379c209035206ec68b90f90372010c655803f192200840048397035216c42e585e50bd617bc68c8d1b1a3e10c426a83a90fda1e1c3dc882f0de6091466c46f384c6098412e8d1d1946332431e85f500a2068c2d581c90de60b4c15a8cf2a1f3082487bc1a9036d06ee0d480470be206ea87ac655014608c2879c5ef0df60adc00481be90671e2c41985aa8cdf0ac415980090b6206fa335c66b0b5e19ba878c1a500a20712877c86f0f5943b637d8714a1d732e468382c71955398e73190eb1676121c5a150eb8936124459b50e9835e05840b282b69cc7128424b848b16c538ce7318e3305963b0a731c2c9059a398a873c04d0bf20712872c16321c7028c2b550e18df6437e2f0870ea1bb1c7c39d90db86fa217442f87e2a1b316242d0859f0ed2159423a463990a61ff231bc6390b5a18da86bc1e503ba32ea86ac5890952106c23b50d38b1642d2868c1a30342069473850cfa19e1adc35a9010a19f3e2c3588f8ca19b193435050cb865a10463a6874b0b9105a684d819102d2007a205c41109fe102a864c1a90be206fa326c64f0c9a15aa863c4210ad6193423e50c58a720552861c16102c6007a30fc8230c3b21ac40945a78c3e169c30e50c182d2029285fc415086542f6211847ca177163428b875b0ad513c627b84f10ea942e62c583cd0836129c23b50b78b1212b485ac3cd08f542ce1e68589095a11da858c7490ed942be20d8452a15b163439787490ee242ae13d832aa1531d2437f82b6a14f161c29681150312429609d90a38f5a21bc3d050a18b0e05743a18187213f1d543da882b10ed203e39885c8864f1fbc434880e864b0c9c2b48324a13b17d4321867ea137049c0b38190a1330cc41bc509785520b5a84ac5110a02424e041840c85a30aa419882d0a12314b439c508f86824222846c6ab0d4e40ea845c5810a3615bc2cb5089823a0612843c571093210ca842c5810946149c2cd50838ae2160424c90818a4e164a04bc097013615aa83fc043037d354e07982b4991f354c0158027191d354e6a98023196d) (ReplayFast.packedGroup 6 0x11928d2c595104618748d2526d824e03e2935c78d1031498e0e582f0a217074488543e587ca1cd290ec81f243a498c1d0870109cd49a60e58224a4cf499c09d50c9808e4322933d1a924c149968ac859a87cb13cc1f252638c221cf2930c8250b35497e0c1925da1de490e410859aa43b1fec40f861107ca13cc39d5219882a118a8d2c70d09b5468e02283bca293072c17450e7886e15aa86bc3cd080d431e01b803b09c542b609790a180b2145a437c5750b4921ae094801e90d3160c92148678b024692414c581105105a62c7816890c3057490e485f8a3a486242ec1af229121562c590c690a700fc864484d86ba42b2422c34b214121061658860907f12bc8d1483583c6435a418c1e721cd061e2c381868b3716042cd41c5834607120e4c1a3039108ae0d2822a874b0e5c1d243a7872e0e9a1d4c397075111962c1846489b7131426d44d7898a135a2ccc5810b311d562c287548317161c0c541838b0e060a0c4c58703111d5e2c287568ea716143a944698b0611a2231c58308c5119e2c18466902f21a440b478990d21e223f7c8690fdd20be43488408f3b214c3ce47c390a61f0a27cc85f09f1207e42f885c8f9f217c3e746f590d61bd23fac86b0fe9200643588008f9b21ac3e647d790de1f5a3eec7dd109920763ee883e8fe71f743f943cb903e0f2a3cbc81f0f2d1e4e40f87928b57219c2d5478590ce1e1240dc86710891bd642a86f48b5720bc2d54819906a16aa40bc8310b55153640e854c8feb206c2a644f9903213e23c7c81709f10f2e3fa83ca80071e3c001525b8e3e47be3a1815d23dd071e0d181c68b2716042c952598bc21c4292bc11d030b161c0c252558a4e16562c08594a4a7005c15b519b8a6215ec8cd47598b0a1d62928c7232121423e2c3908ea2c316348b050b5895e42d28c9c1af2325453e265914ea22f00c488b51ed8bde43b23c3c1af0f0d42c62c690b0a17b162c85e50a9835e42a21dcc39b07710efe1cd83be81f3134407c41d9835607622d2c5890b49139e26584e689c7132c2714425873e10921ddc39b07750ef61cd83bc88ef162c23b43d7873a0f5a118c1ad046111e62c5847888eb162c23a447b8b1611ea23ec58b08f91dc62c687708ed316343b4476d8b1a1db215bc1af056d0ae60d782b8856b06bc15a42b1835e0ac2159c1af0565354e0d78d528ed716343b5476f8b1a1dba1afc35f23d934660d68d18a1eb06b487a509b8b1e426a90cc4972431493e01d8454a49b057c925c12d06d206462c78190a49315bc8b35247820a04da922c4bf1f75490e0c1854908c949060088110a103149c2c0813b2356420291fc5272476422a91ec41b08b148ee3d5882ca393472439c5239806a0212318c5e10e1e16e431851618e5a4582909c1052425462e38f91e487d3185c1f451638b160f3428b4861859a3ac2415c1e71ced200e41588028ffb16248c547f9878a42fc1f387f910011ea62f2863289c316343a4916287d3132c03a852d10c213dc279813b0f4e1ea4429882b0ffa218c1f4873d07421c04270523790a613cc3fe83eaa42314b403a86172421165e2c08596a46b1c8c39c4861899614b430b92330e7613d4430886310a620ac3fe87a907d204cc1d080fb09c548ce29680750c2e48c609d91470e7548be2bb84a908a548b62c38115030948ae24e86baa45303ec0995153a2a60df2913c0fb23391eb627687aca44b1f7c1bd47fb90be1fea911d1ab0265488617e8ffa8f4b1e9442f87e306f14846908813aa16b1a5c85a51df8b0a1d0c8ef486d90de16144368754a42f163434a9216a31316348c4521f8e8616141a487270ea9461e8c384ed09d6427a90ec5250e860d2c8c3521b8e461cea90cc61700e60e8c1f6521786de1db23fbc8070fed42d62c780cb2169136626284d8a40f481c1bf52158c2a33a2909c70d22cd47762c391dc8f5b161c1be87df0fc621bc42f87ad10ba0614908c4f70e751e36001881f0f1945d62c39174a41f045409b520d80de04ea844c587069a42228f0c58d23c1468e1e691a28c7318e43d347eb89423eca3cfc7eb0f3d482e0999209a3521e6a403c86f100d04f62ff86a0826704f42768132a40f04dc902d1a90fc5466e265919aa29b132c8a652038c2e14a403983c509160faa900c82d23ff1fa41bf51fd86860de2428c85310a147ee309873aa3f31f7c1be51f7895e434a8fac11705b2079c09d51578b0e455a8aac33d022a0de48aa916aa3e71a7c85b51f186c205ac85691eca3df0d2c84fc585213d474e29691d2a3af475c39c51738b0a45ca8f6c58f025a05ac0c8514b8e5e16348a551eb883615aa8a5c36122961d243b891e98d2a1e0a8e2d1c50e71479e058817ea3cb1494845870d22b50bae8a3873885d30ba428a82eaa36746cc39a509fa13e06128f1c5550aae0ca28f0c3612295477e38f833f22e547760c291dba2aa0df28ecd15306f5475e30e885aa3ab1c3439c4cab899632aa8e9c137228e42423ecc86b0fb1474626283a309ad473e01a80b2a237446c16b47d190de1f428e6c85b0e71472e34c91c6a2db13142b7908b0e1a45b288dd11b0fa147268bf8858902b21bc40a84f8a38f1ca439685c8a38b0b2c09b51c3a30a0df2651c4cb194547062a5917aa37f1c0439c51bd8b1212e429a85a48fd31fac3f4480b90a6202a8ddc0710275)) (q (ReplayFast.packedGroup 6 0x464608e919124ad4f6e1e293daa7df08c413d87470ee14eb617d82f5260603ec5798aaf133a06745d591a1032a281a6edd30305f60bd46ed93aca7db1c8c38f8ab2a7cf4f9c9f793ed1e52094c6b353ef846609241238d6ca7db08ec11e8d82a7cf4f9c74a8d4b04823a029f3d3e71a92093474253eb8466092c1238f56a7d308ec11f8f9ca7cf08dc11a8d4ea7cb3e846c882411e6d49060029240a7c7010c9f0c5ef21f54f7e003801702212636292898ca7bb04548c8922ca7b701c496f53d98a7a165a4c6c51f0a5a26329ebc57309b50fce1ff83f30a2d180630186010a2d2e5e2b784da931f2e5c4c785250a5a14a44b74b978a36148428e896e931f263c2938b96a7ab17bc38a53d3900210d29e8c73924a2147c4c651b18476091c79c4feb9fd64f448d88fdca7a30afc1618eca9fd73bac7f59048a79f045c3869248a79b17ac87d53cb8ade4bb29e4d1ad21054f0608b8136a77b2a849e589f8a6074f249de8ddb85f603ec17a838d07060e440ce819502ee1c4c82993cd1bb63f349e7930327a215bc8f2872327814f465d7834d154d4f3e5518b990a4a1ce4431919501be166a9e6c70d26062a849e5c34d174d414e81290530e1a4ebc15f930315462a845d381170fa60b5a9e4d3bd05ea0e341c18391032a05dc38993c91b8240948298fa90592036c767820f1a294f265578bb7069a281a9e3c1372356165a9e2c51f27871c342b992ec89b30e8c26c51c9a3921d52551c71f0e462a8a9e0c51f15661c3438f92eca77f1ce48ac859492971c7c391894aa77b0bd41aa87492746354c37e83910ed54eee296881f23521cec27b8136a60727e44dd930313fd4ee63a493a30ed61bf46a953b78df6354a9dac53f0a7a427a7f5c2bb1fd54ece05e8e16a75b4eb44ce53b1822e474a9d7c70d13214eb65578bb715e646be90f8349022e0aa439391aea7571c8c90f8349055246be8d78872a7530f34257840ea74f128c2cc53a5868204744338378a74705949a55355a6aa165a9d0c3b3021e453a9bdd37b080d4e7e1d18dc6a73b01bc099533d85ea4cf2934c29d24d14e6e04e801ea733032c23e53978c9644629cac4b10d2e1bb29c9c35927231cbc9bb538fa58211a29c6c6950ed94e2e2a985a4a71312ac37553878c5a08929c2d1c110414e0e16b87d10f414e062558478a6ff354c15a817f26fb005c00480b2a6f700ec8835379873e15aa9bbc6950edd000e40e8002a6eb1dd49b9c35526e31a54858536f85424db61a98394a6d715bc2ca53698d2611d29b3c35b0d3e1dba9b2c51503214d8e0e5910b05d20aac00f536182ba20848779256a55f1c7c95747d38faa1f4c8ae935f90e642228c3c15d06961d0c8c3535d8e3e1ce29adc1cb043d4d6603e8081003d4d5e312862b0b914d568ac9250a6a701bc840535184ea0bc29a7c69f050d206640c87f107494d3631583ad080d4d1e0039346a6971d24194534980de4c94431914502754d1e2bf80af19914bd605e92f508cd4d16117832aa68702f40725341817a060a99fc57f0ad54cf614e8394a6770d648c1876aa5d30574974513d883a15fc22a845302e644f299cc5e907790f5e1eb8516a66f02f494052ffa5fe060a99ac3d501924352999c41f08b54cc68ca8596a65f1be4388532d8e921dc2995d2e702fd4ca6288840ea64f0f3423a53258c261cf21f2c57b09ca138c38083a107c94c8e40f87fb07c94c8602083baa63f159c22c531d808217b41df531b817a061a98cc3c524314c5e1df85e908b14c560c893138182031c00f53118956106c93c530f878a4b22857c4ab215d4c361b08770a6170734032530989fe144c0aa5307883611f2982c5f1220d4c0e39191e4a603202c41352ff89ea119297ec48324314bee1a3815d24ad4be633a92f788d2119c27a92f58a92060a84bc347212d4bce3228668a5e3144423e52ef817a2112976d1d709b54bae07d92d4a5d30d2c91652e780820ef2972c6ff1aa54b8e20d92e18d2e11d296fc115017a04d496ed1a910114b6e04a80b2a51712bc94552d9878a02f440487fb07d54b5e1d080fb09c54b56295870109ce0e8494ad29507cd4b4e2b2845aa5a300ec04352cf8e5e0db43b852cd80a6021a965c115259302f443452c786de4b163a4876aa5871dac3b483390ce2062423392c190161eca046c05b01194a262939288a57f04dc95ec4f70e714aee307840ca57300ec01a84569027204c09952b78a8e1d4a95ac54b0ea94ace116832aa563025c05951c1a1de45fc844d1c121114abe386810523a521be297886ea55b10843448474a5571c7c3a952a986ba412a953c81f0e714a96191856aa5474a0c8a3921aa54305ac0c8529f806e021a94ec03508a94a6e2dc870ea533106c34f8478a50b02bc94248098f6220244345297a506451c928529589ea04ea949d1c70ed14a4601a80b3001e021a947c743251b1c7c3aa52278e02489a239c64d08e61092945c3cd08ed4a2608291a4a50f105485f80cf08c94a1620f8454a507045c09d5281878a119293fc817107146ce30891b2a4fb179c333527b883a15aa435c12f10d549e634b84788c3f187c26b51a58ade469293bc0b508cd49d626c861d10461652939c5b90e21049e093801ea4e3149c2cd51cd8bda0ef238cc41b08e91c4e38c85b10e25459e26d91670c3a13dc8e6526f8a92) (q (ReplayFast.packedGroup 6 0x14603c00f01652ffea568bff048e095461a4bff97e6093c5ff43c1808217a41e04bfb980631741238c3e97f352c45fc4beb8d221a2c2e442ef83960bba5e4cc1d047631725e2cc7918ba09546014bbb835e06b41964831834620c25dccbb90dbe302460181df17912ee65dd8beb17f6079c5dc4bbb980e2eec0f08bc4980f077c0f68c06a96330b41238c48a95f08cc5fb54ad98a230841258bf6a957317460e824318f152a601f9110a94f1794a52c03f0379528e900908a979b528c5e98bd9048e2f32a51d4a317e609345fb54a38492094c61054a182ba48b2a4fc5e50426524e01c81bc840f081ca49549d903620daa4dc58d0b121b643bf54998daa0a92a4bc4030111525630281d89587015c029828293a7274c1d189cc93b72b0c4ed4a678696299aa49c6052923015c0ec5231822a48c2602d491180a2efc0ef8bf2a92352440ee81e3177152465dd81e917d5523e230909ca91b073c10f49b1868a0d0c19f89b0a91716342c4877e934716342c789a30b1a163ca4589a5069628baa45c58d0b1e0cf419f89ae937f0d341a489bea9130134a414ac3868e2b0aa43c6ad290b17d430c478f80a2520a37ac6f50f1d268e50889a3143b0d1450e54838bfa0712a40c095019951fe028947d8bf20712a3dc48f09462932a3cc5990b3614ec2748464a6d7146c9b55477838a51d630c881d0f8151ce02980cca8e317ac336546fa8de39341638ea6a8df0af415d8e2ca4bb02f4247925d030d51b61e2848908c951ae065835e8d1f1a3c1e98474a8d315ec20d84ab0cc60ed422940c381864302a33c3fd0bc600ec1df5343890e4d0aa32c5230b354c8e29486112645518e6c18e9504ae3e72a30d00b1f121acc804545f821a138a67dceb519f6077c783541b8a4a166ca0d8826a86f0f643174cc5998a07ac0f281ef19593316a1b81ed03c23312a2ed45d28be3e8aa1bd4371961517e75282531b255176a2e8ecb049236eaa2ec247049a3572a2dd45b1eaa3b0c1198f9aa8b7516c11a82471d15516e74e823b1e61510ea218e911afa094c7ae5443a886090411d8d5ca887510c7655459a8b23b0411e8db0a8b3090411d8d54a8af3d4c6b982531d1150fea2b943f1ada08fc6a7543f848a50faa2bcdb51d8a08f47ab5455a8aa09041298e8ca8ab35dc11d8d58a8a709148195451a07e3dcc11d8ee0a2871afc8a1544fa89e51447af82411b7d514612182591add513e8118f4f048a36b2a26c14701093a5e7958e9704763e527d3cfa7289a3b341278ebca89b091c12590229f4f3a5c7d382551f29512e1878f6085470a8c17d8394a89303aca23c79f1059511625485a4a88736ec11e8f5ca8833b046d882491f3150fe12b8e84a87b0bec181543b846608e411b8ea71fa2472c6ca54399d4a35741288ee6a86f079c7395435841643daa19c5eb037150c624c84a312f950be233942d8a761652a15c0fb280150a62b88594a84f149c24f80710b3646ac941527fa4fe1862a12c1ab03520882a11c04309cd5086021804709c5507e2be9196a83b0ce433890b0a76b04743918525069a4ed49c2d3850b2d4ec60b2817ea44f207c8d49226a373149424e926523714536298919b229a1c0407d93b0834f068c0d382d8a837214435c54198c461a4437654178f66202c3d88587282d0fb6296861100e204ec31c83eca82f02f41e284f90a821192a0ac69f2161504e2968136a44f14b4913925088c7151c2315227a44e04da9d8c7232761504637d912ea81f344406a8e16a81b0ad49d1540b8e2217b427154098c5a103aa03d09b280e06440b4856707aa11daa03c513025611dca02c423003d500e23d84790a26159c0c854018a6245329ffc64908494ff6298840ea7f700f402084e2a5cb0cac9728324a78f177c110526da38e1dba8e5c03f2799459e3b591cb0ed9414e25786930dd92636293859692971594229456d8a06144c20642fba78e49b417d819d131a15b44a5870d0ade04148b3494b92964f1c17d82f5032a25244ac916d1249252e1c883830ada0bec9e3926d05ea479438d92c512951c562de87148adb0e0c2b6481184f606422b6c71305f606749e3898d24da204417a8391032a15b49de90528adb2a844fc916d15ce05944c888f711f616343a493a321621dac19586510a02141c2888729238e0ad40088017001215b49fd93cf13f2117c05e80cd1c2d15b64c8856d0ae205fc2b58b690872106c9a68b7f010e2d3c247807108b94fee08b872327a3165c412881f235247129e3cba305f62674936856f0a360bd40828aaf022e4f1a936c19d27a22eaa0b3c16724d94fe61198f7e83170d1c08e909702ba1f548ae818aa7a3067417d8995033a4f440ca89fea7a3067417a82fb17322a9c08281150e1a263409b879110ca1c8c9e853f7a2b6165a9fac46f097d4fce24193f1882a119a9e7c69f16fd4eb638091d2a2db425c8b692faa71f471c3b553038aca1db2093c12b024d495e1638eeaa49300d496651d780ce10228d0d1d709ad425e08e9096a2db45743ea4fe1a71e062a6edc35b0edd20460ce82f505f64eb44088aa1131a03ec8b68aa690230bec9d6898d032a376c38982f52606464c07d925710222e6457391a11321204617d881115d61c34154834706b63f82408c56f023a1c3426d88110fa2492484b8958a4af27e44ff93cf1249) (ReplayFast.packedGroup 6 0xe642928115210620948d492130276019c0378a55210f18b486e4a6d879e1832425c5250e71105e412881f082d1d4e3ba91e087331d4c4a485311956453c1d083b107361c042b885250b2e208c400882121de212c53692e929420ce445d839915651a363469376909715f4388932f0df6212a536c1150ae214942cb88252352207c410880721de126409d87390e6e019c279860f27524b2c536484b82ca05fc19480a7067248b42a490868ea72524550854789324a2220bc52526b90e663ba868d2a8902e62b88597104245fc08a8823100243bc2c08499210e42fc2a485470a82105c0c18753102a02e42fa8399109619faaa2c77506b64dda947c34b251d550e4ac88611341550603390dca7230d643ba9390a9c712bca7151f5a3ea0654596553f8e3e2ab2a9ec70d0c3d54ee2928597104a207c8d492bea3eb47d45965539882610caa9bc3a320b5187e24983a30c3e16529fbc71f27ed54d62f78710aa671a7ca98c7710aca54be23c847d079a130aa96c74902ca132c2c6857d0ad6195421280b327f61a7c280932caa5703ec90750e38b1a1d24871832aaa530e8427355278d3e1092a91c04129bd47d650191f50332266a8facba90a4a15c421381152106208441290ef0fa2207c8d491f515561c84907813b173e03eca938aef230e0574a508bb503060ce405a81152a45549e2be816506a201c45ab8531229e46741d89525a65e1c441568328aa47536c05e8a5f17164d3e0e5829d269d47d608a85250e464ed492894af25f60f2c9078bb50e02183c2e78aef00ce03ec1aa93a3054e47d416c8a5f038217e441887c1053a207460282210c320bec1ec857d24d3347c273516f8a66537286ec2f524d13ff6a6f803f006a089a602c52d02761cec033860f0449075e0d6822f045a075a4c6d1ab131929de28085032959272e19891de936304548f747c386820cf453b47ad936230144e547218b0a13dc90946858a6a12b48b7465b8b463ff22edc34510da13b486e41f382ba0cf43d6951a83e3286c24d81150a5a01bc309934929b648c43d087a709e61c8438e90ef100e1f0c42892cb03e207cc35e86bb0346176c32d86851192205c4235521882a02f40c192c108c9547e1989154a38b045438f8345238a545e877917f2a2d547619b829106fd46461a291570a9645ca8bdc117026e46443d0854b22fe45eaa8dc15d067a4772735d06b1cd6135482b51c58fbe47141bc52138ae6484aa8cc109021e007a8e2c52d10b21e848e2486d8e3e0d141be91dd0fbe152c43653d386fa47743f0853f0a924f4aa8bc345251a152c9165153867e454c3ab55159f46168c7cc5513a08a168c81955119f12168c7c950a3867a0454a5090a30c15543e80d85a320155436877917f030e152c946550b8a5a1cea918c52d246154267f885a31ff5541e31186292305541634a836b050d540e74f93e91e653f7e3868b1e98e330cc63686ad18e137c67098de5047637c279fcf3f1ebe3f7c18790229e7f540c7ab830b1e7d540e188830d1fb1540611885af21f553fe1ce84cd0a2d1ae632e86b8a9fb53f47e186d31f9153f636e86d71f7953ee13482650ee153e6a2f8533239a5372a7bc25f04ba0bc26c8cd9109aa34fa7c7cf891be611847c754f58b5e16dc31a54f3823e03e2a78cf971d3209547d754ef82460192985c3d1261553b636891cb044d53ae7cb8fa109aa3912602c33d180953a602980350111539e1b284e123d24cb2a72cf6f1fca0c3c81c51d58a3e475239ec4c50ae61fd239bc73709d61cf2a71c697264d498e1b5872f024a0be4931488d818a42f2445c88b111a007aa70c899113a007aa6fc22d01654686294857307461c348d054dd821a328a38ac5af0e294f0e34b90d28b0b14b408293c28a8716148bf88150a864a3226cc57309b1518630986111259301619d833f13792ee65dc8c04a19f433ca3053ef813a4fbaa6dc52d24194a5e2969296a54714b495154d98c9619a24dfc343137d1e2e2f0878aa89b00dca2654d78c9651c29f4c23327d152be296921a879714b4941439987320f2a8a1c5ff228551162bb94448187108c0615435807250d2942c57f250920fe2c6883ea4eb146c2b79274a80b14bca5747578e860cfc94644638cea118c3ab511f8f6a061a396c47b08f20f54a02468d8e5a1ca48c1868d0ed911ce265911e813f132c2be856b013e11ca8d2c39b0b8616cc2be91a4a9ab1054a3654d39fea366c2188feea9a33db47da82352065533e80c8ff505923adaa66c8e70cba2422a65c70d11f553260b283552695517e2be945ea45f0e6c1cf922ea97714bc2ba9196a8b30e6c2e185b30a6646963889196a0c71d3c2b548f38a3a14a44795061a0c23ecc3549062999714948d24cc5841606f241accc5297620d473d81e91995515ea2c9456a98f0d2ca62c75509ee0612a61c1b1287e0954a2a431d863a15aa9fcd3f91d51424e29c839b073a18b484954c18b1a13341ce94b58e5e52d298dc34b2635517e299945ea97f36046d282391ad552f61cf839d26d152ee6628ce91d3a077c77d54b9841a529aa5bc57d09c552d60928516a967026411854b1895e435aa57c57509c552b60e5835d05e145d608e8182986b14f42a5917497e70efc2294bef97e630d460a824717dd30d611a94ae97e730845f9823b181930761a98d189813)))) (q (q (ReplayFast.packedGroup 6 0xd543a490e32a5a0caa665d56706e606040128ccb132a2ebc29681150e3e1ce49a4881f14b24b5455382f52ae5332e2be816502fe1a8c21391cb0ef2556c6655567aace0dcc0c080252aff2654575852d022a45b49a48aa72afb0bd452c557b8d464ee657593b922da0d645535579aaf20d2c1a38aa8aaf32bb41a68a6eaaef26545758baf0a5a1c7c3a1834b239155d68e5817eaacf0dcc0c080252ace55ce32e829520360e4c7c655678d46109caad8cab2acd250e4a9916d128555c629681150e72216443190ef228a060c09d80d5019e3602ab7c61120cd15062a08994aadb3e1415e8f7caad705943a4832aaad34e8c87181af003d559e35184270986126c80655658df21d3aab1c3d100fa1032ab0c11523a5557e2d785bd0e21557605e8464aab7495c8975559822a555e38f91d2aaab1be43a785af265d554e0298084aa7f1c8ca9f55518bde5292094c72f03960ba41788129056d553e0e982f0aa9b04549a0554b8e5e1dbaaa4c4fd0ad555162c690f5013215ac3a38230aa6b1beca9a53b98afa50a43328747277150a62f385e909cd4ee692b871125e6328c2808770a4af16c42de86649697147c2948b4a999739bc92b90488ea70f442074025804a47d43a98ccb285203ec8bd82d32772550e9da89a0a85300943a98ccb01f645ec9fbd16d12b146ae2419428a0a71dd4829517b823a420c8d59412999726548fa80250ea603ec296917b26ea332c5d753b98eea0d549dc53c58e52354a8bdc753004a03ec08e94130f4243bc840d2fb15d5332e1a6917a8ea700948409545129247d401290812a8a550c07d85710ea61c7c0b2852519960bd49e289910afa165c412881f0e721cec3808889110a24e430b935512e9332e07d85710ea61c7c0b285250b2e209440f817919964f1439c873b0e02185c4ba8889110a4d544c84ccb81f605e40b284990542332c4c8810f02120d4444488851272075e0eb86290c4645e20ebc1cb03ae4fdc10f47538ea62682aa3c0990165550eaa293910ae2550aaa2c52501f6420c4129541a352483aa05c70126ab4d54313862122f14e4e885801ea10326548fa908126ea47d40129081175e2a9c38f81150a5a03ec09b91d30f221c04432873b0c1e4e4c2c28b98a72723fc48082a106a205942be810f02124d545a9923314b20bd40eb53558a62465c1d891790e620f3c0ea86910c19075e53b81cb232e0ba410f82ad0be2075c5f58280a10315043ba9393154d0f6e2f781bc804b00944ff83db004a47d49aa9080a4d315f46559268a6bf179c3875355932a4dd4296811d0e462ebc1a6917b0fa64b5416b881f058a494296ac7b126bd414e3499052a4273d7479c82471d2142fe1ad9024a12f0f5423e5081a2da2baa425c1c118090f6e01283db13fd16062be856a8a8f50d476543db804a265401291f5154e4e442a08baf0e3e161408a852d17320f6c5a98071246604ec52c879105ea219439c8701210115065d78aeb09931c7c4d844c7878a5482249c57d0867502c65143db9956453c1d89212834f027414340b98192007a012c0b9004a24940d39083104a207c92892d513c5069e292854719561c049aa4025817247d401285250ae2165c85f88210fa2425c4ac406b8e46212a012d5410a4a420c41291a9241e0f2c012881f24a252bc391811d10421f440d38823100243bc2b893850b025514249806b07b60f8440a85450a82131c26481830866023c162878905b21eec418554596be4bec3ba9373159555068418825103e494438082d3195650f42929083104a46a4907881f24a215c49c288610eea54f61658ffaa52715f42735053907e414c2b284210c4e4a4aa94c35521614d562b89354a17f14942b89375270a26821ccd4db143502e605c8925017247d41cc85250ae2278c2498595104a207c8d490bf0e724b5629285710926165441291a90ff64b5285fc525217d4b562a380710afa4b5299dc2c71db942fe27b91ba817347d41cc80b912924cec2b889752a8a14942b884930b2a208c400857d084e05940bf80a72a521c0465184e709fe0e8402090bf13121a5c44680b2aa531d4c2928595104a207c9ae89a0a7ef17bca92533b92ea26444dbc5250ae254f205cd1f5136e420c41291a9022a0e64292813b26764e4405c80712106208487793a996be4ba456540b9a10620948d481150a4a04ec03881650afa05fc0539083104a207c2928b5f0e3e1ce439d87012a5202e299dd083104a46a408a852502761c840388b4ea10329dc65149b7873204542b88499210226d60388a8a87330e644928399136a151c655914f07360ec44db87010a4a15c49fb85250ae212648418825103e1ce439b84f70c1e4d4c8409541135d4a1e38f915a936f4cec38845478a8e27e24dac5250ae2126484192891042208c41289b7100e200440f91a90a6232ac8a7870107421ce439b84f709e6183c09d806727524a1c4da518b90d6458a430c721174d0e662b88399231614c4655914f07360ec4909954712b21c44430933b1341551e3808525022a420c410882521de201c40f91a902761ce439b806709e61c7c30793a90e224cec5c9849925954cee39585c50b721dd499d521382ca0d44a92518b8732484c8c59546aa8b25644309544aa8f15c4aa2918712b14f0e25793c2aa8b4e444d0518b8ea626448c589a0a427) (q (ReplayFast.packedGroup 6 0x15e4acd84272b2e1c4c7ef849b18d20c0480685a3203d31a60b287490af21624397836123c21dc419586510b4631a42b590e32a4d2016073879f100945160e883bd07da15e4acd842710ea2cb4180849b0af2566c665c4270cd6332a43ac57902ca1d242c484cb0ad60e7c9d08bbb0a6a1cbc1b0959d0ee2438c195865108490fb61de83ed0d4614d42bc877b0b4a11fc2568115166a2c6c05e887487db0ef48c587211fbe0fb407d9144a3170ef40e88115084e462c95580fb282646a459a92d515014aae9d081650af205fca028cab07624cbc38886fb29be0cb28c5c5350af246940b281150a5a109c8c580fb28261e4443288d1166a2cb438f940b0e71462e29a91a52742132c0b285790b1205fca028cab0762557c99787111776025c2b586f723152bf63cc80e687db556459043bd877a1a8c08a83ed1fbe1c8457e43ed893604541f68b04877b0ef4acc81d1077a1c4c7ef95970ee64784180901ea02715e48095231878a4b2a1dec3bd160a2cd430880710e3e48c2809c17f07d314bc9fd9012877b04542968579084e2cd438f92ab0e023f7ca5d852f165a2c1465183e9092e01c40878a2d027648c41de87a10c1e17a48778807261e568c58d55ad815a3762accd59916094516390852d022a2cd438f873910c6207c8a292d529b604ec5968b1f150228b4033829f03964e84a02862d04420ec487d537b8ee64782955c52d0e72218c8a2813b00e22c1288dc71f232121d633a93f1101a202c3db88750306152c95544c7895a0f3429a937b0d0907c62f485df080d074626395ad2a3e232c4638751022a109c88d872114ea2b9c39784cb0a5e0dacad28aef0536126c0f883ed15964e84ace8ae1017a07446ffd4132352378e3f1951c83a34e840e5836b0e5e162407d940519560ec40e8932f0e22430c3b595a90df6027c2d18dff05d237dc16082091bc556be14d8b56ab5b131ca8f91c515ed56ae3f1837cab531cbc1b58770ab4f1cbc1b59376ab4b1dcc9bb55a3853e12c4ad0c6970dd148de24d80ad0cba10d28a3d231246e1e9a57ecafd228e2c7265cc7730d2612c465c85a4ab3f1cbc3b4559d8e5e15e42c49163079a12b4097886b0b4a430c211856b0eba11d2acdc7732379566608a852d00e2125c09d83ed0f422cb487788070ee64c3c43784b116350fb61f6914707421c04a5d51478a5a01c4308813b228e1cdaacbc7211639131e08a85791582057492d8721166a2c7cacb865d165a1dcc43791bd08fe12c458284c71635565e5608335084e565c596866b0936544aacbc77310de3fec82286c306025656397836b0edd564e1198ecaab23177c317558f823a455aabfc34506822aa2abdc33d2afd55862aa957aa707159c0bf51e98ed647a43b8511b86820454ac383790e46045488d82cb057e4e0ca09511b8e460454928911b2ac11e363c687beab1b0cdc1bb558b8fd25472ac4c35d050d561e391852d0fbe1f8c3e8881f23520b5c92882c5026d56160b1856aab071c046555581ab022aec1a28aecab030cf41a58b28aaff0d04537557d8b6a1714388557b8ad205fa0e8c01103a204bc3c382f2aaef0bacab9c181033d49ce2d69272aae321acac0518ba3161092ab4cff91d730b1c75c546fa8de3ac47e782c11cad555e3868b9eaaa318240ec50638b8616fc1cf9062aa1f16cc2dd862e911b1c34446811d15394bb628f92eca81b11f43658476a773082caa853ab824a0bc288dc2bd22350bae0cc82eaa72701cc49842eb833a0baa982c04726094e3e2f394d8a6571f4c1a682d6a48b100c31b488d8e1a2e6c57293ab15391cee02193cc85d70bac4ca85418e422e62175c19d248a15041b98181004a0bac21389952ae60e0c1c881150a5a23fc4808165111a03ec08481370f421e44877917f10ca4cac39d85b10b7a1d2c9c78bae911b1c042be84e7111a4d26020817ea6570e441c1873b175e4784a06473b8e3e422439d8aa70c2655f22a0c373030200942a0838d2ae649162138373030200948e9c6a30cd5444607982b68a8344441b98181004a109c2a08aeb093655cc1c8838323a645b455351d38d461cbc17a876f14b21a7c14c9244a2230dcc0c0802505d61c0421391d30722444292bc57d09ce32aca14932aa2231a8c92b8aeb0a8255ec087810922da0adc5538feb05ea44428e9c3730302009421386a3132a15045759257277245b40848aa7056e0d6417481cb03a62964a26806f05323382719cebb1e9a08ec7fd488d8e0215f42738cab24d20ef45a985e30c2238ca175c19d111904e629682eb027147368218fc7048e3b92809c52f234e4734a024ccb8cba543a4a1d0191f221acc809488d911a332c07d8373030200944ca852d022a4d24ab08a590e460bd4553488d911a05946658109021e03ec1b98181004a15f42658901132a14b408a894306aa55a49a491d314b21c6c391910b154d250e08a9557175d22361b98181004a55fcabb8ccb0212043c1b98181004a22344ca852d022a4d2414e8a58911b0dcc0c0802501f605dc4468943022a474c3918aa6911b0d6439788ff132a2bac296811502ba126c9a4957114b213cc9c981cb2a420bc45c285130d3e223209cc52d022a04e2ac0c3d108e54e4e0e582e9056e170c37e9392aacf091c773555b8c9608c2a96c2bb1d71332eab3857d02ca05fc26584271996) (ReplayFast.packedGroup 6 0x496c58855b180a6007aacec115023a2522accd3d92519565e50793b514b14c5e98b8454aaf70d0408e91dc85270a4c1468a5eaaef154c8595505839654128f4c72f06d647a2ab8c5011945545e1da84e6a9bb1d24542540b81f64eea9dfc7e906f54d2614d837aa66f057498d5319816a061a977c09708491ed63da8184997332e434984b10aa6155423a85110ed14af62409318a54f1a6cad451ff83961cbc1b582f0a10314941a2871f022a545c61a88212102427a8f7c6170e6d47461d5945ea2a314142b550db86ca4e8a85bd3a12ae254623eac723023a1f52847c41d045e195a3eac2d70faa46548ae908ea12b48d442c886321de4654847d08f210314fc2cb4f878e26398e2b28555265e0ed42f38452972b466c1d59259080d2de629293be969747849538782950b1a54ad44a67a3fe21924b5c491094225aa4c2c97109162612528c4ed257921d619e909890b70a5c1be46998d824cb22edc52527490fb6854915087630d3453342eb882a1a620f9c1f303360fb20f9c3ed150a07cc97782eb0e460d045a58b5285d7474455341f387da2a1486d83ed150a21d42ed885b03e64bbc1f682eb154e0a4408e83410e460d943a4816506fa1f7c3f187d1103e0b5c39b82a70c1e0cbc0d6822f1202539c8e38a5917320ec484a4875a5de0a4428f81f325de4cdc553485b83e64bbc14b885b2af60df43ef90ef21022a9a42dc3ed10b61c048b78b990e1a216e0ed82eb03e60bfc2ed83ed0a724bbc1b2885b06822a9a42dc29703b6398c8008fff1f0e4cb437b82a50a221b8c36f87130e220ec420341f38bb60fb48e8870122de07cc3868a5083e70fb48e8870122de21d42ed92ef052e47bc57290b703e602d405e861316f2216c8fb8b94a3df1c348e8c87521b74bbc37e8aea94a3498c5284e63852e0df486d87e309da13a473150db852e0df486d87e309ee13cc731c81f25561cdc309885a911b398c2b548758bb61cbc2ed82eb29cd216e34a869f1701176e42d85db15da4bbc1f688750bb6216c57692ef173621ce38686fc8bb7216c1f688730e0245bc2ed888c90e74bbc42d887315d52d2e294829121b5216e5d785db02ca502c1f6885b150b1c048b78c6890b74bbc1a2871f07da109c8f78b4b0e72216442d881f22fe187496a8755153a2a1429e91d0a3df517ca7c857d021a4d226fecd9319de033c6fe515786ba072c14f82868bb70fb48ab92ef2816109c5a985db14b247bc63445db852e185c2ed540b87da14e4a058baf22af4bbc19b9156a8171c04a6e8c68a55702f420a92aaa5df0bac59352a78efa1b2c8f9c72f06c24cb28f7c57d0a660434a7c90c72341469e2f483b8a343049417c8154a2af0d1438f919106f213b495387e2a18b049404182f9218931a63868b9890eb14cca6e87010df910a621486bc8dfb057419e83310dfa13b48ab4805882a02f434c46fd867a0574198909922ae21d43f1465b8e3e4bba1f6c2eb07da55da231c1cb04410fb60e886fd07da266c14d84630cb626442b98c691312105405e849b015a201491b4c698536126c8d089590e921a7cad48949015a197463451a1853607cc85b8611016a47cc4ba465b88c61bf40e883ed0cb615e44cd8989017a132c14d8589084e42dc4ac81650e9215ac1b28e62a16f057419e8331223d196e29784cb08c61bf40e883ed13360a6c44288890cb64e84ace8949068204741be91dd0fc214fc2a48801246d196e23186fd03a20fb44cd829b093625d430881f312b21d2434f95a906ca252418090b10682196a231c6fd03a20fb44cd829b093626843bd8462a02714d425685a488c70d148a9886d08c6256408e904b06ba2522231c34506fa176c43687df0c2213d4403917f12ea118c256898890e71c7c3ab91ef10e613b495343ed8dfa0744a058959231626841f6871f068a26448ea91a110b225d48bf950d0eb202d405e8671216e26221f6c52f03a21bf4442888913420d148098701234e0fb44c480bd2ab35434a93c7df2a39404e37e81d113420d1438f940b12b2109c8098989082a02f4a8688590e7213b427492ab83124b0434c501382ca2214444901307da4aaa809c88511120fb4809540ba2da272c4a489a127a71cbc1b595a4a6e3184c39b53378e460d0486dd0db0e71398e3a490e31b3b0cac665c655084931a61a0811d27a5317e208856a90eb13dc95346fd83a2259234cc48708c90fb6084810f09621a5c39680c9018a54621dec497082a4cda1bac71f108907461ba849b03a20c0437e41d1877a0dd414d849b03a20fb43a481650af21624213872f06c247843b886990d3e0cac11682630b461094614856a86eb0ef42bc83ed06ea566c0e8858910ea1d24213830106ca31a426593a1256202b47318d9c90eb15e4acd842710ea31a21bac3ed077a074462f83748dfb1a8c66543758e9205942bc8589084e0d948c593a306ea4dfc37e87709cc70d045554c5fa3c21dcc3a4872f06c21dc40b285790b12109c1bac7490656194434f822d04c612f473184250ad630a462f8375188d462e3b9914586ca4dc2893c52f234d30e66298c39049e31ca634c721173d218629a83cd095a10221f6c3bd238a0ef40e883ed18d221826ffc39d224d31a621392ab01f604546ff43ed83a20ef41f691c510c10fb608a8165084e404c07d8dfe877b45140e883bd07da))) (q (ReplayFast.packedGroup 6 0x161c1f9834f06b205741e394310b362084411882d104e43bc3cf885125f620cc1ad8981129215c434f95a90e5e1cfca98876f016a0e440c1811309de47fc3fa89390532184c21480e690670dcc0c0802512f90f1e1ac815d069e0fcc0cc8591022a20cc97d94a103060ce4af49085104a46a408a94db016a0f1c507869f053a0a14a98851121ea11f21e3c0b5078d1ae614a86b8906743bc4109083210a2dc21e3c72f2a650d660cc89590b2206641f983c7069e04548428821104620948778801103e46a44199251118a02d453a8359269e0e62462c115030614fc2a4923715ad20ce2c8819907e60f1c8428825235220843e8834f022a2b5c1cc8833016a0d6c34f829d050e07040e58a750e4645ec16282d890670fcc2c88199078e2b5c2b89085022a208c400882121de060c2a492368fb749a442043c786e606041e3434f87e606641b985250b22060425f834f02ba1f6c0128b6312fa123c05e811524bd1f6e0ae81990a4a128c2cd8821104a43bc8d487db13124bfc4c047dba5f6057408a94db030602f45278a9b053a0bd4339c13b01aa3e221a7c3730b2206041a783c7804a2b4a1a7c5250946166c41291a91042201c877875106e62b844ac8ad7017a4bfc20a92cb29aa119c08a85710312056c0ac84f307920f1c565867316f2231446485250e020d3c5738cab01f64f2235dc07123650fce49a819907e61aec34f8a971066253c30887db127a1c8c8dc46bd852a1af23edc199129e0d6c397876f07220e4c3ed8929011618dc14c807319d120ce0cc893507e61aec34f8a970a4a128c2cd8825235204541cc8acb284e29d417a87db86b604a6ad4874502511aee29284a30b3620948d48821100e43bc3a8837312b2045457080bd25964c3c97a8183031213cc1e483c7159619cc29f815b02b22de446288c90e02466c573834f8e121c0c419926b0fb601b41e5834e87e70d6c29289350946166c41291a9104243bc2bf815d07e604540c180b50d76106c34f847d0a2214143b8876f0ad20e4c14295452a5605fa35dc5250946166c41090ef02ba0fcc08a8183017a4bec54d85250946166c41090ef02ba0fcc08a8183017a02d441291a929b60d6c4138851149e1aec30790dd00ce04ea35dc29d03960a1c33882950d752516927817e87e71494251859b104243bc97d819912920fcc34f8a97083605741ad85250946166c41287fb104243bc0cc872f0ede0e441c98a17030602d423e82870786072c4a24a178946149408984f523fe2516a3089752c0a24e21f9c3f30332262429284a30b36208440390ef261e13dc8dc43f38a4a128c2cd882121de4bec0cc894902ba1494251859b104243bc0cc83f3030602f44c443f3833225d40cc898906b61cbc08984f50a4a128c2cd8821100e16340cc8181017a11a433895a90ede15841c8839323fe0bc417681d3142e24e414c894507e637da50bc0cd12ab005c85449458532184c6fc4935926a123c24f8b8b0d3e2a5c5ab4935833214942cd88252352251449a8955022a06644aa94db142e0d6c34f829d152e2b1ca13960314e124d6292859b104243bc97d8945104a46a43fd8aab0d3e2a5c1ad815d08360664397876f07220e4c49a811529b6060c05a82870396297a49ac69f12e251a40c180b508fa0a1c1e181cb126951a608984f523fe24d6a348934ac0b01cc1f54a978836129c99349458a4a166c41291a91042201c8778199128a1cbc1ac8a9712aa2b7408a94db25ea285c338876f0726580e39781cb050e4fbe9f78280952f14942cd899b02ba20848778115030602f45c54945904243bc577815d25f62514aa68a96a67b0d5c99e560180e203a2affc0bd091e045429292ff03062dcc3d890ef285a46a441083c526d62d645d095fdaa565002a16c7b321de202c410942d08c957ee2c5868f236951a6039861707d54bfe24785710b2a2084877880725fd317ea348c5eabf312ac20d868f0b160f3495691b50cc60eb485751b58b9210448da541d817a43bc4038189283a4bd297fc415017a4bfa829c69320a620fc1c39302abef02d493c55f38afe57caafac57f08fe123c24f8b9316be106caf9c3ab280205dc22a4b95896a2e526edd3690a22376aa17c7b321de202c410942eabdf123c24f8a9b2bde2a2a6edc6931bb54da620d84ab26d157c62478ae0abdf106c41f55ed8afe135c26d83a101f64e0e9c18454abd718842054a9195224ed45b955e986e606040128b70abcf1594ad4480f824a14cc1da85170e56203aaf2c70124694ace0b692b3003d486e309921aa2ef0d748bb55e38ade0414386953aabc317a488355df82ca2eeaaeed0f70376043c273558983965622986c72f2619576e1999348abb312742cd498da7ba483c29f898cabaf1f743e04a1d867a2872915c61124554bf61e294651042201c97e55d583e62902998d3310fcd574e02190f6ab331494acc55d1823a0d040c455998fbe1f9c8bf91952b31573e0d781ab05e51f0e1a287c2959b0cf41a28acc92d307cc4b455cd83c65222ae5d5191955572641690958fd221d23eac52506824e9484a82bf0fa9571e05a90b8ab8b06bc0d68324ab870f1424083e6ab8316440f955bf8bd2179c8cb55bd901a1edc0c155bb8bd2199aadcc5b70ccd493e2bf8567249e430aadbc5c10ccd56d632c94bf048a094479355b3956a) (q (ReplayFast.packedGroup 6 0x72c0eb82ab05d1040e062834f10c60d44ae281150e3e14940b2857f0ea2040c0ad8159073203eca0086b9168e123c2cd8825103e46a4a6d88de82b714948d285310d7223720acc1650afe045429283990d7224d490789b5168d040e1a780c510c605942bf95e3022a1c7c29288f711f223d447d86b9169e57e45bf848f017a166c410882521de201c40f91a906b2060c4348739241e17ec33b815b02b20f243858705020649aa543c41b2701218e08a871f24b6218c29286b9126a2b2a431c75110c50e66265858b083612ac3478c5e869f0e640cc834f134129c62c591ea869f03140cc8775069e4dcc9fb8948942f3fec80d82431e990e661cc859103320dcc0c080c50d4600945bb8399142d297e20d94e2942f0454292893d104a578c8d486b9241e2e9ca158b5e941f162c20d84ab0d1e42bc3318661236924f6845859b2bea2e9a1ccc0c50eea04542c8819906e6060435180250d2a0d6c15093770eda24f43a387752a522b5c46388cb0732471ca8386630dcd24f6062834f022a16440cc837303021a8c0128525127a1ae41ad877526ee1ca4288850105420e54a1e916d172a2a2a49ec5251526509c49e43998eea376c292839915c226d68d4848f24c124f60ae877511ce23945498b3f068e414c92e8b64869f4e44062c199018a266c2c8819906e606040628025069e149408a893d2a7e2a444da93b52bc61ae454f8935150d26d6556942716b24534af18ba0927b0664062834f127a045438f85910ef257a499e8a5f00de48cc91f8b57126a2e7a49ec1150b2206641b98181018a00941a7852516e6578c5d086b916b2466ca0086bb0e0203ec5c6953b0a7e57fa35dc41b094e57ca35cc49f00e2499a062c6b9069e066406284a30a4a166c35d871f069e1ae4412881f0332164449e4943817a4be249ec779267a47ec49c46bb869e1ae40cc89a08d7304541a785250d7224f48428825103e46a409d920f01f61aec38f93b50e721c0465589b48d77421441291a90a4a0454251881f0afa1fec35d8b5f0afa14c49138ab2927b1ae41a781990a4a1644a1e9085104a207c8d495e3241e2a8c39c82cb118b1de47fd46b9822a0d3c2928591118a15f435c84a3210a209440f87fb2352536c35d920f01f6237c49e871f0e721c0416682cb195649a42618ec0927b0d445af81651956453c470c5ed2a49237e0b2857d01f605fca0080b1015e237c38f87390e020b3416584e7076a110c87d8ec091bf0d4451f88e111be0bd49b1829d03961c6c60246bb80e21aec97581348d73045484288252352536c40f882121de15f429288c90276483c033893d0e6e183c86e86b8927b03ec3808cab275124d6a00919b01f64eb2464c5250c22576424e882528164872462c115069e421441291a929b616443bc95e3267a2952431c1152bc62b9c92d8ba6818b550c4a440b9818a02e2425cffb203620ce12a8eba8fb715fc3ed47f5887215aa3edc56702e6116a35cc11507324ba4532467383aa0a1a277c619074a10a63f7883887e74e8c1568749261a1cbc2bf816506562eec2c684cb21c615ac1cf827505e2140c097951909250d6624792f4869f0d3c3a481650b1a066429283591336128c2cd8823104a209c400881f10a20fcc4c085710852252490d8939053a19ac14a92370cba02b42098d8d186605ec2b544298e9210a498643f38a4a128c2cd8825103e208440390ef03320fcc4a492350e46066438093af2372466c4ba43f383321d2498686710d3e26241e3c0bd25ed0d661a781650e9216340cc859106b257a48428823104a200440f83c707e6494454985712bc62a84265857d0ad6104c91b44298ce21ae21f9c3c7022a16440cc834f06b257a484288252352536c40f88210fa20d549d182a70e921494380920f01f6578c21483f3072654f2214c199072250f4ab8876a87e703ec38087db14aa2a84391884b05b10f1e08a859103320d3c1ac95e9210a20948d494db0ff6207c25181650e920d5419593a31776163429291e1261a0ab41c883930ca20f1c35d95e307e6132c2be809f21c615ac212846b0ce638121f9ca5511f62d3c38992bf26ae0fca1e3c749261a0454907813b05963fc47c293f501aa380a1acc115069e0d641e384291556509c9288b5710c645348ca908b173d10a61a787490a4a4c34338869f1716123c05e942f25ea4c042cd43c7869e0d641e38aab284e2d5c8a69556878f1c041a783590e9214942c891e1261a555c1c8869f23362e2c2608b57091e0f147f8807105964b7a1acc1650a4a128c8428825105a207c8d4879f06b249441e3952b0fe90f1e29284a3210a209440f87fb06b21aec08a91a929b6208440390ef0afe05943a483551776163439791e1261a0e4433892f52bc64f3c26590e30ad60e7c20d8a4f168e42dc1e34359822a421441291a929b620b43cf881f10421f44251857f06aa4e8c153874902ca16340cc85250e0213bc90780fb02fe1fd439182d90382578c1ac84cb08510d66a1e835914a91fd62bf817f014e0a5407380eb016a02f44da90b9153513be3809085104a46a4410880721de128c2bf811502ca1d242c68525261a19c497a84ef0996466c2b5841b23762d1a277c69f2bc62dfa214d12d09cd0fce4a18ff929ae3ae21e3c57f02ca2eec0bf80b1015e4d8a1acc29d18090d3e0cc85250b22) (ReplayFast.packedGroup 6 0xf942c880250efa0f9c20b86fd15ed105e389857f02ca2d7c25a90711226244424795f917250f9e292871f068a0f9c20b8821250e45fca868759016a19c454380bd0939105e24f859a87cf149438f834507ce165c845859b0a7e14f45a7848f0eaa2dfc43b841b0e564a2a1f3c3450a4a1c7c410882522fe543440f928d0eae1d6405a854b0ce22a1c1f384b50e72105c24e8461255112763868b7e882f02f457043e7a4ba2d1a1f2c71b07ca45bc38091d10a4a0f9c20b849d2bb22ed224ed1d122de1c04a2f83a107ce20945da849d2645105e8e8916f0e022d7c1f3c525082e166c24f84a316ad0f9638d80630a4a211449e80630e3604348e8916f28be0e6c062884516be0edc29984cb0afe20b43f483e70c820f94434858b083612ac22c86612aca15ac0b181610926171400f83d5101d0f96a2f83a1021a0f92320c3e7105a1fa4031871b23a221145af8591004a1df40b9864110d2162c08c486990ea2b8a1f3c0630e3604348e8945f073603144228b5f074214cc2bf8165092617141cc8b9307cb20943fd85330a4a12241e283e507ce185c03391a114c9218e1ae88628c831224320486382ca517c470916e908b45bc38085250e3e0d1420b85970a7a4722395d15d2631135e38684d685df0d141bc40638a4a018c2cd908b004a0bbc38d44db891e2bea177cb1f093e1fd20c2c49f09462c020adc45b08ae106c2604157a0863d6c11c8fa080c721a426d871b104a207c411861d1042201c87780c50afe0094292859102b60bbc03187131fbe2c7c2b784d7172e0e84af6872b01f605fc3c186d70fb5018e397858d024a15fc265916f0a66517c0869459076a0edc38084930a2e4cbc2e286fb108a055c8618063030921161e1872f0b1a04942b594f30826107c20d801f108a018c0ae818585e60ce4528818485df21a426d871b104a207c411861d104245fc06280250a4a16443be82ef0e263f7c431873789ae1cae39b901f07c2053469442efa2de14cc0868701092647bc39586fb05de28449478a2e85df049417c82ee82b7136c38d88250ff6207c06280250a4a05cc441858d02323f7c24f815b264a498c5164119a2de517c1da932f0231220e012817310d21c6c2c8877d11061c4c7ef9049110f0cd45604883815e45bca2f955f2aaa113c11894ab023121a606280250b22452c01284db0e36209440f80c510d21c4c7ef91ef145a0be42c8877d203d21a6092916f0a66043438084930e5647bc51682f92959218e590928f1571211655b80bd091e119226dc71b104a207c411861d1042201c87780c5004a14943fa8fdf160a2c7c29c856f09ae136c1d080fb218a28b49b891e514a21cdc59684f30c1e52c458d80bd091e21a23fad45f07562c1238dc0250b2255ca382c935163d056e5969263145a185c039920307d6056c58d43e58ff6207c29983e482b70f0c9b44159883611e2062c15b0faa031429281590bf7128c2cd415983021644012819f02b61494412881f02b103160ad93b50e4603142bf802503022cbc2c6916d23ca2af458e81650e92132c2b5841b162e14942c8819f22de123c380915b0b350f2608a9412869f0a6c25192010b35056e01280c50b221e0c2fd8181033e149455584a30b36209440f870502b615a40b2834f0792140438d872909261c2c39c4705821a0524389870b203d056e55584a30b221e0c2bf870502fe1904389870b02b64122382caab094615fc0bf85250b3620848bf857f0c821c4c38587050e7e1d24559834525191c2e3868aa08e0b31fc63e87f520e119062bf84cb28be45bc1da8443087a4cbc635856a8bf7009454044d78ade135a20cc41b22a211f21e4c4a30b3620b43f4876b0672576c53a434f8b221e0c0c087c306e240940adc33314e9031601285910302067c06287d5018a14942c8815b0e364fb4af7859b29ce20b484a8a7482b714948f28aa122de0434a00870115161ce424f9264818b15fc2928a8111a2040c469811d0e4647940b28b1f22de0434a0083990e022c140628b1b246a02f41e2881f1011056609c95e522dd04e67ef9234823315fc265912d28bd040e540916d158103164688b050732122458d40258b2206041b98199018a1a8c01281030232260208dc1d505010466081834f018a066408c871f0a4a25640ae834b108a497405a9311131104660cc80c5069e040c09c871f02b60f2408c811b09ea0d44ae281650afe1c7c2928887110622241cc8989091e02f42cd8821104a201c40f87fb08ca11a432084190cf21ce4380870b0e0a466c93589750042480c0ac893882b70664062834f020604e41a8871f02b60f268f2899082b757140b2857f0a4a22241cc8989091e166c41090ef100e4b2498783c312ea466c2988b950b62549209cd3b51291040e1a78199018a040c08a925b0b220dcc0c086a3004a2b5c2c8837303021a8c01281392bc62da209cc1150e3e056c1a895c502ca15f42fd80fb079201bc91981390e022cfc47393548bf71c7c29283c929b648cc3c888650e72560c59f43c98afa059429286b911ce291c59f93a102b1056e9da8a92820715fc1a780c510c60594081815b022a4ed42928591117622f41cc8a9b091e02f42cd8821104a43bc40391a9261e21a4a6d8a8b0786565c25a83ab0a62075e316840682b74ed4af18aa082b30bd41a882a12b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x166a1acc365265904de08a81370e9215fc0b2858d099615ac20d84131572018c2c88181033e0d549d18bb1118a2e3c2518821017a43bc403941d06b251b41c8867116b60fcc99693c528012ae609b859103024dd40cf4ab7950a2aba433c3450fbe1f9c433917f232a4f642784aad84a2353a4a1c0631332128c4cf85910ef221a441090ef100e45fc4a19089130e251c35d933d12e624dc31b808b00e618546924137826e28d254fc8210b3128d6031899c8e6f46b4842469d80e228d209bc7370d3a03ec293811500c604dc8d48825118b42145d8469d8d3a1cdc08a81650afe018c0bf8a9f0a4e2e94462810523592a7e05394010a4e2d745d9849f00e2576414a94488d3b1cdc0b2857f00c605fc053869d0a4e04544628821104a20b4877880723521e7c09b8105173a1ae42518295169a250c07395c716f92316845859b09462e7234ec1810b22067c2bf816502fe02c455180630b221a744628a9f155a0e341c889b5936a3e8a556cffb1d620e4c1258f84953f0b1c127898d931a0e341c88ea4931b3aec1c98e92918b263446284e7089e533c1c89044918b132c4628391208a317454f498d85960b1c4c684e7089e3b924c6c4cb131a0e447738c03153f50a454f498d8ef23aea34ec5270b222634907833923525714412859b08fe123c3bc869c95474f84a8b90fa953f4cbc8994a2f873e0e6c22d469d899615fc0b2817f016228bc548858b083615ac3a58e630926139c27f83b50e321a741cd84109523128c5c44a659a6e036c6fb4a2f9cda40e447c82cb27c241c239bc1810b22067c29381650afe018c1a982a12b8a1cdc5178b8f091e166c42f886314c2019c03890dd0c5a2d6a517cbb710ee2aba508c6b9168926d61258eca927b01c451d493589a2133c15a48f9a67640e247ac5272749238620d909691bf15bc5d148838eea4e3243bc527022a0d343939385186a14fc84f48758e4e427a439c57f026a03ec0bf80a7052a03aa434c75909462662431c1152475217e05e848f104243bc08a885f0a7e060a42fc11526a521163a686890e55203e40390ef017a06240c384f524dd1f5608a81888e6f1a5c39b872a8eb3166c293899c8e6f159425587190d1e0e74208866308a6178c374472b8b16106c25591510e311c6e40390ef1512251c9188a988ce71cbc1b595cf254d18768c2859a87db0d74339917887cb091c76e42938a260bc209cd00707c2405208dc53929810466313871a820700fcaa3406380c600942c8810301f60a4c08d8119021a05241f283ed0a4a1d6441687e90e2616443be88750e56407a08cc5250232165c2b8813913010466ae481188237040c07d8063004a046a149c10301f6018c012859105261874086814907ca0fb42c8877d06ba1cda3acc597211615c45b447378e26407c800870d068a2e9a30ec5250b221f5430e8981129215c42cb882d0fd21cdc8a589a08e6f0cdc177461d8b2204548409413235220948418a9322962dda149c0fb023714941498b0f1046209430e91a90e6e2594086811b27ae2c7a39bc525241d04e6a8f8ad682371c048b78fde820706042c88025033e018c292810302720f9409292630e5e47a4a7385610e8a046c39b85710b2e2084412882d21de201c40f87fb0fd221d450d8ae70932217c38691e515962944279853922c64b24570473795ae21cc5b443e58a4a1f5439b8a928273040c09c83e50a4a1cde2b8870b8b2e562c41643e596ee1c7c4e591e515ae218c5b441398a4a4fb41f284990b36209440f87d50e721c048b7870a820714942c88293104245fc09c830902ba1cdc587810325fe1cbc1b591e9163615943a2869f02361dbc58f8783136e20fc5824737a51e2cd209cc5250526209440f85910e6e2b04a73872f0e522a0408d81388e6f14941498825103e2cd438f873723ca2c7a39bd1bf22dd1c6e31085c889af0d041be43e595264ed45bb42938b2e15c45874119904a46a41e48958818b107c052406380c6046406281810b2200940cf83e524c60dac8f485690e8a0fb419e95c9211615fc0bf811b0162295419890f703663af208cc1810b2200940cf83e5018a149408c908b0b3611fc39794e723d22b9c731916e823303141f280250b2204640c0819f00c60fb42c891e90e8a046c389878324c647841528ae70e1a0a4c7e64119818a06042c88025033e0f9408c83ed820e05241b583ed23d10466411861d03021644012819f018a04641f2411b8a66124a08cc59123d215a42b28561024a1cbc1b595cf0d2a569ca73858d0afe06040bf80af0232551457384d707421c6c36b86d902360a1400a94bd01991c6e22990af0dc60a0414281d30199135e29284d682371a54ad3836b0cc61b6408d46fd899a4de2320c2411e71127608a951a8237046c8c143e78522039a1f2c3e50e36018c06280250b221df41f3849d0c82209440f8713174e2ed4386901f26e20be4532449d8afe149438f8345082e20848bf950d251a1d5c3ac80b50e7e19c437e95570cea12742c5841b08fa14142b581650e571c3457346fd8a4a1c7c8ad8417a116166c2518b9e87cf1644012877d07ca018c06283e70dfa105c29283e5018a018c38d8591004a1df41f38641104a207c411861d0e261cdc5d3441787ca03140318591004a1df41f384170dfb1c345d34641a1162e9a20bc0c500c6) (ReplayFast.packedGroup 6 0x1aac7dd4b978d5e1ab48334b958df60aca5c6c5cd0bf20f8c358861896fb17444188b4d874a2d0e3f787ba9433053404248e98bba1fbc4744a1189860674580488d94322842276c7490b1a22321f5c4ed09ea0faa0d3c1a704612cce0b587492156467a591c65304612b8e7e9952d1ff1105e24784169573163c0af86fc956f2ab48c08756955b14942cd4467900e45fc2334a998af21692548c64b0c8e0caa53fce931d6a079473a4a19943229fc12382491b6929fe50c8d8d04a6518a50cc25504ae092c6c14a11942228646a5825928c528661278aac94233a7c6ac824d1d890f5e30483d685b71c9c16d49998ae212642cc498f8996133c38b4469893e5802233c46908ce13cc95b472b8bbe18d229dc48f078e2084395853a91f31d243b448eb8bc249cc31a48e9820a0e9a055c3970f761fbc3c480ab0749237e11885bd056d220e01185cd086221d61f083a4830b061457f84a116451a4e72b8e5d059238b2272c33d02ba1494851922d093a43bc0709242830f057419e8186825304a4272819921161a4a3fac0c911c104a60948199105a1e7c41090ef09d204dc0318591157e4bec53f87f50e5e1a7c931836b152e1dbc5158b03093e1e0c54380b511051fd609b8063157e1c6c5994129904243bc2748135026e018c2c88181033e13943fa92fb06b6263c4a389990e5e1a7c9b38a9707260e444b98129126e022c31b829900e648523fac135026e018c4ab4693958e1fd458f43c7900e43bc1e3453b8b32166c29d869289d3018c274848f171d13a60318b8f09d22adc43a819900c60cf4598488380e60a3c07444e9901e20842744875946a04d6098813490e750f418047c380fa4c2a3d6c7c30f59218e1ad888289b3147426c478b8d8e1e2a42fc52727a11fe6874937e8eb3122ca0b451f8a3e4f2a35dc4810ff1105e251849f1685060eadd8454826b149c08a84e5030216440cf8ab702ba04d43ac86bb2172263c05a818321de208420b4759826a2adc031875910be218c2478a9090c743bc41087b12352149c92a95fd11bd217e03184e5156e217c3ac90ef10421ec48d481350a4e04540c08591033e12d44318595091e23ac474835b11061a5415093770e8e1bac33191c690c7149c46f890d11f11d660ae81150eb1217e55b815d022a13940c08591033e018c3ba885f104243bc3acc183017a2e3a09acab70a4e045427281810b22067c031875910c6263c54c88730f6243bc8d4882124aa237c5ad8071026a03ec1ad869f0eda1dbc3a28501092521ce20d815d022a52840c18339016a2862431c15d0a4e04544318183017a2842431cb8f0a4e21d45ad4759956e057408a84e5030216440cf806307160e441c9877515321d6441090ef25f6060c05a80bd10e6218a54cc4a3093e2d52439c38b0a4e1d64412882d23521e7c54c8aaf0d3e4d3cad4856910e601c40378a3a95331dd429386b916a9218e2c884c1168a2a4454c80710e5e1174045910b0396218c04382870bfe564495c4ab7826e2ac60318af294331a7c509d2f10edd263e3ba8dda9287022c22e48f987564e84a008531250a03ec0848dff23ae04d243ac49f017a23e2434c06f1425218e1ab829d26b643748858039010d217e29390850b36123c5c4471b82ba45fc8778743298d1396272813700c6237c5799187176d1396031813709ca1c6c5c786bb10be20844348ac7210a2d5242fc063026e139438d8b8f0d7643bc43185230b2206040cf8943022a1ae238dc48f0eb220848778ab715e5139609b80630e36106c25584e529c6237c2c8898f0b2e20848778a1915e5139638d80630d76217c38d86bb026e018c431849f09c9218e5ae897325d22b22272c063026e1c6c35d84ab08361d6441291a910c6139407d8875143357dc0ae818703060d2c558487592ae21d408a8527026913962558e6309ca13fc97148638996106c255857f14e2058c0b9845508b20edc3308231279a515a42fd0ef10422b1c5ad471b830216440cf813700c61c6c5c7848f0eb220848778ab712ae149c431885f00ce21d48438a18956f02f40ae931b03062ac608a899e90eb2b2403889568e3704dc0318b8f091e1d6441090ef0e36237c43a918725f62ac243ac95714e621dc57a471b80c62e3c09b88750a92104c38d84b52be51c6e05e848f0eb2208487791750e3521d605e848f0eb2208487788072aba13d40c1815d15e5211608e887489d302f42478ab90b3614fc29d84e9030e4b04aae469389da1a4a395c53f0b311a4e05e95bd08cd062634f8358826f2114031813703321a4c3a4858d02ca15fc2c8878323c22ec45988aaf09462df408e8341104243bc5718189171e02d434f84188d27211409b819900c615fc0b287490d262e3c598848f169a0d0455b46938d261caa422c1370332018c4228bb717622cc4251829b068a470c5bed08b28ca2e8c8e88b5a96434efc4164a9fa3822a7a422c063108a2eda47cc3c5285921165be8b2102ca15fc031890f121a2e3c20d84ab108a0e64afc8a0f2bf62e8c5ad83a10be2127c47c927496fb04dc0cc80631662123c1a28b4d95722b8c46f882123a251945ad4b21826e06642c8877c95c7123c4074ac7893e519255cc48f0b32203c41048c58dba1b4422b413780c6267429381371572018c20b8ba3104a0414aa0413780c604dc4ce43f3a35a)) (q (ReplayFast.packedGroup 6 0x442c83c48c99212243c2be88c928b22222464c57d1202232446e452391ba0a144698197033623b496e88f3111222748c787b30f3a04540ae833d091601c405e8fe121464b6407486ad120d0a16476828511ba066c444928b0913065c44e428591ba240414288ed084e12ec29191ab1042201c20a8489078a003400a955d113a064c04392c508b922e60968812850b239c47688d31202122414292ec86f70dac397829f22e90a1619983090b7e006c11888ed0912148c2cd8825105a1fec3f49099050a0a2c14f92f706f6569c19d88b92406228a142c8ed0912148c2cd882d0f3e1a5400d8015050a02d4066819325e9426619c9098a5ef1b8c36c92b4a5eb22241488468a5db0c243be83330b7e006c118857f0736133462e8f5d2072418c0b987db1b761b6c11b8fa2a5d73d747d1823920894ba62bd9458a5c7021420452dfa80a4f8ca5d52dd8a5e46920ebc39b073a14d425c81d6a597057408a95208c3f146c30f52c5911201c446e52bf82ba553272bd4c31cad3a9e5718ea71f9d4ade0ec8288a56b0e6c1cf857f08a51bf62c4857902ca1bf2959c53309c54aa62c7812d29fd1a0e2b0855b0a2d1a066a68d6b047e36922cac8110b2916a634085a90d052bc619e8af0a24b44348cc45cf8b9e0f84892516b888645aa3fbc0d11c2d11961e283a3082a570c3fb8464a54f32d40f18e76a383045c8dc45438686045c6fc85430f4146e6038852b237204ea381c3430e051f4e08a91c10fa5431e207840b075e37fa856d0ad218e0212952c0cb2621136603884d8a4ff577c95952258ad610e495851f98ace114a65cc7731971147e38687230a3d1f4e3d08df885b704743e982da8eb30d0c8e091f88e131c6c9124703a4020df22a2c7090e0649fa27cc75909f215149a0528f878a4682946c36d2a954a2e05e848b078a045496e8df8a1e750849f043d7a1e60f5a85bd0b701113c1e2aa86569e0b3e2478281dd1d6521d601488748d0f1a1c32b4ef39e0e07ac77946bb87461aea943c1171bf1136608284d8873315ec1cc527b895e4c9a2dcc5b90c6949d668d95dca4df177c35f8666a4d719143628668a4cf178c97352658a2e0b94aa852638bea186490e8836a25b010489692b08f0b069404980490f0949862999196a4bf1b8c3c1525183ce494292ec035012a53a41378405152e02ca928c5f907c200a42ea8b7d10621974a3a5125806244920e3c04d0bf2079c0e3524f8af647ba91fc5e521f148ee01c90f6828b01540a28084a46707842fc805128ed48c6a33821907fa45bc0455227a8be1c4a474c839107a23a43c98076998b00e4662522380764ce290ec7b91061486eaaf866ca0ff17ac83f9268a42b16f4336520587b2021a8a3c1150a5a18442508071228e37e21f5c071094218441be87e30ff646a41f58df8a403045cac351fb822e489a436c33d02ba21b28b5d4f9077521c629a84ad27164c9a278c8710f5e1d0c278916aa3df011ca1151eb80e2122c07251d7824e145a8e8c10d0a660552637c6a90d6631ba8e4c3212549470e902813294274c0c50951bf852e03a28ddc8110b3121b608293dc8c9f045443644258c9e10928dcd1a92b5546ce0d781ab05d121d62e88874a35b05ac3a48367065518ce10b8632a3430d1408a92aa99b33d8c1f08cd8991f00a4647518780c607ca20cc58b0afe10628bdc36f01961dc42b2856908fa144c0c851758396541434a93eea2e7488c2cb515d8e1a4bb28add0f50c9644fc1185159866227228a8c1af035a0cba8a6c11d2a35452e26782b694530a4414782951451442ea65890ea1c7281c862c70d13f142e62c694b4a16f048c85050ab848a3a02854c5ad2b71427e38a927c9fbf3f7c5985097835606b41415095aaae2ec2846c64d08d61092845d08b211a40c43529032a11740d481e86b12081210642093eb27d23ca2420ce951d8a08e474246938d262104ab44ea785923a9a844c2bf15c53f3e75882c31f9d421e4208ff8a107083467946898d124c9a7f0c3c5091602f47f05053840a52520a1c1510286145a800c14b006e0854aa945938e3e164a7edd27b0b910566254815899571d0c8b84867822a32aa414c7df10ce20a48bf8fd589d64ad257ec36915f93f4e38f91729d7341147658ead847e3d7230ec5270c3a0de2733d3650ee1394e25590af255a1a3c727c6630b9120661cb881892db0d4c118469d92da01bc34e496da72625b271ac42b07be0e92030c85703b2018428b4aff95fe122c58a4e2f801e001c0444e2b9c563ae472782c90576394a715ce2b1c5e3b241628ea89c5f0af41658eac9c5738ac71782bf1c69393e75c8e4f0586399a75cc2cd058e0b047ed4e63801e001c0424e57a87e515412c82431a911016aa98053032603320a9c153080a022a72ac569032138b62f186349c0b14d42d24df98a5646ea6edc5391bfe007c03d84089a4b1a5c3754afd825a032c409c15f03210f1e05e83c715f9136640984d8995705743da4c7d8e4e4caa62fce5f05823f5261ac1df03d23c02602cc05186a38dc15e8eae986b0b1c15d8e54980b3b2c73482c11fb92eee68883e1205d2e9e00d800d01652e9600c800b01652e8601987ef0cba0e925cfc6ad0d6641ea5cec499015a2664408d44701cd1cd61b3816b258a42c428a88108b271494308859322b21cd25cbcb971f86) (q (ReplayFast.packedGroup 6 0x2f44f2526f8bd633142208d1d03760834207526d847a09045fa52358af648f234dc7450e8e1a6c93652118d2644445714fdda04a48447ee522f835606b4140521186223d7284cd099198d480e57181491c5546fe17a91fe9cbb04143868e5ca35756fc37391a78bc617848cb518f8012022284cd0991e2110ce2978432a2f714cc2195177867a0d0453a51758bd64f1a8a6c5eb0bce1a4a8a5c2971f09060e0c1866aa1731f5c3ef509983da39da71ac4d12295318671a8c6118cd425e0a6808a98e70b4c1824be797ce31cc26a8c62a0f30794a3f50538996141427d95e1234e00ec2074e35885a38d20e1c5fd038530662d1877c943300e41078a1898270b7c8294c1188521862607c4cb09a200e483c4bed89a2133c2b0856317da0cb415a832b05ba3042605c04302fd2fb660984cf09a20adc6078c0b17da132c15f93d51831306e2e981e10bf2186260bc3d90115302e60582c91825241e1f089069817305c6058c1b1832305c265909e982f305c60950938ac615440bf4c0b9816091c6094c1b8db2306a844c03720f3051c08844cd806a133426880952b61418e60b8bfd04862fb260bc2550476305a7f0c4fb2a913f3e0ef8f1a9e4715fc22c4f1b8bfa1e3c779d5d70cfd3a9e11a8db49cf339e47538d670486360a753c259048a3ca273ccd8d1e6609047ce4e75ab6a52fc11b8f489ab356d47c64d499a92092412882371d1935266a48d59046635da6a4c23904963522630c43118c138d62178c629b23127c2518b3a8b03132c2c04d299e4641e40f38d289a2f15fc98b4b398936128c59c44718b161414238856a991f207c8d4921098fb125c68b4ba19b422e846d24b7d960a0e8c58f4ae396fa3f3c5714ba18856367a5bed0891d4d2cce2d184c282b7056c2614019801e006400d809519910c7618f831c954736446c34a7f82d64d2a509c3e1074d261636a866a92d71b3c9fa4829868a20a2485c3671665241e0148b7c920b17745d046b98a561ae22c1c52b0b051a1e3a3868691fb175471a461f8ae2187a457c01b115d228e2ee88a291e7191493748f180ce323a344c4210d11054e10d815291df1bdc92c40a38146332a476d22f00490fb684b83ec91c714b49ee48d38db253b2464c57b154522de4b589849167047463e48af80324d1a455c73122ed0fa62ba83e887630d141d848a380660ea244ec21f029a088244ac29b2af60df429f87e7232a4e9a449c1d505e1222e2bf857d220d220602083c1089e4ff499c487f836632cc75a887b83ce39d243cc87910f63a6c0f28ed890f707840ee8fb290f33c6c77c81eb1cf121b643c886d14fd21e67798e7490db07740f08f8a902b34040ef8eba8eb706e487b85af000e08c237ec499092e25ba2cdc5090ad5153634f917a82370dbc34f80cb142645ec3ad8e66804b153408d890f033a0094480458389164f6a2a6c8d30b0624040cd854d0dfa1d2408d890f122647144444583921e018c08d4489899a418a08dc489120222740ca811a8a471c8c08b88148237227408d85231195153608d88ca8a471534291890f11da244c38f839b28be1494247859b104a207c8d48889234a14c42be839b28be424438084e701f64b14099454d921e23b447d81931112123c94445238a461644476839b073a239c241854d0a061454963919f0f0619c436586c725fa101c46e454d86ce239c0b58191016a234c1488b9c8a471d242c6839f099a059499f41d780de46fa08dc90f03ae046c48041d780c6075a08dc19d0235075e0eb889c898b3d6479a82471d1d0a167a98f2f048e3a220ebc195023721fc0eb890f050a234c476887b1116060405e81870f6e21e43ab84c510da046c48244c5817a061c3db88790eae057419e858307360e7429a819b0a46242c440872f0a5a428c08a93dd00ce03ec204940508fe12cc2d188f111c613142b984150a9a1cfc9614523817a061c3db88790eae0a6c24e85229117122443f890090f7075c48788d311da21ec445916d1555222e05e818721de1f7c14d84d7117921ee43f800d003a006c00a887b1116065c45b487b90fe075c43d8895032e23f243dc8d3050a243c43f833b11421f8c40f91a910f6065c480487b87360e744498535033621eca5788c90795228614d837c90ff075c484890f0a4a234c476848d0b3620b43f4829b05af0cc41bf41d7921e0a1446988ed099a0e7416b81d710fe14e485c90930a4a123c2cd8ab7105a22bc3f4885b03260cf4450487f911221fc47688d3050a243c16b81d7025a163c1ce848f156e244c39784732bc623ea43fc1d70b22067a0ebc2851146075a436c285115614c447788d310fe243c296886d112522ae469890f1396241439792a9033d228e16b890f050a234c266839d0a72066c84990b91156241414b915285af0a1446982d703ae066c84988b711560a5c0c9914d1125075e0eb890085af243c46988ed114622f4247833b0e4614942cd8821104a1f4440f91a9246a222408b93c1058a0b5a451c90f050a234c4769093114622cc3f39195091e2ab2459c33b06fa0a5c45648a38736517c006801d0036005445988a30ade123c2cc882d0fd2064c42d833d1115075e1cd800d073a005429a81d709724b8a464c0672575148e266839d1226222429c90b8850b243c2e185b30a460a143c188c912121c3ca8788dd0c22) (ReplayFast.packedGroup 6 0x29e435694af16190c565d7894d0e123e8c18a89c509e20a6c4ec44f1a7962bdc19e8b34862b1c247d1902512b6280c7d18b2d062a2dcc0f98bb2862b2bbc0ae874309e21f6411c831492b71aa4823827904723d72384c709129b19ac822407580ea25344b3833f135e01bc4ad4967a71227024a6d3a5123101d64a68a1d159a0d1403a895a929b4e944b3834b12991c2638493cf138b271455e8af1165d1c2614593990cba1c2256cd3c916220cf456c53cfa04a097c7ae823f054a3b2c502c2091ff527164eb8a05067e271255ec34506962af2384cb7715ae1c244f553cb86960d1456053c9868a0d2c55a4baf833a2eba92dc1f314752ebe4ca89ff175e2bac08a925b17554f1e5d4865d16d94f164bd8921277f07cc4c950eb8b6243aa9dac6530e9d274e4e989cea75f107487a896d109d4eb66cd8eb1047a3d0a9d4cd9b1d62095c7fa53a783c639fa90ac5b1242943ce29990c921e64982449c73111254e66596865d161d4e067638db7047a3d621c1d3a707064e628cec533270246729d3cffb07163fb29d2c07100de287a9ccc39120494e4e67b80db1b354e36a4f8d10a6b30e141c48f84a6af3e141248eb0a637338c0678df48cfb17f40e295d70cf94c5e00393168ceb19d498d5317883e4c5a727d35709664d648634a679c9e114a39cca670e7147f61a1920123f924ee038807312754e260388073125145ae020916a85b70d3416d53558bfa19fa846c55f21191cb6740872ca11f1d348474019800e0062509c5d114254aa6355948e971b079c5c64e53873a4d5247ec431255122be01488fc8d13003c45740ab895e1a22011c023015523a620d8e52805f00bc474526383ce498a846c5532119074609881d08a4714b429152cb890e4b2a919c5d32465486e2f3921a87d70a6c1f544f1869613c28aec10522b94e166ff840ea7031bec8bd495b92b60cf449345438a5a150a9bfc4611e35329e0688ca6a6f3432496f537386de1a6a2a6c72f0a99386e7d480d11c354a0620a9280a6ab16cc2e19354a647460c3b85167873a0e7c991469b8d36459a99ad33502da447244ac34111294a06240928095670d0455950ad899642b2980c08b1a2145460b5836322a24c527edc4111fb5120e24193f3260216629b8c47700494d9e0d581ad04fd4d96886866688cb14742408464a6c71a5c9a54709868a1c22537c343067e29ba9aacbeb073e4e6401253538ac60642546c499091e2a329a7d57720254d2e2548718a68f09847ae53418ee61ff299fc577095248f299dc72f0e920d84944533781020882946d09b0569467e946919e9cab0dbc143476f8ede1db428a8e54a51b0d9c28a92a08fff10e4223856a8f57272419d89ba8c271e0c94644f78c26536c27b950a8caf1eac3ff44218842195a960c3bd25824cda99cc49708b94cc6a9784bea65b366c1c88dba909f15942b383288d7b213c35e532b9fea092c75850bf8d563e6a85cc347217d0dde19d8331055242e41bb45fb8a4a17ea85cd0b906252c8659093a6a64b15542b2845491c3014c47051bb852a46ea5bdc48f16f5393e3308e4ea64711f401252f188361a7c9788358a6371234233531987223e8a8c2c3430a4e0de48c291708e6b1cd48d650a5a14a1f528c2c53d266117ee2fd918511412c8614d8b20926324c4496530f8cba291a986d30d261e3b0c12c8d56a61f095412b8db2a61b374476f82532075482e038920b01d544762bb8a70915306b40d7911c914f06a40d59425081620d4453849f11514c2e15a8e2a905720ac65a5303835e06a471552ff9a8639941228e3ea5fb344476581ed207d4aee6dd904522e709147ae4f33848a33f2721ce431f220b147be4eed8a4e45ca340d2bb1e921a0411e8eb6982b30540ee81df17a50a161428f3304763bb2799cf331d8116e62d885b8a42708ec7964bd399c608ec668464197a63e8c3208d92a363154c2ab80a4a1573cc46c582411f353d2e7cb8d8704823cb279dc237049a3d525e9cbd31eba09346be4f33850a08d474d4eed9ea608cc7cc4e8da4263a34ac98fa29d1b46c411a8ea49d030e741cf8475004921064208eed1d0208d41278e8c9d033a7c1218e809ddb21049f582552a053a9e10894a69cf339e47538d81049e3692753c259049a3e3273ccf851b3609447fa4d7baaf226e44e183491401305660a8ef104663bd260ac24704763bb25f5c697004a2faa606d3e5181a36e411b8f5a981b093411a8d7a97b355b47214bd3846e08d46dd4bcf979e30845e9824118192f3e5ec8c15049a2f3a5ecc237046a2f626bbce791e6635dc11b8ea69aef3ccc7ab824d1aed3cce1278251047235b26a5c039279935266a48d4a9ceb08dc7214e3d9c7a3d2c1628f3a9ab339d46ac4d67a1e6465a6a5cf331a96095c8554d4b9a9608fc6b34c5f98be3aea97dc6010c69494e2d785b124a608c297cc69727114bde14580e101aa299297ac28b2872092c1248dd8a53716b494d52ed8d3e1302971c16506554b6603889a69023128c4089084a58f1d1437b8770a26f0c9489b832aa58b010c88885b1037924c649783a312614b0e2b2876708f93e2e7c581e91d690cbe3a4832e9e67352474f8f33047a363295dc681048a095c7415295825a0da498a47fb8a561fec8d4929494ff0d9c53f52a98baa00b41d252898ee21b343b54b499692)))) (q (q (ReplayFast.packedGroup 6 0x79648a891a81fb0dcc27840b787d603f400181e503260d7c0ca946b018e030405b894d05450b96864902e85470c1c7fd41e583ca03f213ec3d9097507960c9819509e103f600183eb228a07944ff80fd06ba0c5207ec9ff03ca45141ab80fd0fb20474393919083cb451413e8fa302ca0d4c9b7902503320a8c172933d09ee21140f2806f1e3234440e982df289a02148f18349806a05fa172c357069a1f62151c19904fa3e8c4f4892105464cf44fe89a90cb61c840f2806f13ee3c6468893a103a60212151c199124227a49b7835304fa0c0c15182e5015a36ec04a80b3006a4e84688807113b90b967d18e1701a203546dd8d11006a080ca6f827e84fb4514150827d05ca0c5681280fd068a1f62172c6a3061209ac136825f04ca385c8238f5d1e32024c32185fd04561f243ee80bd0cfd09f6150819f053e451414589e913aa28044d480ad1b7605ec4fe871f06fe1f8c40f81b323aa3b2c87989f68277038481c40bbaafe2ca41a68a7c811b0dbc34a876e800702340cb808d04fa1e940018369204a064c0ca8afd025a057c0c880c1018e02dc05d802518ba3fec172833f11822b4456d8ae9090e1c8481c813b15c90b96012812d02be0da40c880c7018231744818b6f170e2eb4243872120722e6c09dc4bb0afa4e84298951909c64a541f780f905c611ca05dc953067e265a05bcb09162a121c81c84bb016e3e8c05d81cb0c5a02b46dd80b3007e4cda05dc961144e01bc6888403010a40fc01c82e4816f0a7c48b40038f4a023413e8933062a0e0c812818f1c2e0c543da8fa30d460a5c06c80d501a240e46888dbb006a254400180870976073422f86971e32411c1418f1b1a3218f482240038f6a3e8c0688dbb02ee39a406a8d11062a0e0c06c9039052e1a8c1ec90b507f2100c817914f207e0e5c01883490276000c3a18aea800745c47e988b5153a2a542d380ff017602dc001413b95522e6c08b85210275254652d8a0d1956285218ac195062924ce0c9808c8f6b0a7c15081932441196e32d808b1a2201bc3da49179612289c4b0806f015a34446dd889b9cc6473a44bc0352aa51e9613e95a7011a057c13e918d0d2a064c1b7921702361404288876f004a06540609221053e48bc7fd93732a0e1b9c37685e909762c8c2068203050104ee3d2813a8cb7022c49987b11a2113265dd903e84fb02340cb827d099202321c1ca6f07062bb2264c19503262bf4278438386762aa21a4c9531326477c4cb4315957629f44b091af16510b860af811a84fb12fc81c827d16d6121c5c0427d897e40e424d82e0811b023413e83150706225c1a48579237a066c264865b1136245c4a8951f15a92546a8f8af5251e2b7a48bcb5d167a2b245a289b109e6468244dc4b12072245c24b8ad911362b5248bd1bd15922b3444dc15d1135196e08a81f322362dda264c579237a066c264815d067a226c48a865b130e25fc960899e8cb707cc5bb865b12f124564b48972913746f425886972072169427f847b016a447c07080df1a2249246dd476b92ba01cc49543498af246f40cd8709022a1dac5868abf16060d2424b84b12071225e2bc91bd0336226c44b486790ce246c0398914913715e40cd91bd122e226c0388d110116253614f892385223e8a48bc9271246272c48b489b93ca27848ef89c0912f24644e789cd00e2344405692911b750e0e1c193d30629219e03792d887070e0c18a44c992ae07cc4a84349961a2c0c1a48b188707066c278431587061324ac0831501fa45943ec4845abaa295a3eccb6f03e62eb2264c38313aa28044fe89cb13850e0e4ff831502ba569c07e833d2b1e0d5e54781f315490d261e292ca85cb07ac765427d833a09f4172831502ba06642648bad06961d0c422835685cb023413e82a11f46270c4f48a0113fa0664172933d13720d241c142e5924231744d4806f1a223fec1c1808b069226e40f287211e3227dc172857d0a6242b20f2c1e503ba078c81f938d1d951ed60388a368f6301cc4b7427d833a02344ff8315272209f485c8aa484fb07cc13e476b83e656ca384c95f03e6258a27bd3bf12f513c61808ffa8993461c5b78ad1099225ea07bc0f70ad50d5e812835715490236046819b07d50236046819d07d719ac9e39044862b2b440f98ae884fb09f454742e1897e2d84248903884fb0d1c1c140fd961207cc592408d862a067c046827d1406067c62c8c5d13d603f419c89c906760a6c24d89bb1f4640e4397954b04c6167c338869f1fba27cc7fd837f05c21f7c28b88070786486207ec19f0af2409444b889b124a0a6c9a48fa30fc609ac40f91a91c2e281c1f584f71ff6278c4d681fd2026085410b8f1913e6344481f8051016e033c03688311b761eec0bb878901fa39a213ec57904fa07cc278899b22aa2bba278c27d09e20cf457944f1a04a13c44ac829b093604549a487df101e2b8480991b9159513c60ae829b0f6a0dacace427d84fa25f48aa8ad284fb09f44c08ad70536219a13ec339067a0d04535829b2a963e8c34f826f27662b3a046c9d9011a07cc598408d833e316462e8b0b156a09f419c834714f21cbcaa5876b0d3e2c1c24880bd2072385c2cf84bd011a09ec06689551fb909f64af8115033e15e481294a10f62207c8d4827d1bf22be213ecb0b20262c1c05e8e1704d609f47d1836b208e) (q (ReplayFast.packedGroup 6 0xa1c029816d226646d43a58603233223a43118404840f177c0d68057040e09cc01a8d1902da0fb2239c0fd08e6352c1c144738706000c224945c87070e0c07e80391ff6083c87b40498806012209dc0df1b7503f607e8d111f4604ec0018449016d03f66888fa3016e411407e8fa325d6344409d8d110006109c221902f08e6411c13a8f19120e48fc81f4473a05e17546888003084e48fc81f81ef08032eec43a842909ed03f66888fa300060e0c05b8fa3089204ea05bc0db1b75012e954847280931b243d24003800602dc024804b01fa1004765820b2951100607e804b006a02cc4c2903f012a551c7ae84010cb61b14335465b8ba640e470b90470d561184321909d109220ec33d81db0cb6398a33dc5f51e36186478c83d903fe38ba200c8c101fb472c0258ecb1f4600d4aa382331eb9012e02580fd295252e42f581db03ea40fc9359047118240e435590471e3200fcaa380b31eba025432182e3a6fe385a07ececb05c640fc2e992fd01fa40e4688804b18b23174200840b008217a444592b10c8e19b2200c3e30b220d5c1f78b390d8a40bc82385f50c3220e43f7849910e90b8e4c2804a81fb2304025d1cb0095013e36192f2809734447d1813b1d961644027903f00963a345d29547174e0264325955b001200f40b28e69180a0b347fd90492272179c37d82df05c619a48bc8beb14d9012e76585d31a223e8c0f484c30d86411c1f78bbb290e20dc3dc80d51d1a012c70b404f8bbe1b4c07e4049816e012402794351d96411401a95471d59013e05b804f00910fd60a2808907ea1004932404f806a013a290c035292d0e0e4da904486af12646c84049816e01241c1835687ef076c87b43839a224114a5c903f07063c649288853205d0e0e01f81f521ed0d5e05b8049007e013eaa392ea8093411405b80031d9601241ab404bab9a09cc78c40499d963444822823f1eba01240ef804e80934114765823f1eba098c823828b0bae3444013859100960f641c190392a8e00f40208e69205e0fdc81f84f7107200bc3f78049173a0e921fbd547008240bc1ec8263208e1b8425f845f0c7a098412e8e171e323f3c3c783a7920a1eea1c1c23f1eba098406b8e16809f097478c404ba08a098c823863d0bae009c0d0859118ae316c1c190392a8e130c25d803d00821a8c370845f1cd240bc81f839707ee0f842fa8837107200bc2d5881b0fde012c027867b059a0e9c39287410582146c37a438384c60e0c81783f98082551a1c1c383208e4114353847f085628c459d83f90dc913de352948487f3085c7fd43f78d461b84367903f208e0f84a4240b79b7602dc441902f07ee17a427b83f9207222d466287a889ef220c81790c91b763444421874287ef220c81780b71b760fdc1fc903909ee1ea410581ba89ef1ed482243f7a08a36ec6888743110640bc6dd80b70a4234441ec80030b2213dc81c83f7207e17344818e1712d6411c35292631e3207d40dd4903819e36ea27bc4f71b75220e6dd8883116a00e44818fa304a24f3482249158bd63312481c8b5286a220a47ec0d31c2d22d66dd8ecb116a09247d148b59b7614848228ecb047a3d741308e1701a6230481c48839b7634443a180b7108622d444188c18db619aa45ac8431a2236ec05b83d9208a175447e87f1107a09147ae825d1e32420c81f81e70bf2033c30c8e170d4a09ec82348838742420c20548439a2236ec765823d1eba09843eec0cf1c2d1f26067847384ce385a05bc473016e3e8c6dd87c90072034470b80530112083c7fd47d987ba0e923e4c0b728b91e962ff87a48f53037c7d147a584261ea23a1c0db1f4511ce05b82a39f4636ec06d8d10816f02dc3a19223205e02dc6dd84730e861b6c81c82a30daa40fc362800307ba034c2478e17166e09843d28f5d047a3b2a3a1c473016e36ec0018591208a1d0c81c86cf09761e943dac76f1d951e9610580390116022402c805308fa154c2b3814702fd1dbe12b8dba8e8711fc3a186e501a609bc70b47438432022c32dc14d1ff511ce05b8dbb0006164426190390546364205bcdbb08e602dc8228d110db610ba05bc6a31a22037481c86e10d9e411c81f8d11016e40bc68f852184ae3b2a05bc63d0b9a10c444187f11086197a048c091011e02da27bc0dd1a2111ce6888dbb00061644261842f81ba40e21f7c5e925cd0e0e1f183df207e499c81742a3885e10b48229223205d03f6334864b1d1902de9a38e16800702dc2bc800302ca03f41f791bd05463e8c1c184f7295211cc74644f78af205fc278c73b28b911ce0b285790336022c688847329be00f402083e9205e06744988291274911ce0f481ef1d963fec81f8ea708e50e0e8228fa307064baa151c19b054511ceae9817e85470a8415143ef833a0a945148fa28707092c1288ecb1b7600fca6f40fd800602dc07e829f0af2059462c8c5d070644341f7866d0bd63a321f7c57902ca316462e910d28e215e40b28c5918ba443414f866d0c52179c9ca80a30ad60c8c7f54383816e03f42bc91bd208a3fec1c18ecb1a3e083c0fb821107d740bc6888f1924a240fa1c1c29f208a0d5e1258fa281fb02dc001819d01fa19ac9cc904481fb248c335904501fa3fec0e58f19042e082410a903f1d963444928823f04ae40bc7ae95231b7503f60cd80fc862b178c93391a302fd) (ReplayFast.packedGroup 6 0x36e233dc67b19c628366c180dd1f3127568e389d4940b2fb49368bd693ff2a5c06649fd9d8636cc11e8f54919f3af47a7823d1b591b2601b86c885cb233c1728ef49183126451048b582fe057c0cf442f885e3e121fbc3f71d2a338c0f68f9a81fb03f445a8ce28cbf197c46049e18c7a19f24eece13047237b24ead5070ed122d645a8f98939b3d4ca298db0938b408406e8dac8c030f64261415380aa42820a2c153028a18024e1c0d31c0527060398b049373155c8fc48cf85ca233c74a49b58aaa444a3b2c55525a519362ab931e824304840c846078c9a181c3b286a0936310f4894499799aa342c1228c8a932715fc538497d9e863fd411f8eb092f7128459c496f86122e524b5c9551fe525a6763823f1eb124be5188071125d259e4b3902907c634124b3c3dd07be34224b1c497093228da4a6c94d2075258665a8d0b047e335209fc0f1027e04424aac9551e05240e481903292bb0524088495b9e9e3af411f902292ab07847584931926242624a9ce131a66095c6f0495184ae36b24a6cec3047e3d52498c93103c2079c65a49339bc208fc6f649319d8634240ef8f1092434514591876c922f40cc76082571b61241685b808a92073d4c11f8ec091d30f8491948cf83be338a460d31b1b0522d606b8df49147053c0a085169107347c91a8d1c8cf71f7433d48539fae3b041608e60908f05240cf48438b1e475a41dc127032120be0bd92ef0095206e1628d968fbb038406d8db081fb03f468380d9193d1f660bb83e88f930c8c37f82b88f6b4d2c27f94448f4b00fc023845a8e87027402fc0cd00b6017a3a0c5070ac21da2392c291119d1bd6283804a8d934904042467b9916037c0df465f8cbe322c0688c9e8cbf035406d8d328c7f18f49bf405b80b603322a3c0711479134e6298c4509aa2f92217cff303de33da214c24b20750fd602b803507e90fde1fb8cb503de3b0a1fbc1eb03d23422172d2a703d2077466342e38bba00cc1d284291835081e2fa85fd1e2104ee16f913881fb038406a8e0e812317f47799488809705ec0b9856a805706b42088b22800703f40258091122a3444001813b1b7610bc001842701fa00ac0258091122a3444841903f04d2134c78c413b940a52a2048c02b01fa012c765809103b609a478c81e1228640fa048cecb009600ac07e8003040e3d74048823d1b7502461348f191d9609bc70b88f3207e17e409d8b4321e1012e00180fd00564114048903f00960b8c6dd404b80963b2c01f83f700963b2c1318f5d0c7e109c1728d1104d23c642fc820b037640bc9dc904904d23c641318f5d24ba09b470b809321e21eec3e387ef0456445c1848fdd258a39a2172c04b1d96109c1348f190a8e0b9481c4547884e110c269c907205d0b965c688390fde21d41724091a08a00ac07e80911b7603f401582e384c645ca103c0fd04c600aa048d04529723b2c025c2631d5900ae07e8003084e411c103802b122a3444025903f01223c640f382e31b76241c817842f888210ba171c5f51a22109c224844f207240bc5dd86ab0ba2304443a409181fa081c01589151a2207d4a5487c91b75012e07e90830057081c82380fd00063b2c171903f00963c640158e1704c23d7411e8dbb0892113c09d9039205e1fc435583dd107a306a015cecb05c640fc0258f1903c20684103904701fa000c21380510f1e1eec3f7813b1b760244015854701a640e4220902f072e228c3c484d301da04048448e688277174c2138449089e40e481780330fb1012e82382e3207e3b2c2e9820701fa000c213813b1eba08f46dd8449089e40e4817803307ba0e943f6881b0095151e0678d1085c73b2c103904701fa000c21390d91e320b8c7ae823d1b7611242279039205e11cc6888219293249741c3828888e7177401981df009a0f7c5a69482870729342518a4a85c703f410386d50c964662103d04701fa000c82282e3040e3d7411f8546840f50d4822863d084e3b2c2eb826104ba385c78c8051040e40fc35281e129060e0c3dd42079d96097478c85fd04c2385c2eb863d084e081c81c86a707db118433f8847070720bc32f42e3a08e411407e8003084e34441f682e31eba09146dd803f297240fc2e686a508e60fdc1c14473a97240fc0dd844303ea40e478c840187c6498a171cd11208a18f407e8003084e097478c8473207e173435281e707060b8c6dd84010fb911ce84180fc87db344482390450c7a03f400184271d96175c12b823f1b763d741f68f1903be11cc81f86a507060b8e221826105c640e2239d0470bfa077c822823f1eba095c6dd863d0006100470b878f0f7611cc817844320721a9c9bf44738fde41142eb81a10c7a109c1cb88a3102e134c38386f121be4122200c26101f90fb68228ecb047e04ec7ae43839a221004817420784321b84922413b84ba03f67d1847320720fb481f8207070603f4001813b1f461adc213844f295240bc0ed81f90ba20f7478c80018bf2186441b88390f721fbc0e280010749081e103847320720e0c7d180031d960fb481f86b728ba3a3413a827b089e3c6470b902f0cb70f7491943ed870623cc103c47320720e0c07e80031d02352c8238fa3084e316462e8ecb28ba3a34227902f00661774103903f03d60f741d28429290d081e228843f1a320c7432581ad013200d422785df040e))) (q (ReplayFast.packedGroup 6 0x12561cf91a50a6223741cd945f284e22221cfc02509560e7c2558025092a164c2588ad48b2712542d985bf0b86199224ac4ab11da187c24a85932a1d125625588ed0b66009426388dd095623b430f88e70736243c47d89090c220e8c24a905d20a90e7e1cf839d0e4a12c49704725895616fc2d9866711da53343eb461fa0c212aa2e1c4ab0b7e16cc33388ec8b2716cc2df866509560094006839f003612b48598e8104de09ec0598d76895712ac2c985b3001a16fc00d88e70b8619943c194cd016656b22e1c4ab11ce23ec4808025073e538c46e910b0c3d12ae25585bf0b66199c88585930f06170c2d9870f20fa00342d987251f9a36447bd823f21f63baa2c9c59312011f5e2e185b30e1e442c83e45938b2623ec48780250956239c3eb84af136e23723ebc7d70049164e41f891311f615bc48780250b7e16cc333890910a2404c95a84a711ba442c2c948518b7e16cc3338a2e907f23ec2df85b3107e199c4288a2f814e02b451788e690a323ec41f89090b7e16cc333856f121e009414a84a326d6209c4289013256a129c46e922b0ce2459c05a8bbaa0270a542df85b30cce003400d80b3299a37646c6838f1b4920fe3a88025073600341cf801b202620fc3ba80b311ce2374056939ea0bb168c82e5061804a12c43eb50299d2240861c98840a02700941ce936912253f5e0828132945f15fc5174f3984aa3a92392c2950e493ae675c92eb1e72090c7e44599994e1662255c02509561f5e34b8e8086271074886845285530cec1bc82a90fbe1f9c3eb91950626165a7e9c12526a13efe9d0940125b50b5e41687e905ad3ede41291a9022e491a414c03f21fa232493442ef90520bba449c35d112645e2189c53f0a7a0c4a233c48f0a4e119c9214b3980e22b1c24f8b389e671f7c3f38807232a51e26f2c28b1bca3ab2795c24f1e3b08e47a14eb9a5d608d41278f7887f70fc41fd85169d233ae478e8ee704863a4278ec23b04aa3de278dc49109162c02691cf1d03be348a779c6a50d4e419a5cbcb971f9641dc35b906e974f2e9c7d98fbd0d4e3efa5d3cba70d621aac7e24ba7974e3ed2756d0610d5e1ad48394de58d5a1adc8344ddd8486377269ccd391a5609646f24d3984aa094c69c4e61846a34f426a8d709ca709341208e3b09aa3cb26fec525091a19d49214df984823d326f7c2591f9137b61208f2a9b2f4cac7c24d67a192359a6c8c26304c2459a6afc70d14c125ee2508fba87b714cc0dd942107b649821abc35712f534ee5db81f316ed250e09881db00de250a5a8c35125c525ee4bd8b51092e2daa4f8c48f13e118e66fe863901aa036c69d4d43952e4b32634cc69175534be3588f9a999f2b8c8c986928ea701f43a94cab9956144c1ea8168995742f423e856710752de62b88b78994f15c42b78b68994b04147764c99aafa4c0a640d44b1fc5319615e8f82986b32046328c35274d249e493899e992f3ea468a80db1b8132066328cc103ba333a632ccef186a3a924d4c0bd09f1211642289a8948747d45214c5b856a2b8a62bc2511f31314e32286a0982300448c74be5a6b23fea5ddc4a323752ece825830d1edd2ebe2478b16974f1a947db4b9d84a6357a2cac4990b292e6e2478a4e971b073c13a9322970f0e3498c4863a3e6218a1f3c48707cd1006355840096e7107c9d743f584060fd2537ca6f280d1a6e150869a89ef173427b437ba9ba0dea5a2c55921190fbe22783ee8b8f171c72948a788fe229a241c571090515d69379304886715d42194b43819600949894b3d8e9a4d1259dd3e72ab6223259cc7fb104920a61a287df105243bc8bf853f0a7a531259bce491f5e13547e3437986760de22cac571015a1652552c36d1171218e1b596028d371a541ad922f0eea1a54431835b26ee1a6c2aa8aa4930f07cc4c34b298d3e565257acb0515ea2592404c36528291aee1af928c8a3b147435d443198ca31dc2188be087cf02f44078799015a0f9a32bc52b0cae570a31ccca7192914a6a5d9127074203ec31c95c289f30f142948587023a1c8c27c8808964b0d045454b038aca46223d6cdab201e034c70543b18f5a0ec2578caf11b812bd658d928b13b12bc682580df1f5118e631c813295db4b4494e4ad980b24352541cad91339276e248915e93071a7caf38474924f249c0f9898293672cd44b28ac1235e2a021d8c3b113b62a0a1a6c9d9069a2a021d8c3b1136526fe05a92f0936726fc4d94ae9a3e60d7c338927695cb12444074adb86860d144dd44358ae610d256cc98103e62492568c33f15a12b563608e808d7715cc35d4ad1a3b21d5a566c0d901be320248cc0dd1a5d1c263848918957f32247998cd292e7329464c81e1192d24f6037807312e524de49e8936957b24ec51f4abb8b9a100255acab51ae6035c6964ab5819e03746f74aa9801200f49854a9d92ce2a7254ac5ad15292a9628091aa952b16dc3364a139bda08f46f042b1952a322a014c029142503d607a82b0953b40c468383e1204d2a5666a823d196929b66b18db31916241c6d74a6b9eaa08f47614a5794d6295c5364a8f846e36c253ec57f270529be1ce839f26e129ae5358d3293ab177c4ea4a6d9bea034c7cc4a6b9b0603646d84a5b88da028a52bc0df01a2383a4a2c57f1289293604c91ce943b2fd460f824917ad28566a18daf09aa) (q (ReplayFast.packedGroup 6 0x17a43364d7f8c9619b26b4c33d22c9351607c801e9a7f4bdc53280cf1b11194632882309a7b179484190f91aed3326118816b107532ae7e38fb90d623f0264cc5eb02dd2e9e5d38de50d663ab2647c5e50dd132168648452981b3e546d682371e9d13be2e883dd0bea13ba5f2c8bd0dcd2eeeadf866c971b2ec40318a0297032c2c8fa8b2a96d706745d44b63834e0a025acc35d11aa2d561ae954e95ab064c56a4b0183361e0a56acad50332275a56ac19b06e61e0a4efc337229525c64b88b5916022d5432789de958f2fb4563823504662fd2563cc1f04762fc255cc40b096a1e0a551c029243a1fb2533c2fb0722299a54ac24f1ba1299e0018335152a299a54fca2f057a38ec1208d3e952b4de4575819500c6272253bc2bd1a79299e19a8af29357018c4d54a2f945e35fc11a8d68945f09341208f2493ab27541268235190924a64948073129d28566888cdf04823252507cc951b8e35944838dd293ab321c1208cd0927b24f449b494b93aa252c7de49d5846a093c7b84945928a2754126824f1b8a375c26a8d44938730344e194eb142a08dc71f84d51ea1275659b82591545270e7298e61154526de7c68f2704863e124a5c2431e612516a758a1504a2399481584d52085245e8198ec104963e62449c6510b91003600688928173003405c4913801a32aa488c00d17191a6e006869a921f00344ea490d801a2512015c00d0055210e00688429077003441d4909801a3f6a480c00d14cd23ee0068e4e91ef003499a48ed801a4542473c00d2529239600693148d1b00343464127801a049a46ec00d2b952356006927e91a300346ed4119801a0462466c00d141d19ce006867291970034afc48c3801a46d245fc00d2bf50e660068398917b0034a8348bb801a5462435c00d10d505b6006816c8217003408548b1801a45e2456c00d238d22a60069182914f003466448a5801a430a208c00d082105a60068168913f003486545c9801a172200fc00d003d22664b38d06912308d47a4488f8b6a56da444c25519fa077c7844885910a3b7c11d8f70910b09541218e8a8913245c244825504b2355243ed0151d7607b4680442990fa3b0c2148f9a90fb21f412382551f7921f676f824f1d3921de11a8cae90a33ef47cd82591b1520fe1218f2c902b37cc6ef824b1c0d1f5e54a872a8edf3b24772824f1d451c963ad801a8e373fc47fb8fef1d6233dc2398f028d93377c70482c91c05199612a82591a9918be72b82631119187e6cd89c31fe118460bb86928b8f0cdc51645c5a1360d7c89c45c3801a145c421818d218116fe2f390ec8b271e0c858439b9c7a0e6c2c942c39b520b0c6ca45bb8a0e143489945b38af644bc273439b858a0e6a2c9ce751a8103de71a80f68a3f205478544ab9d1e094c6bc4495892a3b2c6ae82591dcd125624a876f2089125612a82531bb1122676d82531b950e7e72d8fd1058a40621cec69f0ef10e6ea1d8f7c871f0e6c1c78487091e2daa1cdc4910936128c5b0438f970212645b1434b8a0214442068441081d0bde0b38b428017002c17b88d0865f06b40d78165065d0bde2e281a90b6a06bc1a58c99118e0bdc44c951f110a043438b920285ef326407d82f70b22002c0d481af2afa24347f58ae30efa0e3c45d83010a3e043447b434b85ee0d2c1cd95c5113204dc472857109322a7c1ae88ba87370e2448842f785ee23fa1c7c72f035606bc1b6812d05e50bde17b8389070a231c0cd8331071e4554442438f832e22621c4c7492bbd0bde17b8385801623421a5c3632b890bde47f8197113224441a582f7051606a42da81af070a0e24aef837d05ea03ec9978e2a871312748e288c2870b23fc0cd8884869723fc00581ad035e0ce4192834b11aa233419e8197113d0d2e0d681af11fe0ce4192800b070a22fc1a5819711210e160d681af06720c941a2833f032e223a1c0c17702950d5e3be8c0485ef052c0bb8c98829706b40d493e6801706740d681af05ee0c941aa85c1035216d40a5800b07360e3c7ee8ea9047e440479f414b835a06a40a58e8c86ab0cd4463414b835a06a49f388410b6a17043368449050a10fc227866717de06bc17b83250b8a1b443ba912f0e9e4c0c9088175114e16040a582fb0d910bde2e281ad035206bc1aa884105ee0e148978ae285ef0bdc19a88a9118d0d560ce838905ee0cd447f88c7033206541aa8351110a2264488887711750bde0d681a91d963d74746823307022f92005c357035a06bc19281a9001606ac009829d114a06cc75e8e7705aa22c48d982f710fa02140378cb486af06b40d7832503523cf4754835703660a74452438f87360cd41888fed071e40921cdc335035a06bc7a1838f1fb90d5e0d481af27f10bd63f191a90fbe45fc877922d1faa483a012c5551295007600681ad2735006ea1990f7007e35da00ac2531d15003600a85c7073e0e6ca2f92dd001a067a00ac39f25ba16cc00a800d121e0e7c2dd8783234a14c41ab862f09862374ab78908802b00341cf802525d24b740cf80cb073e15ec012800d25d24b740cf8ab902be4694281858b073a0644961836309110036006839f25ba2402006c39f234a14c446e8ac7073e469429888dd0736517c4448503121e003400e801b002a20844128495117a0654a708c8f115a0bd425591bf122512ae38d8a771195) (ReplayFast.packedGroup 6 0x449c997912c8ed74e943b548cb92fa232c74182551e91232e11d82431d6d22c619193b4912705dc0ce8892913334146848cc711320b8c65a48af95ea0ccc4e4895915c24a2c5654893860e2226389869290f721c45f8887997fa093c5fa487190e2091c12a8c3290e3313c1258c1e847f418c5f68c4f047e2fd2430c40b080e48e42888152902b43d402547d7960a2c3c5be8a2d138231f234ed0d318221cb2311c623037e2efc69f8c9a80e701cc99c467f8c46117469f88931935118e2318301044d02ae0558fb483930724258819b0d2e011c618877708f2108c32a867f0602455c118467f808e4f0c258869708f60f5423c85530ace066c1a481c9053e30c4543867f08ba327406c8ce08cff188c08188d3102a035c06a95108c47299448c4349a53e0d2404341c983921a5c2588047033630c43bb93c3060e066c04585c7094b33dca8480d71c05072602393c30962066c34b81db011630c43bb84790caa159c2a9847b07a60f54282851309fe2a1c2c481ad21ea072431a88b10cda554418283150206302c0de41c989621a5c023847921ea066c0ed8c310eee154c23d85110a262a1c2d881c904be213c18394f70ff10c5667d8955062a222443d4315911232ca0e4c4b10d2e011c23c90f52786066c0ed808b1862159c2a9847b07aa141428984ff150e162447b81c9106a0fdc1389551109e0b7c0f781e39966091c67041c989621a5c47b819b03b6022c22f85890d460c543688aed234e22340bb81c903c60c9e19384a50cfe32c2252c24b049e32d2193cceb197a091c68541e383b61a740f180e1166d078e2c881e329e2092c1278ebe83c7129419388ae8393022c22e89170d3a39ac12780ab84aa3a6a023c4b104e60984023819b0392067405581db060e3c12055c69704c2011c2bc81e3019221c443081c9096211740cd80cb04e609dc04e81ad0156188c314821d00561f5c238847521ea22c418047d78b12158c2b3816500962cea055c579096206b4a7a823102ca1f5c38c80ab11991f5e0cd87d7125d21862c4927b237a21842af85650ace1b44896888c8faf066c65c859110ce2af43eb8fa7068a07cc51541e3839215e4258819b0d2e098402380cb04e6032404e8591035a1ba49ca88790c96556c0b2894503c60884342845d117f219c49781f3126d07262bc84b103361a5c1308047019609cc064809d197206b40e486e9272a192caad877702ca251411088350d0a078c441c7150522217424b8a4690bb28fc4d38a3b0c9e24b238aca1f092e28820f1c41b0cc622fa0e4c04704c2032434b88710392078c123824b1106038468541e383921a5c38a88830d2e0324130804710e20274258845f0dd61ddc31d81e319d619fe12a8ce28c773e7c12a8fc483c7077c35181ad012218ec31e82311f3a05942e382c90576188c3148fc71f0222c442e41c98d2e0324130804710e21c540cd845f0d46078c6588ea1009a17f475287770da23a7c31e867f012221240ed86f31d2631cc0e441e38d2e0324130804710e21c5422f86a3119632d476381e3012218f476286d11d9521c62bc819b013a2e7459d888d02ca1b440bf8871253d2e7601a8d431499232e127888301c232f2441c64b0da2177c3da866c8e2b011c13082730d2e1c5444188cb1cee39cc126824f1a8e39f436887b5149a038465648cb91963bd412a8efd0da23c02465c24704963c4c3688f1891073bec73d82471e211c562bc84b10d2e098402380cb04e6032404e8591035a183c37493952ab605944a28221106a1a1446588830e2a0f7492d89a6928b192c0cd894525a217a454b866c928b05942bc84b1033606b44668a4d02fe4a7c2d090d69197183c11088350d0a220c38a83a107ba23345184883995a038473947158e2a3bdc77a83ef17391c5612382491e1a0fbc6b1439989de0f741718cbe82db177c33640ab87a638b2023c4b104c21a5c04e816d2ab61ba4139827716c62c8ca4f80ab255a1414023810302e64472023c09d2ab6220c96f87150af20274aad933f008e54020b6c4b10d2e098447b80c9013a08bc0b683990cda12c434b82610dd6167434b826109621ba4a4f809d019205b41cc822f11ee09dc0d68c8f109e54d446580478086011c8f7894510c22da433d80ad1cc2125c5a74e619b96093c6c44c8f8962059445f48f78bd6323a465d0fb279a323a1ccc1ad0e3215dc99f841b0a0a0f4c2f584550056011c47b416d835a00fc081816d0aee0e644658d1d119930c623d847909fe4e2a252c42b07be1292049c643012608aa5dfc89325ee06fa5decbbf177a15aa5a2cc2f186215aa566c6ef168a1b9a449d2f7159917fe2ff88929ca7041403b4481841e48ea154c331055111ae240905a884b11ac2124aed8bc24bea56ccad915da021a56cc05315b11a6634c868c9c9f04b407a48f9915a23e2704cfb107ba3eea67cc3e107ba33e269fc0d901a6321a532c0d71a7d246653280e1123137ce1ea88a483df3e2c0f781ed1d25377e7db9254888b11148734ddb881a13025d7c14d033d0bce39782f283df07bc7c54b159dba41c41668e6c830b376c0c28df3162a2a5c6ef4b15962a2eba6f9cba916122a5c58a4de5915a0d620a1c143033d377e2518b0a9bb7126424d8ba8962b128c2488b149baf1c4c8bd945f0df244b26d6cf47202209146d14d91a21a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1408a828d14660a448dc428d822a0d14146837d23ba1f7c3f1854b22fe46a43aa84eb24190bd619b82db90ce4c02167d5eb0816189c46141c18382072438d81970af21c1400c8591059e12e429a819b15060b6c50389f30e42121c4fc93a1045e537c5dd937909110b6e1a281f307ce2e3a167c5910b46066c54182cf03e62e3c9478b5a859f16440cd8a83014605942c48a0713e6278c2968721092e01c44fc85290b021f6499785ef0bce12220e0c19b03821c7c0cb870500321644167858515050b3e0e085910e0a07cc38d819700322a0c4fc852f066e0dcc8fe89bb06ba4b8c192874b054e124c07d8de30f9e46a49dd82cf02664e7430781b100ce26b414f84628383006438d8373032e1cac0cd87390b222a0c5d181150a5e0bd41808aaf0e4e1f4c96a88b305b61d648c88b5b23520af40e0828b052e04cc5308067270d0bd61a2835d25c61d2c24980fb05e91ce61a285911506041417ac2f52a391cae0cb8a068e37065c382871b15e61cac1988d688e571c14503871b939616440f989c88b8316d40d485c10cda2102382c01916ea066c0cb80190b2227ac8e28a828d9312c434b8c308d1b0a5c0378cee8033065c00c44f997a632c225bcbed096e08d41218c32896f307c11c8c4e876b0aac1804047807e00e433d4033a7ce1b6472b401980321a5c3da819b096e106c2bb8033247a115436c81c921924f9a019c4b7083649e425b8a5f076a106c34785770b124d8c34b85130a0a011c36c86d107de00cc058817702e6012ca12890101721bfc07c4047950e00cc023829f2b46129669e8840876b106c2bb8ad886eb247c245891a803300644f98b8f076a2e4c0cd819d1312471458d4019876a0dd40ce8019140e282c4f1819b124a276438f852d05220cdc39c87012336431200cc375017a12dc0cd8033053e06741da8577094a13e45db8b5f134214d431681150a5a1d4c14883371bea481c06680fb003113e60cd834509f226743ea90ef2a4d13e61a29558894b2bd45988965166a045438f92af0e090dd62458375033a12dc1ec819b124a250c4d689d9053e0a4419b951486eb066c25b83b5251626744d080bd09160f6427c8949094a2bd41a2803306ea0a7c4ac835d05223e92252c777267a00ca03dc07b2572007a22cc0af01490fc66bb873b27cd0ed69a085370a0212dc3b9886f0aee566c01983b508b2129405883f10b5e0efa252c4a51a2e0114ab09188894b159421d862f0ed1116625b8773268214dc01984fb0b1244f41f8c00b0d2a0a7c375890f0dd90196032801e876b12dc2bb959b0ee621bc9a085370066140427d85891a3a0ed40b9829f03520fc434a86ea87e3198c899868d117a1d9c37643b596061152119c693280a1c4a019c4b70066016e0db88d28067067418384b7033a065c0198233045a059402d84ff26c615dc29a808b0a5e0ed422c80cd24820fc40bf44598e260cdc3648cf701ae3fc21f8c52f00e908ce25b819d032e00cc0b2805b0a6a14bc281850109fe15dc2138307001608cc0bf93e71cae198c36a86c5001a4b941f8826501e6183444f43f1860e022c89b811104ca011438d8337076b1c4c0458fdf0ed633fa119c05b0a5e224a03ac177111100ce02d85350a5e15dc25b83f1016200cc03a85a11d2101d6a5990f50b5e2fca019c3f1015e067402d853509fe4d8c45783b5011613ec25b84270b1219841f7843f2ab601d422e8cb51a0a33540d080330bba08cc67186d50d8a259c6848d0d009617d4321874f0de2206203ac3f1015e556c02d853507de067427f9363115e0ed404584b70ed601d422c8285094a0a341fb8e951d2e1cac60a81d506e112960708f9707be05c222cc19d00b614d43b584ff26c622bc1da808b05161b6436a92fd157a05c49c4807115a226721f8c19d00b614d427f9363115e0ed4045852f0aee12dc98b8b3b05160fc436c955b0daa515c158876b25fa21741f180dd1b650fc622c90f51cad0ed602d852f0a02067434a87732316569c3b483050e8a1c4c908434b87ba0f8c66b823b196d05c642e8a1e80b70ed40cb87fd268212dc0ce85770d46234c32680fb00b605c491e845908ae395c446841f21ea01140d6828b0dbe098412e825f261a213c07983070696022c1ec86651c0e3c249198eb686974e1418a834b1256287c4d2858314450d2e42e81e3927226b49458a4e82e3016c25b85770ffa0ed4469864d02e2065c0ce86d90696022c18381e3066e1daa1a5c7fd0db24f9c0a586d10d8219843318577096e162454b889908760d2c731944d07e2015ca398b3b050e230c18e85070c190d2e3fe86c1152e1b649f386d1096e1624207834b0a0a1d0c33f405b896e15dc3fe83b511a619340b88197033a016c25286630cc21b0436c86d1152e052c9f38a1d113210ec47b8b3b013a295a47bc58911860f3c207944d00ae0c747319473050d2266205840700b25132252c3072751016e25b83b511a60674045805b1cae223413083070949016e25b808b0aee1ff41da88d30c9a05c40cb9341033a109c35186630cc21b6436893e707ee287452b809d04e609dc59d81c900b623dc44c89c50ed62af41a2886691ef052c2bb858908764454461832311560c049c98f848c9b1a240bf81650c9a1b6459d48d3837650cc22b43b5836e05cc0bb85770b12224c2659405076a) (ReplayFast.packedGroup 6 0x90c50a4a25807e06a412e8099296609842d78cc500c9285601f84cb0d1a34749f084d292bb08240db895c8f0b0e5c01880290f0a1fb24aec4cb09a2424c021895c940f281c35986b718cd281e61486b1186522fe1ca88bf0ef121de2658bed096e0f0443b468da1921a324e1c39324bd24ae4e18c7690b307eca53429990b20a5c14c8b1c90b3289414d8a528d1b2164346909290b3141427d8043181e10342f290fa8d1b141427d868d297250d4206468d90b2040c34648598352134427d8859007e06dc87c85e52ac624aa42cc859096a157c282855109f6116c9e68039081a420c43b939717d9270e1278c3c92fb2fb443bc87717ae08d45e84877848208dc60f48598a0a13ec204949f080d1d563aa824110b11ef65308e8704a62852181c66b05420c0a1f8ca0714390c0e3de83f10606192c33685eb13891a6e265915b0d364ed23dec7bd06060e44a2e47bda9ae0fc6181887727ce0fc49f195610f7a270c517897d14ee270c43b83f106064f9c9f195610f7a093454f49c392fa3d741c88f4292fb0c0c4be89c3046a4cb24e1c97d10ee0c0c9f383f127c655843de8a9f1b051ef63de8b51220925f6181887727ce0fc49f19561048208dc5c38fa307164b8c3de8bd88f6b00b436b86d10d821ed44e1824d12b63d544be8f58938700b47978f3112fa3cd23dac02d048208dc4ad8f9f12fa3e6a1f8c87706060fc4181887727ce41fc98289c316d202b400dc01b05f61ed21cdc39b1c7a299411b8f9094cb0e6c6d44a61919e090450a4a558726000a527cf4b046e09347a84943928637b2523cf4b046a35c2522ca451af11eae6ba87ab1b6529166c782351b6d28ee60689431b0928564678d6f04763542509cc01180615aa503cbd1048e2f2a4fecffb1b56094c75d49c5938a4d5c129824d1d2527166c08d9b048e35324e0cf9904a63a6a4d6c69301e62b8a4bec42d09dd256e7a98a8f1f3112ae9c084ab048208ec6ad4953997608ec66d4303860621de150866a860705dc18144f989f2091c43b430392b634640b2864b12a6472c33685df0bce495c4be8e2b033a06540cc82fb06060b7c41a8845127229546af9168935330041238c3c92fb29344add1cb12a60e44746487790ee32c24aac48f13cd254e8e5921b0c2125365f6823518510a4e39882930c1925169e68c849287093411a8d6e92670e4c8108933158e4f9c5f789430bce44bc99791332429250e1c9893782e64f9a262c6b70d56131449b8f9e925f24bc9b2493784763a82499c39327ce0c6e1c8861086330c6c18c9132925f1144335492d816224ae057801e8eab1d546cd49219d9a36fc12990228ffb1ac435587fc92373fd41228d9a9233333466382431985243e1f18cf92005240e1ea80c908ed23ee325866691ef112433548bf8b222daa459cb230ad50196284850509a20192458cff120160954759472b8e56256a449cdf11266095444948af920622bc12182551d1122be7b6823b1db5226665782431979224e6ee8df0910b372c1208f6c8fcf284c3f3485d90ba35d412c8f7090bb090c1208dd090b73d1c7f982410476368ca548eb48fa719949d4401593fa005412087d290b33a0c6b582531e8520667ba904104763b8a3fecdd52082094c77144338e2654942d884328fcf34b4695823b1a651f4e11d8d568f9f22144a647b59ad6360411a8d9a8f5708d46c547779a62322406b8da08ccb19946d282531d6d1d9e1218da48eaf090c6ec47559ad608ec6a64015802a35d23a9cd3912a51d3e87b81b9001244d23a1c2431ce11c863908e8c8e730104a2f472b8e56090c11d8ecc8e573a1c12a8f5e8e4f3e8c6f78d928037006c9f347219d72472c320471b86860df43ef87e722fe46549ec917c8e0b028c9ff88408693014c1a446c984c24a82346cac7239612da313d1c306f913be35584ee8bff45dc3d54581891626a22a5c03f1551150e0978b548a571bfc4584529835a17fa28ec35d2b8a10441948b3d055a172228cc1af0df61722275c52b0a5111ae29a88fa828b086c0a244658d2a2482231c3a308d50f9e2f585e50dc90bd6148958c851b07040cd83e7032e24942bc91bd13c601c4503871f051a26ec1a1854323824a8c1e2828b0c1e4e544f9428d8382066c1f38197124a15e48de89e3003227ac14684d913f10a361f381c1032e066c4928a07051a454c4e481650af246f44f1801913d6125c3ec817f01f602b4905428d8382066c1f38197124a1c7c2bc91bd13c614ac038801913d6125c146828b05ea27cc23189f90a521c048488859100e45fc94092bd0eae02d433895891391118e23280d10a390bd625882f487cf0a340e08579237a065c0cd80190b222a0c8e28b5b16ea01c424b928f171e12c414f82f5a72a117410d900e85b72b240f98ac4851b0a340cd819700321644541428d8382065c0cd8579237a0bd41a282db051a02f43ea90ef0fbe216c16d828d038215e48de8197033600642c880bd068a22fc8538a3b251e291216dc1c1033615e48de808b032e00642c884b10b4a146416d8345022a0f9c45f8d2108c6036485244638ea2193c42e849714890f9e1a281c100de1a3468a826b0d910b6e2bc81c10962169427f84fb0392066c8de808b032e006443382db0d2e11d42b28cdf0b12285411d92b1007e3302146c1c10af246f40cb819b05ea)) (q (ReplayFast.packedGroup 6 0x2bc3bb819306521b8c0cd83b10dbe0a7ca52865b296622b4457807b0022041c01290af29f60334449891b029a047e20582f0820f1ddc32d832903360ec403d8161020e047c07c829f294a52cc11f857f0b1a44b43a282b280f70a7ca5294b3047e22b405780b103261634371819b0dbe1b3400f81230fea234403d83d70a724e121ebc43d015e02c42c683bf0a66017c1eb804b0ebe0a2203dc01f00f6054c29983be91a3007c3fa88af047e064c2c6802511a24a24a7d826b11260bc40a7815285e30a8414f82f109b7136c425c33315c2123c57542f19262259c1784621a11e37921d8c32905421df2194c65b053e52947488263143a0974130825f035a1ddc15086a30336064c42583b102ca08bc47486e106520104aa3888b262210f4310904518b240e48238ecb1c2e3c6462e863d08c2230c7e78ffb028a3442310c3b11d2206b431082551dd23b7473f8de7142611845418eaf05aa2a6a310c3b118f241ec714906d1186118431084db14022a6a194ce9106522934557c5d5153e349c71480d720d92a7e12a8edd1bce035c66045d5a072385c06b8d108653517c0b28427004a0ca487083ed05fe3fea1f6c6a3153e09547748ed71dba39fc6f3863d0baa17f41f64a9f9dce0b2483e48e98cb60a7ca528e9104c61ddc15086e507f2517c17f87131ff620cca6748d390b60fac12a8d271c523c8483a88e920bd0fe622183f887d70fac822485b9dc23b5c73f8cc124a23b9a425cecf204a0954827465b85420a7c17f865b0db23fec425866d0c962b12425c65b05420a7c36c8ffb0db6234c54f8eba8cb71b5436c829f294a196c71947ad866e221a3bbc2a1053e0c1442586d91ff60a7c15083050f5a52943bb884b0cb61b647a6823b1d75196e14f94a50db61b64351826104ba192c336844f200e403c7058f0b202a196c75d47ad90961b6c36c8777053e3fec42d82610f59216e3aa885b0376524c2058aaf121e28f40378974958b37e46d54aaf99120904669484b8eee0a7c48d826104ba212c3e981bb29262aa65578aa91e063fcca698cf7157f241c7f74aaf9b4a381c0678cfc955309646448d611b4649446cf4a659ff6222680d82591b55212e14f891b04c2097c13187770542529444486e31095222648d81ad294a026455486e514ca102c55780192a8e00f41f48888955f067c3be8813233e1454591928894cb29945304aa99136299600c8a648eef0a7c36f86d50dc2246c1308777294a212a3bbc7d329261ddc80d82591ff5246e46594a50ecf246c3b38f4904b235aa3b3c2410ecd246e48d8f4295473dcc0f68cde94bf09540d8825d1a4607b40f08ccc8363095411d81b10f9e07b466e474384c2099c3e781c703ce1d0a26ac25f04c2204a216c42d01ba3412216c0dd085a343c65484d516d11f6e0dd857f02fe234c36d87da943f098472b482b85420a7c513848f093e20ac5118a5f143d2a7e0d985c692d325a440c4a8f8762513a4a8c5531e0d2486490895104b209546a8495192a23af2541c74906461df47484a778efa12523aac755275928061a1834113ea123c5004a65919602640cf88130162049a530c1bb0082551c4654a53944e04a44d24a2f81161dac22e48c18ade329241acee11cfe079c66044db95fe127c26d482b9182289a3e2c57d24e91a0692e82888b9f20d436282630f9e06cc0e385cf03ce226465a45cf9ce2090c162c82b03da078466341c79cfa3b7c0f38cbc834b064435d8e4e80471a046d68d59004650d455f4023804606946ac8681038e0b141228eef04ce033c6f542c59ac235ac0fa8d1b2ba606e487b8da91a8216c400482c50b9e099c6ca87ed04d234c415b87c51b4e0c2404941c7804649440d2c681034a09148648f44834b1a048648d9e804735643408f491b4a0694a1a90c9157e40141f085d1038e406468d93e303ea396c784804d10621eec01187ef020200a20e3d0c9200a17443808a2f2ba606e487b8e5b073e16c400485cf056e1d3c3f6830905a61ee43e281c71e12099c1348e070126405a517c3e103b607d478485f9145e186c3868aa2945f20e43f780ad10e9289681d89072055287604c825f0eda42c45914a158b62124a4aec2631cad24a61318e9090d3199c0b787470ed110ae2158928897b3e5c6718f9b120e3bd223ecb0506622b2a218c33112b10fc61f88a1d049a094c5f8442ba71221a2178c9a7017a28ca173c019133502e6029801e814b50d4052803f035202e4173824317da097404c826100c90b9e178895d188502e64ae8c40814b158c2a8817f0d1a029410581470115029602184cb0d1a347417382f10862157c2a8845b16d210ac0d484d1097a02e42af82f10aa2132c3468d1d08b60b9c5b4842b086212f40d4850508fa09a413180a48863132c2af855108b62da421586e3086110ae6308bdb17be10ac5ee42f18ac6154439d957485cf0bc417385630aa255d2178c73b05cd02962b1855f01490b9e4ae81a9099e132c26885070a12285451280430222444415a8177028e0b9c12e831705e10b9e2b185610abe4b8c173826b014b02940324a25942a25742b084cf09a2141c2848e35056a424c01f8b58942b2574621895d142a2f5412c8c40942b06a42b18561007e2854a1a832d0652097404c826b00c928560bb8a2517da00fc265868d1a3a28549f08be6942b) (q (ReplayFast.packedGroup 6 0x46f436c87090ea6101424389d103a22c62202cb07017a273a039c47f01161c54202807309162c1a202caf9090e2bea0a4ca49092e28fa046c12104c2152c36d86d5011a09740a48405105611840698e1704a6379a202c4052071152e0468494858b035c06981c799260954641408d84ba0984046814905421b8c36c86df0912067c3a9930d10561f4c0a682c514be071c12c80d7190502360c9815f011a1b640198261249614e43e9408d82be136c046453985420a7c182408d811a492c030414982921b6426d86db066e36ec47e90388847002c21144db84c2510a0a4c2a11cae06b4131825f04c2125437184890292500c211c47908f6067c2a9856708460f54085817e8293395c12f849504c2098c150847f09b6067c29c857f0c9a05243e945399cae098c12f826109b61d4c49085390a9625544f4454b868a0cf405e8341159e2d845b3933b151914e672b826304be098426d8499090e27bc8c38b8289b711fc150829f0326057c409924b0a2a01841ac884b060a187a230cdd31aba07846b244059dba094c6e742f185e21b7c36c817b080a008e14f82a105fe187c1308022880b15fc14f802103360bc436c86df0be645bc0c9855300c216bc150828b080a097c130927900f61d3c9d1407b8462136c717807a880b15fc0c9819b0aaa154c0308695004216b4150829f0a724b8c944851108ea136c2308039292238bc20282888a7315fc0c9819b05e2154c2a880610b1a0a8414f826b06ca1d8c93c84db08c200e40a7890488c30a2c03d42f18aaa018434a802107ce1db412f817b2885022636d849480c301840cb8088823f1b8c24a406181120a8414f811f05e2118403086d90dbe14dc12e84d502560bf42e3887f2472199229bc6d905420a7c17e88ca80c3008403085e705e2047c2d882a1053e0c1418a406180c21184178811f01120a8414f82fd066e232c443825f0d910186178811f011214dc14f85090b1e00842d685030a2a018409585b505421a8c24a8e91247202641308127008200f446985e1060a1a4a29bc5130a060bc408f802105420a7c36a86db0bd207c4045830510fa340409c8a3c88c30bc4150829f05fa1df47fd411f80420a7c150811f01110bc60c98088823f1df42f585b503260c145328a1702be00fc12f8261013220ea044c089053e06dc01080890bd60a7c17885af05421d3c87b95d3000e047c0d8d56121fd02260d8808900420a8423085e714ed118601082a1053e16c41ebc2ff062906c617880210b6216b414f81b10d8a179c3318c0903b2152caa392db0511078e5268680836306c40f1434d869a2cd20f1c0210b62078c18ac9ad18b5078e0f186e31d221b8c01085ed0bc20a7c351826104ba234c52684b5244e022a167cc591802095463b41e38042178404482a10efa05c649486e4811300842da85af0b5a0a8414f8589003202240b881e307ae066c604889b03b215e421088cb116229840e480a32a8e52cc01e81650d260b3c2f08315110510862f3861087af078c0b887d30db227f21b8ceb304a636820f1c171011200641788021053e06ec2f581e30d9a0dc43b382610392187c1eb8ba11b4234c46d3846116c90f5e12c8e0701a6402a1d8d0431b7209147ad4371804217942f580190b6a16b414f937d020600fc96d872d06e1078e01085eb02e202241f38263142d02260b88088823f08c408f417185420a7c0cd82fc811312c425c86e30dc21b6c00c802105420a7c14580890bde0ec412e8495149a066c18a81e302e1022625884b90dc21b3c36d801905e200842d885ad053e1ccc2c485ad06e2098412e83d70fa606ec0528aa900720224045853702a50f5e1fc81030be50dc60118c0929024ada178c25f03620bc41b843b18bde232a1b8c02106e217944654371853e232c0db8022865305ec91242f180421b642f58e3285675144162883504762a8a0d8c2a1053e0bfa090c0332885008614f81b90041028655889c88043028437180210cb61252050c0210cb61ddc0d881ad04c6097c130825d06521b7c1b88773073243d4159927909121d4c1d88231115a001c0509289024226d4454860d2ac204340a383cf220e0bc21d8c1b104c60dc41cc82b305420a7caaf82ff199d0e660d6822f1bc901ee3eb833315d617fc03d43718eee066c150877d06510cbe0a686928653196c010849505670a7c0dc41b18042196c14f81b91cad047e1b88a8e80f7166441687e906fa1f5a010c65b0eee0a7ca5283290d9a1b8c36f819b076216340c9807b174a302408382b304be0994135875f047e22bc449832f0042254421092b1225a00d408f4021853e529411f8ba5004200d434e882e80430a7ca52819b174a22bc449937d0d460f5c8fb872d25ce008406b891912c21f3c44c81b104aa08ec4b183991ecd0f5e11f882e865f159c4528479006a010408f42b386521b343bb86e303360ec403d8ba5020e0acc60481930b1a0a7c2db874703b24a242838511255a520440a828885670ca436687770dc6066c1d8807b174a041c60481930b1a0a7ca52865b054252cc456823f115e4a242b288a90d1e5204449828910ae0acc45180d712c10ace0cd884b110d041e1b28165167a379203dc7770652066c1d886cd0cb601ec1b2832f0c4101ee005877703360ec42c6865b00f610743a3868704be1bd4944407b8afe) (ReplayFast.packedGroup 6 0x71e03a82a10512071c0cf42898542067c00680210bca16bc030807504ba0984131829f037614e48cf94b30462398c55441c7825a135203ac1c700ea0a7c00681b72575081e03189d8838f0034150829f036e0cd419b81c7158101d6006829f036e01d414f800d038e1b8c4e681bb08ae06e468d923b21ee574c3e285b10762002497f842d056e206a0e3c00d053e023403095d306ba050eab092e280eb0a7c150800d0dc61b7c03a412182be239a046c3652ad5022601f92da80eb06ec0db923b10ba102c19f4073903225a412182551d1d003600686d900ea0a8414f807305fe232a039c00d00e60a84044836b0ef902260448075001a1b6437188af053e1b340e38289024205ec0bb817305424974395807304ca0a4c36f87cf07c602540468193024a002c11f86a30efa375c3a891e90e5e1a4c0a8814300be458c1e9845f08fa22a44b482071262172c2d4949d0c3109961ac8324838f02240bb808905664df404682a100e601d400686e30db2099c1328893115e071c349946f0f0e0d6654192e2856702340448075001a1b64005826703a61b3405880af114a007c08594f303c6232a0e3c0d7029a1082006c1c7001a1b6c36286d500ea0224150829f0566109c227840b28a20cfc97e8d111d96411c8179039004e13ba19fc3370b8e2cc430b8b0485670acc19f81c7011a049400686db0daa01cc044829f26fa0d648e883c1081621f480781d910560cdc4b343598cda4854aaf8feb056e43a416e8a9085670cfc0e3808d001a1b6c36286d500ea01cc04482a1053e16d42e586630bce17a460494511fd60d640f182df012a0acc08585c7162a344482384011e310d66205887d201e171c26481d8867f071c150829f067d00360e382a1053e003419fc0210b62179c1eb400d811a051c0e3808d024a0cfc044803500161a4c2f3946f0df60d64604937d114a00343c343598bce114422792b30e1d0cfe0a6808c83c70b7416f8288838f3a4403ac26100ea071c0f186df0dc22aba149cbb91345078e0e380750112097413082630d46078c37283f911a5078e039808901320ba403a8089013209741308263035a0234150829f004201842d794b306b2140428a851129de042c17f8154838f023404482630db2287403081250daa01d412e8261038e551c39c81ad01120264046826304c2097403a86d50db228740308125038e302408586db00e60a8414f83c1081635fc2f38b1503c607642e3896683c706cc41a41c79a32059404c81ad0cc602c428e80650e6222ac30683230a1644ca03ac08904ba097c131808d053e078c03a86d51a32198c0b2865b0a3a05341494075811a02240e3945f029a01d20e3c089053e097c12e826303c615fc0e3802100c216bc2c694b30e920d640b285072259071e13181c701120fe4372809900e60ba6150877d23d24cec59141c781120a7c12f825d04c6078c130808d0dbe1b840e383fd11d648c20e3c57f084e1a8ca2f845321ea213c87083ed1d96411c81c8e17208a3c640d9863e811b01cc150819f038e0224174802100c214e434a808c85d3057c09684d5038e3a442c7812d06d20a84409808902f605dc14f826f04ce0c1c174430582f64434899882e85d31b54349829305d2179c4c7910d0a31071e15081c7053e1b6418388ca838f02240e38041054201cc230833e838f118403980890542071c182833f835a097c13080991076067a182c1c7060a0a8414f80670dc61b7c205876b011201cc36c8461033e14dc925836904ce4b6c395802525c62a142158333067e24c455e41c7860a019c37186df08160a7c04480730db2001405881c704c2099c45787cf07c607640f687431261076651b84991461071e03982a1033e0a7c04486cd08c2492c01080610b5a0dbc0ec81c7051111860b98088860b02240b9829f01121b6409082a100e60c14030924b033d04861308120860b0a7c150808900e61b6436683052472226c01a808b0022004c02a857f08c2067c1b788e488c31b6437182a10ace15a422991e9075a0082182c42104be09840e3c09902e6067c733919f1645048692e842080e70224150829f003230240cb819b247204840e386e30db21b7c182842108ba098412e954703920104205888300e625cc1468b77092e2d22182c0190b220c14384806f134a28840e88a2a860b00642c8828d16ee249c03789af03a2298a0e3c121053e022400c819b181248e42bc8197054246f40e386db09625204182889308421dac146893b169110864b0889904aa08ec66e4305838e1b8436d8019011215e48de87d92642048414f819b181248e4150825d10b60c143b5828d157a297c49843059a22095469341c7824201840cd857905420a7c2d285010a06071c18394f6838f3a440cd82a1053e0c1c2c48089003215e40b985a509f64434210866c824302240cd82a1053e1a549e9877300420c14046ca1d0842232a044c08d0af2048412f81c72b4a1dcc28080890b49071e046819b011a04840e482610af2065c00c82a1053e071c1468b77015a11842438b9113ea07444c544618b32152c8de8b49011624ec64a41c7811a04840e482610af2065c00c82a1053e11842cc91bd145e022c3b586db0ea6101405681c71b75166637186d90911152e3a986db1a6d11860468121039209842bc819700321644150829f00e6)))) (q (q (ReplayFast.packedGroup 6 0x1a6634c907720ea1aa47e146bb829a0c1a2cdc58f02be166a212c4390849166e2cd81908d3b43d486487a508b60264a80469b829a0c0234ccb9f1f921a943598fca8d1f3e6485f8f9e8d0f14049944681813205cc02587ff19951996118956521ea44fa32dc01926f9193600c95468c77179c47d462b9566282a310c2ef0e4d187e1268dd28c2f3ec41268dc68c23407c1658e5e8c1b27344428259048635ca2ffc58d0ad517060d685c08bdf083ca4945eda1ea22ca2e7c31d116516ce04c92250d9614743bf45a998e231bc61786a5186d166642790f48af70934649456f849e0964643456d978e093c5e0452998da093c62544e398c6093c62244459e5e090c7cc4383849e090c71d41578706055a21dc23519b9017e04a805e885b390411a8e4888570fac4a5824f04861ac479743eb87d61ad469743eba0621acc7cc4375936e3cac4488ff482af055c1ba8fc68707055c12782351eed0dd61218f3686a33cbc1208d88843b1eac79d90aa83df04448e5801a828730344a18a3a8037044418181ef21921ceca1993cd03b6493c0a190eb003614dc030401b8726006c3da8a4e828704449e680090e760adc15a835102864f3401c9433085643720f7d3e30df64f5486485b282230e4c08881ef27ce223432585e724e614620f7c111282205dc0888393036607ba094c38328f612445d4406f80de1ec4094837483df0e4c43d817b02e62ffc49983e7064644b42b5822f02ee06640ca819d07220e2c08886fb149a0c9c0f785e10a3214a4302821d050e296c055842d229e10ec03786fd07d510b6870811083df04440ce839310f605ec0b98bff12660f9c191912d149a0c9c0bb8199032a0e447fe81ef085a10ee49e884500c6219a088c93309c60c0c088832316461bfc88886888223044407983910d250446271853708760c0c2bf819907260e440ca861107e22f340bf8a71088a4f7c9208111019a00dc33f443b89c60c0c2bf84cb126614dc21d919709fa152c1c983911389152e68c8323226510ee29b864b060615ec2658393089e10ec2208bcd0ad60c8c37f869b030514e60d782ab10d62d6229bc5690aba158c2ab832122b513be27791cc89c70e44271451d8e922c8a07bc0f72965146e16582cd1d8913be3b7825504963e82271c3930c2222321f9c52707e513566e58dc90d4a373223ec5530afe4cc2235c5270e6d081e1038b268553149c1544461842a0a7a216d14f0e2510ae3689396884705942bf8908854b1b7c10b82a487d74f144bf806312390ed6007801111bd0bce1b682f2876322b43b842f3825a0bca177d2f505de37641278dba85df094480d848101b6349a171c0210f050af615e8e51058e3aaa15ec2bd057638c20e2c56f0a36377c4b241b38afe1bec874817f282243f4005842710822ffc43d83e7064644b43ff80ab24e624242e585e108520bbc11394f107620e440e281b31d2a06d619b8b2c83670f7417181b3036a13bc31d82751c720b1c77a41c587ba2e9c358827b04ea39246fd8e9f1dfa00c40f080510bf22d340e243b18d121c0437d857f21d205fc87e941117fe21ec42083e7045e0c8c89687ff015649cc00589090bc210a4177822729e20f741d88a7106460c5c1da87710a02138c38943b5a1fa09d410f886d076a500438943b59466124451c43b1a1d21ffc2bf8a7107621a841da83eb032a2dac09b89f087d71e040cd85a1032e25c44cd840b10c2019ca39935b15563e3c94b8b88876b002c1c887810336065c1da830708d625c2177c6fb21d215fc0bf90fd2822002c5ff887b10820f9c93989090bc210a419187ff015644b418b80190dd21a5413d82750d760fac1c8819f029a22741938ab90b9e294c1f18337147e269c1778a3687d70064214821f10da0fac0cc87132802022c19383e314790fae52983371b2d0ec65d38a0714e24332113c28b076221045ff888d07ce0fac0ce82951752089c09b83ed832a280a1f5c29505222cb21f3c09921ea2c8c0254227851e089c5148a5d033a06544d58ba8844f0a2c44688412a8e2934193829101c202ac1f393a100820fac2b69337044e09c413982fb10262cac585918713ad0fae145888d1082551c526832705220f9c9d083b117fe02641f586250c5600ac02590f5084a1c141cc84ad170221045ff888d0096195404c82fb12da22fa1f5c291051e28a452e819d14850f9e2618a11033601c44cd435986b2092c1278ec687a7049c47243b190e221e21acd041048e3b8a19fd0db2a890bc62808d6685d3084467942bf85be07dc3a7409d813a02546a442b38bce22b42c6927d22b60d9434c42a180a6015c13f8651050d0a7e01082a485131ef446741c7835206b442041b99b3a15aa0d8cf7d057e3e12055c9170156093c1238eda80f727046c440759e362c5c2508afa80c315fc8f34023949e291a010c29f001a50cc006829f036e071c03a826104be098c14f800d03760a84145819b0326574ca2f95610fb606c401080610b5e17bc2f2876d25121b8c28085110846101c01182f1276201ea0d8c29f001a01d43ad829f001a071cae982a100ea06e437186e10376517c12e825f036247b491d83eb066e171c7ef8d288373071c03a829f001a066c131875b045a0ba41f381b8838f01d414f800d038e006408182892ba60a4e2bc93b0851301d4006829f0eb5) (q (ReplayFast.packedGroup 6 0x11c9be817302ee399413682cd20860b047ec91390f0e10cc1324047884a342c0238f13000a4104213826f1c26289406b8443206506160cd899a82cf082414f40c98d763fd2043c161003d011e0028269208100160438f9d019240cc002867101be03640708291008e36d47098d0b012a0224029949f02ce1ba40c2819b032e27fc96640c9800a078c0648f1303ee3fd2064c0c91a16021c7ce80db1b6a0354709800501120274213923f1449078e0648d0b010e3e7406d8db5036e00120d9d04507223fd20b3c039012a02240b38a97032a51ca0b3c1992599032600280c9041e3fd2064d23b0009021e00283d704123fd2002cec5000a021c06481671a16014c0d98a1f111906ce0ed8c4f18a2148481d81e104b5059e0f481df0365051605c803502ee29340b9817b07ce0ca4191816729e651cc2538348819300140a2888d1082021c7628c4f18a205dc73282c11fb2032415280cb03c60f9a152c88d1082313c628948108da089e025832307cd032606483b503c70c8c34041dd88fe544a0a2cff51d8a1194685800504ce3c4ca4487bb010e098472b809d0f8220743df87931eae190c2fe904520560e5c3f7804d004e06841c982a52076174c51283e1005215cc40b80770c361c748ae409d8886024e02092da810f021c6858ff501260dcc2304093800a021c6858ff5111a051416f80052066021c6858ff50ce2024c7ce888d0d5e21040ee8ec52076174c0e380b9006a02740298c4f18a2053496683d9016622942138a970afe17b40009473205605dc0b383232259077610d8145829a225a049cec501263e7442081dd0579024e0ed8ec5028a40ec0f08092828b40047328c4f18a2098472b8035028a411436f91410a36410a0d9cf9d0127099c7894087810e3e740498ff5042e0f5a049c0871f3a3b14819903b0ba60dcc14f840103c63c4a043c0e12065001670980931f3a001406a8d0a800b024c19086710826001402b8035108202646278c510166111c21c828702e6173a002c413044e0c8401a8093108219c416e86e70366001404341b3896a2932002c1c7006a22944208099003e042ca798005036602ca209c0931f3a384c06c9032844f024c1138f9c84b73c4c1fa8ff481270dcc04984251a15024e0338373053e024c10b8ff481273b1470983211a160dcc06b829f04b605dc732809303c707f47fa40939d8a3d5c0ed8e130ce23c4c111878f0f760b0428d87c71fb2410c04981e312dd096e0ed81771cca05ec0b990330516029c6278c5104520fe41f3825b20561f2c12e88031e261e3c16087bb1fb23fd43f78323042e15ac81d8a25082610d401443219c2636d4190888d08cb0dcc212c4611fe90f5e14f837387264112190c0cf1a150c6e2f0851885bf080c78942dd8dba411215ec2731e250acea6b8019272d01ee03d94408037179c9f1817727ce2f341f8864b0cda0acc16e82bd0b7e2dcc00d831d0b7e4d7c37c90fe80374f8c0bb82b3057a517400d838b23c50af616e93e302ee4f9c32585e70cda0fc45e6814b0afe0af216ed3e302ee4f9c325927d0bce19b415984df09ba517436b801b16e6115215ec64b0bce456c332929b11510ace9f1817727ce51741f8814b0c96179c336857f24fa0064388877d0df20aca03dc07b048e09346aa42b9899e2b1c0d6864b0b910a86a078fa283b3300411d8c5883830af442941b988f211d40b9847082e3258c0ec849f148104664ee8df48057048c0a9815480130084002c00d02f60024006802b023221045ff887b000a1df40b280990a3a44b434a83992b5216c42f9862907ad0466420800d00df21ec5ff83e6800b0034010884110f62ffc002914507cd001600680211082026443d8bff038e046403780050a5600d4526857f02e20a8445285ec82e30084420800d149a00d404c887b17fe071c015800902ca08bc3ff86eb04f633240bb832f033d046600680211082026443d8bff04f21bac1f38165063e0c5c3ff8e2b01ef00f40594005801a0084420887b17fe01bc00283e680df00340bb8e2a800b00340bb802110f605944208323001a2ffc0378693000a0ca4375827b0baa2a7c77382471f9100162a9832302ca026400280b103722b34692869708da304c143406f80422104191800d10f62ffc025402b801a002401580f708fe05dc3498119005603dc23f8d2500dd046614f821702e103de01080ab096201be2bc802b001a00649be8589108221ec04c9547014600f4715869305721194295856b02ca03da015c02b00de00640048b0e80df00242c88197003200ac0cd870913b20744598402b8ee600640cb8591038234ec5054009801222341c98494801305dc81480092a8e00842bf887b17fe0264715802b296617b42de90e880571a4c715802120520024aa3831b10f62ffc97c857f0c9a06b4015837326ea0c8c1908195045e489489681990156139c17d82dd0232425c193806f0a8d0b7615688728013008443d8bff20520c6c015803d1c561a4c04c8009057200f40208005016205ec0b983e709ce0c8c17d804b03721a5c692846d050e0b7ca4a402ba0520c6c010887b17fe026437386ef084a1a441fc85f30056012a15cc2dd062e0ae42de82308d9f195402545478a8e24e2006c00d11191b3600186cd1ef209646be46cd84821d5a05cc035012a02e2364d17b0e25) (ReplayFast.packedGroup 6 0x6741c887f9056a3ffc1ad82bd277a45a449242bd857a27da1adc137277a0af65d58e5d13290ad6871813718d1055e0ab852b056a1a048358fb9049e40da15acc751876093c62a42a1833a1de4134c1ef007e029c1c883930b1a06743ba874925c6040c04c939702ca53240ca819902ee54d491f90f9119209a433887610d3e14e449a832905420ad45d49095133645a45bd42b58922128c5c242a185420ad48718295078e04dc5c242b599564194359906a854342548064269833a06cc3b8843908361404288934d174e2ea484a8417201907be0ce81e9826a07a414e943283d304d41c981e9000506c66328e4a826b016c0b281350c420e4473c4143849a0944002413586061cec03093cc80b7016c15a827f057a04d4864872514ce0654001838b03620c0c39d81ef06b615fc53e81430dae09a4150839a836309fc0d8435b86061cec344955a826b04d4a2e42bd80b609fc15a82bd026a3b2c7468fa31a320cd61258004857b016c13f82b50e4a472c87c8a67000a16bca59835a856b016c52a827f866a2baa0e5c35b000906c60028d77057a06c492990fa826b0e441c98111056a01ba02dc05b0332065451a892480b7016c1b9806315e60e2c1c88393066a04d41818005070606c415e87250cde43ec0e5925304fe0ec60448d7686e7000c02d83351561016e02d8373032a272419a800500060e4c1c882bd036243ec929835a86e7016c1b98335070701bc1c98c5d18b212541f38e9080df2234037884080b7016c1b9c1951391016e19a838300060c0c330839307220e2c0f786c10dae0ad402d91cb06e50e0e0ca90eb14060e0c1c9839103de0ad42f5873b052a1c44721438387da0a5419a8a551f450dce33d81f916c50d261a480051c7e08e4722435b9e8608e47c24243848610ec67542438486093c6684349870610b2190c1fb03750c5e2b78cea85e30bc418b8c571b610c5e12c8e6085e300147da824d1b950b7e6d9825110a10b761278f3883630af487d85af27c239e4a5981571e3a06c215ec03f1cf10ad6a37801b15c50ab67d187f71b750a8688c864719320e2c3b882f1213d09a68a48d7a84cb40c47b5823b1db1096e20f9584848b066c3c041eda7ce112442041e18aba2f2450941d983b22fb2062c163018905c675982c71fe105262e981e1225503dea2e8e8d1a3205b407b8245228a2fec1348303149a551c61a803d04b6179c715831706460524361828714b609b40254149a8ba3a34aa3804103da102c38a8171051a052212dce8d0c9609a4336416d9d1a192c134816c83db099481c40f7848a51747468d190c9606b404c8269060607b42ef86050b92096c15686fb05fe03dc34941ed9d1a09cca2e8269149a0a84134945d1d1a09d43768a4d04e60ad47c9824528ba2fec13483030cb253f461e8ea507ea33bc0f685c6856b091c66080d51bcd0916746945d04d20af43698245149a0882122c26928ba3a343258245039619b42d8937d05690af6134945d1d1a0264325824501ee506415e82750dda081418d8692857b517474682691afe29348ba4269a8ba3a3468c843f17f6114415e86630cc206b42248268857b51747468bfb04da096c152c5370a9509a6a0c826884db26a462c426982ca230a132c3e51f75096ea1982459fd6006c60241f7973629620f4c38d111107760ee81e907be337c11a8cee83d33ec411a8f6883bb3eec11a8f6e828b22a43be4047804222344208099008e1634004887b0a3a05140ee83651029077634a80990a3a56a4010858d050e4b1c3b885010a2a55446048a870d02496437441458d2a0084420888d0132147443d800904ee1dc447786e90d2a026428e8277258e09cc010858d0e2216bc5b181650ffe296c0d940478b1a003434a8021038e210404c804704e609dc43d851d028a1b3c0ee414590f6210404c81c70dd2051411041dd8c5222f41d840478042210434a81db008e1d44351800503ba0d6c1b7827103d209147cf8e1503ee1b7406c9034848b09146fa824b1bc109160ed86a303c63bd406c8f0f0dba07de1108baf043d07a68238e171e32078e02889e083bb00840e3869503ba2f943b641dd8d2a00840068841038e011c3ba81dd0aa615942b386550ee2399c45687290c521ba421c80a3278605dc0cf916b0d9217ca0eec6950042003442080990a3a06ce2c686f50ee1042e08594f28093358c1228ef0808f011c01087731245011e2bc959b0336065c65c819d15e900160f180471f3a07a470980d51a16001482081f7009240ec0ee90450d9606cc1478295052228a40fc8f1320f21f0440e825b09862c2c1ec91f50b4d096e0fb80471f3a07a470980d51a1606cc002904103c6077482286cb145207e47898295051e012481d80d11b6a109c221902b0ba200041ec92ed0f0107de0238f9d03d2384c0688db501aa342c01a81dd208a078c0d980052082313c6288841013202cc2bf81730b6507a6002904104f6001482081dd03c6411436593f508de02d40d980471f3a313c6288d77052a0a445d48b170a76275c56a815f13361ffc233875d165d07760ee81e3800a41040238f9d2066036470980e11a16014c7fa8a19019309ec420404786e6001482081e3008e36d40678d0b03d2082c06441e9800a257482041e384de384a023cff5008e085c14f404782ce3b14002904104c6))) (q (ReplayFast.packedGroup 6 0x26d42b0855b0aaa443400c80f70d821df40a287450ebe069c0ea87c900021a2489d81e082db1b440b6433b86062cea16dc0010ef900268648009089e008400c884101320c0c59140098002113c21e8443008211347f082db0a0a134426582fd10f608fc0d6809900120a7c00f931d00fa502217ec4cb0d1a347216dc44f087a11342b590c900422ffa153c00113650a5e010866a83cb0bf40ecc40b00d9062e00087830c8218849cb945c8107020c036415d84e64f9a08dd40100d903fe20d932700d9039e26486d715390306a7a85b90c0a17942e4406d80da2b2c07382a701fe03040cb8b5302be0574198897505520dbc08d8a8b11722d1c05a848f1e660dfc1bd82971479030606089e282bb03040c989e2818303fc1c580190b2201b416d80e7054e32e45a380bd030e1ecc40587af02ba0cf400c8587167e2d6c0cd8415090e4fc44ba867111c603ec060873f2ac21cf41f48b4e81830a9c5ad87732b3e062c545406d818201b407f40c1818203fe07f8b568183000400c80c123160762036c0e700da2d6a07fc1e500020a9c351819701fe1e0c39a40ff9596079407f819716a503fe07380ff06760d0c1988b208687039c35195af01fe14fc29e837683cb07944f140ff81fe2a2a0f2c181054e039c14d8343070e04741a0838d16a6066c26b81e50fbe546c8778ae5129e57444df8b46871b039c44a8387868603fc49f819b16a6018c544438386820bd21a1c0e701fe2d6c1a188a124022a2a1a1c0e701fe2c9217ad20109ad03fe07f82a781822d7a0ecc19713ca066c4bb8b4103a22d7207fc1d901fe0bd407386a32b5e07640988181054e1d248f9816506c20cac34f8263168e0cdc248951485eb25d40cd81d9871a2a9405a80e703b22d4c2a68b471e66057c426829b06fe2b2c19880e685b3460493842a781ce2b2c4ba89e32b5e12720eccb53091e2bf45a34105820a189a060c0e716b603040cd81970522278c327897481ff065c4f140e780022c12060cb530706064c5a9838313962d4c0af80e701fe253c14d90850e062084534924b15fa02d406040ff81fe0d7c05a946b1bfa2d1a07fc6a30a4a2a2cad7871a81cf039c4e58aca81cf01b45ab40c18cea2d1a036c00100da1df41c68b5f01ce2a2c1af819328d625d405a871f16a6236446d88d70a4a1a8c5a38467091e19c433b8679155a008406380c1104a20b440f879f2a164d740eb860f0a8a1bb43738b4f097622ec0ec40e796a601b45af83432b320bd2036c165070e01b408d8b4680db00041c3819312ea537454581170e462d4c46d88d714fe0a9c1c48525091e2ab41f9869529ce041c4108825105a03ec148919f0a021f4440f91a90f3e285405a82d92a160f2c90680e7169e0134a3e806d015203fc3c64387870e278a1c6c9e307172d6c1c3c06316a50e0e03189e286eb3ee41648e9a86e700043c1800286b70cc481c409f82be163c967809f15490d5e284887b04c21f0a1a9c09701321a3411f43458b46344215ec6d10da60af219acf9919c60f7c7cb430380021d243be801a85fb0a14a2d83e309f22a7217dc88d29662102173c00106ad0b7616e8e68853b0a7413642dd859a4122167c57f02fd06c60d88fa2816f02dc7d142bda05e34441ef9038833f00040cf42b582be20ea150c8a51a890a7616482c71cdd09b67758ecb059638da0ecc0010afe112445a419d82ca227a0ccc001164d04de00082fc825321046bb803f02ee4f84a7540bb868a2edc0318001068a2eb40f98b6f2b0200040c08291066e1df47d18137033e0a7c05d82f91ff504460cd82e71301016e2c687410ed24434456401b81ee07ba000c00100b604441c883930035016e02d800104d9016e00081291d22067402d936f03b205dc000819d00b64db414e81990c6e0a843188692854350048a783b32a8d06660008129033a016c9b681d904c20a7412e81992a8e2934020851f11a64c3c80d41e18cc61c4457141298252076600089fc82530004094819d02ee05cc0ec94110d25076602d832503c20cb2094c19d00020a84010864b060646640ec812885430e547468c1d28b909b60ce805b02ca0e34746945d04da2fec0bb81ef0606152c60241ef83de09a613483351d9509a616e956683df3e8c0f4c2dd1f9107660ec805a83c3016c000831f070e3a320ccc05b025206640ecc00102ee1d340ec8e910646317a0ecc17724fa1a4a094c05b000207840ec835300b60594195817703d204a48a688fa8253016c0b2800103c20e54195826304c2106412e8bc5059e1ffc1458001025225ac4c68255203504a609488b083d3016c000936f03c30e2c08890fe83b30a7410f839504e23a320e9c1d903c215aa00dd46f15c605dc00d888c83334dbc02d4001833a07a400081b6832b24ac62c4157987e31741278c78826b090479a40d9886e43d46bb400180020d4c06c400180020a740ce8135072a0bec0bb88288003000406cc19d00b500060f790fd23960e441c9817700020c940818bd9073e093c7fc8177105206540ce82b4800307bc0bb882902f643f48e590f90b9616c491f90c904d200fc1c8839303520a840cc80012a8e0dd2000c2ab0d4605ec0ca8165033a076c21380af119a0ad400f8c3902ae074c86e80b9057a000406c8f908003389c70e83dd00010af678f8f17049e3bfa0ccc199032a) (q (ReplayFast.packedGroup 6 0x9445e08bc31a221b5c0028327047200fc66a809902e60ca428e82da84a30a3c26d80d50006004c36b8005049608e41e78251011209cc4204251896a09cc128806c879f383470881191bc20f840818391896a01b219fc003070e168c26d43059f46344400d80d50112385a14cc4b5099201b2034c75d03c1011e3528d0d1e2a4944816401380261b5c0348047082501a600985a300d108a6671851f1f3501a600986cb03e20a6422184b500da13e42738439088e1b5c351822900d22f045e18cd5044e05cc19f841280d3001431e8069044219f2128cf5507c23d42114c1f10026110c25a806d09ce1b2c27c86d7000a1b8c351822904a2032214cc1f100261b5c00286cb0dc61a8c081829907b203241828ef504723bc2182c3051f363e7c2e69262860b08e41288f58853301b468f84bb09ce13e422f863d01220322128c04d13c208863a882da83e3004c36b86e3000a07c403681eb0dc61b5c00282df07c2088406d81cf1b5d08860e78f9683e3001416f85cd0d460f6404a85f90c3220dc3dc883103d7338c1288c8a812b331c77a80db1ac5004e01084db01fa041c02080950026472c0d485f10dd207ac68f93050a62103c9c2851307a2058408480f911ba1bec5f541eb8012136a064cce304723352009c02101fa041c110801301921ba2083c1070fba2832083cce31a0e037c64540e7998e3434683863f193d017e0bb8013053e1094a538e951c8a017c2f080c080bf0a7c00994a7084a01bc7228e95038e017c060c2cd09dd017e3c5810703c9004e0b9817700261b442ef83f1125e1b4414f84cb183e0f0414c863109a5004e14f94a9002616242c58bf7184231340f5842505221b5c1f48391091e3122009c01300be0e1a045c51d03c1017e009817b02e60a7c0cb85a10b46022c07380fd0d0e1a141e7805e8117066c91c808b07a20f3c06081f1089e443a009c29f0d820c14009819b003248e45268ac2860b1b5c14f851b0a7603f2009c1772952002c009909707de022ca37869328be16fa009c17b02e61b5c00983cf221a05dca5483fb029a0504a3786930bce0c1429b9162879f141426583c1080d0c162f3817b02e6443418285190aca0f3c85d82da87f7004c01a86d702e6225c91c8e63033e0f4402a883b080e113c829853d07f5004e01a86c10dae05cc27d814f112e48e4731808b033e434c009883b05b61d7c182453d8ec60b6a29dc095089e010405940e780da0fbc07384db08922cca29cc6d10bbe5362290c5210d6a1a9c7cf45218a423e6229bc8ad05b5148635490348a3f0f847cb451b81ce076227fcfef1fe20f747f942bd9f323e6c1ee8f9681cf0af407344f99a1a40b41f0903c89cf331c78683e11e21137e0b98d7689bb3e5c41f8fae89b7102c54e806c89af0f8403644c786de09841318e6680fb01f40364367871246b41b3815f00c21a244858cc8890719c424143cd879a01b2261c1fb1f0912c60f08002894f14d4036448d9c0a01b223cc337240d11d62468675104249c2238c27b04de4f9a0e4c90f2011030629a840680470724060802300422102122c0210dd209ec6bb400180020912237c001108d059e000816688db000434d4467800216ca1a6c00106990b8e00082e2838b00040e242078002081a0dac0010369119600087ac8533000414c4075800201d2230c00114ed1016000840488770004580443580022ae2216c0010b2510960008a28883f000438444198002274a20bc0010c25104e0008c18880300047ef43f580022d2a0e8c00103a10fce00094e687e30004a4543ed8002526a17fc00105fd0fa60008a26853f000414f43e580022a021ebc00116210ed60008b06876700044e743b180022c321cfc00114f10e6e0008b08872b000458c439380022c4a1c8c00114450e3600089d08717000453d438780021e0a1bbc00116350d0e0008b2c867b000458f433b80022cc2183c001161d0c0e0008a2c860300044af42b3800225920fdc001060d0796000877a83c300043c041bd80022cd20dcc00113b1069e0008ac08183008406084b100465682060c5e5004600840e48d77007e030431681bc8183072434b80210352069c14181fb0181069e00c8023004207241d840238962008c36885df003219b495684ff1531008e01180212729008e36c81b9060606e400c84b1034e1a1436c947100da192c9f3821d1a3e2a744ea83e1004506e636086d9034e1a14258801907de07240f294710c92191c2bc81b883ab000418041a783c2075436080350032069c96d91f683ab07840ea85b50cb602e49a781a683c3078436c859d0566072401942b3829612c400c85890bd600e4159866d12fa4ab46f9910c83c312c400c81e10676245437686450cd90cee34b84b10675078625885eb03c20cee61884db0dd907862f581e0860707249f341e18d8a03da0eac4b110de006426381a78032066c94840098012155c2b1855d0ad200840d3844f21924f9c0b2915a839f432444641a780424324004816500dd0516864884080134324000800906760cf436c814b0d8219842f481d500320784019814506061df40e7875f034d0cf619d90c9004203da19dd0c9001200320eac001001206ec0ea8441053e22320eac0090376075401081e1979a22341f8911483ab008400481bb136a17a400c833b00024f9c11680170296) (ReplayFast.packedGroup 6 0xf400080e70092265c130809d068a022a024c0e70002009c01e80ef027601240818db0827703bc07380010253009c08cc261013a022c081c5a31b7503be06e80cf01de039c000802704c2022c2d18e1681df037401e80e7000218342d186cc81cf000401e80e72192395a024c005053e395c0fa8049041a11fc04d80dd04de36cc6db908b1575039e01380210002009c14f803d000a000c12e826304c2039c07780cf1b6e358c07e86a51b66083410b87d281fb076c0f1875103c103be000803d21921d4a073c001007a00146458257219232d204ec09b1916034c64f409b81ae0374699408b9a0e03047074001807a009c020809b0042113421e844321920274036808b01ce000c0b980fd04c6097c130859b036600040cf40e780161624077809904ba0984032804a8117027403690c9004e026c0108443087a0a7c0ed803d000a15842ad808b01de098c12e8261044e05640bb819b038201b425088b700e2039a077c421115e01c425081848117027403690c90136110c0138021007a000c04588af0942127c5d4408b8132022a04ec0ef013903f611f85ff096103be864809b087a11340138041053e00f42c480ef06a6012c268823f06ae06b400f40ef8136009c0108003075a0a7c00580ef0c4a22a40f240ef8b4203ba04dd0c9013503be2d181e5226222a204dc0410166026c96d9547004e00f4210889301ae22bc01080ef0b4612fc1ce933081df0104aa3803d1d21024e002908b04c622bc35887ce812336dc12b8ec6807b03f40498091007a17a4335844107560edc87d80ee81fb02440f34093812200f42f480931a3a0ee422088fb01df01b4013945705620f8c85480150c661d52070cef1047a358a049c0910126110433540d5a66203262d194428183035c0678db0813b02441b940938bd20244017844b012a23ec04940958ac2156c2b49364812702440178003007a009c04a83ed012502561d7816302c20594875888f1bfe0e1c29a829f0aea431c10b909f2421024e8648a05222902460108026807b113c017c297004f009c04a803d0782132c1f7844f008219ac2e08091005e2204368862d294e006a017c095004e00f4227802e812317a4445850b07a222946c84089881a01b201ec03d09b6009c2ef8089004e025404e80931842307c048409d804e02545e08bc30121024e0708c49188e02460b9892e8113009c3688fa320720384688403d804e0254224802f012a23dc013402f8dae0c12013c0950122009c01f8093007a00bc42c809d018208a403680890192040c0bd83e702e612d425982710725022604e8095004e00bc42c80c1045201b40488089096610d400140c9823202540bb8349012a02746718f2901823e5c013802f10b23e6c09487851f0a03bc15f8f7e81834324013409d812a009c01788590122094404e844307f2046406a8328807b009c04a8c1f05fa00f2049c027012a308491f90c904a100be0178027012603048648f9b1dea001406492511f2d03060f580268127001406480270122025406a8119013a00f691f8250805f0254013809107f2040c213923f012a094425e40278122001404a832710820fe40138295051e092c06a82511bc209ec1ac863d04e639dc026867d0ea203f41344027827621ec5ff8841005e00f4722802701223a541ff80c1007a18142f080930c6a0814a37413b908200f47228027012a02441fc94b70385024e302809506361954113403d82ee0252013c0051082025401782751f3e18f404883f91f2e0e5c74a85d7064e009c0d08099045210a41fb85f509ee20dc41c85ab0fde00a41d28707084e13bc9be80b3007a39141608f7f0276365a017c095012221041fc802f00da08a404c8bff10f6024c01e817502fa489428e8fa301fb1b740f240939d2a391416082cd1efe448c277402f864e3bd402682e5000a3a542eb8095012221041fc8f9701320f6404980b3007a4e84722802f01fa197460d8f9b03873a5416684ef058217848768f7e81fb009c1d28b690fe61e547294093812a0244420809917fe21ec25a8439096607c47d14091812a03f41248177038600140bd81731f7e08dc43d8bff064e210403780e104f6391474a85211f3e09cc31e82e51dea024424384731f2e0b3404983ad225a13bc3a58716846f08dc04a42778ab22512124c1c307b2025407e80051f32341c055828f04723d4c13d903504e63c3cae687c1103a13dc7f88ea72061070e04a806d038602ac11bd0c9247e136a0e1c005049208e41478237012a03f4070848b17822f0c193832919aa09ec686827304ee18f46638d0326aa212437981c305aa33dc6788ea7044e10f426d4249846e03f404a8f99066a338c24f809300e200244cd819b175108de14a84a11f3107c6045804a83d748fc04a41e78bd223ea04ac1eb016e079c04a81070532168c1b94095820e0a8c2d1865f1aee09cc04a838683cf041c11b81e703e2168c0c541f185de3e8a0f3c65f046e35dc0f580b704e6025604a800503d6041c36e81f103ce0b7a11bc66b03d6041c36b80b683d7041c6718c8b03d6092411b8005196a3354a6b93970533110436986d705310946128833e8727000c233842d03c10ca600283270472040c66a42518522136c12883291a0a006401184b9032e30240369481193e1f642028419074602f41c9432989b6))))) (q (q (q (ReplayFast.packedGroup 6 0xd040cd899b04722dc414891db03122aac5018343068208ac3ea80b5017a4bc45c54239976216440f98a0283130d0c0cd899b04561cbc501836b04722bbc8f9956b031209ec148826317160cdc05e8df48127024c0fa41c983920762158c2c500010a8e0d68cc88217058408542998cb210aa14bc62b03790a261318a1c84ef153c13b40958aaa025204ec22f0139036621c80d88487090c000425b8afe096a138c94d188d09b60b18458818b02bc062426b87b21302134c3d9077d099e1ec83ba80db103c0364265880e01b212cc40900d9095e257806c84a30eac036424b875e01b2124c62d00d90206040806c848f0eb4036424187fa01b211fc40300d908f6298806c83570f44036403d835600f211cd51f140508de098819e84570d0c5018bb50452066c4cd91c5176108a65c68ba88443051c453416782ce3482103c5650ace028c19542058d460e1a100c4b900d9035e259806c81a7035c64680d31941035e06b80dd1a6907f670c8dbd019e344a0fac3eb000905c60b88e5883e3252c0028f9b04723d520f5c95b06a2093411a8d7283cf0a543f54075a93e14143468bed099a11dc03681e7052208d403a8c4683cf158c2b08c2518520f745a241e389c630920eec529185d07060ee8000804f102c03681c103c6009c67341e387ba0f8c67241c18816070403641df87ba0f8422e41c3806e09c402b90ff01e623520d0c0010c2e0f840d041c19f6633a41ef8fac83473f0c30f903e834333bc1268c94827304e40004185850a516c1ee82bd24263a620bec35d1aa50466205811900d905d600082650816117403683e119b208ec7684167a0ce0f8482d415ba0ea349c1f0905e82b314249a941198002056408c824119b105660ac90308293052481841599b9209047b541499db2094c6e441438002050c0a483df1da608ec7b2414992a600020a1c34b000104a61998000823f047c09481431f2d04ee4288143152a36ca09cc3170ade15ea094c11f028609647d7411f9b0e37141278dae8233370c6488dc90816135a081c44529a10406256806c81fb46a43fd92d7026503be0118773172103b600d94d70c41039e335849481c309b414e82dc81b733d47c180db1b310356906920903ad03061c48354817f081c19d40a99586229204ec16527ce05ec04dc8410c8e19242db85af05722fbc2b5409190824f9c32386490b6e16bc15c8bef0095023e1f083df08521b740554049a9e2093c024407785f601461f9804f85b607ba026c1e103dd0126a7882471da9011e0b2832c807b09c4488402d82723402014d3970c81009e7d583e11f65000601e8001004e00a402394b902ce0a7c0fa802d0092001201ec027007a011a016c029004e000402394b9005a136a024cff31fde49447814047808e009c00182e30002136c2d18002808f009c014829f042e05dc017c693224651ba016c449005d00a60148049009e192c04e8047004e0a7c12e9199044500a6027804d005200b40008027053e014406780ad042e07f46f489071c21013e014802d009a011c06787e6809b00a40168001008e009c130826708e209ac2558289053e02b4026823d01c23d444838a6b042e1d52026c1db015243444788ebf1d0a39dc1cb8643009a17f4a4487bb0f8e1e2411580ed06120c44754804f102e1bc415b404f8bb21e1c7644029804e013c6998267004e013c69982611ada00046d780471a9e17740d08397005a23c46b1804d03be023c6d983e10bf209bc6db948914da190c3dd87bf0f821fbc40b8793103a00a403b81490e3a1612047c027011e0a7a027c0011b5e00b4013829f009e01b41f0808f1b65013e013829f07b2013c047c2171b35013e013829f005a36cc02787ed0f7220c46b181fd1b35013e0248027005a0004023809d1b5e353c14f8db3011e36e42f380c1016a21d4213938f0cd2013c32480d4811f076c6cd81fd1ac651fc3dd87c10fde2074014870d029101260168047004e395c024848904c2026a024c047005a009c0248e57019e09843a9404980920004023800501ce02740168027011e000c05f83d91a9e395c002829f03b6080413182611ac602443a980fd074e522205fc09d011e011c72b8001004e056c131826108f9023e02381291cad01260238e57004e012408c8001008e00b40028e57013a023c0134049808e00b4000800501ce395c0248026811f000c12e808e80930974024409d808e009c04e811f017d039e6d782571d7d02fe023809d004e000426d86df0929027600080270db61b5426d4047804e011c14f82091b35011e013802d008e420c0008027053e08247818ff3015a2afa047c08f053e098c13080491b6e34cc6d98d630d4a03f2024c2610092033c9288de8811f36bc028c0cf04c23832024c0cf04c23842023c02703ea0a7a016c02d0562009c01ec29f041233da016c027005a0a7c10b8cf6805b009c14f81db0002341468485d1008e009c6458261193e023c01680ad04ba331c01e87bb0fde0e941d483d91a22009c00084db0db634240ed825d198e00f43df879704c2327c02881a31a0a0e5c3dd87890b46130422f80bf03024e5c111846f020232a2023cc8b0002009c002825d198e344402484db1a1202740ed826304c2011c6868c9f03c6168c110409d853e009a024c02704ae420c65a403d84c251fc64f4001804e) (ReplayFast.packedGroup 6 0x104017829f04321b7c0f2808d0571050e02086d9070e05dc335844f280a427c01781e5011a43ac14f91cb0572050610a921081670f340524079806a301c902404182f605cc0bb802f008201e40598e91089210fc7c381d280f30a7c070820b041201e2020c17302ee00bc14f80b31d2219ac4c286db24361a4c92b821507820102059c177053e082c104803f27c201e63088000808305d40a181d8805f00bc02080210132098c0cd807903ca075428e95a880f301e4000802d02ee0a7402080790336097c0b982b9005e05dc21981d4805f01e4016829f02ee0974017822280f300840c4829f00f205ec0208a4d05ae128410a802d02ee02cc45883f9046502ce224817080f3098c0208a4d04be0a7c10a8219005a00840c485a30b4201e40f240a5866e0dda03cc173013214743b881b30a2216ec21e8265094222c2020c29f013205dc12f8261035a01045268035043205cc15a819f0282020c03c82a1003e134417180210312128413182890a56264c1358c6b20de3bcc152906c808300b404c817704be09840108263014a02cc0208155033e163c409815907ce140c289842d03c2059c0e4822705cd059e0c48089094218040b34155813202940598041004200b40bb945f070e05520e4c29f042e0084052866b000200b412f826321ea10b40f08833057502960168001013205dc12f82610042098c0d6817b01620ad40cf8465070e029487f919d02ab1c4c07040a584be00840008465085a0c8c173402d853e02640bb825f04c2097401081ad014a082c1068209007e02cc15a817302aa156c2b28227005a067c98494f329de24b2016c25f053e082404c803f014a00841308177041608340aa817b016607241fc85a3005a035a0e4c5651289055604c803f035a0ad4059818902aa10e421e81d9094207240df415582f605cc7f0804b0a1e16240aa819e85770aec00042c786120ae215dc29f042e3adca6782bb058e05dc2f091031c990b7e21882b284e709cc6bb42dd8d321b9c0c442d58a06144c13242b7892e127c1cd42378e920b6a0ebc6ef0311069e1248188830347cc036411582da4662074cba70dd20622050c32500db069c0c0806d01d202840d3806d056e060408a81d105ba006401182e50b022b3a036c06d14e906060368a75034e0b7c15b411580da069c53982b7022a065c4e34115834e01b453980e9034e02840368a73056e0b740118adf25160b92074c18903020282036c06d15e503569e9818880db01b40748ad7230e2722036c0e90142075c575801903122bcc4e4806d228e035a036c1d715d600640c482dd01d2069c050852d118e272408a806d014e02c4057829110d6451c0808ae1092202f41e380d50ce2286c43191ff042a0ae2036c2dd03ae2bac074801903122724463857f014201b40bf86890ace05848a382d480db069c05082dd03ae2bac07480190312272408a80fb07921e843d3879121de201c3ce88650536451c253810115c2124496489db078613cc033950b0c1e01b20ebc591014208dc074c1a705ba2a940cb80b515d60bf41828009052203a43ce87e508ca0dfa074c0a1034e0b74234839105de2b8424781d701d2286c033824903b10c1616e819715d62a9405a80a1034e062420b83870536128c338827b15e62044a0d80a70cb21b3217ecad701420b740cb8aeb0a4e2a9405a82bf034d0bbe1e6936885cb15e43b982e485bb0b740d342e58402123216ec2dd15d62bdc146818905360284579864f05bf065c4e442dd8b220adc0508a7515e62bdc84089c902be2bf49258ae1016a123c799951c85af035c2464101879a04044c142d58afe129c06b845505aa092c00f42d5848e1cbc2c6812f0356099e3418517099e19ca114c41b045100ee01d826681432564050819b15d5088600c8188814302844ac407f80fe01e42bf822085a7043488440a183260282166c69703110b161f08088858306ac28b42b988ca000215bc4650572064c4ac82b715d60b0415c81170d7208f42be8af323f6209493882e12be10b06575918515ed0ae64e482b915d623d42ed895685730adc086853322de15f4169800b172a0ae4160946f28420f6c45380790246474215cc2d3056e45bc5ca810d0a6628542be93fb05720b060a68000857343eca3742b795ce2bac14894a285530dec0c44239804206220dac257079a09920c0c1310302067c1a0829b06fa1f7c87787d5016a1f844008ae52af6152429f91c10eb248dc5708af715ae040494c4189836a062411c84b08517032c925418983120dbc11c8ba90516123c5c582e103110a2e15c81890326266c15b834304722ea493882a915de0a2c0bb80fb104a46a41988133070e02da15cc2b715de06241a182391752064c4cd82d724e10aa61a18239175206240c9899b24e220b43cf82a9154a02d40af82b90afe05fc14891b68573062411c82b905c212fc11c8343070e0d6a15fc2910b290ae615b8ad303120aa455280b5056e08e45d482e115ba120c20b42a9856e2bbc1a181890326266c555823905522ea215bc239175206240c9899b0a4e057c1a18a7f235a2cf4116842d052247c413d8aab0546045c35c82b708f20cdc2e281370e9e421a15bc081036a000211cc197031108ae0cb838684530f3423b41898452280c0c48aab04562ec48b68aee8457280c1a181891556)) (q (ReplayFast.packedGroup 6 0xa4c03640cba20e09a400c857702e1031644588a681870d3456d8296816f379c66080cf1ab9028e0cc833d038a0f92050c2d3033d022e0ae868f0d6e1abc81e40898e5e0b6a042cc6b187e1abc63d40698b1a028c0b2831d09d901061b0806c807b00849cb4033833a01b200bc2010311004e0c48387172d00360098513007a065c020806d002e01a40068a7f109e50340f0400d80d2005c0bc8033035a05dc0cb803d002604b407885130a12163c3e490e5024e010c1c380b7001901a6020806d006606b400985150a261424281806900860212034c04100da00cc0d680130a2a144c284850300d20216116884280d300cc00b8177006e18e4034803d0026144c131930701cd01a600b8033035a05dc01e80130256064c0424041807a032c1848177002604b403480890612464c02040898066098c184803d0026144c284815f02f2215401990bd0461021605080210c7101a601e80130a2614240bc8089006605dc0cb85150a0601a404586e30109022e1319402810b065c042803c80d306b42c7888d0086210c537891321ca1b2c0344089806606b40bb803d002604ac28981930196022404580a10c7202de36086d708f5028601b920504ae29ba045c0130a2600f401980cb0112065c0bb939705c20784a2e408984c642f4aad4041855a02dc18580d08067065c020803d0026002c0bb80c3024e010c019808585c20782020c013025a057c97280f5008201b201ec0c5004200f2020c0a11fb900f601e8177032e12fc1c780c50112004c095812d0326057c04280df031a022c0208ab5061a4b9403640c582ee022401e80130a2a144c284850302be163c0a593e70086210c062818d27ce35dc2f591b1221d031604493e71aee010c0a5803d002604b428a85130a12140c0c9815f0b1e06342e18565040e464c06280a10559031603686d70d82295c73381c88113004c0c6819702ee00f4009812b032602240628021018a0e3c25f8dcf1c4a033c0428d20818b03b433586208113065c1718088810b008401b8085041619ac244408982be05e40bb8197007a004c09585130a12140c0c9858f011200dc90280c5111a14e43358d910dae0b52062c0370326004c0958085240a065c0bb81f90426432414382d50d96062a044c67f04fa12fc36b86dd111a4324044403d802604b4078850902be163c01e81af032e05dc0c680c5024e010c01b8e4f034a4b9419185b101b607ec01084c703c1036e31c802111f61252062c25b0f92031201ec0130a2a144c2848503007a08cc0bb818d0006028406d8639016e034401b830b108608b403640db807a004c28181970a12144c1198177000602842bf811302be163c07d802101b6049c0228043006e166424a8455224a376a06dc189032608b413f806d066611ac15940d19c36370205bce011f0603446cc40a1816e028201ec0130a2a144c28485030b1e005c0bb819701b60e0408380451086096c0628653001207843ae8e552b762234ae985f10079041e0cb81770afe07f49998107250907f600b80db0702065c0bb8013024e010c01b81fb911a19fc083c6d7070d00760d4888f1cad005e0c68013802600dc409805302ee041c80081932aa6083c9f3801d01e6080c00b819703f60bcc16d41fb802611b4083415d8d1e40c43569034820f07ec0ae810683f7204c0098053032600dc9029553002e065c124838682bb204c0098193006e554c0bb81f903fe0572083c107032607ec0098813006e554c105801702ee07f436b8e7883fb004c409803702ee4f3412241fb9026004c0c980372aa6005c0cb82e3043d043e130826f0956005435594568027004c0878193032e0cdc1598199067a10048b441078456005a06fc38f097e1172009c193002e05dc0cb881301be041c1c386dd0026076c0fd842e80271b5c139801281bf005c06dc19705c5031e2508258816f0a246404017802e010c0bb881328860984a2e4017802e064c4098177016e01b411980c7053a0c92063c26109e2188205bc0db01be09ec82380c704c202dc7d182231a2207f4902823f07220aec81f40df84660a747ee40db8466036c06f8f61061e0a747f140df84f641440638261192e2bc47d49205047e0e4415d904c81b708cc18582a704f60a746cc8fe9018e098406d8f83240a037c0fe823f07223f9c15dc6ad03110a9e185830d04663d0414ec0f3168508ce0d781ad2b8a01b47ee823305130c341858f40846706bc0d695c500da32047ee40179026032c00b41d3a0364054352901c802f204c0e9801700420e045a1401782f205dc079858f02be005c2688021046609362f6872084670084076832484471ea46dd41fd9b9e40e41268fba83a705dc0cb8813097e0e3c81c904b03a607f40798fe5061601b419282610cd60bc20e9c1af035a57140e941fd9686204a087c15f0212043c00588e483a7539403641c986620a9a0d9c4a1015505ee24880a482eb1224986862f0ff905c60f282d682cf388c70f86a51c41056603381d882ab1484002402380460622091c123058103be2f8826881a717aca494093894e15e40cb82e5051a16944fa81f301dd01ce00c83b5051a0b945b3404181a607f2017c29f005e010401081e500e6023410582b880e7050c01781550f9e01040c4838703ca168c04688af012601b424886ab066601cc34f837682ab) (q (ReplayFast.packedGroup 6 0xa7c131821901fe0294000408d803a08c4250800f08ae178c1289467049600cc14f826303da0834065846080670a54007888d0272188c06e827b1b1a1a9c6c7401d8066007406f85df034a06bc046897d179e07fa046c033053e0834046813481bf395c8418d76806700cc01784a4806700bc2ef81bb035e037c0c1843f08a2113c250800f008602c401981cf01363f8413b81fb293e141412c40d9801e0a5406c8c2d1852050c1428103035217940d281af03fd050e06c800f0462050c17842318bbe07c20a1c00f01b248fc05540d98286003c14f820d01b2060c017848882870a7c106800f115e050ca2b422f831e00320cec4a704c906263518c52826b1a8c0ce40138d46004a093c6a3026901ee351807a80db049c03640d381a60622034c06900d908b6351866684570c2416f40758d4601d2049c0930311089e1728188803b1a8c00e42258d4612fa111c3090499070e0e1806c84271a8ca1b42098d4656ea0dac1b5031101ce0398188808f011c036405f8d46017a103c36700d90146028806c84030c2413f40958d4602520ffc42300d907f618482fa801300240c4401b803606220fdc31900d905b60b6818883f31a8c31d41f18d4623ea0f6c39900d907ae351886883d343fc036408d811a01b20f2c28d0311078e47c806c83c31a8c64c41dd8d4644620e9c6a30875073e971806c839b0c2432841cb8612456a0e4c309296507161c4806c82df1a8c0b741bb8d46223a0dbd0db00d906c6404806c835f1a8c85441ad95d201b20d2c6a321d5068e4808188834323b40364195a33e01b20c6c6a3082d062e952818883071a8c8cc417d8d46060a0bac3092ab505c6351939682d723140c441658d4644920b1c30922b105760c488cd00d9056e0c4937b00d9055e1fa806c82a706248c5806c82a31384036413da95a01b209dd0af0311048e1af806c823f0c2468c40f7a3c201b2077c30921e9037e208806c81b308bc03640d78e9201b2064c6610311030e3b98188816f1b1c0c440a18d82062204ec6bf0311023e34a818880ff1a2c0c4406f8d461a8202bc6eb031101563148188809f1b540c4404d8da20622024c32b00d9010e0b2806c80730aac03640298d460792010c6a303c100661b1806c800f014c90280070199003e01080490afe003c00c802902fe00e4021800908b6047c06c8147033e0d8c006404380720084024800f111a15fc014817f0086006431081e104d6106c170845b014203ba01cc021009200641c8818a80530124010800f111a35dc2bf856702c605943d2950080330084024800f0b461882007c00f0042012400c85a300420124007818a803300a4a2e400f88820084024814b00320e4436b86630da603dc32081a30342524c01c807f240a067c0078053024e556a024c04908920084037804d088e119434e84810395013615c804981620084224816500920134a4f804f0b12006406b84a90336305c90281f9041e01542a1805706ca1d249d189350ffd015e0c48197033616242cf805680ab014c22380210a0e01543038ac3063e0a1a02bc295240a150c06f84b70b5209e40618c22809f0594027805507e6059402784490042015c3ff82db02ad015e224802105b6065202ac50702a5013e010844900920134240823720363e4c1278ffa809b01240b280b10042112421c844703da2ffc43d87ff23920c743a480c9009e1d24010809d003212a40cd8c17240a015c0298055050e1a8409e88ab03aa5232024c1650892110c0108001016e0c9c5ff887b00921ffc3a480c9009a00640c482950b4607a2026c1ef011e0132064c0210722035c02640b782ca02c405780210892071c21c80c90b1e049c1b1800d07a60bdc91f84d1044e02da064c1650162008422481c70872111c2218177247e02dc11781b721f64f842d685b1027603242b0855b0a5605740cf94f3125a0734112815105f2104c39981230002056c12781b082bb006425485a30d420b72064c4390892111c22180211fc203240bb80010ffe104c5f482cb18fd04ee0b2874902ba3f84064c50503c604ec16281dc816f000422484430042090c0f8808d02ea13740b883e101ae05aa010c02f004202dc064939704c60a7c1068209031205f42d181d282fb008405b80c9272e097c131817d053e08341048189085a07840e940c9816e50d406482b882fb02dca1a82b8819315fc05b816502fe010c39d90fb0afe05940bf85b10be21d94971817d008d02de05b818d089203244e19442833b0794a2140c9831a112405b80c8831b02dc0bcc02f1cad02de05b85a3138505061848464816f008405b817921d618ec232829f0282000205bc179045e06342bf825d04c20a7c01084270882112421b863b2332067405b8c5d23923faa05bc63b053e094c05b8c03042a4724571419d941e2f8c6ae821523920b0a0c6cc0118b209541298c7708922f820bcc02f092904ee2b68bbc823f04e408f862107c21b7409d41759aee110c14a8235049e06247b3817187220f8475c86dd03e105ae0f08eb882bb16343a4804a82a714343ff4013894e004a09ad1992b760762095c135148901ee03d939703d5049e1b1816b26ce20ea069c6ef01a6006a083c5510abe115207ac5df02da199c47d809081e3115c0dd817481db38247e140e7839e115a06fc1532409036e5d9800281a3) (ReplayFast.packedGroup 6 0x3c0108d89031e02c40088009250a01b2010c00f0022002400d8027014e27046a58456803f0a440cc836f00320da40c981bd07ca0acc16c921e803b0044110801d00220884007819f0012006c013814d1f11004e009800f00220024942857f0036163c0af8193001a018453e80a7003e009c6148c2b184e3ecc7d58e4700ce0c4c01880eb0f321e74413802105460ad40d482848043174411084272aa6014c0ed9205074a1fc441e85a70c322ab42fb89950a462a9a00fc15f001a00240078a7d014e01840c992850442006c1488385056606640c582b524e20ddc05a882d0f3e47ac0ac80e48027003c0088009250a15fc11080130b1e057c006812d00c2204c00f828f05220c0c1c28b4305ee0aa4268803905b6088a00fc0110012003c53e92850442006c0138f991f76014c04495cf01720a840a08038802715fc00882210012006c007819f00160494009801f004e30a46168fbb028e05340a7808914fa4eac176802b087e182449682af0345007e00882210039004e0088221033e004c00ec291017d004e0088221001e006c0eb808901d200240138103029a3f4a008c00f052a00742508fbb00520a5400e84a1001e004400980ab007e040c04c801b01d2073413d81771c8e079c30a8df704ea3be4a3f87bb0fde010c6168c29084e14749f089b11956445c7d5401d801e004c00e801f219202aa00fc00f0036004c074801f04f608a40bd81f4803f004c0a2801d801e006c00981f5052a0074081829909223f240598020803b004c00782950036009c07481f504f608a4052849101561204867401380220a5400d800f035e113c21f8027003a047c00f80591206009413280210a02004c0a88188804b003c14a801b0022113c00e81f902e212841ba82bc803f004400782950036113c0138035003a02640b881bb003e134401284a1240a2fe4152810a804b00743258011023e113c0d7801b001e009413280210a02004c0a8827b045201ba012c011089e006c00782d509a2007408f80430a160a940bb80f8803b004400782950036113c013803508a206ec0d7801d1d1a06145f78ac7050a516c262802103560f340c4875d012e021c89940218036003c0ce8204803b004400782950036113c0138035087e11440dd81dd03c209dc03a80a90625004614a801b001e007403d801127ce08740f086ab0256022a008c00f003a01ec25184a1092206bc2bf8011003605c40f8864b0bd2049c0be9285264a29f420d80ef038600dc010886d043e01640ce8a4a803b003c0734011852a006c007801d00f600449f3821d03c217ac3558d8f0bde03746764011801e15fc00e807b094212440d7801b03e2192c2f4812702fa4a149928a7d05aa053401b841b01de00840088059034206740cf402182960a5400d800f003e03cc05281b700de1a3a00ec01b001e03c4178888d1aee083c019401b801e006c00e8021009a00941788f2301be03bc046402580a2006c0268021052a00742bf800f1d4e06cc43d80ab0922013c1208025137229c4052805f1f45013e010801b009a00740078ea7009d014600d804d0042007400782110436013e0d988410156000424881348043088400e857f0036003c004845708a63a9c20e8021009b085c14f402183de07f402a805105b61cbc17f401d8036007402782e902d9007600e85df0036003c14a81af046223cc0dd81a5009a008402b829f010a019461e81fe80af085c1088e8c809b00742ef857f0052084c16b401d8afe006c02b801d009a074c09b82170422045411889370135013600e85df02de1d0400e858d0afe01342b48164809b15fc2ef804d003a006c8b0821322420b5c10b8064809b035c02181c500b500762ef801b013a013c02680c902da17bc00080c1003a078a02bc057013a013400e818080af177c00d800f00fe015c289812f0122086c02e825900160944125844f027e0312048c5df035e448203fc72f0bbe0174253820503d501762ef82130b6e08b202bc5df00ae180c890801b042e084407a40578e5e16342ef82668037015c14f8219058e006a02bc05d00ae006c2bf800f052a01944bd82d680cb0a540078fa31f76128c100405d80ae01fc0dd81830462107402e826d012225f456380b1293e2164032409180ba015c057807f0bbe08c40c1816f001e024414183212279017602b80af00fe08c40dd809500b902be2c4858d0041025600784fb0a0a21dc4be8271099a031a02ec07f00ae177c04a8231037605bc32c857f0036183c007816504b605840af805d01fe1c6425083d5125a01ea02ec0cd00a601741408129067206e41bb8491101e1af203fc01b001e01fc6bb80ef1e4501fe02b801b001e02bc03f81cd0282055203fc01b00ae0a542bf800f108212dc081949f09be1244250812906ee00a407f875d14e1015e00d800f0afe08e400e804d0012114c20e80ef1a7a07f200ec239001e007402b862100fe072475c401d8472003c004816d250a05d4a4f86410382069ca54401b8afe04e400e8221001e002400d804d016e05ac229841d247e0b6c03b81810e5223bc18a4055809a071c02a853700ed006e021801b0bca0364065801a8273007411c40d9a1f21cec16740cba47e188200ec0d90942124414a801d01963e1409ac00f026a09ec11480a4826b003c07f80a4819700742508491001e)))) (q (q (ReplayFast.packedGroup 6 0x2c008801389320c1a008c011002600340058131000e028a009c011001a149c00580150b2e20948d4823d194603ec9e083e48023002c1c28013067a004419d4013801a04c4003823d283e328c02281090242067a005c3370522002c11c800d0262130a005c0170afa003411c8131000e0cdc005951d0522019c3f187e51f0a46a43ce819f0902086c101813302be3a547cd8ef501f605fc05380132466038a00bc009001a005c2938ca70e15005e00b80071755005e0058009001a001c00b854116d9005e004800102be019c006852d194e3bb42cb8821104a201c40f91a90c160f2c08984f514a200445b48aa109320b2c30e8339032202d414582eb16fd0046af1800d80222674004801d0e3e1d4400382db002e000415989810932272c8f28b7913221c0400c800d24d2038200ec011056600440048017000226840478981133a149400e801f032900760048017130200044ce852502be0074925801f816a0afa00ec009002e26044cc882d0fd225241158378803700241b6809f001a1d142494017800e2654008c1930003004400b801b0e260a4419b8001028e00041978481286a3e1200dd16f021a14cc249955f0dee15f400382390012359c5dd8076802f001c05f4015801215c41834011833e001e0cd8007133a066c0cb8591000e24940f98110800f00242c88017000e00440f98b7703ca0c1a008c01103ca0cea008cbb7000f005400b80bd0022066c0cb8023044e030c24580711a42001c71240178012065c4f581970372065c0f28a0b001200542438011032e089c061807110de348401d846313f100560048011032e008c2c88015002e0e344f381e5012627d424b8071018621bc69089ed007654da00bc023171e002400a80230b2207cc03983b500e20794851815316ed0056004819b032e008c2c8891f130e25e2008c011032e008c4f980110b2200540f98023171d0056004801100462d92008c009032e00544f580150336065c492801700e2004423f8579003614bc07e8de28037006c00a801103ca005c0cb84d913f6030c07b871321c6058c824401b802e01c4008801503ca065c00e89bb0186005c0388011002a15e40119287022e1e843d18657100e1f341d083a3257a19c43a0801f0a5e52dc27580fb0e020b4400d401f832e27e200eca09137a045c94b86570e020e841d194bb13f5005600b83c5002207942c880bd002a20140f9928b101a1edc0c395d10336267c0ad8946802b002400881e5002e066c5bb801d002a03544a0401da516005a008c009002e066c0cb802300220ecc1da928b06010046011801d0b22065c008401d832e005c00e83bd0371007600480170336065c2c8880d0f6e1e7c00f841f00e24afc00e401f832e06e200ec583268603ec05380d08037002403480d701ee4edc023401580120f142c08341023a4aac4bf4013801201e2008c38d03e60e52007c00916ea018c4f5400b866e0002004c009005e002414f800b041608543aa800f0022002414f800b041608e400d810f002606940dd807d0102085412f81f10bd24c9416a810702d200542bb819d0a22243400e8589039500760f4813d1aa500560088009053e002c041819e8027002414f800b041608e400d800f002612249868e5704c61ff2005c009005e002411c8011001e006c0ec8247001607c4130801d09120ac43a9400b803a0044007801b03b2091c1d080090472002c0bc844f02de005435584aa803b003c008801b21920762008c00904720a7c00d800f0942004410581bf003a0984131803d02ce033c01684d4803b002411c829f0022082c250801b001e004c86481188023002411c84a10036003c008802f02910046004829f001e00440ef82150742006c27f8009053e003c00881df042a08e4250802f001e0dc2008c0090472128400580110012098c11c801b001e409c00e908a8023002411c84a10016003c0088013091200763258208802700bc00440118012002c11c800f1da2095482b81f905924162005c00f28ae22bc2278ed11ec608ec813400980220884009800905220664247849f003e0dda004c0130afe004411080090036003c0138067001600740cc899500422e1424582d5004a115453e856701f6067c11781910672189a012c0110012006c0078013044200740058021170a122c4ca802700ce029c01280b501c61e6c8d4817702363f5c5cc402581620044004801b001e004c110801d001600845c2848b05aa009c033802502ee088447f88a50332265408d819f1732064419c8104804b004c0088221003a002c0108b850916066400780090036009c02c807d04ca034c27d84fd0a0244f416d819f02ee081c5528333026e3e12010c00f0022002400d80270afe106c09d84550162007c07692050142238200fc00f0022007a00ec00f0022004c24f801d003f0b3407f401d8026127c247800b001e0044004801b004e019c1bb89892a3a23043f18b7f235248a408d400b801e0044004801b004e004c0c9814f001606d400e848f09d227ca00ec00f0022002400d80270016020c0098221029e06d40fb814d13be0662005c0110012004c007801b004e002c0a38a7d02e615fc11082bd093e122c100815d1709004e00e8193003a00441108013003e008400780090036009c0338f9901d61e7441380250666080493882b2804b) (q (ReplayFast.packedGroup 4 0x1c5498001001208940058b6d001a2bf44f5400d800217ec27281570175001e0048007001a2ddc00a801716ea00240008131033e2a941b6818d0a5a2db4102834f01ee09ec5d9401780122a4a00ac009001a2ddc5498009000e065c4f580010536127406b8181008601040248263066e3e62006c00d00122dd4000829b0c9e004e0cb8011801227aa006c009152600240038131033e002c5b6800100122adc09180b508ea2bf45b2400b80122dd2003c001001211fc24d84a10946002c0038b6c80170004004849b060e000400484a309362db4000800909360a540cd819713d626045ba800b07062a4a005c00100121284248849b02022d92003c579094e00a42d24001801a04c4003819f0012002c00b80130012004400680170a4e0004380800b24e2209440f801907624d74528806b07ae1ae400a839e8033003400b9271104a207c4118801002215f4265815f0b1e00043808571003254ec07d8a5102fe1ae4053823d142a52dc99783a12a72012a00cc00b0675005e00580070331005611e801a80231c4c000c00b000e0664000800d002201c40058527002a165c41291a9250623047768b39071603ec1d092928003002400b800d002201c4003800b056e149c00a8597105a1e7c000924d016a02b407240178012002c18340118012) (ReplayFast.packedGroup 3 0x243a882db00060cec003800903321c7c2b88131033e002c1f2811710bd002e004819902be493414580b5005a0dda004c33b000e065c0e881b8800f00540048007001a149c19b802a800f0024003802303260042004c01d0026001c1a080210336003417a800a800f001c006819b003a064c007400180020024112402d88ea0002015c34f000100a600491d30001009e004841e804b06340004023912a0002010c29b0001007e32e8000803b00245b6401b890a000200cc49b0001005e1028000802b0024183400d80122602003c00916ea00340cb800100120034003829b002e27ac327849d16ee168c07b400d8012))) (q (ReplayFast.packedGroup 2 0x2e0dc800100060b840de4001801606e4003833b2b820002005c1970003001c05f80010032002c0c9801703aa403a005c3770332001c0058415003626644108807017e005c1b68aa5004a06b4000827b01b5002e00181bc8013001c1a393611331000e0018009017e064c15940098b22065c0cd80268007) (q (ReplayFast.packedGroup 1 0x2c2c880090002000c00b81b10379002e003833b03e6002a004c0070676002c0f9800d001600241f2400d800e0cec00595c10002000c00b8b290379) (ReplayFast.packedGroup 0 0x600a400080048007007c0034001866e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36016 : (runProg 6 (evenMask 217) (s36016,get4 s36016 0) p36016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h78 h80 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R Z7747 u28 28) u64 64),(R u1 Z3 1)⟩,⟨Z1022,Z5306,Z1022,Z1022⟩,⟨Z1881,(R Z6346 u64 64),Z1881,Z1881⟩,⟨(R u113 Z2603 113),(R Z7127 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z183,Z4108,Z183,Z183⟩,⟨(R u87 Z1196 87),(R (R Z5670 u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,Z6713,Z2050,Z2050⟩,⟨(R Z2811 u23 23),Z7411,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4704 u62 62) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5757,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z6847 u28 28) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7511 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z5034 u62 62) u126 126),Z724,Z724⟩,⟨Z1656,Z5843,Z1656,Z1656⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6972 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3315 u124 124),Z7639,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7770 u94 94),Z35⟩,⟨Z1038,Z5374,Z1038,Z1038⟩,⟨(R u109 Z1930 109),(R Z6460 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,Z7159,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z237 65),Z4252,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1236 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2068 8),Z6740,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2834,Z7431,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z545 107),Z4932,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,Z5778,Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z6873 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3007 43),(R Z7563 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5056 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5859,Z1731,Z1731⟩,⟨(R u80 Z2480 80),(R Z6995 u28 28),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3432,(R Z7658 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R Z7791 u94 94),(R u65 Z68 65)⟩,⟨(R u22 Z1103 22),Z5392,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1981,(R (R Z6534 u28 28) u94 94),Z1981,Z1981⟩,⟨(R u49 Z2693 49),Z7223,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u87 Z340 87),Z4534,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1315 26),(R (R Z5715 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2100 u72 72),(R Z6792 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2868,(R Z7455 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z596 80),Z4994,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1578,Z5795,Z1578,Z1578⟩,⟨(R u45 Z2306 45),(R Z6907 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3117 45),(R Z7587 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z936,Z5259,Z936,Z936⟩,⟨Z1782,(R Z5994 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z7015 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7680,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,Z7833,(R u65 Z128 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2006,Z6630,Z2006,Z2006⟩,⟨Z2763,(R Z7259 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z372 8),Z4620,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1389,(R (R Z5736 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2202,(R Z6819 u28 28),Z2202,Z2202⟩,⟨Z2885,(R Z7482 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5016,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1611,Z5818,Z1611,Z1611⟩,⟨(R u109 Z2323 109),(R Z6949 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R Z7611 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z993,(R Z5282 u124 124),Z993,Z993⟩,⟨Z1853,(R Z6098 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z7073 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7710,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R Z7754 u28 28),(R u65 Z21 65)⟩,⟨Z1026,(R Z5311 u124 124),Z1026,Z1026⟩,⟨Z1885,(R Z6400 u64 64),Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R Z7135 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4116 u62 62) u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1200 87),(R Z5677 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2054,(R Z6721 u28 28),Z2054,Z2054⟩,⟨Z2816,Z7417,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4716 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1466,Z5763,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z6851 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2960,(R Z7527 u28 28),Z2960,Z2960⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5040 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1660,(R Z5847 u124 124),Z1660,Z1660⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6976,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3319,(R Z7646 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z7777 u94 94),(R u1 Z39 1)⟩,⟨Z1042,Z5378,Z1042,Z1042⟩,⟨Z1953,Z6470,Z1953,Z1953⟩,⟨Z2667,(R Z7169 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z4294,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u26 Z1255 26),Z5701,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2077,(R Z6755 u94 94),Z2077,Z2077⟩,⟨Z2844,(R Z7435 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),Z4941,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),Z5782,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2250 43),(R Z6883 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R Z7569 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5203,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5864 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R Z6999 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,(R Z7666 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R (R Z7796 u64 64) u94 94),(R u1 Z89 1)⟩,⟨(R u22 Z1107 22),Z5396,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1985,(R Z6580 u94 94),Z1985,Z1985⟩,⟨(R u113 Z2713 113),Z7234,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4547 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1325 26),(R Z5722 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6800,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2872,(R Z7459 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z5000 u62 62) u126 126),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1585,Z5801,Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z6933,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3147 109),(R Z7593 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z5266 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u43 Z1802 43),(R Z6028 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),Z7022,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3525,(R Z7684 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3868,Z7837,(R u8 Z148 8)⟩,⟨(R u87 Z1181 87),Z5654,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,Z6666,Z2021,Z2021⟩,⟨(R Z2783 u86 86),(R (R Z7264 u64 64) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4662 u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1407,(R Z5744 u124 124),Z1407,Z1407⟩,⟨(R u43 Z2212 43),Z6824,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,(R Z7487 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u109 Z659 109),Z5021,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1615 87),(R (R Z5826 u62 62) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2327 109),Z6960,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3258,(R Z7617 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1001,Z5287,Z1001,Z1001⟩,⟨Z1861,(R Z6232 u64 64),Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R Z7086 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,(R Z7731 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R Z7759 u28 28),(R u65 Z25 65)⟩,⟨Z1030,Z5363,Z1030,Z1030⟩,⟨Z1889,(R Z6410 u28 28),Z1889,Z1889⟩,⟨Z2645,(R Z7140 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z4214,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5683,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2059 8),Z6725,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2820 87),(R Z7422 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4730 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1477,Z5767,Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7534 u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R (R Z5045 u62 62) u126 126),Z776,Z776⟩,⟨(R u80 Z1670 80),(R Z5851 u124 124),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2435,Z6980,Z2435,Z2435⟩,⟨Z3339,(R Z7650 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R Z7782 u94 94),(R u1 Z44 1)⟩,⟨(R Z1093 u86 86),Z5382,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1962,Z6476,Z1962,Z1962⟩,⟨(R Z2676 u124 124),Z7196,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z291 78),Z4470,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1301 u90 90),(R Z5706 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,Z6781,Z2083,Z2083⟩,⟨Z2852,(R (R Z7444 u28 28) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z565,Z4946,Z565,Z565⟩,⟨(R u26 Z1520 26),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2270 107),(R Z6891 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),Z7573,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z883,Z5247,Z883,Z883⟩,⟨Z1771,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z7003 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,(R Z7672 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R Z7816 u64 64),(R u1 Z100 1)⟩,⟨(R u22 Z1111 22),Z5403,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1989,(R Z6588 u94 94),Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z7242,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4582 u62 62) u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5727,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6806,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,Z7468,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z610 80),Z5004,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1599,Z5807,Z1599,Z1599⟩,⟨(R u109 Z2314 109),Z6938,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z7598 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z970,Z5270,Z970,Z970⟩,⟨(R u107 Z1819 107),Z6054,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),Z7027,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,(R Z7693 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3882,(R Z7842 u64 64),(R u8 Z159 8)⟩,⟨(R u87 Z1185 87),Z5659,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2035,Z6690,Z2035,Z2035⟩,⟨Z2787,Z7398,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5749,Z1411,Z1411⟩,⟨(R u43 Z2221 43),(R Z6830 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2893,(R Z7492 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5025,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1621,(R (R Z5833 u62 62) u126 126),Z1621,Z1621⟩,⟨(R u45 Z2331 45),Z6964,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7623,Z3263,Z3263⟩⟩,⟨⟨(R Z1014 u28 28),Z5294,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1867,Z6302,Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z7103,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R (R Z7735 u28 28) u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7764 u28 28),(R u65 Z29 65)⟩,⟨Z1034,(R Z5370 u124 124),Z1034,Z1034⟩,⟨(R u45 Z1905 45),Z6442,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2651,Z7146,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4246 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1220 8),(R Z5690 u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2064 8),Z6734,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2828 87),Z7427,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4927,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1504,(R Z5771 u124 124),Z1504,Z1504⟩,⟨Z2242,Z6869,Z2242,Z2242⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7538 u64 64) u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z5051 u124 124),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5855 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6991 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3392,(R Z7654 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R (R Z7786 u64 64) u94 94),(R u65 Z64 65)⟩,⟨(R u22 Z1099 22),Z5386,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1973,Z6486,Z1973,Z1973⟩,⟨(R Z2680 u124 124),Z7203,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4504 u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1306,Z5711,Z1306,Z1306⟩,⟨Z2092,Z6787,Z2092,Z2092⟩,⟨(R Z2864 u64 64),(R Z7451 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4950 u62 62) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1572,Z5791,Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z6897,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7577 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5253,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1778,Z5972,Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z7007 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7676,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,Z7821,(R u65 Z118 65)⟩,⟨(R u22 Z1115 22),(R (R Z5410 u62 62) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1993,(R (R Z6598 u64 64) u94 94),Z1993,Z1993⟩,⟨Z2734,(R Z7251 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4614 u62 62) u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1384 u28 28),Z5731,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2177,Z6812,Z2177,Z2177⟩,⟨Z2881,Z7474,Z2881,Z2881⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z5010 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1605,Z5813,Z1605,Z1605⟩,⟨(R u109 Z2319 109),Z6942,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3236 u64 64),(R Z7602 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z986,(R (R Z5275 u62 62) u126 126),Z986,Z986⟩,⟨Z1837,(R Z6068 u94 94),Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z7033 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R Z7701 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,Z3886,(R Z7848 u64 64),Z175⟩,⟨(R u87 Z1189 87),Z5664,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,(R Z6700 u64 64),Z2046,Z2046⟩,⟨Z2804,Z7405,Z2804,Z2804⟩⟩,⟨⟨Z455,(R (R Z4687 u62 62) u126 126),Z455,Z455⟩,⟨Z1447,Z5753,Z1447,Z1447⟩,⟨(R u43 Z2225 43),(R Z6842 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),Z7506,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5029,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5838,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6968,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7629 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1018,(R (R Z5301 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1876,Z6328,Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z7113,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3653,(R (R Z7739 u28 28) u94 94),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7748 u28 28),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5308 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1882,(R Z6348 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R (R Z7128 u28 28) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z187,(R (R Z4113 u62 62) u126 126),Z187,Z187⟩,⟨(R u87 Z1197 87),Z5671,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,Z6716,Z2051,Z2051⟩,⟨(R Z2812 u23 23),(R Z7413 u28 28),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u26 Z473 26),Z4706,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5758 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2230 107),(R Z6848 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R (R Z7522 u28 28) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z746 u16 16),Z5035,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1657 80),(R Z5844 u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6973 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7642 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7772 u94 94),(R u1 Z36 1)⟩,⟨Z1039,Z5375,Z1039,Z1039⟩,⟨(R u109 Z1931 109),Z6462,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,Z7160,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),Z4268,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1245,Z5697,Z1245,Z1245⟩,⟨(R u8 Z2069 8),Z6742,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2840,Z7432,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z547 107),(R Z4934 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,Z5779,Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z6874,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R Z7566 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5197,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1742,Z1742⟩,⟨(R u80 Z2481 80),(R Z6996 u28 28),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3433,(R (R Z7659 u64 64) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7792 u94 94),(R u65 Z69 65)⟩,⟨(R u22 Z1104 22),Z5393,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1982,(R Z6554 u28 28),Z1982,Z1982⟩,⟨(R u49 Z2694 49),(R Z7228 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,(R Z4542 u124 124),Z341,Z341⟩,⟨(R u26 Z1316 26),Z5716,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2101 u72 72),Z6793,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2869,(R Z7456 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z597 80),Z4997,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1579,Z5798,Z1579,Z1579⟩,⟨(R u45 Z2307 45),(R Z6908 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3121 45),(R (R Z7588 u28 28) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z958 u23 23),Z5263,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1784,(R Z5996 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z7016,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3512,(R Z7681 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7834,(R u65 Z130 65)⟩,⟨(R u87 Z1178 87),(R Z5416 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2017,Z6638,Z2017,Z2017⟩,⟨Z2772,(R Z7260 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4636,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1390,Z5737,Z1390,Z1390⟩,⟨Z2203,(R Z6820 u94 94),Z2203,Z2203⟩,⟨Z2886,Z7483,Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5018 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1612 87),Z5819,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2324 109),(R Z6950 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3244,Z7612,Z3244,Z3244⟩⟩,⟨⟨Z995,(R (R Z5283 u62 62) u126 126),Z995,Z995⟩,⟨Z1856,(R Z6100 u64 64),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7076,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,(R Z7711 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7755 u28 28),(R u65 Z22 65)⟩,⟨Z1027,(R (R Z5312 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1886,Z6402,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4206,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1201,(R (R Z5678 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u8 Z2056 8),(R Z6722 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2817 87),Z7418,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z496 78),Z4720,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1467,Z5764,Z1467,Z1467⟩,⟨(R u107 Z2235 107),(R Z6852 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2961 26),(R (R Z7530 u28 28) u64 64),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z750,Z5041,Z750,Z750⟩,⟨(R u80 Z1661 80),(R (R Z5848 u62 62) u126 126),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6977,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,(R Z7647 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7778 u94 94),(R u1 Z41 1)⟩,⟨(R Z1068 u23 23),(R Z5379 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,Z6471,Z1955,Z1955⟩,⟨Z2670,Z7191,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z251 8),Z4296,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1292,(R (R Z5703 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2078,Z6758,Z2078,Z2078⟩,⟨Z2846,Z7438,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z556 107),Z4942,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1516 u94 94),(R Z5783 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2251 43),Z6886,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),Z7570,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5204,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R (R Z7000 u28 28) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,Z7667,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R Z7807 u64 64),(R u1 Z90 1)⟩,⟨(R u22 Z1108 22),Z5398,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1986,(R Z6582 u94 94),Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z7237 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4548 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1326 26),(R (R Z5723 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6801,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2874,(R (R Z7460 u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨Z605,Z5001,Z605,Z605⟩,⟨Z1588,Z5802,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z6934,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),(R Z7595 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z967 87),Z5267,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1807,Z6042,Z1807,Z1807⟩,⟨Z2522,Z7023,Z2522,Z2522⟩,⟨Z3533,(R Z7686 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z150,Z3875,Z7838,Z150⟩,⟨(R u87 Z1182 87),Z5655,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2025,(R Z6672 u64 64),Z2025,Z2025⟩,⟨(R (R Z2784 u86 86) u126 126),Z7279,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4664 u124 124),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1408,(R (R Z5745 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2213 43),Z6825,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2890,(R Z7488 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u109 Z660 109),Z5022,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1616 87),Z5828,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2328 109),(R Z6961 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7618,Z3260,Z3260⟩⟩,⟨⟨Z1002,(R (R Z5290 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1862,Z6296,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z7097 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,(R Z7732 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7761 u28 28),(R u65 Z26 65)⟩,⟨Z1031,Z5364,Z1031,Z1031⟩,⟨Z1890,(R Z6414 u94 94),Z1890,Z1890⟩,⟨Z2646,(R Z7141 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z206 1),Z4236,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1216 22),(R (R Z5685 u62 62) u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2060,Z6727,Z2060,Z2060⟩,⟨Z2821,(R Z7424 u28 28),Z2821,Z2821⟩⟩,⟨⟨Z512,(R (R Z4732 u62 62) u126 126),Z512,Z512⟩,⟨Z1489,Z5768,Z1489,Z1489⟩,⟨(R u107 Z2239 107),Z6857,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7535 u94 94),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z5048 u124 124),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u80 Z1671 80),(R (R Z5852 u62 62) u126 126),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R Z2456 u64 64),(R Z6981 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,(R (R Z7651 u28 28) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R Z7783 u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1096 22),Z5383,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1965,Z6478,Z1965,Z1965⟩,⟨Z2677,Z7197,Z2677,Z2677⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4492,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1302 u90 90),(R (R Z5707 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,(R Z6783 u28 28),Z2086,Z2086⟩,⟨Z2853,(R Z7447 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4947,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u22 Z1521 22),(R Z5787 u124 124),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2272 107),(R Z6892 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3047 u124 124),Z7574,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u26 (R u22 Z894 22) 26),Z5248,(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨Z1772,(R Z5870 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z7004 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,Z7673,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R Z7817 u64 64),(R u65 Z115 65)⟩,⟨(R u22 Z1112 22),Z5404,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1990,(R Z6594 u94 94),Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z7246,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4584 u62 62) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1360,Z5728,Z1360,Z1360⟩,⟨Z2155,(R Z6808 u28 28),Z2155,Z2155⟩,⟨Z2878,Z7469,Z2878,Z2878⟩⟩,⟨⟨Z611,Z5007,Z611,Z611⟩,⟨(R u87 Z1600 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2315 109),Z6939,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3232 u64 64),(R Z7599 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z5271,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1827 107),Z6056,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R Z7030 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R Z7695 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3883,Z7843,(R u8 Z160 8)⟩,⟨(R u87 Z1186 87),(R Z5660 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,Z6694,Z2038,Z2038⟩,⟨Z2790,Z7399,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z440 65),(R Z4684 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2222 43),Z6833,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7502 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z5026 u124 124),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1625,Z5834,Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z6965,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3298,(R Z7626 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z1015 u28 28),(R (R Z5296 u62 62) u126 126),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1869,Z6304,Z1869,Z1869⟩,⟨Z2574,(R Z7108 u28 28),Z2574,Z2574⟩,⟨Z3641,(R (R Z7736 u28 28) u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R (R Z7765 u28 28) u64 64),(R u65 Z30 65)⟩,⟨Z1035,(R (R Z5371 u62 62) u126 126),Z1035,Z1035⟩,⟨(R u109 Z1918 109),(R Z6446 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,(R Z7151 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4247 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1221 8),(R (R Z5691 u62 62) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2065 8),Z6736,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2831 87),Z7428,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4928,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1505,(R (R Z5772 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u43 Z2243 43),Z6870,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5052 u62 62) u126 126),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5856,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6992 u28 28) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3394,(R Z7655 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R Z7787 u94 94),(R u65 Z65 65)⟩,⟨(R u22 Z1100 22),(R Z5387 u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1975,Z6488,Z1975,Z1975⟩,⟨Z2681,Z7215,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4506 u62 62) u126 126),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u26 Z1312 26),Z5712,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2097 u72 72),Z6788,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2865 u64 64),(R (R Z7452 u28 28) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4951,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1573,Z5792,Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R Z6900 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7578 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z5256 u62 62) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1779,Z5976,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R Z7677 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R Z7822 u64 64),(R u65 Z125 65)⟩,⟨(R u22 Z1119 22),Z5411,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1994,(R (R Z6599 u64 64) u94 94),Z1994,Z1994⟩,⟨Z2737,(R Z7253 u28 28),Z2737,Z2737⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4615 u62 62) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1385 u28 28),Z5733,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2178,Z6813,Z2178,Z2178⟩,⟨Z2882,Z7475,Z2882,Z2882⟩⟩,⟨⟨(R u45 Z633 45),Z5011,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1607 87),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2320 109),Z6943,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3238,(R Z7603 u94 94),Z3238,Z3238⟩⟩,⟨⟨Z989,Z5276,Z989,Z989⟩,⟨Z1847,Z6074,Z1847,Z1847⟩,⟨(R u49 Z2531 49),(R Z7036 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3609,(R Z7703 u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z176,Z4056,(R Z7850 u64 64),Z176⟩,⟨(R u87 Z1190 87),Z5666,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,(R Z6708 u64 64),Z2047,Z2047⟩,⟨Z2808,Z7406,Z2808,Z2808⟩⟩,⟨⟨Z459,(R (R Z4688 u62 62) u126 126),Z459,Z459⟩,⟨Z1456,Z5754,Z1456,Z1456⟩,⟨(R u107 Z2226 107),(R Z6843 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z7507,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5031,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5839,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6969,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7632 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1019,Z5302,Z1019,Z1019⟩,⟨Z1878,Z6332,Z1878,Z1878⟩,⟨(R u49 Z2587 49),Z7114,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3654,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R Z7750 u28 28),(R u65 Z19 65)⟩,⟨Z1024,Z5309,Z1024,Z1024⟩,⟨Z1883,Z6356,Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R Z7131 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4114 u62 62) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1198 87),Z5675,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2052,Z6718,Z2052,Z2052⟩,⟨(R Z2813 u23 23),(R Z7414 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u26 Z475 26),Z4708,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1464 u124 124),(R (R Z5759 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2232 107),(R Z6849 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u26 Z2950 26),(R Z7525 u28 28),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z747 u16 16),Z5038,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1658,(R (R Z5845 u62 62) u126 126),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6974,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,(R (R Z7643 u28 28) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R (R Z7775 u64 64) u94 94),(R u1 Z37 1)⟩,⟨Z1040,Z5376,Z1040,Z1040⟩,⟨Z1939,Z6466,Z1939,Z1939⟩,⟨Z2664,(R Z7162 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z244,Z4270,Z244,Z244⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5699 u124 124),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2070,Z6743,Z2070,Z2070⟩,⟨Z2841,(R Z7433 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4935 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1513 u94 94),(R Z5780 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2248 43),(R Z6877 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3011 43),Z7567,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5198,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z5861 u124 124),Z1754,Z1754⟩,⟨Z2482,(R Z6997 u28 28),Z2482,Z2482⟩,⟨Z3434,Z7661,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R (R Z7793 u64 64) u94 94),(R u65 Z70 65)⟩,⟨(R u22 Z1105 22),(R Z5394 u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1983,(R Z6574 u94 94),Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R Z7229 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4545 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1317 26),Z5717,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6794,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R Z7457 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z599,Z4998,Z599,Z599⟩,⟨Z1582,(R Z5799 u124 124),Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z6913,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3143 109),(R Z7590 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z959 u23 23),Z5264,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1789 43),Z6012,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z7018,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3517,Z7682,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3864,Z7835,Z139⟩,⟨(R u87 Z1179 87),(R (R Z5417 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,(R Z6650 u64 64),Z2018,Z2018⟩,⟨(R Z2781 u126 126),(R Z7261 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4642 u62 62) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1395,Z5738,Z1395,Z1395⟩,⟨Z2204,Z6822,Z2204,Z2204⟩,⟨Z2887,Z7484,Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5019 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1613 87),(R (R Z5821 u62 62) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2325 109),(R Z6958 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3248,Z7613,Z3248,Z3248⟩⟩,⟨⟨Z996,Z5284,Z996,Z996⟩,⟨Z1858,(R Z6198 u94 94),Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z7078,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,(R Z7722 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R Z7757 u28 28),(R u65 Z23 65)⟩,⟨Z1028,Z5358,Z1028,Z1028⟩,⟨Z1887,Z6404,Z1887,Z1887⟩,⟨Z2626,(R Z7138 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z193 u72 72),Z4208,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u22 Z1212 22),Z5680,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2057,Z6723,Z2057,Z2057⟩,⟨Z2818,Z7419,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1468,(R Z5765 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2236 107),(R Z6853 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u26 Z2962 26),(R Z7532 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u80 Z755 80),Z5042,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1668 80),Z5849,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6978,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,(R Z7648 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7779 u94 94),(R u1 Z42 1)⟩,⟨(R u87 Z1082 87),(R (R Z5380 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1956,Z6472,Z1956,Z1956⟩,⟨Z2673,(R Z7192 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R Z4308 u62 62) u126 126),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1293,Z5704,Z1293,Z1293⟩,⟨Z2080,Z6779,Z2080,Z2080⟩,⟨Z2847,Z7442,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z557 107),Z4943,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),(R (R Z5784 u62 62) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2252 43),Z6888,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),Z7571,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5206 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R Z5867 u124 124),Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R Z7001 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z7668,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R Z7811 u64 64),(R u1 Z91 1)⟩,⟨(R u22 Z1109 22),Z5399,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1987,(R Z6584 u94 94),Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R Z7238 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4550,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1327 26),Z5724,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6802,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2875,Z7464,Z2875,Z2875⟩⟩,⟨⟨(R u80 Z608 80),Z5002,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1591,(R Z5804 u124 124),Z1591,Z1591⟩,⟨(R u45 Z2312 45),(R Z6936 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3151 109),(R (R Z7596 u28 28) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u87 Z968 87),Z5268,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1815 107),Z6044,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),Z7024,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3564,(R Z7687 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3880,(R Z7839 u64 64),(R u8 Z152 8)⟩,⟨(R u87 Z1183 87),Z5656,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2026,Z6674,Z2026,Z2026⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7282 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z406,(R (R Z4668 u62 62) u126 126),Z406,Z406⟩,⟨Z1409,Z5746,Z1409,Z1409⟩,⟨(R u43 Z2214 43),Z6826,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2891,Z7489,Z2891,Z2891⟩⟩,⟨⟨(R u109 Z663 109),Z5023,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1617,(R (R Z5830 u62 62) u126 126),Z1617,Z1617⟩,⟨Z2329,(R Z6962 u94 94),Z2329,Z2329⟩,⟨Z3261,Z7619,Z3261,Z3261⟩⟩,⟨⟨Z1005,Z5292,Z1005,Z1005⟩,⟨Z1863,Z6298,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z7098 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,(R (R Z7733 u28 28) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R (R Z7762 u28 28) u64 64),(R u65 Z27 65)⟩,⟨Z1032,Z5368,Z1032,Z1032⟩,⟨(R u45 Z1892 45),(R Z6416 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,(R Z7142 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z4240,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5688,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2061,(R Z6730 u64 64),Z2061,Z2061⟩,⟨(R u87 Z2822 87),(R Z7425 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4921,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1490,Z5769,Z1490,Z1490⟩,⟨(R u107 Z2240 107),(R Z6862 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7536 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5049 u62 62) u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1673 u94 94),Z5853,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2457 u16 16),(R Z6982 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3359,(R Z7652 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R Z7784 u94 94),(R u65 Z62 65)⟩,⟨(R u22 Z1097 22),Z5384,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1967,Z6480,Z1967,Z1967⟩,⟨(R Z2678 u124 124),Z7200,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z300,Z4493,Z300,Z300⟩,⟨(R Z1304 u90 90),Z5709,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R Z6784 u94 94),Z2087,Z2087⟩,⟨Z2856,(R Z7448 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R Z587 u16 16),Z4948,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 (R u22 Z1524 22) 26),(R (R Z5788 u62 62) u126 126),(R u26 (R u22 Z1524 22) 26),(R u26 (R u22 Z1524 22) 26)⟩,⟨(R u107 Z2273 107),Z6893,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3073 u64 64),Z7575,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u26 (R u22 Z900 22) 26),Z5251,(R u26 (R u22 Z900 22) 26),(R u26 (R u22 Z900 22) 26)⟩,⟨Z1774,(R (R Z5871 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z7005 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,Z7674,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3835,Z7818,(R u65 Z116 65)⟩,⟨(R u22 Z1113 22),(R (R Z5406 u62 62) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1991,(R Z6596 u94 94),Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R Z7247 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4586,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1371,(R Z5729 u124 124),Z1371,Z1371⟩,⟨Z2175,(R Z6809 u94 94),Z2175,Z2175⟩,⟨Z2879,Z7470,Z2879,Z2879⟩⟩,⟨⟨Z615,Z5008,Z615,Z615⟩,⟨Z1602,(R Z5811 u124 124),Z1602,Z1602⟩,⟨(R u109 Z2316 109),Z6940,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),(R Z7600 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),Z5272,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1828 107),(R Z6062 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z7031,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,(R (R Z7696 u28 28) u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,Z3884,(R Z7845 u64 64),Z161⟩,⟨(R u87 Z1187 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,Z6696,Z2043,Z2043⟩,⟨Z2795,(R Z7401 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4685 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1444,(R Z5751 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2223 43),(R Z6838 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,(R Z7503 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5027 u62 62) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1627,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1627,Z1627⟩,⟨(R u109 Z2356 109),Z6966,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3299,Z7627,Z3299,Z3299⟩⟩,⟨⟨Z1016,Z5297,Z1016,Z1016⟩,⟨Z1870,(R Z6314 u94 94),Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R Z7109 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,(R (R Z7737 u28 28) u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3741,(R (R Z7767 u28 28) u64 64),(R u65 Z32 65)⟩,⟨Z1036,Z5372,Z1036,Z1036⟩,⟨(R u109 Z1924 109),(R Z6448 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2653,Z7156,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4248 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1232 87),Z5693,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2066,(R Z6738 u28 28),Z2066,Z2066⟩,⟨(R u87 Z2832 87),Z7429,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4929,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,Z5775,Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z6871,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3002 43),Z7557,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z5054 u62 62) u124 124) u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5857 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2477 80),(R Z6993 u28 28),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3395,(R Z7656 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7788 u94 94),(R u65 Z66 65)⟩,⟨(R u22 Z1101 22),(R (R Z5388 u62 62) u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1976,(R Z6490 u64 64),Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R Z7217 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4508 u62 62) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1313 26),Z5713,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2098 u72 72),Z6789,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2866 u64 64),(R Z7453 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4991,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1575,(R Z5793 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z6904,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7579 u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z5257,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1780,Z5982,Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z7010,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z7678,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R Z7826 u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1175 87),(R Z5412 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,(R (R Z6600 u64 64) u94 94),Z1995,Z1995⟩,⟨(R u22 Z2750 22),(R Z7255 u28 28),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4616 u62 62) u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1387,Z5734,Z1387,Z1387⟩,⟨Z2200,Z6814,Z2200,Z2200⟩,⟨Z2883,(R Z7478 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u45 Z634 45),Z5012,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1609 87),(R Z5815 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2321 109),(R Z6945 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,(R (R Z7604 u64 64) u94 94),Z3239,Z3239⟩⟩,⟨⟨Z990,Z5280,Z990,Z990⟩,⟨Z1849,Z6078,Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z7069,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7704 u64 64) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z4078,(R Z7851 u64 64),Z177⟩,⟨(R u87 Z1194 87),Z5667,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R Z6710 u64 64),Z2048,Z2048⟩,⟨(R Z2809 u23 23),Z7407,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u26 Z462 26),Z4696,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1460 u90 90),Z5755,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2227 107),(R Z6844 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z7508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z715 78),Z5032,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5840 u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6970 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7633 u28 28),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1020,(R Z5304 u124 124),Z1020,Z1020⟩,⟨Z1879,Z6334,Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R Z7117 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3656,(R Z7742 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R (R Z7753 u28 28) u64 64),(R u65 Z20 65)⟩,⟨Z1025,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1025,Z1025⟩,⟨Z1884,Z6384,Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R Z7133 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4115 u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1199 87),Z5676,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2053 8),Z6719,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2815,Z7415,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z486 78),(R Z4712 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5761,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2233 107),(R Z6850 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2956 26),(R Z7526 u28 28),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5039 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1659 80),Z5846,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6975,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3318,(R Z7644 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R Z7776 u94 94),(R u1 Z38 1)⟩,⟨Z1041,Z5377,Z1041,Z1041⟩,⟨Z1943,Z6469,Z1943,Z1943⟩,⟨Z2666,Z7165,Z2666,Z2666⟩⟩,⟨⟨Z247,Z4278,Z247,Z247⟩,⟨Z1254,(R (R Z5700 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2076,(R Z6747 u64 64),Z2076,Z2076⟩,⟨Z2843,(R Z7434 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z551 107),Z4936,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1514 u94 94),(R (R Z5781 u62 62) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),(R Z6880 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3018 43),(R Z7568 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5199,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R (R Z5862 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6998 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3436,Z7663,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R (R Z7795 u64 64) u94 94),(R u65 Z71 65)⟩,⟨(R u22 Z1106 22),(R (R Z5395 u62 62) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1984,(R Z6578 u94 94),Z1984,Z1984⟩,⟨(R u113 Z2712 113),Z7232,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4546 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1324 26),Z5721,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2871,(R Z7458 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z602 80),(R Z4999 u124 124),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1584,(R (R Z5800 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z6932,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R Z7592 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z960,(R Z5265 u124 124),Z960,Z960⟩,⟨(R u43 Z1801 43),Z6014,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2520 113),(R Z7021 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3519,Z7683,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R Z7836 u64 64),Z141⟩,⟨(R u87 Z1180 87),Z5653,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,Z6658,Z2020,Z2020⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7263 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4644 u62 62) u126 126),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1397,(R (R Z5741 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2206,Z6823,Z2206,Z2206⟩,⟨Z2888,(R Z7485 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u109 Z657 109),Z5020,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,Z5822,Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z6959,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3252,Z7614,Z3252,Z3252⟩⟩,⟨⟨Z999,Z5285,Z999,Z999⟩,⟨Z1859,Z6218,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z7081 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,(R Z7726 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7758 u28 28) u64 64),(R u65 Z24 65)⟩,⟨Z1029,(R (R Z5361 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1888,Z6406,Z1888,Z1888⟩,⟨Z2628,(R Z7139 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4210,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5682,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2058 8),Z6724,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2819,Z7420,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1471,(R (R Z5766 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2237 107),(R Z6854 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7533 u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z758 80),(R Z5044 u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1669,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6979,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3327,(R Z7649 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R (R Z7781 u64 64) u94 94),(R u1 Z43 1)⟩,⟨(R u87 Z1083 87),Z5381,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1959,Z6474,Z1959,Z1959⟩,⟨(R Z2675 u124 124),(R Z7193 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4312,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1296,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1296,Z1296⟩,⟨Z2081,Z6780,Z2081,Z2081⟩,⟨Z2850,(R Z7443 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z558 107),Z4944,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1518,Z5785,Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z6889,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),Z7572,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5207,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R (R Z5868 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z7002 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,Z7669,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z7814 u64 64),(R u1 Z92 1)⟩,⟨(R u22 Z1110 22),(R (R Z5401 u62 62) u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1988,(R Z6586 u94 94),Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z7239 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4576,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R u26 Z1328 26) u28 28),Z5725,(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,(R Z7467 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u80 Z609 80),Z5003,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1594 u23 23),(R (R Z5805 u62 62) u126 126),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2313 109),(R Z6937 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3153 u126 126),(R Z7597 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u87 Z969 87),Z5269,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1818 107),Z6052,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z7026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,(R (R Z7688 u28 28) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3881,(R Z7841 u64 64),(R u8 Z158 8)⟩,⟨(R u87 Z1184 87),Z5658,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,Z6678,Z2032,Z2032⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7292 u64 64),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R (R Z5748 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u43 Z2218 43),(R Z6828 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2892,(R Z7491 u28 28),Z2892,Z2892⟩⟩,⟨⟨(R u109 Z664 109),Z5024,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1618 87),Z5831,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),Z6963,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3262,(R Z7622 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z1008,Z5293,Z1008,Z1008⟩,⟨Z1864,Z6300,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z7101,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,(R (R Z7734 u28 28) u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R Z7763 u28 28),(R u65 Z28 65)⟩,⟨Z1033,Z5369,Z1033,Z1033⟩,⟨(R u45 Z1898 45),Z6434,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2648,(R (R Z7144 u64 64) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4245 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u8 Z1218 8),Z5689,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2062 8),Z6733,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2823 87),Z7426,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4926,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1503,Z5770,Z1503,Z1503⟩,⟨(R u107 Z2241 107),Z6863,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7537 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5050,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5854 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6983 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3388,(R Z7653 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R Z7785 u94 94),(R u65 Z63 65)⟩,⟨(R u22 Z1098 22),Z5385,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1972,Z6482,Z1972,Z1972⟩,⟨(R Z2679 u124 124),(R Z7201 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z304 8),Z4496,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1305 u90 90),Z5710,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2089,Z6786,Z2089,Z2089⟩,⟨Z2859,(R Z7449 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4949 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u26 (R u22 Z1530 22) 26),Z5789,(R u26 (R u22 Z1530 22) 26),(R u26 (R u22 Z1530 22) 26)⟩,⟨(R u107 Z2275 107),Z6895,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7576,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5252,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1775,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R Z7006 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z7675,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7819,(R u65 Z117 65)⟩,⟨(R u22 Z1114 22),(R Z5409 u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1992,(R (R Z6597 u64 64) u94 94),Z1992,Z1992⟩,⟨Z2731,(R (R Z7248 u28 28) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4613 u62 62) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1383 u28 28),(R (R Z5730 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2176,Z6811,Z2176,Z2176⟩,⟨Z2880,(R Z7473 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z618,(R Z5009 u124 124),Z618,Z618⟩,⟨(R u87 Z1603 87),(R (R Z5812 u62 62) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2317 109),Z6941,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),(R Z7601 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z982,Z5273,Z982,Z982⟩,⟨Z1833,(R Z6066 u94 94),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z7032,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7699 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3885,(R Z7847 u64 64),Z165⟩,⟨(R u87 Z1188 87),Z5662,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,(R Z6698 u64 64),Z2044,Z2044⟩,⟨Z2801,(R Z7402 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4686 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1445,(R (R Z5752 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2224 43),(R (R Z6839 u28 28) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),Z7505,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5028,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5837 u62 62) u126 126),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 Z2357 109),Z6967,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3310,Z7628,Z3310,Z3310⟩⟩,⟨⟨Z1017,Z5298,Z1017,Z1017⟩,⟨Z1875,(R Z6316 u94 94),Z1875,Z1875⟩,⟨(R u49 Z2578 49),Z7112,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3652,(R (R Z7738 u28 28) u94 94),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3756,(R (R Z7768 u28 28) u64 64),(R u65 Z34 65)⟩,⟨Z1037,Z5373,Z1037,Z1037⟩,⟨(R u109 Z1925 109),(R Z6458 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,Z7158,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z233 65),Z4250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1234 87),Z5694,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u8 Z2067 8),(R Z6739 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2833 87),Z7430,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4930,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,(R (R Z5777 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z6872,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),Z7562,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5055 u124 124),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5858 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u80 Z2479 80),(R Z6994 u28 28),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3399,(R Z7657 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R (R Z7790 u64 64) u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1102 22),Z5389,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1979,(R Z6492 u64 64),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R Z7218 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z326 u23 23),Z4514,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u26 Z1314 26),(R Z5714 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2099 u72 72),Z6790,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2867,(R Z7454 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z594,Z4993,Z594,Z594⟩,⟨Z1576,(R (R Z5794 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z6905,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z7584,Z3105,Z3105⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5258,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1781,Z5984,Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z7012,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7679,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R Z7829 u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z1176 87),(R (R Z5413 u62 62) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,Z6606,Z1996,Z1996⟩,⟨(R Z2755 u62 62),(R (R Z7256 u28 28) u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u8 Z369 8),Z4618,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1388,(R Z5735 u124 124),Z1388,Z1388⟩,⟨Z2201,(R Z6817 u64 64),Z2201,Z2201⟩,⟨Z2884,Z7479,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5013,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(R (R Z5816 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u109 Z2322 109),Z6947,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3241,Z7608,Z3241,Z3241⟩⟩,⟨⟨Z992,Z5281,Z992,Z992⟩,⟨Z1850,Z6086,Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z7072 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,Z7708,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,⟨(R u87 Z1195 87),(R Z5669 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R Z6712 u64 64),Z2049,Z2049⟩,⟨(R Z2810 u23 23),(R Z7410 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z463,(R (R Z4702 u62 62) u126 126),Z463,Z463⟩,⟨(R (R Z1461 u90 90) u124 124),Z5756,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),(R Z6846 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),Z7510,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z5033 u124 124),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5841 u62 62) u126 126),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6971,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3314 u126 126),(R Z7634 u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1021,(R (R Z5305 u62 62) u126 126),Z1021,Z1021⟩,⟨Z1880,Z6336,Z1880,Z1880⟩,⟨(R u113 Z2602 113),Z7122,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3660,(R Z7746 u28 28),Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36016 ok36016)
