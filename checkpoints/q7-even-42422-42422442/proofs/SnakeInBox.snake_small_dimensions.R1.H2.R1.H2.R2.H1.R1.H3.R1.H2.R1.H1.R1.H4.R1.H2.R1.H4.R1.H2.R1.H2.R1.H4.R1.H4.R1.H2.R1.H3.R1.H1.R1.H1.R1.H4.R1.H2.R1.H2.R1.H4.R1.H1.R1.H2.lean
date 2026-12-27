import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s33713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913268928) (lf 57349) (lf 57349)) (node (lf 3288670247) (lf 92369177608216) (lf 3288670247) (lf 3288670247)) (node (lf 106115691405495) (lf 9297969753449839362088) (lf 106115691405495) (lf 106115691405495)) (node (lf 16980386013) (lf 1071972721737187378) (lf 16980386013) (lf 16980386013))) (node (node (lf 9740205152083657170950) (lf 3277113) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 9298113875234985246772) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 6272559594774731063308) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 133603213598867) (lf 6862900447727854010392) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929432590) (lf 950340894631034892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 6567788577942053109796) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 107213926793244) (lf 1302559) (lf 1302559)) (node (lf 8254906427) (lf 900818886352863260) (lf 8254906427) (lf 8254906427)) (node (lf 1827033) (lf 950363985986175012) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 8707908142365311565886) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3293449) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 12080021532) (lf 97318121824421) (lf 97318121824421)) (node (lf 532543) (lf 9298023796645367906344) (lf 532543) (lf 532543)) (node (lf 1585320401457348696) (lf 1098994320709419076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885787659) (lf 3375433) (lf 2885787659) (lf 2885787659)) (node (lf 4228259879) (lf 105565599039546) (lf 4228259879) (lf 4228259879)) (node (lf 8560262138234951729288) (lf 7527136375461634375738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 8781415867995595816972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954846693886673028) (lf 10939990040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852171301) (lf 6715425574329711493144) (lf 7852171301) (lf 7852171301)) (node (lf 5436465229) (lf 950373879980359692) (lf 5436465229) (lf 5436465229)) (node (lf 139654017630414) (lf 8781451909986754379812) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12886196376) (lf 138551552344092) (lf 12886196376) (lf 12886196376)) (node (lf 1126002723126591642) (lf 1144016568389681180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729173) (lf 950367284655325222) (lf 729173) (lf 729173)) (lf 8523849851))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 3959791659) (lf 105563719991326) (lf 3959791659) (lf 3959791659)) (node (lf 97926681079912863791333380) (lf 7822239236948668891180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11142328850567661961254) (lf 113263120072776) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 42336231399437) (lf 9298167931624653324364) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 34638307680295) (lf 9298077831044803428376) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 950356287928270862) (lf 696403) (lf 696403)) (node (lf 1657384043480219696) (lf 7010555475006696325162) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 88255274378863047984037892) (lf 918841538447507508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140525) (lf 9297915704756752678942) (lf 8389140525) (lf 8389140525)) (node (lf 761883) (lf 1004417077522071594) (lf 761883) (lf 761883)) (lf 8389566573))) (node (node (node (lf 2617368583) (lf 3162411) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 123156577386536) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 9371900847131911159852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 8707610875103090622472) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955783) (lf 3195245) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879678120) (lf 138553498501216) (lf 11879678120) (lf 11879678120)) (node (lf 121510062301325) (lf 950357387037261832) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 7674584206371291693076) (lf 8389500973) (lf 8389500973))) (node (node (lf 972861642219094152) (lf 17047249022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532535) (lf 918826688060915740) (lf 532535) (lf 532535)) (node (lf 134704470204565) (lf 950357387842568212) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 8707664940288851722288) (lf 7852433461) (lf 7852433461))) (node (node (lf 6912663591) (lf 927847087293972544) (lf 6912663591) (lf 6912663591)) (node (lf 35738356211743) (lf 9371765731446508404766) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 1004417077924724784) (lf 2056395) (lf 2056395)) (lf 17114816703)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 102264782405656) (lf 7046766631) (lf 7046766631)) (node (lf 140200686117047) (lf 9297978760649094119464) (lf 140200686117047) (lf 140200686117047)) (node (lf 1135030266232471756) (lf 950373883335802942) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110512261111943) (lf 3244349) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 123157382692916) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 9297996782744185028662) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 6493992581253686394892) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929061900174174208146) (lf 7084306412609045069848) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405532717255) (lf 950350790235832332) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 8560054952304818077732) (lf 7449927759) (lf 7449927759))) (node (node (lf 10551960982613777367054) (lf 100060054863900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94905178124557991190806554) (lf 1144013269854748700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728711) (lf 1044957720103157796) (lf 1728711) (lf 1728711)) (node (lf 974903) (lf 8560226106682844512324) (lf 974903) (lf 974903)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 13422362652) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575601) (lf 9371873823335123632168) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 1071979320820219984) (lf 15101305041) (lf 15101305041))) (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 7449600049) (lf 116560715481146) (lf 7449600049) (lf 7449600049)) (node (lf 5302231115) (lf 9371810782835944980538) (lf 5302231115) (lf 5302231115)) (node (lf 860201) (lf 7231916387398939181068) (lf 860201) (lf 860201))) (node (node (lf 954862087250813060) (lf 13087522846) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573461) (lf 9371756720948718764056) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 1062972117002059788) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976881) (lf 7674728330355460833316) (lf 7449976881) (lf 7449976881))) (node (node (lf 15033958552) (lf 878301993499017246) (lf 15033958552) (lf 15033958552)) (node (lf 4362559517) (lf 1144019866924613660) (lf 4362559517) (lf 4362559517)) (node (lf 6510288921) (lf 1044957720237375526) (lf 6510288921) (lf 6510288921)) (lf 17114833147))) (node (node (node (lf 10000375941) (lf 3490079) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498123) (lf 123155906297886) (lf 129204227498123) (lf 129204227498123)) (node (lf 125907840344261) (lf 7822257251347178405932) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 7674512142180183867400) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3408225) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567259275278) (lf 139651399532616) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 59928820162573) (lf 116010288668720) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 7674593210272011567118) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 13423370312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322675) (lf 9372080980121890029592) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 1004407180038225934) (lf 1990867) (lf 1990867)) (node (lf 8255332403) (lf 8707655929791062081578) (lf 8255332403) (lf 8255332403))) (node (node (lf 95119098552453) (lf 918841538581725238) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389042205) (lf 6862963501421172195358) (lf 8389042205) (lf 8389042205)) (node (lf 104576584825608356753915930) (lf 1062972119015325738) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980599021))) (node (node (node (lf 11208302727) (lf 3359023) (lf 11208302727) (lf 11208302727)) (node (lf 3288703013) (lf 100067101294636) (lf 3288703013) (lf 3288703013)) (node (lf 13893181639) (lf 7084369478396991160372) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637))) (node (node (lf 113260302033034) (lf 3285391) (lf 113260302033034) (lf 113260302033034)) (node (lf 92484965266054652776169490) (lf 756688302966538264) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306960629901) (lf 936823494854443016) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 8560081965106489327636) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080595987) (lf 878301993096364056) (lf 2080595987) (lf 2080595987)) (node (lf 532533) (lf 1134999473395925020) (lf 532533) (lf 532533)) (node (lf 9002984002601856041108) (lf 950373880517230612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 9002866888664269963312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 127004935774343) (lf 1144019869408149568) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823350956063) (lf 9371783745845017919518) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 1062972119417978928) (lf 1810525) (lf 1810525)) (lf 140204578824383)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 113259898847256) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866527) (lf 7822257249148155150376) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 1071972722542493758) (lf 778271) (lf 778271))) (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907620) (lf 105565330604086) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455598217) (lf 8265006136212335362102) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 6494001588452941152268) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187621) (lf 6641602569237720039448) (lf 3557187621) (lf 3557187621)) (node (lf 8781650092566125297862) (lf 950356287794053132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909391) (lf 7674638258362913259556) (lf 909391) (lf 909391))) (node (node (lf 12819095695) (lf 107215269134364) (lf 12819095695) (lf 12819095695)) (node (lf 105015911211163) (lf 954863182198259740) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 1071979317867429924) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 9003056057440805912656) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 15033171996) (lf 128104447385737) (lf 128104447385737)) (node (lf 1597507) (lf 6715425585324827770924) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1071984268823871592) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 7449436199) (lf 109964048269376) (lf 7449436199) (lf 7449436199)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 8781442889593360089100) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1677910023) (lf 12080021539) (lf 1677910023) (lf 1677910023)) (node (lf 134152566751380) (lf 7084387477402337886232) (lf 134152566751380) (lf 134152566751380)) (node (lf 114912858317001) (lf 1099000914021089292) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315726417) (lf 9003074047650059616292) (lf 7315726417) (lf 7315726417))) (node (node (lf 417827) (lf 864783498371137576) (lf 417827) (lf 417827)) (node (lf 8389091381) (lf 1144027563506122780) (lf 8389091381) (lf 8389091381)) (node (lf 15101272277) (lf 1098994318696153126) (lf 15101272277) (lf 15101272277)) (lf 17114816755))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 98967321215016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377247941) (lf 7600959372857044434988) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 6567779555349635563528) (lf 1892515) (lf 1892515))) (node (node (lf 112161729912970) (lf 3514795) (lf 112161729912970) (lf 112161729912970)) (node (lf 4362477609) (lf 139651667968076) (lf 4362477609) (lf 4362477609)) (node (lf 114912724082829) (lf 1004380791356112904) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 8707655914397899292686) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677893641) (lf 15033720928) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 837756396002066460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51132995510293) (lf 1071972719321268238) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 8707718980185845383210) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 864793393975787578) (lf 99517413499013) (lf 99517413499013)) (node (lf 11658900732827557789724) (lf 9371720695450234617886) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 2056413) (lf 1099000916034355242) (lf 2056413) (lf 2056413)) (lf 16980484317))) (node (node (node (lf 13355835527) (lf 3195187) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 113261241024556) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165191) (lf 9297996781644673400884) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 8707664918298619166728) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 837753097467166744) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132620) (lf 1044951121154342920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 8560145015501272629268) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12550660251) (lf 1134990677303123992) (lf 12550660251) (lf 12550660251)) (node (lf 4362412057) (lf 837764092583575580) (lf 4362412057) (lf 4362412057)) (node (lf 729111) (lf 1098994317488193556) (lf 729111) (lf 729111)) (node (lf 139104664330421) (lf 8781587024572645507120) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1035920284480454790) (lf 1144026468625399884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228341791) (lf 9298167906335885885470) (lf 4228341791) (lf 4228341791)) (node (lf 6510321693) (lf 1099000916437008432) (lf 6510321693) (lf 6510321693)) (lf 17114833089)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 139648178307096) (lf 3288670217) (lf 3288670217)) (node (lf 1144019871287689374) (lf 7379562412976084877352) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826975) (lf 950373883738456132) (lf 1826975) (lf 1826975))) (node (node (lf 900812294652502150) (lf 3227973) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288686631) (lf 116560447045686) (lf 3288686631) (lf 3288686631)) (node (lf 128107132035209) (lf 9371873831031705026614) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 7010528436916257636364) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235077) (lf 3473791) (lf 117108257235077) (lf 117108257235077)) (node (lf 434197) (lf 7822194189957278826520) (lf 434197) (lf 434197)) (node (lf 8781650092016033906830) (lf 950363984375562252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 9002803831672416895012) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12953313433) (lf 116559171977244) (lf 12953313433) (lf 12953313433)) (node (lf 855786745484361882) (lf 864793387331960860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023575) (lf 1004399485067329574) (lf 2023575) (lf 2023575)) (lf 974965))) (node (node (node (lf 4630618117) (lf 3424537) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 94568603549726) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663171) (lf 8264952087519248678956) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1071986468652433516) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 123158187999296) (lf 4228177935) (lf 4228177935)) (node (lf 8634004080183119200394) (lf 8265096213702441074752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227))) (node (node (lf 10671562903) (lf 12214255651) (lf 10671562903) (lf 10671562903)) (node (lf 4228309043) (lf 7379562404179991855128) (lf 4228309043) (lf 4228309043)) (node (lf 123159329751244) (lf 950350790370050062) (lf 123159329751244) (lf 123159329751244)) (node (lf 1657385143260479568) (lf 8707718977986822127654) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1466531) (lf 918841537910636588) (lf 1466531) (lf 1466531)) (node (lf 4362510381) (lf 6715371534432717832222) (lf 4362510381) (lf 4362510381)) (node (lf 15101272217) (lf 950363986388828202) (lf 15101272217) (lf 15101272217)) (lf 16846250171))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 109962437656616) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 8265060173910305767468) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 6494001586253917896712) (lf 1990851) (lf 1990851))) (node (node (lf 2080497675) (lf 3309923) (lf 2080497675) (lf 2080497675)) (node (lf 4362477613) (lf 139651802185806) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301381) (lf 950352988990685192) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 8781587005880947834894) (lf 1941613) (lf 1941613))) (node (node (lf 10268893321) (lf 16913031292) (lf 10268893321) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 819747494782369820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 950350790772703252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679253) (lf 8781587021274110623786) (lf 7852679253) (lf 7852679253))) (node (node (lf 8412490009117514285188) (lf 1135009371618508858) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592315) (lf 7084369466302363254814) (lf 4362592315) (lf 4362592315)) (node (lf 1826971) (lf 1004407182319927344) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014))) (node (node (node (lf 1122313) (lf 3326259) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 139649520484396) (lf 7315234829) (lf 7315234829)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 8707800026287440527368) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 133603213615283) (lf 1134990677302804504) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028197523471) (lf 1071979315988381704) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 8781695095570539806740) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946378261) (lf 107212987154460) (lf 1946378261) (lf 1946378261)) (node (lf 11511056562061215858712) (lf 1144008871808172060) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 581655) (lf 1004396186398179364) (lf 581655) (lf 581655)) (node (lf 1135041812513849524) (lf 8781713125362212110384) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 26940786663461) (lf 1135030264486920288) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341879) (lf 6862999535715749363752) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 950373882530496562) (lf 6241755165) (lf 6241755165)) (lf 17047716032))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 94568200896536) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405471) (lf 6863008542915004121128) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 1071979318806954034) (lf 14832804045) (lf 14832804045))) (node (node (lf 9740205152083657170948) (lf 3391803) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 9298167918430513791028) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 6493920523659648335884) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 6863008549520194945170) (lf 9297870665461944008728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644899552838074382) (lf 1004384090159480844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735147) (lf 8560036937906308562980) (lf 8523735147) (lf 8523735147))) (node (node (lf 10551960965571011592206) (lf 98966985670684) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959840811) (lf 918833285130780700) (lf 3959840811) (lf 3959840811)) (node (lf 1777863) (lf 1004407181514620964) (lf 1777863) (lf 1777863)) (node (lf 974963) (lf 8781695118660283990078) (lf 974963) (lf 974963)))) (node (node (node (lf 1597579) (lf 3178765) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 12214255644) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592305) (lf 9371810772940340330536) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457348688) (lf 1044951125986181200) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5033271307) (lf 3424585) (lf 5033271307) (lf 5033271307)) (node (lf 3288653839) (lf 109963645616186) (lf 3288653839) (lf 3288653839)) (node (lf 8560262142083443769480) (lf 7822284280641524072506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 9002776796880513089548) (lf 1908841) (lf 1908841))) (node (node (lf 954862087250813074) (lf 13087473688) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7852171285) (lf 7084360455804573614104) (lf 7852171285) (lf 7852171285)) (node (lf 53331750412361) (lf 1004417075508805644) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 9002812838871671652388) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15033680024) (lf 139648916504604) (lf 15033680024) (lf 15033680024)) (node (lf 9224227823600260169882) (lf 918839882200645660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 950373881725190182) (lf 5973385241) (lf 5973385241)) (lf 8389615675))) (node (node (node (lf 10000343173) (lf 3408159) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 109961766567966) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136196747268) (lf 3490139) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11142328842870677880846) (lf 116561655005256) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 59928551710733) (lf 9371954909019137376334) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 7674512145478718750734) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671546503) (lf 12885426211) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730988573316399126) (lf 9298113859841822457880) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 679955) (lf 1004399483456716814) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 7231916403891613597738) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414891845003001860) (lf 1008913530995081268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389140509) (lf 9371702681051725103134) (lf 8389140509) (lf 8389140509)) (node (lf 1007691) (lf 1044951123436044330) (lf 1007691) (lf 1007691)) (lf 8389566557))) (node (node (node (lf 4764852231) (lf 3244331) (lf 4764852231) (lf 4764852231)) (node (lf 3020251149) (lf 138549740404776) (lf 3020251149) (lf 3020251149)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 6494019600652427411464) (lf 7047258181) (lf 7047258181))) (node (node (lf 86871016292486) (lf 3244397) (lf 86871016292486) (lf 86871016292486)) (node (lf 12886352044) (lf 139653010145376) (lf 12886352044) (lf 12886352044)) (node (lf 130306155323533) (lf 950363984107126792) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 9002749779680795328532) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269787) (lf 107212584484888) (lf 1269787) (lf 1269787)) (node (lf 3691323417) (lf 927833887449874460) (lf 3691323417) (lf 3691323417)) (node (lf 9003002018649834406084) (lf 950363984912433172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 8560145030894435418160) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811120682653817520134) (lf 954870336271843392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 7084387480700872769566) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 1044951123838697520) (lf 1663131) (lf 1663131)) (lf 17114783983)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 105563317338136) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117023) (lf 9371765736944066543656) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 1044957721847988286) (lf 794719) (lf 794719))) (node (node (lf 92919001325701) (lf 3277117) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577741) (lf 138550545711156) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 9371783759039157452854) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 8560027917512914272268) (lf 7449927719) (lf 7449927719))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929061901273685835922) (lf 7822176175558769311768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 113813078204559) (lf 1004393985764278284) (lf 113813078204559) (lf 113813078204559)) (node (lf 909415) (lf 8707628904894762926116) (lf 909415) (lf 909415))) (node (node (lf 10671579279) (lf 107214597963804) (lf 10671579279) (lf 10671579279)) (node (lf 105015911276715) (lf 837769590141796380) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 1062965521542905892) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 8707800059272789360708) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 13690830876) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575601) (lf 9298113868637915480104) (lf 12953575601) (lf 12953575601)) (node (lf 1843421) (lf 1098994321514725456) (lf 1843421) (lf 1843421))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 7449485327) (lf 123157785346106) (lf 7449485327) (lf 7449485327)) (node (lf 99740291179273090748661770) (lf 9298113878533520130106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 7674638245168773726220) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 6863008534118911098904) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 1071972719187050508) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 8707800041680603316260) (lf 7449944145) (lf 7449944145))) (node (node (lf 303139) (lf 878307491057238046) (lf 303139) (lf 303139)) (node (lf 8389140539) (lf 1008918473160097820) (lf 8389140539) (lf 8389140539)) (node (lf 729161) (lf 1062965521677123622) (lf 729161) (lf 729161)) (lf 16980599027))) (node (node (node (lf 11074117765) (lf 3522847) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022219) (lf 138549069316126) (lf 129205167022219) (lf 129205167022219)) (node (lf 112713432342661) (lf 8264979109117012951084) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 8781316786604770230280) (lf 1925351) (lf 1925351))) (node (node (lf 94567463469188) (lf 3440993) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 113263388508236) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 950336496316022792) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 8781397854696597929998) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 756691601501437980) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 1044951121556996110) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 8781442906086034505770) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692598437) (lf 1008913531129298998) (lf 125905692598437) (lf 125905692598437)) (node (lf 8388976669) (lf 7527046288075924013086) (lf 8388976669) (lf 8388976669)) (node (lf 1827037) (lf 1071972721200316458) (lf 1827037) (lf 1827037)) (lf 139105067245805))) (node (node (node (lf 13355786375) (lf 3440943) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 8264961099116549947444) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 8707655911099364409352) (lf 7315693605) (lf 7315693605))) (node (node (lf 113260302033030) (lf 3375473) (lf 113260302033030) (lf 113260302033030)) (node (lf 92487031319406406334308386) (lf 774702701744455704) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898132676) (lf 950373879711924232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 8707655917696434176020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3959676955) (lf 878304192119652376) (lf 3959676955) (lf 3959676955)) (node (lf 3557105689) (lf 1144006672784883740) (lf 3557105689) (lf 3557105689)) (node (lf 9003002017000365523092) (lf 1044951121959649300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 8707746005082144538672) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 127005875298439) (lf 1144021520621748288) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341815) (lf 7527136360068471586846) (lf 4228341815) (lf 4228341815)) (node (lf 6510321749) (lf 1071972721602969648) (lf 6510321749) (lf 6510321749)) (lf 140204310388927)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 116558433779736) (lf 2751766537) (lf 2751766537)) (node (lf 140200551833759) (lf 8264979106917989695528) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 1071979319612260414) (lf 1843423) (lf 1843423))) (node (node (lf 756688309476966532) (lf 3547567) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062946280693907596) (lf 109963377180726) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128107668906181) (lf 9298023804341949300790) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 8707610877302113878028) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187621) (lf 6715389545532692463640) (lf 3557187621) (lf 3557187621)) (node (lf 8191291231262545068174) (lf 1004399483322499084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 8560081973902582349860) (lf 8523735119) (lf 8523735119))) (node (node (lf 105014032031887) (lf 109964249595932) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 1008906378532012060) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 950352991003951142) (lf 1826967) (lf 1826967)) (node (lf 17114783927) (lf 8781713142954398154832) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 16912449564) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 6862999537914772619308) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1071984269629177960) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 4228210703) (lf 112163071557696) (lf 4228210703) (lf 4228210703)) (node (lf 15772278987) (lf 9298077853035035983936) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 9002803818478277361676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563219) (lf 12080930868) (lf 2080563219) (lf 2080563219)) (node (lf 1098977826827436180) (lf 8264979098121896673304) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085573325) (lf 950340894765252622) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315726385) (lf 8560081975002093977638) (lf 7315726385) (lf 7315726385))) (node (node (lf 1351843) (lf 878307491728326696) (lf 1351843) (lf 1351843)) (node (lf 3959791645) (lf 1135023662652096540) (lf 3959791645) (lf 3959791645)) (node (lf 14564368585) (lf 950356289807319082) (lf 14564368585) (lf 14564368585)) (lf 17114816747))) (node (node (node (lf 13221798021) (lf 3260709) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 100066832859176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111747289221) (lf 8265042159511796252716) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3539297) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401449) (lf 116562057658446) (lf 401449) (lf 401449)) (node (lf 130305886871749) (lf 950340894362599432) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 8707718964792682594318) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573011789929414664) (lf 15033172035) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220161174) (lf 1134993975837704220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 64327135043605) (lf 1071979316391034894) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 8781505956480817807402) (lf 16846315699) (lf 16846315699))) (node (node (lf 125906229502117) (lf 878307492936286266) (lf 125906229502117) (lf 125906229502117)) (node (lf 11658900736126092673052) (lf 6862999530218191224862) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1810587) (lf 950357389721616432) (lf 1810587) (lf 1810587)) (lf 1139548161054703836))) (node (node (node (lf 11208417415) (lf 3227955) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 116559775957036) (lf 3020201997) (lf 3020201997)) (node (lf 15503777927) (lf 9371783757939645825076) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 7674701293364533772296) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422740499) (lf 3506545) (lf 3422740499) (lf 3422740499)) (node (lf 100617462112403) (lf 864774695634042904) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854107422429315212) (lf 1044957718224109576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 8781532965983954173972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12550627475) (lf 1135014318682636312) (lf 12550627475) (lf 12550627475)) (node (lf 532521) (lf 900814488306286620) (lf 532521) (lf 532521)) (node (lf 680007) (lf 950350791846445092) (lf 680007) (lf 680007)) (node (lf 134705544077493) (lf 8707908134668730171440) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8486322021408760414342) (lf 1144027568137027662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523341883) (lf 9371954882630858309662) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 950363986925699122) (lf 6241820749) (lf 6241820749)) (lf 17114603713)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 10603446300) (lf 7046832169) (lf 7046832169)) (node (lf 1144019871287656606) (lf 7527136365566029725736) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843297) (lf 1044951125180874820) (lf 1843297) (lf 1843297))) (node (node (lf 900812294652502148) (lf 3260741) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228259883) (lf 123157516910646) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443769540) (lf 9298167919530025418806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 7231889365801174908940) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136316053) (lf 3506559) (lf 117110136316053) (lf 117110136316053)) (node (lf 958517) (lf 8264916047727113371672) (lf 958517) (lf 958517)) (node (lf 1712209) (lf 1004407179904008204) (lf 1712209) (lf 1712209)) (node (lf 139654017663206) (lf 7010564478907416199204) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15100797081) (lf 116561319460892) (lf 15100797081) (lf 15100797081)) (node (lf 1126004372998078634) (lf 900822184887795740) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798002143725928598) (lf 950357389050527782) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 958569))) (node (node (node (lf 2483200005) (lf 3375389) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957384) (lf 98966650126366) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1099008065611399276) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 7449600039) (lf 138551351017536) (lf 7449600039) (lf 7449600039)) (node (lf 1679437) (lf 9298113881832055013440) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8560226075896518934540) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 12215148598) (lf 10268893319) (lf 10268893319)) (node (lf 3691405351) (lf 7822284261949826400280) (lf 3691405351) (lf 3691405351)) (node (lf 123159329751240) (lf 1004393985898496014) (lf 123159329751240) (lf 123159329751240)) (node (lf 1657385143260479536) (lf 8781505954281794551846) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1351717) (lf 819754099167117364) (lf 1351717) (lf 1351717)) (node (lf 4362510365) (lf 6862945487022662680606) (lf 4362510365) (lf 4362510365)) (node (lf 14564270233) (lf 1004407181917274154) (lf 14564270233) (lf 14564270233)) (lf 9372081034555501134010))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (node (lf 3288703019) (lf 112161460944936) (lf 3288703019) (lf 3288703019)) (node (lf 7822338331541218279556) (lf 9371864818334892130348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 6567788562548890320904) (lf 1990819) (lf 1990819))) (node (node (lf 2080497671) (lf 3342691) (lf 2080497671) (lf 2080497671)) (node (lf 4362477609) (lf 123159530176596) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323589) (lf 1004396184519131144) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501035) (lf 6493992585651732906004) (lf 8389501035) (lf 8389501035))) (node (node (lf 10268876937) (lf 17046683683) (lf 10268876937) (lf 10268876937)) (node (lf 450613) (lf 837761893560287260) (lf 450613) (lf 450613)) (node (lf 134704738771141) (lf 950352989795991572) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 8707908131370195288106) (lf 8389566549) (lf 8389566549))) (node (node (lf 8412526037914533249156) (lf 1135009369000796218) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244511) (lf 7600878300367170224158) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 950367285326413872) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318390292645) (lf 100067638165556) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 9298023803242437673012) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 8781587002582412951560) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 1143997876691763224) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 1098994316682887176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930401964) (lf 9003056024455457079316) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1946329101) (lf 92369915805724) (lf 1946329101) (lf 1946329101)) (node (lf 1531963) (lf 819754091852234780) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 950356289404665892) (lf 974871) (lf 974871)) (node (lf 1103514964915290292) (lf 9003074054247129382960) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2751782949) (lf 1144037463741677664) (lf 2751782949) (lf 2751782949)) (node (lf 69823216672799) (lf 7084360464600666636328) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369885) (lf 1044951123972915250) (lf 8389369885) (lf 8389369885)) (lf 139654889996480))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 98966247473176) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117051) (lf 7084369471799921393704) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980353237) (lf 1098994319501459506) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001325703) (lf 3178813) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125901) (lf 113261777895476) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877828) (lf 7084387493895012302902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8707529812508821061644) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061901273753084066) (lf 6715371531134182948888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858300559) (lf 950349690724188172) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960527) (lf 6494019616045590200356) (lf 7449960527) (lf 7449960527))) (node (node (lf 10551960982613777399830) (lf 107214463729692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3959775259) (lf 1008905279020367900) (lf 3959775259) (lf 3959775259)) (node (lf 2023641) (lf 950373881590972452) (lf 2023641) (lf 2023641)) (node (lf 1040503) (lf 8781713133058793504830) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 12482723868) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592305) (lf 9298059825442386935848) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315920) (lf 1062965524495695952) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 7449485351) (lf 112162668904506) (lf 7449485351) (lf 7449485351)) (node (lf 8560262142083443753096) (lf 8265006138411358617658) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860263) (lf 6567833600744187363340) (lf 860263) (lf 860263))) (node (node (lf 7822230218758660702340) (lf 1335324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 8264952076524132401176) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 1044951121422778380) (lf 5436465225) (lf 5436465225)) (node (lf 7449976937) (lf 8560145024297365651492) (lf 7449976937) (lf 7449976937))) (node (node (lf 123158188507288) (lf 139651063988252) (lf 123158188507288) (lf 123158188507288)) (node (lf 4362559541) (lf 1008911876090232860) (lf 4362559541) (lf 4362559541)) (node (lf 6510288969) (lf 1004417077253636134) (lf 6510288969) (lf 6510288969)) (lf 8523833403))) (node (node (node (lf 11074084997) (lf 3440927) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 113260301500446) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681115943859833552900) (lf 9297978762848117375020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 7674485120582419595272) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121271134789636) (lf 3318163) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11142328850567661961230) (lf 123158724870216) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 59928820162629) (lf 9372081009808703979598) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7674584203072756809742) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282224791) (lf 12886237248) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 9298167903037351002136) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 950357387439915022) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 7674638261661448142890) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 3557138461) (lf 6641602572536254922782) (lf 3557138461) (lf 3557138461)) (node (lf 614427) (lf 1044957720505810986) (lf 614427) (lf 614427)) (lf 14020088513050675347548))) (node (node (node (lf 9597689991) (lf 3260715) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (node (lf 5302198343) (lf 9371954890327439704108) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 7674611221371986198536) (lf 7047258149) (lf 7047258149))) (node (node (lf 927828394254614662) (lf 3309933) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12886352040) (lf 139654889193596) (lf 12886352040) (lf 12886352040)) (node (lf 130306960629957) (lf 1004407179635572744) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 8781397857995132813332) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080612379) (lf 878288798956634136) (lf 2080612379) (lf 2080612379)) (node (lf 450601) (lf 954855485616750620) (lf 450601) (lf 450601)) (node (lf 8117540287063797563540) (lf 1004407180440879124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434676543674628493180980) (lf 8707718983484380266544) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 100616656707719) (lf 1008911880586788928) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592287) (lf 8264979101420431556638) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 1044957720908464176) (lf 2056347) (lf 2056347)) (lf 17114783935)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 109961363914776) (lf 3288670245) (lf 3288670245)) (node (lf 105015911309471) (lf 7084387486198430908456) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 1062965523287736382) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3309885) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 7379562420672666271798) (lf 128106595147913) (lf 128106595147913)) (node (lf 108203214782563847118569510) (lf 8707601870102859120652) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 83418980840616371454885892) (lf 3441021) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 8264898033328603856920) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 950352989259120652) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735119) (lf 8781415881189735350308) (lf 8523735119) (lf 8523735119))) (node (node (lf 12819095707) (lf 102265520603164) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 864791188308672540) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 1062972118612672548) (lf 1728663) (lf 1728663)) (node (lf 17114783987) (lf 8707908152260916215888) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 872488965) (lf 3326221) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 13825064988) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581247) (lf 9371954888128416448552) (lf 1581247) (lf 1581247)) (node (lf 1843417) (lf 1062977069569114216) (lf 1843417) (lf 1843417))) (node (node (lf 13624254603) (lf 3375445) (lf 13624254603) (lf 13624254603)) (node (lf 4228210727) (lf 138550948364346) (lf 4228210727) (lf 4228210727)) (node (lf 13893214411) (lf 9298167921729048674362) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 8560081960708442816524) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1677910035) (lf 11543085091) (lf 1677910035) (lf 1677910035)) (node (lf 99517749035156) (lf 7084369463003828371480) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510223437) (lf 1071979316256817164) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 8781587017975575740452) (lf 7449944113) (lf 7449944113))) (node (node (lf 319523) (lf 1134996726899245086) (lf 319523) (lf 319523)) (node (lf 3959857197) (lf 1135019264605519900) (lf 3959857197) (lf 3959857197)) (node (lf 5973286937) (lf 1071972720931880998) (lf 5973286937) (lf 5973286937)) (lf 16980599019))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 139648580960286) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377215173) (lf 9371783753541599313964) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887))) (node (node (lf 112159649513604) (lf 3473761) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362477613) (lf 123158993305676) (lf 4362477613) (lf 4362477613)) (node (lf 59929625468941) (lf 1004379691844468744) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846282987) (lf 7674611224670521081870) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677910037) (lf 14228676692) (lf 1677910037) (lf 1677910037)) (node (lf 135801968418983) (lf 810734797835190300) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 1044957718626762766) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 9002803834970951778346) (lf 16846332147) (lf 16846332147))) (node (node (lf 99517145063557) (lf 1135014320695902262) (lf 99517145063557) (lf 99517145063557)) (node (lf 11658630516849915559964) (lf 7822194193255813709854) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1810643) (lf 1071979318270083114) (lf 1810643) (lf 1810643)) (lf 16980549869))) (node (node (node (lf 10134610055) (lf 3457327) (lf 10134610055) (lf 10134610055)) (node (lf 3288702989) (lf 105564659515436) (lf 3288702989) (lf 3288702989)) (node (lf 13490512007) (lf 7084387492795500675124) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 9002803816279254106120) (lf 7852564549) (lf 7852564549))) (node (node (lf 927828394254614662) (lf 3408241) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031301390908245950482) (lf 810731499300290584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 936823495659749384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 7010564470111323176980) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671579283) (lf 878307490654584856) (lf 10671579283) (lf 10671579283)) (node (lf 434217) (lf 810742494416699420) (lf 434217) (lf 434217)) (node (lf 729159) (lf 1062965520469164052) (lf 729159) (lf 729159)) (node (lf 139104664461525) (lf 8560226095687728234544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819747502366670982) (lf 1144024269602144328) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576148511) (lf 9371810767442782191646) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1071979318672736304) (lf 6510321741) (lf 6510321741)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 123155503644696) (lf 7046766629) (lf 7046766629)) (node (lf 864796144299327646) (lf 9297996775047603634216) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827023) (lf 1098994320306765886) (lf 1827023) (lf 1827023))) (node (node (lf 900803497552822404) (lf 3178821) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 9371810780636921724982) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 6494019602851450667020) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3408255) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 6862963498122637312024) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297806) (lf 950357387305697292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 8707655926492527198244) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 105014031999119) (lf 112163272884252) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 1135007169977434140) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 1004396186532397094) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 8781713156148537688168) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 17046683676) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1099005866588143720) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3490133) (lf 11476885643) (lf 11476885643)) (node (lf 7449600043) (lf 113262583201856) (lf 7449600043) (lf 7449600043)) (node (lf 13893197963) (lf 9298086860234290741312) (lf 13893197963) (lf 13893197963)) (node (lf 128108541313192) (lf 8707664920497642422284) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3691241495) (lf 12080144436) (lf 3691241495) (lf 3691241495)) (node (lf 134152566636692) (lf 9297996766251510611992) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709085573321) (lf 950349690858405902) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315529777) (lf 8707655927592038826022) (lf 7315529777) (lf 7315529777))) (node (node (lf 1368227) (lf 1008913530189774888) (lf 1368227) (lf 1368227)) (node (lf 8389091373) (lf 1135030259721961500) (lf 8389091373) (lf 8389091373)) (node (lf 14564368537) (lf 1004399485335765034) (lf 14564368537) (lf 14564368537)) (lf 17114816699))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 102265856147496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125907840311429) (lf 7600977387255553949740) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315))) (node (node (lf 112161729912964) (lf 3162467) (lf 112161729912964) (lf 112161729912964)) (node (lf 532529) (lf 123159127523406) (lf 532529) (lf 532529)) (node (lf 112713566560397) (lf 1004392885984198664) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 8781505941087655018510) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893333) (lf 15033983072) (lf 10268893333) (lf 10268893333)) (node (lf 1107986125593821334) (lf 1144001175226662940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632900) (lf 1098994317085540366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 9002866885365735079978) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6641602578041397330052) (lf 1008913531397734458) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 8264952079822667284510) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1004400585250062384) (lf 1827019) (lf 1827019)) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3277107) (lf 13356032135) (lf 13356032135)) (node (lf 7315234853) (lf 123156845821996) (lf 7315234853) (lf 7315234853)) (node (lf 8486430125394151096454) (lf 7527136372163099492404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133602945179827) (lf 954846689523630104) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854109071898083468) (lf 1062965519663857672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 8560226080294565445652) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12550627467) (lf 1144021517937393688) (lf 12550627467) (lf 12550627467)) (node (lf 532505) (lf 918828887084204060) (lf 532505) (lf 532505)) (node (lf 679959) (lf 1004393987374891044) (lf 679959) (lf 679959)) (node (lf 1135041812513980628) (lf 8781695110963702595632) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1035927981061849222) (lf 1135023667417153620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216705567) (lf 7527046293573482151976) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 1004407182454145074) (lf 8389369941) (lf 8389369941)) (lf 16980385985)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 11274616860) (lf 57727649128457) (lf 57727649128457)) (node (lf 1144019321196298398) (lf 7822284270745919422504) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12986944728738600517712) (lf 1062965523690389572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 3288686607) (lf 138550679928886) (lf 3288686607) (lf 3288686607)) (node (lf 7969930299079227113608) (lf 9371954895824997842998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 8560054939110678544396) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 3539327) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557072917) (lf 9297933715856727310360) (lf 3557072917) (lf 3557072917)) (node (lf 44535523156041) (lf 950367282910494732) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877774) (lf 7674647265562168016932) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15101075615) (lf 123156241842204) (lf 15101075615) (lf 15101075615)) (node (lf 1126004372998078618) (lf 1008908577555300380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 950363986120392742) (lf 6510288981) (lf 6510288981)) (lf 1693418338862825560))) (node (node (node (lf 4630683653) (lf 3391773) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915941000) (lf 100066161770526) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 46734412161093) (lf 6863008545114027376684) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 6272523563778688778248) (lf 942147) (lf 942147))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449403407) (lf 139650862661696) (lf 7449403407) (lf 7449403407)) (node (lf 59928820162635) (lf 9298167925027583557696) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255283307) (lf 8707800028486463782924) (lf 8255283307) (lf 8255283307))) (node (node (lf 12282175639) (lf 12214362166) (lf 12282175639) (lf 12282175639)) (node (lf 7986405427) (lf 9298023787849274884120) (lf 7986405427) (lf 7986405427)) (node (lf 123159329734856) (lf 950352989393338382) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657385143260282928) (lf 8781587019075087368230) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 88253503491431971867082756) (lf 864790095440904244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389140533) (lf 7084306415907579953182) (lf 8389140533) (lf 8389140533)) (node (lf 761931) (lf 950367284923760682) (lf 761931) (lf 761931)) (lf 2072701))) (node (node (node (lf 4764803079) (lf 3227943) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 113260972589096) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 8265069181109560524844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 7674593206973476683784) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301854223) (lf 3424615) (lf 5301854223) (lf 5301854223)) (node (lf 106114751766697) (lf 138552693194836) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724033677) (lf 950356287525617672) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 6567779561946705330196) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877013) (lf 17046986878) (lf 14563877013) (lf 14563877013)) (node (lf 4362526761) (lf 864783491727163420) (lf 4362526761) (lf 4362526761)) (node (lf 119311307415701) (lf 950356288330924052) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 9003074050948594499626) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956091) (lf 8264961087021922041886) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 1004410480854859824) (lf 2056403) (lf 2056403)) (lf 14093884494345342271550))) (node (node (node (lf 9740205152082650513412) (lf 3178809) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390292621) (lf 102266661453876) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 9298077846437966217268) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 9002947931467330224136) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 6198817661073102192664) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 950337596096102412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 8781713109969049321492) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6241361933) (lf 107213658325020) (lf 6241361933) (lf 6241361933)) (node (lf 4228341811) (lf 837768490630152220) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038938879508502) (lf 1004399484933111844) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9298262528114529304756) (lf 9003083061446384140336) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 22542605918217) (lf 10200776728) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341855) (lf 7379508369780556333096) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1044957721042681906) (lf 15101305045) (lf 15101305045)) (lf 139654889996480))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 100065759117336) (lf 2751782921) (lf 2751782921)) (node (lf 106115691372703) (lf 8264961092519480180776) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 950367286265937982) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187370119) (lf 3195197) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 116560312827956) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877768) (lf 8264979114614571089974) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509573) (lf 3244411) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 6862945483724127797272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967695) (lf 1004392886252634124) (lf 131405666967695) (lf 131405666967695)) (node (lf 909419) (lf 7674611236765148987428) (lf 909419) (lf 909419))) (node (node (lf 10551960982613777399822) (lf 100066497314844) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8254873643) (lf 1135006070465789980) (lf 8254873643) (lf 8254873643)) (node (lf 1777815) (lf 1044951123033391140) (lf 1777815) (lf 1777815)) (node (lf 974951) (lf 9003083069142965534782) (lf 974951) (lf 974951)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 12885426204) (lf 97318121824393) (lf 97318121824393)) (node (lf 532529) (lf 8265069178910537269288) (lf 532529) (lf 532529)) (node (lf 15101305041) (lf 1071972723750453328) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3342667) (lf 9597722763) (lf 9597722763)) (node (lf 4228259855) (lf 113262180548666) (lf 4228259855) (lf 4228259855)) (node (lf 1663051) (lf 9298023806540972556346) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 7010555458514021908492) (lf 860233) (lf 860233))) (node (node (lf 954862087049461892) (lf 1597468) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573477) (lf 9297969744653746339864) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223439) (lf 1062965519932293132) (lf 6510223439) (lf 6510223439)) (node (lf 7449976913) (lf 8707718976887310499876) (lf 7449976913) (lf 7449976913))) (node (node (lf 15033958558) (lf 878300893987373086) (lf 15033958558) (lf 15033958558)) (node (lf 4362559533) (lf 1135012667535654940) (lf 4362559533) (lf 4362559533)) (node (lf 794713) (lf 1044951123167608870) (lf 794713) (lf 794713)) (lf 114248139091603013227069498))) (node (node (node (lf 13221568645) (lf 3473695) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 116558836432926) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111747322053) (lf 9371765739143089799212) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 8781289765007005958152) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3375457) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567661928462) (lf 138551887888456) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 44535388872717) (lf 9298167936022699835476) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 8781388847497343172622) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159239) (lf 13087801408) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841239) (lf 9371954879332323426328) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 950363984509779982) (lf 1728707) (lf 1728707)) (node (lf 7986896947) (lf 8560081977201117233194) (lf 7986896947) (lf 7986896947))) (node (node (lf 99517413531813) (lf 878307492667850806) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389042221) (lf 6715389548831227346974) (lf 8389042221) (lf 8389042221)) (node (lf 1007643) (lf 1062965521945559082) (lf 1007643) (lf 1007643)) (lf 16980599029))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 98967589650476) (lf 59926403964941) (lf 59926403964941)) (node (lf 6912860231) (lf 6863008549512073887796) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 7674638242969750470664) (lf 7852630117) (lf 7852630117))) (node (node (lf 113259295359110) (lf 3342701) (lf 113259295359110) (lf 113259295359110)) (node (lf 1466419) (lf 711652306021744664) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 950367282642059272) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 6494019607249497178132) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3959660571) (lf 774708756306296856) (lf 3959660571) (lf 3959660571)) (node (lf 450585) (lf 1008898681950502940) (lf 450585) (lf 450585)) (node (lf 9003002018649834406036) (lf 950367283447365652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 8781505959779352690736) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005875314855) (lf 1008913531800387648) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523358271) (lf 9297996769550045495326) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 1062965522348212272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114718399)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 112160387203096) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866551) (lf 7600896320263237877800) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 1062972120357503038) (lf 1040479) (lf 1040479))) (node (node (lf 110512261111941) (lf 3162431) (lf 110512261111941) (lf 110512261111941)) (node (lf 792728653582860428) (lf 102266795671606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107132035269) (lf 7527136373262611120182) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 9002749775282748817420) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 434227) (lf 9371702677753190219800) (lf 434227) (lf 434227)) (node (lf 131405532684431) (lf 1004396184787566604) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040495) (lf 7010555471708161441828) (lf 1040495) (lf 1040495))) (node (node (lf 10671546511) (lf 107214866432028) (lf 10671546511) (lf 10671546511)) (node (lf 138001528610995) (lf 918834384642424860) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827015) (lf 1071972720797663268) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 8781695128555888640080) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3391763) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 14227767324) (lf 128104984289445) (lf 128104984289445)) (node (lf 1581233) (lf 9372080988917983051816) (lf 1581233) (lf 1581233)) (node (lf 1843409) (lf 1062977070374420584) (lf 1843409) (lf 1843409))) (node (node (lf 10403045515) (lf 3391829) (lf 10403045515) (lf 10403045515)) (node (lf 2886000655) (lf 139650460008506) (lf 2886000655) (lf 2886000655)) (node (lf 15772262603) (lf 9371954898024021098554) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 8707655913298387664908) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080579607) (lf 13087637548) (lf 2080579607) (lf 2080579607)) (node (lf 134152566751396) (lf 9297978751853001097240) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510223433) (lf 1098994316951322636) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 8781713118765142343716) (lf 7449747505) (lf 7449747505))) (node (node (lf 352291) (lf 1135014319085289502) (lf 352291) (lf 352291)) (node (lf 3959857181) (lf 1135020364117164060) (lf 3959857181) (lf 3959857181)) (node (lf 729113) (lf 1071979318001647654) (lf 729113) (lf 729113)) (lf 16980598971))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204834) (lf 94569274638376) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111478853765) (lf 7527172396562072010796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 6493992579054663139336) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3490145) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401453) (lf 138552156323916) (lf 401453) (lf 401453)) (node (lf 130306155323595) (lf 950337595827666952) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 8781415869095107444750) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910025) (lf 15033172003) (lf 1677910025) (lf 1677910025)) (node (lf 855784546461073558) (lf 819741997224149020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972254741) (lf 1062972117136277518) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 8560145027595900534826) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229469349) (lf 1144021519950659638) (lf 125906229469349) (lf 125906229469349)) (node (lf 11658900736126495391788) (lf 8264916051025648255006) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1810635) (lf 1098994318964588586) (lf 1810635) (lf 1810635)) (lf 16980549853))) (node (node (node (lf 11208351879) (lf 3162419) (lf 11208351879) (lf 11208351879)) (node (lf 7315267629) (lf 109962706092076) (lf 7315267629) (lf 7315267629)) (node (lf 15503843527) (lf 8264979113515059462196) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 7674647250169005228040) (lf 7852564517) (lf 7852564517))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 819738698689249304) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707800064226900869260) (lf 1004417075240370184) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 7674647256766074994708) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671579275) (lf 1008913529116033048) (lf 10671579275) (lf 10671579275)) (node (lf 434201) (lf 819749693805658140) (lf 434201) (lf 434201)) (node (lf 974937) (lf 1071972719723921428) (lf 974937) (lf 974937)) (node (lf 139104664461493) (lf 8707800048277673082928) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1035927981128999074) (lf 954875284275494988) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216705591) (lf 9371900839435329765406) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 1098994319367241776) (lf 8389402717) (lf 8389402717)) (lf 17114833121)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 138548666662936) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019871287689398) (lf 9371783751342576058408) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2089183) (lf 1099000917376532542) (lf 2089183) (lf 2089183))) (node (node (lf 900812293645844612) (lf 3195205) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062946280693858444) (lf 113261912113206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128107668971721) (lf 9298077847537477845046) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 6567806579146423091212) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 3441023) (lf 99516071190661) (lf 99516071190661)) (node (lf 434213) (lf 7379472332187444281368) (lf 434213) (lf 434213)) (node (lf 8781650092566125265038) (lf 1004400582834143244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 8781442902787499622436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8191210140077751713934) (lf 113260637044764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 1144014369366392860) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 950356289538883622) (lf 1630359) (lf 1630359)) (lf 1144050111280365750))) (node (node (node (lf 2483134469) (lf 3326229) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957412) (lf 92369580261406) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1071986467847127148) (lf 876647) (lf 876647))) (node (node (lf 13624500363) (lf 3359063) (lf 13624500363) (lf 13624500363)) (node (lf 7449436175) (lf 116561118134336) (lf 7449436175) (lf 7449436175)) (node (lf 15772246155) (lf 9371873836529263165504) (lf 15772246155) (lf 15772246155)) (node (lf 128108407095464) (lf 8707718963693170966540) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10268893331) (lf 13087703092) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 9371783742546483036184) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1004392886386851854) (lf 123709085556937) (lf 123709085556937)) (node (lf 7047094321) (lf 9002803832771928522790) (lf 7047094321) (lf 7047094321))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 8389091357) (lf 1144037459110920220) (lf 8389091357) (lf 8389091357)) (node (lf 15101272265) (lf 950357389318963242) (lf 15101272265) (lf 15101272265)) (lf 16846315707))) (node (node (node (lf 1105927) (lf 3326245) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 125908377182341) (lf 7822338316140471222316) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 8707601867903835865096) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3228003) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 138552290541646) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871693) (lf 950350789967396872) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 8707800029585975410702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84122774184073) (lf 16912769148) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220062870) (lf 810740295393411100) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762089264516544363790356) (lf 950349691261059092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 8707800044979138199594) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113757855906) (lf 1135009369000722467) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356244535) (lf 6863008537417445982238) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 950363986791481392) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 138550008840236) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 8560226073697495678984) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 102816485367955) (lf 1008889885857382424) (lf 102816485367955) (lf 102816485367955)) (node (lf 43435743043599) (lf 1071972718918615048) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598572) (lf 8781587009179482718228) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 837756402512576650) (lf 89620801110044) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 335897) (lf 954857684640038940) (lf 335897) (lf 335897)) (node (lf 974919) (lf 950352990869733412) (lf 974919) (lf 974919)) (node (lf 1135041812513980596) (lf 9003056039848619868208) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1384489) (lf 1144030866671910996) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 7822194198753371848744) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 950367285460631602) (lf 6241820701) (lf 6241820701)) (lf 17047716064)))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 11543085084) (lf 7046766601) (lf 7046766601)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1071972722945146948) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (node (lf 7449485355) (lf 139650191573046) (lf 7449485355) (lf 7449485355)) (node (lf 8560226109437932765320) (lf 9372080996614564446262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 8707628891700623392780) (lf 15503777959) (lf 15503777959))) (node (node (lf 810731505810817156) (lf 107215269134371) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557072917) (lf 9371720692151699734552) (lf 3557072917) (lf 3557072917)) (node (lf 53331750412365) (lf 1004410478438940684) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663182) (lf 8707664933691781955620) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 15101075609) (lf 123158389325852) (lf 15101075609) (lf 15101075609)) (node (lf 1126004372998013082) (lf 1135009369000722460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 1004407181648838694) (lf 5973385289) (lf 5973385289)) (lf 2056315))) (node (node (node (lf 4630814725) (lf 3440925) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 102265185058846) (lf 1400875) (lf 1400875)) (node (lf 46734412128261) (lf 7527091331768779194412) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 6493884492663606050824) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449600015) (lf 112163608428616) (lf 7449600015) (lf 7449600015)) (node (lf 59928551710789) (lf 9372081002112122585152) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 8781713105571002810380) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671546515) (lf 13087719478) (lf 10671546515) (lf 10671546515)) (node (lf 4228309031) (lf 9371810764144247308312) (lf 4228309031) (lf 4228309031)) (node (lf 1728595) (lf 1004396184921784334) (lf 1728595) (lf 1728595)) (node (lf 1657385142991847472) (lf 6567833617236861780010) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 88255274414894044227608610) (lf 878307492533633076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362444829) (lf 7600815249972386922526) (lf 4362444829) (lf 4362444829)) (node (lf 1007709) (lf 950373881993625642) (lf 1007709) (lf 1007709)) (lf 8389615725))) (node (node (node (lf 1543626759) (lf 3309863) (lf 1543626759) (lf 1543626759)) (node (lf 3020251173) (lf 116559507521576) (lf 3020251173) (lf 3020251173)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955787) (lf 3178861) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564995944616) (lf 139652204838996) (lf 105564995944616) (lf 105564995944616)) (node (lf 130306960662733) (lf 1004399483054063624) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 7010501419716539875348) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877001) (lf 17046683715) (lf 14563877001) (lf 14563877001)) (node (lf 4362526745) (lf 900812289282998300) (lf 4362526745) (lf 4362526745)) (node (lf 134705007206549) (lf 1004399483859370004) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564565) (lf 9003083058147849257002) (lf 7852564565) (lf 7852564565))) (node (node (lf 1368103) (lf 918841539252813888) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 9297978755151535980574) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 950373882396278832) (lf 1728667) (lf 1728667)) (lf 115457101795695841518534718))) (node (node (node (lf 79791760605869319544422404) (lf 3211577) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 105565196386356) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120437257) (lf 8265096207105371308084) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 6051198665889813790732) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 6346391613663047041048) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644900102929465358) (lf 1004380791624548364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 6494001601647080685604) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10478164980977407000588) (lf 94568939094044) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228341803) (lf 864790088797028380) (lf 4228341803) (lf 4228341803)) (node (lf 1777875) (lf 950357388916310052) (lf 1777875) (lf 1777875)) (node (lf 1135041811574325428) (lf 8707800055974254477374) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 57727112241189) (lf 86871619387416) (lf 57727112241189) (lf 57727112241189)) (node (lf 96114251527134608856891422) (lf 8264952085320225423400) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 15101305037) (lf 1062965522482430002) (lf 15101305037) (lf 15101305037)) (lf 17047486656))))))
set_option maxRecDepth 524288 in
private def p33713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c336875719d640f473280a104c640a425d86f90d8a0ac473d503f9206218281ec6cb0dee094c3e882f10ad62e4281dc6cb0df140e673c8387099609e45ba5037835a20ac724838501e21d1419d82ed10de201444a902f187e39d4219866d007a154c81ac4430f3611dc35a8e7690570e140d9804f105639e433f81d903ba0cac8178e7ca0671bdc36286cb1cf60ac47325013920a21c2415c04f070a06cc415832b1cfa40bc5fac1d90cf240b2415c82b1c82013c1c281b303aa088472e8bf51cca032c053901097eb0e140d98f9d1056390405582509057013c1c281b31056404c732804f070a0cac73e827917ea40bc61f4bf59cfa02ec36c8385036639d41c384cb17ea0764817c22f205b1e6c73b4bf5870a06cc32086430cf2073c73b8bf504123974815c1f12047005c12850138142099c815804f070a06cc415c1dd103319e434184f5905639da277c58706ad0e1e27a85cf09dd0e160d9825705120a1c13d8e791c82399436080a12046404c73a8685070a076c110822f05ba397473b83871c922064093856110571e6c73e4819835e03bc07d8e6f07060cec121886311ee0c3c43982e8870f39dc33084351c82095c080817b006a0c641c384bb08ba11842d984a30b2e3f6415782ad1c8a39cc409c19103410e1e05086c1035e030c411882b100a204c43088e504861b941d58b7e870b404c73a8685051239e41438e4104f6399481180a10d82095c186902b1c9240b473783271cfa199c73e87c11c9200d40bd80a10d8206bc12b8ced19d233ac817880510c2090c1c3838510321b9406188e520632314415481982f610d425d84cd0986117423085c90b6622f42b388190c0a17f44638623176940be01a817b086a208c418888501860f4c25d84610a9a0dd4087502d806a05ec21a80a1035e0e0c078824310c2201441188310186043425d854d08c140ae18686c1035e0c941958e6f1cfa0e0c3e08745048621844318805101a221443983cf06c20baa809c2871c8209ec73280a1051239e436081af04ae19a42658039202640a4737838304862184402882311be030c372817b0f8239241958e7ca05300e42198325064e392473e817b0aa6030c2229027904e409647b8898a0270a1c7208039051239e42658669086609ec732902301421b040d78257036640940ed86450d0639f43e086e511be238c402880d10c22264121844506f60e0c2a98e6f20263922812c2871c8200e41448e79099619a4219827b1cca095c0d98221045e397473b8689204a201444a86a70881409673c8e41099619a421d843301421b040d7886111aa0abc121863f1c8a0ac41bd83830e8639ec73783090032007c07d80e71c9214340bd831909de2e0a811c0a10d8206bc12b81b3002200ac02981d1009e39d472484330cd2132c0bd80c31046209c402880d10c22264121844506f60e0c2a98e6f1cfa40763a78308a037013c724804b1c8200ac00784330366190c32f867f0d0639e473e84cb0aa6111444c880d104e094473280a104ce316e0bd80c2987f06cc029868503b12f2e1568e7301423904143842905c526de4db82b1057a39947228bcb016209325e5c6d11cf61b54677824b1796407472e82bb1ce60e2c737833b187e103c80d8c5b00e21c4c2888c54a043238c80fc8f710a1407636886d51796092c73d86cb1cf2192c4db806f03ea07c480e8e730552399c11487251ced4076037901b881a038a5e5ce7b19de391428a82bf18aa39cc38980dd18b610445e550198cd600ec0e250178daa02dc12950158d061d3c184801103b9404e07d8308a0230abc72248d7901a235c31f500f9c8a39ec806c0b120171b4412846ff86060c14008864503b91bee37d86430dfd4026489884081d71a3c7d540e981d2005c07550018e9e0c9c3bd4ac1958214ac8004ac1a0021484560500786e60d841ba8b04a00b0d941bb8b2ca00714ac3538f8ca0032b2c2928abe9fff08ec11a86790d5d3ff6357822f0ce60a527fdc0b70bcd3fe63a786750ee93fde05985e69feb02c436582549fe71a6c3628722914b23c44524ff19cba399c14c8e648d6f0074006868108bd1ad635b86410d693fbe30985450b62166a0fcc20503f239527f6c6130a6612b42894feb819a17fc0d34fbf8c2a3efa249c4930912166a7f4c6d10e393f9e6ee8ddb0b35346668c8d1b0b353f961c5830b0ca609527f1c1b907160c24329824e9fc31b4c1284fdf8d9a1c627eec7b90f6e19727edcfaf032e05bc01444a58d12078a24fc4a50b06127a367c4350ac21a0423046cd8d9e1b342f34fd98b7605827ebc8c91fab242c4574fd382de02e27e8c5f70aae3f3e0bf883f916223fc41f4fcd8be205fc30f8fcb907a242c4644fc9836606d411c4fc78b6e14d42348fbd1f82128c259868f0e353f1608d81609f87185423484ad0a62144a7e0c6130a6a3efe23485169f7b11a430985350a253eee3d787d29f7312b42754fb79cb2082473447218da2095238fc7210c961c7a7dac61102d61e940c38fb38fb23ec642488d112350e6e36a85e687330e6c2f283989f5f04fc0b681969f5b1c540734fab8cea1aba7d4c6e70dda19727d3c6e90dde19727d2c60b0b3a17ac3104fa3826a06127d0ce7b1cf21ca47334f9f815202b42f34f9d8cae190c02781dc9f3703ec1834f99835607027cbc0490199) (ReplayFast.packedGroup 6 0x391434d904f80de07d2825d029032a3fc23f4c7e90e3520964828824a073194c38d48039006002a814c1951cce109c81c904b032a399c0d990291ce6413c72e9057002e02c47228a6d055639ec368869b049e10040fa5057a09e39742af82251cee40e40ca8e6703661ccc16f8e78a09301bc128864b03e940a682481951cce02c48145049832a399c82486d1055239ea824d0492073065473382831cf2157c8278e5d044a40e282ac1730739413e0ca8e670abe077c11d904f0da20a8473990538d1e2fd2827c195209e399a828c67f0ded413e1528e7aa09b23dc444504b84ae065473381b304da096c1378e411cca39e405582dea09306cc1285047886a405627384609fc710cc336855308893e8627284d30bcd157e0ca8e670366157c12b8fa103b2012c1368e409f43157c0ca8e670cfe09bc73c486f920621ba5fbc7e7082d203625d904a900b0f3c823886e8abf201473e8fa10abe19b473a9015187d157e67581951cce157c4028e7d1fc6013c72480531cea154c3cd8e77209239040bd880d0f7a3e8433f8bf70402201c72e4bf7809e014c5fb81d116ad2fde5fb86fb0c0615aa7f1cfe31f41412e2a68553206b118473a480d9f4220347f1d0151fc5226621a8460901b412472081951cce109c4028e7d0abe00ac029804f1cea3924219817b0aa60f4c444880d113240d280ac2832029410603a859a9f43410473c81951f4141260258fe305024052823c90311093f8e0ca8e670366076433c867f1fc5203e03781f0900b40540ca8e67036620141bd90471cba203c0f8801700de1c8472282ab1cf5411e0ca8e6703660a9415190439cf639140588720901f065473381b30c961a6c12a8e7b01620aac7224805a02a203c1408e41032a1a0c141855f1cce06cc82181db06560c9c7248e6f02f600d421381b101e20f344428889100a2034437883305720d9c08550458d2a39da821ce411cf2157c02981d1009e39d41c38e49099605ec5c1480fa02a1a0c2af81951cce06cc0eb81d906560c9c007804b1c9239bc720817b084e06c482183cd110a2014407886f1cba0cec15c504383660dec12650159cca06547338ff1053a40540378e44a02b39940ca8e6703663fc414f81f10d3639ea7f1cfe31ced239e0d990148dff06cc37f4817902e239a5e5c90310b1157e186855f032a06cc5e5867f03ae076c1418011009e392419183151cfa39bc3a78c35060d2f2e2af8bcaa08339e40ca8e670cf240e63998e76a05b06cc029868503b52f2e5e581950d0639e47d0ce670e663e8473b902b8d1e1ac242ec80d10b9236e433863f102e236a2afc55f061e39ba7f1c7331cf13e7621b80710a1e1a6423a455f861a065473381b30632392402780fb0abe3e740ee86451f3630d41288fe3016239cc814c2a71c892fd63f3871a8abf0c64724830d0366157c5fa8f9a8abf157c0ca8c34a0371bd4807c6c70d92179a61ace651cce3fc414d83451ce5157e18c8e4901f60c340d9855f203a2f2a2afc1cb07160e5c1ca8245048e157c5fac74f1795157e186855f17970c6c73e455f83663e6c07d804f19d633bc4db84390bce157c09349b78cba00a40f5865d00521e5443ac14706ad21c600f8245061120ae0d986830e9e0774008830690331d3c3bb48098f7a1dda31ec29b1ce50e163628e78832b20ac7248319070a06cc0ca82211046399431e8e731032076400681ed068a39bc1c18385032a208c73282210c7a39cc0d9881903b200340f8869b1cf61b0c0f683451cde012c72080a1066e20244158e49057221cc406826310c6090a31ec195101218f2411c2210366203c0ec86410c8640aa404c22110120e140d981af03623994737880f03b2190432181ef05e2093a407c00d001e07c4325825090130e1461f8e750366075c80d81d48c7b0e140ca82210c7a39f40d9880900962fd2404c82b070a06541108c3f0c7a39f481c867f0f3639dc403c6950d6118f60ca8221105639241c281b30d0607640eb800f00960c9c7208e6f02f603c41be833908420ba44378805110a0f3413c82631cf2399416fc6cb04a10ae607882e8832b0e1472e819505be0ae473244a5901e21d215cc1b31ce60aec15c900e85bf065473982ad1cb9065672e81ad105639241c2902d1cf20654732826505be00ac02580531c8239d41c3817b014219a42658c352052030c737882301e20cec1c1880510de0ba216fc2df1cfa40b473c81951cca099436086831cba06b44158e49070a06cc0ee83271cde03c419d838305d221cc40688631796090a0cac2df1cfa40b43418e5d035a20ac7248385036626dc0ec81dd03ee08bc1938e771cde03c419d8195013a02c40558e451c82018401a84a510b620244038871001618f417641959c9239bc07881ad19d633bc128824d0caa1b54368837b072239ec17488711012216c25282bd00ae391401480ff0b2e065428880ec936f39e40d9800f0096014c1288e411cea0e1c36884cb04f226dc73d503390de240c43e502d9cba0b7c73e8683070a1f3481942df9cba0e14816833f1ce61e6c73b822f08560b7a81ec43500a61a1422e5037886a014c342845ea05f0e2c390502d9cba40bc816882b070a30fc0d9867903b2012c81b90399c8239240bd90391ce940de1c28c3f1cea20ac72485530cf240dc73781b303ae07640258e4102f6)) (q (ReplayFast.packedGroup 6 0x52c12b8321109e241443f834b037240440f7806f0d36204a230c25708c21a6c80a88139cf60adc7224461821a052c0fb8257032a394c18b8321109e241443f834b109a240c43082dd037206ac0fa806f1c8a02941598e73056e39ec5fb837b04861ae45fa434b832a394c18b8337068a0de42108e72821b06e44098e5d11ea01bc7d68461021a399412b81951ca633ac67783170642214447b888920220b7480a81f5068a0d2c1a68e7308420dfc15a83cf1cf61ef438e88010a1e18b42cd501580de40447d681951ca60c5c190884d1206218432681e70d3639ec36182b51ce6405400f907ca02b06e40ca8e5303560c2c1bd8243013a41f2808c1b903e207b434d834520bd3f9634a8229101d3eb60dc81951ca607dc10a904503e123d64098e5d08c204347328e4505660adc7398e7b0d362fd2190c1951ca606ac1904813821a3994840881320210c860df8321037a19ac73e90151cf1204e2148812913b414c11c8636911702cc285885981c601b42cd480d91d2222a3b2c0fb06524072230c10d1cca118472e82ad1ce60ac473d880d055e39142148765081a06823b2c1910eca1062406c10d1cca118472e82b11cf60ab4739868b05ba0abc722819108361d9638a80e88d170ab4739863788560b92230c1951ca611847208317051639e433586b90c9604347328257035618dc0e29019037e00ac0018e4903ee03ec32f8e7308420dfc1218861120622141e787c11cfa0ca408f465f83720d140f746378d72095c0ca8e530356213448188610cbe090c1bd86368cbf214447b8889032a394c18b864b04ae06e404e80a51c8a01bc0f881f505ba0d147398421056a0dfc1e78e7b0f7a3eb43fc46378d72065472981ab04860dfc32f8e7288c31ae40868e6504ae065472981ab006e02842308e790d8a39ec18b8637109a240c4308243056a0dec1588e731cba197e1a290608c6f095c0ca8e53035607140de866503f639dc32f8e5c88c304340ca80bb0db20a52222c5fd0acd043612b81b9032a394c0d5827f04fa39e472083170cd600dc0e2885110a623dc47488e3106a41fc2228e4902f61184124830b060a007c008802701de0cd412a810d0c861ae42a6855b0dca1ef43ba455b8976132c81a446182f6065472981ab0cd600dc18b81c510a623a447a885111ee209c0dc86450ca619643a1874f04aa39f4007809d0f821d9440680c2849309f47208e4902f6065472981ab04ae09fc73c866b006e0c5c0e2885111ee209c0dc8ceb19de18dc0078023013a092443880c3066a12ec2658e750d02118422e865d0ab61e5423584a30b361a5434783471cba39ec15d8e728c6f09f47208e4902f6065472981ab04ae09fc73c866b006e0c5c0e2884d120621640dc8cef04aa1c84321864b0d721b4c73d86370f7a1a2c739889d1cba0d343f6842f0ff122760dc906a8d170cdc0ca8e5303560d1472e81fb0d16078c15e805720fa391231bc1951ca606ac3358037062e071442888f71112238c6758cef07a61b943928421099639dc7398e75068e0d242aec4930d5d11160ca8e530356095c13f8e790cd609f47208037062e0714426890310b241fc42988e911ea214447b88e3059606e407d9089065239f43e0908b088a39cc2ae8e5d03f6227419b82f50c6e095439086551cf600a4345805703c518de0ca8e5303f606ac12b827f1cf219ac13e8e41006e0c5c0e2885111ee238c426890310b206e4011824920ce1a1c31b86890cba1b9473b84cb0cee39d244ec0fb032a394c18b81b906161d0c3b2854d024115760dc834506163f94326801703e911163e080fb032a394c0d5866b006e0c5c0e28855118a227442988e911ea214447b888911c606e46768ceb19d233bc21083cf07a60e040b3817d0242153422287651cea1e6c3a1863b086a157473b830b0dca19dc25d84c308ba172424488bf121623b439f82bb1cba0d2c1a6859aa1170654729866b001e014473a84cb0dca1ae412a508981f6095c13f8e7904fa390483f81951ca606ac3358037062e071442988e911ea06e4184901d0ca61d0c73e87c10eca1534092800f04a941fe0ca8e53035619ac01b8317038a2154462889d10a223dc444837b071639cc21083cf079a1f040bd8e7d1c920ca407d811f0246014483f508781620942842c27f04fa39e472087c1210705ec1e85081855a39ca83fce750a9a111621984cb088941f60c880e2a0f7179c7cf84d501a541e600680e2a0ef231444e50758f7a1bd43208bf4a0e719cc81550718c8a194c37c4bfb89ae13a42f34bf988d6128a5abcbfb17f20ea45ab506f81f641b6024811ea0d70ab415d8e650e4239ea834c6c10dc9419e0dc81951ca606ac12a801f01620c2c722833700c2078a832c46d0051418e2198553088541860dc864b0ca607d400c830aa0bf39ec15a8e72a0b706e482d505d82f6412a82dc017003e07d4326830aa05f399c0dc8e5d05463fc415282a11c8a39ec73980b1205d405633d81951ca600ac01f803b006e39d47248e41086a158480a4321835619bc19081bea097027c05f50298b66166a367c0510ac2049a32fc695032a394c0d581c5037a197c0fb86b0870b01443674195a05239940ca8e67070a18f22afc6c50ded0e1682590291cca0654733829f1cf61a6c2af82251cee1ccc1c28bf4a0b305d40b98028a0af) (ReplayFast.packedGroup 6 0x242c46888fb122a243c3ce87d720fb1c943e250759faa23ea441c90b110541ae2a0843d0aa922de48988b70af9419e3c687910cb931d62e38c748acf16d42b3505f923222ae47888aaa09f0594308904e986b18441fd8c34a0af059430885a7209f17c431088c712262104826c3f71f4541162d385f10c41410e30587890f4a0fbc81ac7d919da1882806d00d073d40be08d8566a047183c1fe8bf6a02b0bc4198461d8b4a14bc30e501185e20d527f8c5490bcd3eb67cf80289cfb15dc2434e7b8cf2075a61ac7a11cf63e8a469c5f1186911162a28444912730d409788d3030a212e449884a90f723fc43d483991fe20e273dcfb118e9390672088409cf31ecc3d8865c9ceb185c3da84110fd939ce2a286030acd399e2a285669ccb111c2b14e5d8ce61bda729c5450ac5233e46888ce91eb03ec181409b825e23d204cc099001a026a724c2f107313916178839c9093183c4244e419226231a424c621118e244c42089111091214642888ae99df1e847d28c7519db231c675c913122133a61788352913b042444e4c758c1e1e2c1fd87d8986b16a43104bf78e1e1f6a484c46909452406485890891eb18441ed816b030923b64648fa4916323fc458489d8bee223e2a0859d0ab221867eb8fa490a3242c48a4849830a15ec3ec483d91a22122409c90b10791d9646788d112011d4609e879306a512de0ba84b70bcd070601f81c08cbf180c22385648c7b02ac805455d8d3e1a742cd455b8da21c6a27ac6530cae03f418444938cae192c03481f0884b02ac06543ff90de2132190c6730d61096633a86b0832b06ac174800503890436086902f04b204340dc8195064239cc1a2906120b60ffc12a8e451cca0adc73d869b03de414c11e43ff80de118411e81ec871f1b2c055828504a50c860868e6706420a6c732432184b2043473381b905520a9c8214259832a394c0868e6703720dec12c8e73084a0e3c732826906422134481888f05420aa41538e5d1cf6391434d86d1016201bc0fa833709260ffc3ea871a892739140c080e288c31a54827438f821a399c12c863c86430654729810d1cce083418b832084b30dec0868e6707160e3c1c68e6504b20a7c73d4259832a394c18b810d1cce399412c8427041a0c8442888f711120f3c3de884d120621846758cef09261ae43608e7920ea11845fd828e8927043473381951ca6399412c81b90356090c0528ff1186a415a230c6b90d8239e437b867b0ce613d206ac0b50bcd0346068800f01a90d2e8268850821b10bc08682e2868f1a6c368902303e90926365824e82fb19dc2ae410d821a095c0dc81951ca606ac6758cef062e0d2c732827f04fa39e4720866b006e071442888f711c622240be8e7b0d76092473e87c10e4a1b9473b84bb099639d421a86770cbe0dec1a383d302f6392407d805102aa156c249811b08c10d1e6758cef083e1084739868b092604e41a38414892719dc21a849308b211742da805102c11a2e348875106921f943cb465f832a394c1a58e6504fe39e4335817d1cf606ac12b831704fa390401b81c510a223dc47182491cfa1f043928e770d761b942658e750cee10d425d8889021a06e46758cef210a0f3c724842101f60144739855b08ba0e2c0aa811b092611863a88308849309241bd846084931d3c0ca8e530356095c18b834b1cca09fc73c866b04fa390401b81c510a623a441a810d029606e42618e49049205ec32f44618d16065472981ab04ae0c5c1a58e6504fe39e4335827d1c8200dc0e2885111ee222423083d1084205ec7398e490716130a345c74f032a394c0d58257062e0d2c732827f1cf219ac13e8e41006e071442988e9106a04340a581b90eca118421083c31ce60e2c34547658e9e065472981ab04ae0c5c1a58e6504fe39e4335827d1c8200dc0e2885311d220d4086814b03720dec1db868b89863924124865f821603bc18544c383721d92230c74f02fa39ec1a58e65032a394c0d58257062e09fc73c866b04fa390401b81c510a223dc444884f120a21fc086814b03720f340bd8e49085e03ec194830718da0cdc1c583791ce607ec10a82bf1cba39dc7f28e4482fb0d2c73281951ca606ac12b831704fe39e4335827d1c8200dc0e2885111ee222416586d102fa130c73e874f0d160dec1c58e73084211841e687bd02f6392421783290dbe31d41c384cd8d021dda261c1951ca606ac18b866b006e071442888f71112238c3e086e5099a130c38081951ca60c5c6768ce919de197c739842107a60f3c0b38381113905f61a58e650da21c040ca8e530356095c18b827f1cf219ac13e8e41006e071442888f711120b2c6768ce919de1af435f865f1ce610844098e7d0f820f4c1e7816702fa22763cd85c9117e242c476873e9027095c1a58e6504fe39e413e8e41032a394c0d583170cd600dc0e2885111ee222436d84608d171d3c1a58e650372095400f887106160ca4124465f8da206e41c587e704aa1c6c38f80b1016e1a6428944618e9e0654729831704ae06e41e983cf02f60dec7248255065221c21a5c34b1cba0ac473d846105ba06541a58e5d21020abc722823f19d633bc3f3889d0d8a0a5405381910832038c1c6800d1fd61b32230c34b0d1639721a5c1951ca606e4230834b042a39dc34a8fe50cbe39141598e72869706547298317021a))) (q (q (ReplayFast.packedGroup 6 0x44563d487fea22712c427651118f0a40d2887c46509f939f63ad86a71cf944362c38196a21719ec37b48e9828e23a2862ce65088e4312884c3fd2179060e09781650305441e2f5875b1f4a3f5c2aa51058be218840b288c72012060a881cfd511921882880c5571faa232430f50ff9172246a09fc13f005143f63c287a10fb143ee20787f8a1f30bcc07f50f78d02117286ec4ad0a211dfe38885008ef31dfc3228778a1931e941f68fb2a093187c7eb8558a08b04fc07f50238d3607d245dc56b207a0cd2408c8111175406686b883d1236401638787dc9ffb19dc22e487583ca21d27e2cfc50f393f6e3c287a121b93f4636f87389f9b014c34281dc9f8b15dc2424fb5895213ea489c325044a0d52485c2f1069d241e38783f90fb9133e26785e6920b1e84811490388d2126a47fc043008e159247ec14711ef01ac2cd48e9828200a2470cffd0d69158e2a2856291bb18647ed48d98a823f4246ac60b1f991e8e0b587a291a305ac864488f8bd6223a462c3f51f69070633881c09187182c8224871836e4122124c1b704910d1e0db834684070dcc80241f9840607e215cc02110e106c60d882b8918306ac80c48bf8b6a3f120c3c611030d1896305862485db06c417642eb83620baa177c1b105dd0ba60d882e8848706bc121444188661102221c433088506fe0d581be838b06ac0e244fd8c1a13f22acc5410ab115562a085548c47182c31147d98c1e1f620c1c6110305062630881888fb7183c3ed47d78c1e1f5a3efc60f0fbd140e30685028a03183428044fb8c1a13ea27fc60d09fd070e0d581c2837b06ac0de48b991a222e2405c8f7101520ce47b8832903f23dc40f4897920a225a443c905110d213e482884e917b2414470468d91fe1a322bec8ff0af9229e47f88fc905f242c41740f5921603d2448c913114d21a6489886889572244255489f9122227a410c8c5104122064748880906b23a441a463f920618fa401c90310051e9e48387a68d1b2374346463f91aa18fa45dc8d90c7d172646085c89173230c2e448a7917a1722417c8bf0b9115f645d857c902b22e42be44ab914e12aa07ac82f01e9002e40a800a9017202c00550f58f0a42763d2816b213943ce34481e3835a078a30ec60b0c3943c609a81858c22061230fc60b0c3d43be00f83089ccb16cc3018e648fbb183c3ee50a78c0a429a47ac1b911e93f8e01e8fe288c306d42305087836e421a407c1b5101d18f60db863c9feb06dc7fa50018d06400280ec1b92039239e19388e690570c9c4154fe18d363fa2737c1b71fc11c860db872083bb06cc0ee41db8366076a22cc43508b1117e21a845e8eab15243aa40ff8a9603fa0ebc1b303ad07660d981d883ab06cc0ea41f3836a07ca0fac1b503e909360db824c83e306d40f841ef836a07ba0f6c1b503d915ae2a2856a8acb15142b245698a8a15a225cc4390971116e21a845a88bb10d422e45138c2a144a23ac43708e909560db8254849f06dc1274253836e094a128c1b704a1145630a85148a23185428845178c2a145a28cc6150a311fb630b87ec821b0434737430983720c22185c1b906150c1e0dc8306860706e4181430583720c127cdc1b91f35425e2069096871f06dc1c74fe5836a3f9280bc1b7202d208e13d88229f5f18647d741978c32065a876c2f50cb943ae235859aa1d312b427850e78082024a853c5450eda429a872c61508d2166a871c3f920694386206814506a530d62a98dee921f059461a48b5916a243a469c60b11a542262d785fb211121064898841209918863058620a1bf059482647a3825e1e8a86ec3fd1f65436e25690d98bfe14cc27550d78c2204bc0c250d58a5e1cfa73dc1b31cf5434e3d687ab0cb943462e985e50fa5228e47f88a2a19f147462c49119226183c48887d890e723dc43950cd8f4a0fcc5fbc60f17ed432e3d2860f07de1e2c3ec48498be21e940b383f50adf21242b8856f1f6543262d387a507ea2122817c5b5205d42563d2860f2129155e2a08556a1371e143d2909a8ac7158c732844d0df1428e8518a6c9dd33ba40bd8eaca18f06cc19750c58f9a0e1a861c43d090943060278120a17f174c3e950b5865e42d419848118016231440850bd8be20594449c611112540be3b8902ea17705d4805c1b7201542e6339865c8acf151430285669f4718441fd8fa2a16f15040808558a16b013c0ec504d8c22413245ac8d1116922a648988a8a1671a3c38c50b18f5e3912857c041019542b6307878521590b7e0db82dea15b1c3c39f87dd19d623aa855c5410b4204243b085f70ab139962a28e648cbf151432f50a9809a032a478c36d149d23be47888eea14f11342b150a586ca293a806c793201a39d2817c5450c0a40ba7dbcf33043e3eda851c373149d21b6478886c8f471e8c3c2909ca1431514817509f8e4a1cac7bf500d8f6a103c0b8900d212d42761fa8fb38c1e3eca84dc5a70c1617c431088c71226244484a50898a8204148445099823a045401450978c3205140b88196a12b0fcc3ec50938b2e16541a950918c0a1f4a847c4ad0bcd40d630585ef0f4240d21a8c5f5115d0d3e1a7859906a122be3d087850a8216843ad88ae9cfb39f43ce4fb39f660612846c5d10ba60e72845c54121131d6c2ac50858fde1062840c2f1081e1d4283fc40f19d122be2ac88af116a) (ReplayFast.packedGroup 6 0x18ce31d863307060f3c444901f10e6071400282eea0931674824521b8d06075a90cca25017a2a9290bc0bd1529485602581d4a4273e7c89952118da2093a907c0850051082e1058efea41b08b40ea520b9f3e475c06552098cfe075a903c049024d48163488796941f14b450752038b4e1882900c4ff0b7a187a8ffc5ed0c3d47f63e385e6a3f717b4296861ea3f3038406f8028a3ef029c06651f5815603328f9c04f0ad547c602780530ac947be32786550e3947b60fa87910d361fb261bc1350f12169c1fd8c3718eb31d431051eb87aa42f28f4c8ef0e79479e2e184faa3c316c42fe91df0e9e3e6c8f051e58cf61dda8eece5323ba399a8f1c171034547863bb86810ac9477e7338e5301f64776028811ea35f17442e9839ea30b0fec8d79184a3b7434c8bb45979f5e165c0cb88dd0bc611c428945978b2e050c28991d9896a00a232fc5b30cbd475e024804d0ac93f5e0258fd6a3ab029c07351d3880605c41ce51d18b0e165c25051cf8d0212828e6c6530ef51d8e3b1888ea20717ac881504582da41128e5c6f309e5472602080cca38f12a427f51c58f5e0e728e1c173060d47063a98306827f050c09f4eed86263bb28dfd01f104d46f61478ff5052d31fe3ae875b18fd46e68dc826904be09cc74a51b9a3723a241318f04a373096c1368e86a36f3acc1318f4ca32b013c8c7c68303b9462e1fe83f317ad442635390aca1830fdc1f583f917d1125e676861e8917125c245859a8d271a4c348859aa06b17ac2ac5019837e0d2e1a583d29223244430f4fd78cfe0a340ee4e6f8ec22a2a630c39d1cde0e6262fc00f04a1310614282de986f17042df8fb2979b0b7414b4b1b848e197258bc5a711a92c568db849a96231004178908c92cf1e143d28fa507e6244648888c682533f5c855412382520044091492d8d2a07d2457c12f02ca3f6a005c00b14e520963c2812d87fa4062005ca6d00161fd45018a1f001604b430781050bee22bc53b412d94da1fcc53c405da30a20f448d83fb0f164012005ca1f14da462c4b3800b18be17c431088c719d6017462087f118c204b48668c48825b2c640968bcd0f720dbc61b412d8fe231848848b1880bb0d9c58c400b94da259c81a87f1143e17dc8c5800b16362c7c7d288c71192232c6758fd5114e42ac588805d219a2c5202ec7f1163e1e1420090c105e233a43ab834f073215642aa879d020210ec35186a70d520cb458b8a4f1046088c8c7400b94ea29b450f918b206a259c3f881a31f4a23247ea90ab00161ee4533400b8bee04147d288c91faa15642ab83770f32204c463860b14f20174096813114d624b4005405d8bee04147d288c91faa155c46588391026231c305854102a622dc23d805d006617dc2a0892d00fa29ac40e81670f4a002c412817f1122002426080c08147012c065400b886633ac2fb854102ce1e940bf88910fae00e405184c1001540d66318a028e0702c4014400b8e1a1c0c0054871816221c2631c36714d1259e8c58a1f2326259c5394b1d87e640d236dc6db1021259e5368b1d12ce2c6c5e78c6306de30e43dc83b71895259e7d288c71192232c67588a714ee24042fb91bd12ce2bfc3ad9195076e2c7c8068b148f73101c3dc4b1d963a31168dc8b1a963b46fc6228b1ca37f280c7d288c9237b3f5484451bb9082231a85dc2f10f6a46643c9839921761fb2828c6cb20a146e61b38c42988b0d9c6224c7598ea231a8dbc047113146d621c85e6a3671a0c3ba51b18bd6187a8d7cfb10fb9438e3c590e2a35b16640cb51ab8d1e19d432e51a98daa02dc1284ce98b0e16142008ce8a34f05ac1f88186a34b05c485850c185e242c4198832f01f243028d1c04b03b94686044808f0051467e35586ad0cb9467633d919b8d8a19728ccc2f1232f1ed41ce51958f421e143e2879d0e4a1f5a8c9c181034546460b583f121ad463e11e84a12002424a8c6c1d9001a07c28c5d18b163216a462f518b8b46167458d51898e2e1c5432e51878cfa11728c2c1651f45460e0b28184a30311d42cd50c9826a43228bfc55520eb41d43ce517d8af61e728bdc6751f5645e632687769f973f2c31051778e9a1dda8bac0a7019545ce3da87eca2e31a4c7d5516f88d214428b6c8a711463f128b5c04d08b545a602691678d02117a880c5eb0b3a14a421e9100a207440c2ac516588be19f42785147a28e1f4a8b1c6d90e814586720861ea2bf0bf43aa44ab8b06165c0b0400b8956002a73ec8a3114e39f23bfc4650efd457634288989ff30cb47fc8334a2b7147c7da515987da05ac878515788d214e28aac6c50df1454e0348236a2a322ac48c87dca29f013422e514d88e63fba45ac8b50f89452e27d905f0fad45260a2879308260d4a8a3c5e109e545163c984130fd9450e31781a8a19305ac864514180ca025289dc785227544fe00c811ea27b434c2f350b78eae42da89dc70d0fad44e621d84eaa26f13c489ac4eb009a117a854c4eb014e42a2899c049019544c6257865ca25f1e3c17a8754a25b170c3eb4c75a01233ac63a8fa28f7305c41789097073a0e643dc9086a2571e84894c7850fad20562a084a3093e118c21d88151faa1552893c171032d44960218094a247007c08f51218c9a1dd287cc14121f1447e058900aa23b1e945fb511b8e261f7288cc6cd0a1a12e288bc4690a25)) (q (ReplayFast.packedGroup 6 0x1a401447bf8c2e18645f18bbd1356326420d47478c2618640b4c41f034d03ce1868de90cd606fc426886f1796376430a86170c321efc20f841b08320cdc1bd838b1baa0bac17486390e8e1d2400380f302d2078c6cc92531a863ecc06e8c2913e62f6a3dfc30d1bd219ac0df8853101a21344378dd90c2e184c30c87bf1a4610b420d8c1f13ce3262691c6170c32348a3dfcde91bb2185c30c87bf1b930dec69147bf9bb20c3430b8619079a0f3c0b285f10f7e15bc2168c231952106c4f58c99866e2f6e05581b7061a16442c9837b071637541aa832d05d2079402480ef00510ace3e185d90bae0f54159839f073a0bc46e48bdb067e366492987231a860afc6f64bdb8c2a185c30c8c9917722f6c5f087131bda2f0439182369933185430b861907fa326406e92729b93185c13f827d1b92497c1fe83e518162f3464a525f9b92185c30c8bb917c22f341f38bd89b93185c30c83f907ee0f7c92f8bc285671f0c1598dc904fe09f430b926d24de49d460b83e5179a32a293ac3fd24df49b430b861917d22eec1f38bcd17c549b61f9861707e218645e183d924bf2f345f64dc98566344c05587211bda371615d8d9924a60afc6a142b38c2a185c1598db5056a1c7c6f642b38566372415a925f0e4a3712934c7bd0fed497e15d82bf1b2a3f9469f4dc9856a343c1458dc88567185430b871f0c2a18646e682b301d2354a68bc7c31a2e35e430a86170c3203a438f8d37056e3642859d26f08313746375865c9a53029c0724d178f86341c13e8d7d1a2e494c69b872305563642391c6150c2e1c8a68bc27d0c2a186468b80e91a6d345e6ba82a31af91c8e36887229783185430b86d121651f0e0e387c30502497c5e0837b1a2e185c30a8c290c322f0c06e8cff0162494c3908d0b054a34b268bc1c70f860a045e0837b0b1e164430b85930c32160468b83f51a32348e21684189a2f185430b8619177e1c4c677c71f1a5930be058872097831f0c1408283038e29542eb85d917820e7460484010ff9302630b8619085a106a5e0cd290bae185c30c85cb064e0e2c1788d310fa6346c3e08c2f17820fec6044c1199fe02c49334b0782ca17c40bf47c3838e37443e185cb0c2a17543098b071a46304429c853b092213ca608c6150c2e184c29c86f30fed2c1e30a861314ba149c53047fd8c2618640d347c39ba21ff46898d0f038e095c18685d90bae185c30c926d1a621f0c2138b07064a0e8468b926907061d145dd8c17079e22244398c3705d52c1e66686130b261604681816102a22ba458685f1160d1f0e9368d310f861ef46668d0f0bb2175c2c886170b2618642c08427160e0584192811b0742345c9349265070610b45dd8c1718220d4c6778c02960f343c2ec85d70b22185c2c9861924ea0c941d08d1724d20e0c5dd8c17160e30342d4842d18ea0d4c60152758bb2175c30b86130c32340c0d28151085a2bf45878b0d073e2344583526d999a343c2ec85d70b261604193832b02c20e8468b8d0302a20e0c58347fd8c2e184c144926d085e1ff2936c5d70c26164c30c85cb0b021f4c195842f02c20692934cd0f0bb2175c30983a11a2e0e0c6094dd1851a0a1c9368de91ba2071c2eb85cb24ea0c9c3e992691be149d62ec85d7074237541c18a54a4e703a46a1526d838e49b4939927524ee49e45298785118a2954937c5d90bae49ba93cd277186e49d293bc61714c949d630c8a36a4e7071c3098a60a4e3169c31251b18b3a46c2937c2f1074149b614e8dd096c721245b147238d361c8a932cb5d18420edc6064dd1851a071c93192651b92175c2c985cb0b0205841958dd10fa649a63e08a62a4cb071c30a861924ca031c93492671a7d49ae1518d94a4d3185430c8a3701ba2972932d26924ca3702934c6130c2a14e2933c06501c9499630a861314c2297428f8a5aa4c7184c30c81a2a4c3497c6da82871a1d497e13d82811a2549763e08b68a4b7185430b871ea4b31a6c4075257806e06f2929c6150c32494a92ac6150c320a6c1538dcd1aa6494e058806f01d936266c48de5042a35f26c4c20d043636227afcf5f1ed23d3415a8f7c9f0f0fcc1fe8bc89ebf3d7c7c3829f1ea93d7e14d82a91ebd49460188f9889fb119429184fca49f1c4429384fea49b1d3c18351f7808247da925c45109d544f6303913ca493125433b804708bd491e2d28624a48b01bc8f652438ada15e430f8e41030945b62d586a722d9490648c891b1156233c27d856d0c3d48fe127825501560a5a91ec6cb0cfe0a0c37c40d38502012c069523b8d4e264a4dac9cb06ca26d272ad23b1e06081c72a523b83f6084c72f51e98b4e47a4312523991de23328f4d1e91199396630286071131393e0098021019508763548b5e84171a9c5fe420584160844102821d1c99082e105821703fe3962105c20b1c9d48de78c82731d6541e683c80cc9e1348dc12d82691e1148de789825f1e8d3a2e91b8ead04d23a2a91bc27304da3c4a91ac6a9149d48ce19a923181f60c2a917d22f04c609cc785522f9d3e097c746522d801e007c090522b801a00640905229831602bc0715227804600540695225839e1dbc197522389c614e2910c15b01253c9e00d801d20cd3c3e787826904de3c9a787cf0f04ea3d9290fc67f03b118ce1c183cf0c662224442901f207e071490ec0030485) (q (ReplayFast.packedGroup 6 0x96c1348d789afb35f412f8db49b93367c5e14d8d9b1a09a413a8de89b1b35f41378d8c9b8b013433e90469a3719541284cf399e6346a67cccf91bb1307660e875b184136be30a8613244536a634a82210cf246326cfc42f0ff9364607686170c32367c5e88d9118523e1a6cfc0ed0c2e0ff41f883f7189a30a46234d9987e22f426cac3250739364630b861917a20fe45e34d89849a093c0078d2c9aeb09441d04d65837206dc1d04d4f815631026a6c6d70cb9350e0348092859b0b345274d3f8096487a696c64303b133e6137825b19f134a6055824c9a2f19e4683c04b03b133e6707838f1b7533ce1368dd899cb08d45274cdb8d2a07ba66accd11a2609a46834cd184e609b46be4cbf842209ac5274cb5903e218a616c16b21ad307e33c8231182301140ec40f3845603ca604c2f108352f6e5ed885497db13245ba4bdb904201ea4f9c82110a91d0e32586f88e4705ec2a98b7689271a54190441d806a4172159cd17038907ce60f8bec83db0fd464241eb83d635f40fd8d9883d708041068d7481e71a54077c06903e503b607789f3059603b40fb80f303da0aa4150829b03d636bc6ca821b178236a20f5c2a919be4952079cc0901df27cc16580ed01de33440fb82ab053a03cc391869b03e208640348cda81e707dc079821919f103be077842d19e503ce10d8e3281df27cc07682d1197e0cdc65a81d303a206cc4f98c2d01da07dc12b830d0c2e1864159841901e634a41bd8245048e1c8c1e7888910e603bc0f58d0b0e861074175876917b6380a077c1f703e2193c34a802901de0ba410d8dfc856707dc2c8859318520d4c15982f5043608647058ce50926304265fc5910b260d5c1aa8d2901e532d607689f305962f0a1ffc2e907fe07124f9c9f30ff92f6e30a8617197e1c4c65a42b38c2e18641598bdb19a9337e34d81ee93e727cc076842f1a862f0c92d8ded19be379415b8db505061c946f44cdf885e496c6f680ed178627cc6a18d2d083e30b40fb8257061a16442c9869503de07c40348cdf056e498404f802d1a7605ec6af8325085a0d4a69dc3d3017e34de818888c99f32d8c67c4d2d93e603b430a86171a5a1c7c69b8d3b1aa636bc1578dcc9a7734ec15e82b11a7d34ee69d82b71b2934de13d8d4d1a6e34ec15f842b1b3d34de15e81fb1a6d35366d781fb1b2134b64f980ed1a8636641048de5057a0abc6f68bc11b6933ce2c8859306ad10762eb85910c2e1864897875505f21072668c6150c3249cc0fb89f30436353434a81f100d208646684cd58566185c30c8be307fa32a2616c7bd04f907b60fb8dd90402086410d81ed1b3d30a62ec85d71c89304634a8d0a9787304410681fb04262f0a608cd8903ee35f410082191aea2d8c66a4bc383ee36246cc8b6319bd2eee03481f083db07bc0f6869500d233ca5dcc06903d92d8e03488878d2a07c2076c0ed10ff10b43fe40ed8ffa03b405d887f038e0b74147925b182202c4696487f8ffa107c07682570bb2175c30b86130c322d8c1bd839d05e22ee4443881d185221fc5dd8c2d178642f4587487f8c26186443f81a29a931c7c7094c298bae17645b1839d05e22ee41cf837b0ffa107c0768257061a172c1e68889203e495c6c18283064e383c3e9925d1c2d21fe12b80ed0ffa107c5b1837b0bae17641ce82f11772221c40e887f061a184c30c814b06f22eec5b38b4b986e2d2a5ddc14b0c2a18640bd8d65064a056c0748d8319ca352401b805900f5221e186884f110e495c1e68d8302f60c946b24bb98c322ee430b861917860fdc6054bb987fa0fe45dc4b63977618644f98d49146e03745b14bbb8c2e2eec1fe83f1182d2eee30b861917860fcc5dd4c2786762d62607c78b21912efe2e58581064a0c9c7334b638c2a185c3098619184e2efc6078b63185134b630a861924a6499c11a4d298c2e18641c58418982334a460882a91b8930466088dd89a53354c70982a71bd9348e2f788d09a330fa41f183dd17ad345e8df80be9a1707c400e865c8adf1e842b74cff83d60d52677c0dd030d32661fd83ef17c5307e1f68ca898230aac1528d4924a6367a5edc3f107e62fb25dec22700d21f0e34d81f08567185c30c83e707ca0f645f440ed8c2a185c1598cef0c2a185c38f80ec8f7f016c0f140ed84ae03b415987bf061a345c01881bd0f862ef41428857102e214c40682cb1c7219ac21387351c5238e418686150c2e184c3fb87bd079e0dec91f86b90dca12ec29c4bbd85962ef23dfc2b301da0b2c3e187bf177b0a444f986150c2e2ef47f98bdb1a7e0a6469d4bdb853a49aa5decdcd053a354a4f9c6150c3203a23dfc2b301da1efc1428d2d199a185430b86191fe6342c1518c108f7f0acc07686150c26496c67c8e390e661cd47198e29093214ea159c0ed05661efc14286150c320aac07487291a9d1efe07682b30c2a186414f82a50556365469f806f1a510ace07682cb0f860a3c15282ab1a16494c67f427d8c2e184c3fb40ed8b1e164430b86130b26160415980ed0f7e09f468c842b0ffd1efe07682b30c2a18643df8dbb24b6384c15b80e91a911efe21580f38c2e1864859841a81db185430c8d1301e636d492d8ded056e350c05380ed00de0ac46cc40f38566344c68b87c304ae0a141868de90cd606fc426886f1bb2185c30c80f30e8e372421687be9357) (ReplayFast.packedGroup 6 0x4b7e353852b0e7d4b760259272a2f319048bc529b8c824a6a6f4c6590caa10e46f452db8c92194435752d98c8e193c35752d78d261aba96ac23508c208f2969c64f03e1352632784370caa10e46a452d1814e4b32967c3f719394b3603280e2a5971244247823d22bb014c8ae45c988b6116481e80470cee08f22bec57d0b914b261b38c86a58f013c0ed52c589321ad2961c78520094b060279278a57f071c19a5233a4660cba95ec0fb06114aee3ca878f1f4d4ae68a9808904794ade238859aa56b16c422290f70e8d4ace0f8807306a54ac66758906a55f02dc12a446d88da3912956c6cb04a54aae0d981b7051d4aa611e919f25494a9e95383f507da3272953ccaf07f6321a45dc77111754a9611e82350d2a3eaa951c1c71799082e354820a9ffb123c7fe52a181f60e72845c5a121154a7e33f81daa53b1b2c37a529b8c961bd294cc6cb04a91eee2c2858706a51d363a687baa52f11b404484a0a52b190c3298776a52701940495291851a1bea947c6430ca61dd2946c683050e341a945c34506152ffe5ff8b2506da2c32911c237244608f2944c681009a2262943d27d24d94a162c085e6a5070ddc59952818e9e496a93fc67b0cfa15aa93ec6450ca61bd2920c4a90a3e1c4c92087dca4f711b42515263848a498a8ffc51f23fd49e633f81dc9a331e141fe8d18a4ef09141cf527590ea00a2939c68303b549be1fe83f1195d2ffe1b7837717fd49b633d8774a4d711c428c43e18f0a0f82933c61508d23912931c1e50051454e8a9823c92230fcc48844ef8b0a13ba930ca71038e454e8a98094a4bf0fd488e525d838e08da8abc4a122ae127a04bc069012d496e3418776a4ab145428c84690a793fee30b87b51ff60e7a45dc8bb1ccd494e33d8d82917716cc45d522380d207d2910d1770eee0bf41ce509599d642528e6c6432399487e0d9832ca13b1d842ac4d198ac61f625f4c1cf06690f86097909c87b70f841ed8c8a87af34641eb8be8a38f1c448e3520d801a003c07151eb8b6e14d448451d98eae0cd2166c2db059946fe3ca846f1fdd435e5fb85c721ad469678a825f1e9131ee63d875d0eb631da63dcc7b0ec232ea8cccde7232b38b43968e36a31b071c11a518b8dc61cf28a5c2f701fd446675985531d0503fe09b80fea20f04ec03b50d9837206d41aa50c98b1615241848354a18311b403b43d787b60f5a4cdc4a3093a19dc44c49998a5a148456a498b8a8217cc41749879332266c014421d9316261c01440838d4e0872040c0810002020a43fc5a110fd26be19a832d0e9e0c2a4d6c9ad135e00a25f0c7850f4a1c348a543d787ae0f745f04d0b836a342a64cc5f118e909fe365827e87c70f8c64c50b38cea40aa853c0432441241e3c58906a09317ac824507fa3161f54860505d8b3a441a2a1c40f233103d62a180f48c671a0431940d38156034a823c045241940a6058824c838310348d241ab835607021a8c60f06a11d1e2d887469fe70cac8ca4fa38b66429a7c6c7a507ba2fda790c5170a2a11c48ec48b585e2073c0e688b49c8b151481445098a121c7271cc5e701664462719c79320fd385e09e8091117d37566ea83349c2705c430c87af0c0e179a707c4a909f9382e128839e9c07193c32386b093731b7c37089b89bfb10d421c90d89beb16c42fe8e529bdb10d432c86470b6a1594729811b0eed37a63dd85e690ff1d6c43f4dcd812237326f2cf8d1eda1ca47c74d498e361462102c22d03b107e61028d4903f23c0c1078e5e9b9b10d421b85bb094137261fa87d91b5f15ec0c24d9f837609d49174d918722179a6c1d23f052135f630b8547086e2de63c98b789aa716ec24e4d49840a39a478981fd1e652f2611790b4978308bc68b4b79827a166a58fc14506ad09fe13f86f894e3071c16e823c925f0c3c18b8f20916b0d3c0f281e720b23f741ce4893838e0cba43fc5f5116a15623a3c5fd0ac918ce2b0845e8bab16842ac427d81da35f430b86130c3209f42ea8b1f17a231945bc91eb01da35f430b86190baa2f4413e8b79163e184c6328d91217917566be887f1b22185430b870f1a9109f60768d7d0c2629d413e80ed1b9235f45278d9f0c2e164c30c85810c66058411e8235022e044453c8a390baa30dc53445d58c3228e4497861514e2185c53c81b50bb217540f2802901d202e438980dd1782354a319c0ed1b9235f45278d9f0c2a185c30c80790122172c5378a7914e228e423285a502b6287c19685f102ca187c46388cb2012228c7d1848714d21a8c11b83451b2233ba2e5c6150c2629d4538852314dd15be0b2856e8b7f188c72081868b23212c48e911a8ac716fc2e3889284fb21fc13e856301da37246be8a4f0e8e18542eb85d50c26164c2e585810fa61dc43b7800b01a216440b08091008214ec22f84ea8b231d1c0768d7d0bae172c2b187d30b221ef418685d90b26012419480cb06a60e740558bc91b06383c6fa8dbb0cd618ca5e4c6170c3236bc5e88bc907de2f1a6d7c61714f20fec1fa8c3c8ac7367c0768dc91afa293c2e5858104fa1f3419a832f0092379407d823d046a19cc92d86950d5e36bc0908dcd0ac536be2c78581205e36bc823849c9b9b1b2c6e64de582b6498a6ecc3350cf63756196874f0ee937366c88dd91c260a7c6dd4d7d9b3e31066bc8cd5015631046c64d799afa))))) (q (q (q (ReplayFast.packedGroup 6 0x51428085e5032d4fce2dd90650052021c24e469d85e2242c1a9869d101d09861309068a7e303c408553efa2ae14f2235c46b09414fb61948f9aa7d719d43bb53e98032007c07353e78f6a1fda7dac5211f694f9607c8176934f269c1ad89a8a53f169c88245bf82ca16fa176cbcb10de1efc31c82ec8ecb4a7c14981d48c3b169c353861d0eca1e729f1c04527c319e40ed53df8a96151409353dd8e9e0c12963c32b258d4f6e02c802d00f94f6684c84449d1b019404a800f01cd240e7468902a7af15c42bc84868b5b47b49228143032d053e2d68579029e121a850c5b5214101562d98054a7ab10049e982f107320d3c196832f03ce079484c87730ed6092c32e53d3880222d2369c6d304a53c8e18783171e454f4684081a089ff22a467584fea79f1b2c363839ea79b144428a847101c54f2e00b81f0a30300d40bd80bea25b027c0604e8d84d209d41398eae9207240c13782791d11240e78a826d1d1923ce2ae91808c471b4c12745bd8a62240a27dc8eb11e622a446786230c4a16f42b684faa0bf03e408f47df87ce40122e2c09123d514063c987ec89ff140427f8577225906260c481870af215ec2e285c70a06417c3ef4661805a1984265848108814f261419278a78f1b2c8434e41a2b2390499151b3a3660cc2959c5f10c414abe1a7864d0f1e4aca900c14706a5471e4239201115615b4280515f8036008407143db8a42471a1ebc3db07ad40d62ce903481ff05cc07f50618f1e457a36ac6d5255d416e1a2838b20b6418412a48b5836622d2905c545241539f62cf8e7c8daf12bc36b53c5864e1d3c3be4dc982d633ac80487a51b9136be1fe870f1b5d4f0e34d855aa78302c499253bf84520b926d7c8c70fb7402467587db0fba171c6d753bd8d061df29ddc04f03b94ee67f992c10fa54ede21c843509e54ed62a58549060d4ece2378512a4d712b493553b18a4e037438892010311158e1fe8562a75f0074011843701c6144a975c1012609435e0ef8356a13b169c84e4b2d81224eb22e0d2eb16460d6c59645638ac604bc2d3878521ae17029d6c5bb23a205829d5c1c706594ea625880b8a74f4d8c3b4865d0ede4d8a8dac54723694e966ec8294a747056c11d53a1987e1a14982845ea36746cc196539f8a5e2ac29cec57f0a9600a49cdc085260d03fe17d80fea43f06e490f5399810e3f629cbc4ad0a294e5637987d2a13b17ac84e539386ea2caa9c8c54b0a920c2a990c4ad26421462847c615211d114e229856495af037456b538f87fa40120fcc0990d6a07e29c6c42f04794e2e61b8a06a713072414b507da0fa1e729c3c75b0f394e16256853122dd4e0e0c382c510da211a7f8c65d1fba3fc2900c847201222ac4639200a37746ec30f4fcb8be23f2c5835075a0ea15629c0c58d02763eb2856c2d321594546237859a825304a47d24fb58e1a45447da52418bda49029bfc3b314d94df60828558a6f70fc464253798982262a96dd2db1f91226633e8898a6ef0d9c602537581f64dce0278126a6e319ac0df463380a218ca9b7c1e500ed4db61b0837515dd4dae2978624a6d3186c3ff53678e02435635390d4a1ef159487b8e66a6cb013c0ea5363a25e4d867d487d2a29704448a5535f8b76046402a535d837206d41ac43db87d20f6a9add2390e7d4d660838810a6af1d9c8af535583a20a3a97fd2ff0e754d4e0f290c0a6a31aa416d873ea69f46243f6534d837206dc1cc50918ee2424245dc60511754c6e2d391bb26354d2e1fe8186a69319f433d8e52a68f012409053458c06179a9a1c64b0ded4d0648b88a70f394cfe833859aa1fb43f4428908aa67b1dac897533b80ca00a299cc75b11494cde56e8ac7087a2b3a99ac7571125452e0b9914aa2cb4594276533389ba45aa998c2d1182934b602580ab050234b412844518ee611442b5532f8cca0712996c24507414cae57581c715d14ca63ea9316a64f1c04985532580de038a227d1d70199015622788ff23ae47c402a4fb390de06c22e0c8c70b823eca991c5a72635422e2fa908aa64316242f3531f88a237d22e0c5c10c414c763bc85e10ba245dc228867b09d54c6e2f78620a6330eec5cf44cd8aca13347335317883e1fe298ac41f1001229629588a496430d841b4837516414c4e30d8800a6230d841ba8b2e83db0fec0f64c198d521a9c60c4c8d991a0d9460c530f94fe331e1ad8a90914b17cc21e86a7114911b609d846c98ff331c63f8c82a1d71e5487551cf8b7602440e384ab1baa0cd47fc91cea61b23fc0b0530b8f26103c8b953099f1219f422c48a58b562292983c13d02c14c1609e930381223f62663c30d18fe1d8466353018ede1da432e52ff8eae1b647dd52fd8966419a97dc4690a6a16dc58a849b0d024b9c3e952f98f0a18440b583f50f4a23145fb80d7122a3ef4253882ea2ff16848bf52f78f0a0fd43d28bf7122e229c18d879ca5db1a8c861c7570f393f1629590c291f73ec45fb48b3a07a4bb422e48a58aaa22cc7ea88a511f63f1297ac39f25e71b5425c52f185e2224a222c5b108894bbe2db84690a6a1272832c43720c94bb633e8290a5d70dbc1b38c68a5d31e245484b158a6a11a42db8b1523d54b9e33e8673093515ce2b9882ea5cb19cc3574c09874230241cf52e38f221fb2970c76d1ccd1bbe3b686ef0fa5435e8048ceb21ad) (ReplayFast.packedGroup 6 0x4c2aa13c5a7284d516e2fe8deca12b1e1484a54558b6a51529f1c23127c515be1fe856e996f1c4465b53c58c0a394a9c3c67b0cb94bae8078e5ca4831a0c9e251e783224b32897c59f0d4e4e1a676c7a517ee33b49014e899d2207ec74450b5a18e42d2832cc6104a2194c183492d846a24b411e41f583ea3ffa539c607211d29be1fc92408fb729dc3fa87db14d20d8453647db94ee1f6c3f78a788897128c24f844b20c9119623285250e1a479c8944a478ed244ba3edca7728b6280c50f819b0fea428c53683e70f0a180451c870f05aa1f7c3ed83a912360da447c88ad11d629ac41e8a67230640bc2b88a73148e17dc3cd86a70ab24bac537545b86ea29dc3fa8a6ca82f0f9ca0b54598bc613aaa2bc78f05fa0d4aa2ac11b0ad142ee20290baa8a70dd40055451883e06825f0c351059115ce5f085731229513e387912aa89b04141a8482582ca2092820d1f1231d23ce82088f287370e6c1d153ed84562d8a8ddc74f27d92f265e4832ea19f17c40b291ba989f10241ab4523a43647cc0ea451f8a3e148c867451f98a6147c6274193832602bca25d3cd01d13ff626e8ffca0f7013483d54498b6a394a831c03d20c54fe607893f8a88f180c8f95445802e032a102c0450409510e12b86faa883095c068543f987e15a2a1ec7bd262d50ee08d8444a87301bc07351f380a647caa1bc1a9034e04e48935435827e166aa19c79306ad50c65968a80a85f374c19d8d96a85b1ca43998e30a8571f046f7512f8f5644baa14c1050aad42569019095118d04c602c813102a5509e3ad9102a84b05c42f3537d8bee4df2a11c017019950862ff853309d9507e2fb810502fd50762d9849ca83718142f353218c0e4c82a0ac41f0ffd4e060458160a69f0e641cf817324994d0e3de8800929b071c4a6534187ce49028a3c6070de6451a8e5c60723954bfe283871e90331a0c1cc832710314b1e34192c691eb0c9447a52e3837206d41a752b182e21ed4208839ea4ef18e40f14f3d9eb20abc79e51eb8f0a1f72861c1ef19be4b8a813c6730de93e2e301844709d53d9e8dc828f14d93cde80b86cb01aa094a794c0a9019939ee0dc81b7074539be2a48308859b0b3453682d714ad33be4df835b138d30b605980e697af0f941ef83d917ad2de67b18f670e4a3d9258ece79269d2b7e81380c295bb185c5bc4adb827623da569c2091e6d0ace3f2859a84ef09dc33582b2958719049a14ab7a51e442a52fca5f05912a6609e813908292a1e09b938094bf1d6c7374a47a5fe1e72517c7852682497a509c22f1cf5253616e8a71046e241603491ec91f700a482c927687ff06440744195832a218c121800300120ffa0cad01f10e606522d7c5af1e5619a479445af8ce219ac7c545638f0a1872164ccef156e0b2454c85630332291c0cf8adb0b4e413c517456394260b241b38a988593158c50982c906de2a1a2b1c2c9150e158c56e83c9145d158e6778ab70332291c3fa87f115b62b7c2d385af1236233c9598a2e859333bc55b88fb059206648408a4715be067c56d8a2f0b4e158c2f88621118e33ac2d7c3fd23d5158e56e88fb21022b7c6778ab70332291c0cf8adb07fa430a164c8fb19de2adc20082f1129a284c164832f116a0ddc52f42c9942623ec6778ab70802242c17882c90c8219343ca869b0eea438498587f5148e2b7c2b18ada8593284c47d8cef156e100456187810f262b7c16481c12162291c0b1812c85931d5c6778ab715ba0b24523819d0fed0b2656f85af11f633bc55b84011216077c1788399120a246ca0a82c915b52b0e3ab8a130b5e23ec6778ab70802242c0ef82f1073243845238b1d0fe61fd456e82c995be1e1411f855b07fa241438789171232229c436879d05921a9c06b80dd15863f045694b1d91f60bc487081a29553444431048fb95524ac456f87a519de2adc58e8adb033a067c5238a1307ea23ec61652c380521a8c95c4b1d963a2b7c958ccef156e1fc456e92c315512c7658e8add15524334958891b282a284a58ecaa90b4e1e1458e5415919e234c5175335824e0582961c3b7145d4ac69588cef03322ada958ccef156e1fd456d8aa9148e28bc6778ab710921fc456f51eb99de2adc3f892c315bd444695888c699df506488888c719d633bc56f87850fbd33be1ba836914262a1c8408cef155144468888a7324062b6a888ca7315b617c451750c38b4e4442539ca7319df0ea45174a73955229cc56e83c3145d29ce53987ef15bd29ce3d78a731586430c35186a914be1e143ef891b107a505452383e906ea284c0488a2f23d605946778ad2a1871e143ef891b107a24644778917114e0b543879415148e0fa4300873b0db228bc8c187d30ae2430a539c785282a291c1f486a70b5628bc1b08a990e1e1f6c1b48373077e23e45438a5f14e61e741789334a8330d8454c541583365052a0bc2d5221150561ba8a12a82701d40f854118e1e1f6a8d6d1ad0fd9503e2c6857f02c1503647f90f6a817031c0648028a8134d343da8793073e21d482c537f87524dfa93fd27f0ad6399c27385b3229d501e3f3871ea80b1a544074d4d8a8e15242ed85dd1a99500e33b845e88b3123c22c540184ae1be29ffc27511814ff63608242a7f719e4403522f8506307a743d22f04f2099474341c38cca070a9fcc33b05d94fde0fd81c2a7eb)) (q (ReplayFast.packedGroup 6 0x17bc2d384972255383e16a894686970d2c0e24507814e141ca1c4277806e09da4e4c59d139137f605891e69bd304f4a1945a38b4650a2130c66b04c125a62a589689b9b0a0c8284d498d8a397269fc5a326f933be18f93fe978319b48314a6f8e964faa4a5c439129524ae3db892a9253051c49449fb9a9205324fbc287178127be1468d3e816f02dc97949ed9bfa05324f5c607274d279e303936293970b7493049b7a5c626da4e3c60125f527062a3939c937f168483a49a5801a4ae24c8c0532741172696585c892d705d47fd49698b1a43224a5d3af029925262d2936a92571e3c9ab492981124d4a0f6c3e903d9247e39f9239236123962f89160915f04049cd482f8f6e41823fdc15100fd1e9e36080a1112a41dc44f903f11ca20b412186e5076e030a35ec7e725fd114e30184528c1b18347db821b0432397a306c2010412081c734446788ce07ec10082091e25119e233820d042a3cca233ceff04363c0a218c1d703aa190c0078252829b05344938431128e0f0c4ac4431829a119c21887f689f3195432c80230c9e191c200890b16220bc46f683990eea342c178889304a1119e49384f9134a119c0a6860d126e04a4164835b28ca24fa306c8c31196229c2f890810b4e10d44ac893f06ca1e2449585bf0c3a1e746e689488b7f1d5c3ad9455059113e6218895489ef071c7fc44678862464c3fd44318cb2053432384310eea516c3fd89270fe6256449188af12c110c60a68959124e10c43f9819f12c251344914431886a37d416443bb9d0609a473f421d8f0a06963a38fb1138105364d287fb12d20534233821d03021fbc4cf81a528e242041dd89c2843b252c3fd8969029a119c32a864f0e3208743868960843b060427b89fb0c5e087421889ec89ef1e141f4911b123620f406e818888cf05344b487fb0302252c32a864f13ce1fbc4f587190e1a18bc10e89dd08630d440d0421d88ee149435392d91f1d05364b487bd134a1fec0c0814d12961834218861b0b4e3cec49487ff0a4e189446388c9119623347ea88a711de087448f899102ca17c42df89c70f1204d41b2929f13663b543ce8cef205e278c2a0875f0eb222dc23384f909ee1ce441786bd11ae1e9a2dfd08128ca26fc85589e2843b26944b4861b0ffe00540138023003a0d842df91ef043916fe3fd85bf129524a63fd8929129525a63fa89550fe21fec4a5892912c1258e35482d70e7d24a629389628b7f149c2f880dd07ca16fa3fdc14d0ff625a44ea89ef12d624a41ba819d13a525b61b389ca92d31fec4f7896912da272c1b3896e92db518449449699252008c00e945f125227bc4b4819d12d925a61ba836112d127be494819b0ff624a44f7819913ce008c00e836128be272a4f7c9290ff605340cd89d48ff724a43fd819913dd27d6729832b0ac927c619283270ad527be4d2892328c20d9c49f49c9820a440a3fdc9290ff626960a689408ff7186c4e489a50ff61814a3149a59392186c4d287fa93831c4c1f387dc934b27242d3894b0872151c70989a513be26444f189eb23fe1e144648fd5215626fc0e08a6f138d269621c85471c2627244a589a513821e149a0894a934b10e42a38e130b4e27dc4f889a523fe23247ea90ab138a07041b089ce92eb0d9c4ba496d9bd225b24e4d3130f6a46d421c85471c2618144fa89df138326544f788c311923f5485589c1038227224fac7b5082205c432a864f13ea1c748d64de986ce0dd44e349f59296169c8ff88c7115210e42a38e130c36035c70789490a720d440d4498585e246ca4c0c165030d25f62178eb092f31fcc4ef496381ba1c4c1fe91c703111d1e06e934a829b51b41bd894b002a196401380230c8e00740a6861b0b4e1d1c2938979134217bc30f88c719d644ec1da83b1134a26044c2861713ea1e4c4b194651afa261c3ba85bb0eb64b6491d853b1f21258e4d083b1130a0ed44c080150cb2009c32389631bd21dd4090833506ee071c4be4de992c60dec4d083b513020ec44c289f51bd20ddc4be4de98c36071c16e8015086e068c0a28e4525b2454a4fac0150cb2009c0118647003a08741b2897d038e48cc4d7877502360d9c4b149798a4e25e4463927092f333ac89d87f113491d1ea37946d0fe2252c0a685f10b4e149c30f88c719d644ec4b043518b7610d421b849b093a0244701414d92aa51b41bd8015004e008c00e814d033e0d444c387470fe617f43098547004e008c4bc4351a8da05341db83510fea27d21a8c35128da067c309837b0a8e009c01185fd0e8e25e66f4819d02ed0d463f9946c829b51cca3a814d076e258a0a6d47528da0edc1a887f3134a053487a819d12f10d461a887f3134951d64ac87f528d951ce0cf946ca8d702eca0f4f4b8c0a10d400a802728d61592786cf4b04d23c327a2cf4504d23c1a4e4c361139137363518dcca8e30d844e5546f876e2562a36c9470752249aa35d4691ca51d1e21a8015004e1d1c6fa94698ee2047aa33c6031bd951962a384370b6a2b72488c7850f4a169c488513b8f4a44ea9fac7471fe637d279dc61b03493b6620993f49dab1a8c3538dcd13b93b2630d81a89d0f3b3476482b11db10abe76a8f3b055e3d4a6cfcd9f1d0d3c8e18d8f22a2c345848c154638f5e46d2a30c023003a517e0739096a8bb16d42b251b58c3205c48da51efa3de) (ReplayFast.packedGroup 6 0x402d93f70386336433888799b8649246de4311861a0c449da8db6800f36e419f858b0b1a077c1ab81fb0bbe17742a4854b062e0e7c1858db706fa0ba4175800724ed21ae21781df0bbe17742a4854b0b1616344358005073e0d5c6dc830b08420cfc6db837d190921ae18b866b03f606fc4268bcb0db215242e68d3d10d6018415e8d5b21e6372c19b833f067636e46db923123763eec3f387f890ef01042a3854b014e4cea435c03b062e07ec0de884d1796176c2c48d3d00c20af48798dcb067e36e4433c7e70e3e212e289862f0ffd207e2a2854b103b056c09047eb8b1616340dc81b5243e43646db8d93067626ea3f4c27504be371a3f2c5450a964d1a3e2cd6302a2338a2b6ccd702a23562285cd5d02a2337218ec57f250907f60fe8031063a05445ed93f684e34fe440d4193832609e41328e9483273abc1318f48804309ac1388d8a800b0644214802108360cdc00280af84ae0b8a002c0af0a8a06442148021083610641ff80050342069c317856d0c5616e417182e5032612b43fc87af0de6423c7dd84eb245218cc9cd4193832210a4010841b03420b9400283ff034e18bc2b6920d256a056c7e4811b05c604f48df8545083218ac2dc86350c2a0b2c1ea80d70ff21ebc4958fa71f761db432e84b303261fac38087810a160da43e28b8917062e04176c2ed282d1f1654687dd123620f44c08a3a8a170f54558850b17462ea429591088a170f5455e87dd1232246c477883d13024b7c5f540af832210a401083ff000a06840d3862f0c56142c05787f88c53074c19740af8832106c2dc82c7241a0f5406b87bd0f5e1f6c172881d1f7602c405780b3051230240c981270e020acc51d8a211302212c48e91eb1519142e0c884290042106c20c81a7034216e400286290f7a1ebc3e687db05ca207405380b1015e142c80083a08c5306441ff8005085206840d3862f0ada00841ea87e50eae035c3f48a35059228cc2f987c50c5228a23e2c7a11162243436f87c48fd317e43f48ab1103e18a4164481f915a40244c08a408fd30b241e187e91302292a3f4c5f90976210c7ea8ac7266e167c2aa47e5832248341ff8005085206840d3862f0ada008420d862b0b72207c17182e5103a029c059916510cd00862148191034e18bc31581a10b720ffc3f287e90041219e55983c3159d207e1ff8191241a10a40d3862b0c5e00140d0856d10ce10a440f82e490cf45d45ba84ad22c9207e2148191034e18bc0d085b9000a0ffc40f80e3103a01c420d8b8f0fce437240fc19107fe001421481a1034e18bc2b6862b241a029c059916514552076163920d259a4c949838239038e049a2b6c56d0c6d1fae2cd85e700e248a23f4c6150bb6222a3dfc4cb1c31064e2888193072500863f3819307fe1f841c987e7032218bc28885db00411a3632086430e351a2e2648e1c8c73074c14a4635803a008c07146298b3e41aa285c42905c6064414a93c10a1515b62dd80911211142e21482e505c6001414a8dfd0471105655f852d15890e4e30a85890a16179a176c52b15010b1e00c801f01c5008601084b501c5008603680710c5a0082162c62f0a790ace18c831706363b8a010c6150565001621482e5045e08cc17183ff032206840d385b9000a05842c6806d2452038c05380b101660a543398e7f0041001620a842903220b9411782e3241a0ffc00280a7016202bc05982950ce639fc01085dd129630249ef4005885206440d08155082a069c2dc8fe507fe3aa408d80050b16252c808841a800b06440718071082a10a40d081a70b72052c172823305c648341ff86150b361a4c00285cf0c5217fc7f5851113361fac2ad88e0800b1e0418680e300e2015c00e801b06f60b94117823303ee0b8c12b8fe50d46483416583d501ae0e4c3f287f90d16106c3de92bb244a3eec523833715321abc32e87570fd2144423b899b0d72058c38084bb058e00141624195806206f44f9807e800b0654176800505d215b44318243000601fc40d881d1796213c3df81bd1e0115b642e881f0f7e01fc0188f00800b0014004807f196a090a176c877094a2084432921d00fd0656176856d1cae39840ca81e30c6a216c80982ea8adb364442d81e31c9a19ac0ca42ed9ce2396c728866b0dca078c42e88e2858f18c431c82c7058a0bb47388e510dca40840df42ed832a0bac72b8879102e1b92163c2c510ce18c412182ed058e21ac453868d0ada1e72433c6390c62218c433901f10e6205c92882eb17dd0bb6001800900fe206c40e82ed109e22f49288bef8dca3c7a162d383058a21ac43688a712321f745f785a10f393aa60718071003a006c00c82e504660b8c9068615024e4f7c7f785fd0d263aa43f287f91f764aec20d4ea99f561b3c9774a99803a006c2f084b30cba19d43e943938c2a1414299853507260334470494b8bb616242148191034e3aa41ff4415885206440d081a70b720b9411782e307fe105420c8a99129616242ed8ea98fce18bc288494b8f26185456e90e50d2601c497280e3014e02c414a4021834e185475486eb0a6617fc4a58511279a179c3f0846f00423fc420c4ea9834e185431585e720361ebc3d484189cff1b148294d91a02622f417586350dc91fa630a93cd0d1e179c36687e887270e4c6c84e6981f6048272fd1191d5117be0b89196892f))) (q (q (ReplayFast.packedGroup 6 0x8b406192c71b9e01140d985df0bba176c2a385450a961734143828901721f4c6e3802906361f0403481fb1b26371c68680011aee176c2c5858d0b9a36f427984cb18fa0c941aa8db70676325a061cd3d000235dc022822d0366177c2ed85470a8a152c2c5858d1ab60b1412b82870512343405c8dc7013e00d40bd802900ae01a46c981ad062249cc19383551b6e0cec0788b591312202c10488271b86030c92484cb1b790c466e385dd0a8a17346e787d30f822da45d982090aa621e2162c0011aee07f61028c1f0d0601820fdd15d206e124427841bb9b7e1cd46e3410b8ce61aca01fc03f1b25016634781fc808f15140fd403f854a372a000c1bb0002364c0da831700b236cc2138269041a011c34a803f10a622040858d3d05560a9c6e58db903fa0a440e141fd8a92151c339919a838710b4536410b8d2a36cc213854508c2203c19b822b06f233640a581511ab61f94147800a807f01646d9820d04d20c5c0de81bf007e19ac6e3404780b236cc6e1804703f902762168db8808f011c01fc545007e00dc6de8dc51a19011e0008d930386336403480591b66083418b82691b8619940df8855206206d42a385450a96042c02388991b8a00a425d8d0d013a0302085c0011b26070c66c806900b236cc106831704d2370c33281bf10aa40c421381b50376151c2a2854b1b7a0b14686828f197e002c045815b165a00a46ad810b013a316a162c041103e356c188847708fa36fc27182c4862301646d9820d062e09a433281bf10aa41dc0008d93036a15242a3872d1782372c6e7869b2339070e6e180591b66083413481bb0a8a01e411e8a4f03860a3c2408dc51b79016621783110906372c2ed858900b210846dc80050fce212a02cc0011b26120c6e5869b036a15242a380590d8a1974339867b00c101660008d930906372c5de8cd9042600c418b81bb0fd2371c0de8a6d10aa0a5441093bf1b861cc46df85071a7a0164353884f03290c460008d930906372c5de8cd9042600c434d83170376177c2ee85490a961c7c38e87e70d8a36e41cf87e9084206f44298881085e11fc536830b052a0cdc1bc814b02a20c42241c4830c6310bc1724483885e1c040008d930bb6162411382291b861cac3928dbf1b8e18c428c84828c6317742c580050c5e1fb43ff44838b1215fc31785390a76136c250447f9b7210842c5858d1b6e0d4c1be833919090d7e317880083fb1ccc6e341fb88ee12042418dbd266636fa0e1c031062e08340de8855104200046c9872d0386372c92c8d3c8387016403e410b8976131c1628dbe80f7151416440619b9e00ae3cd8dc2800f01249ef4001862e07ec2a2800710aa208400086710cd619bc3328dbd1b8e373c6e18dc52492343466c803700b601f403d847702a218cc6ad40018002018400281fb000e00ac0858d0d03860cec6db81b900c221dc053800103be06ec6d9823504d211fc52782910322138c83c40619a7a01841518db280c30184000810b1a1a10a417182570516371c435835f1b850186003802b1b7a00fc69e80610216343442a882119b207ec0fe863100f511fe66c8dbd0b1215fc6df849d08fe29620e1c10b1a1a001c4298881109a2f2c00081fb03860de40a587e51ab61fac0a88cd910ee34f403090f31b860a8c6d9835f885220220e1c0010bb6162420f84271b66001469e82bd10ce372a085c00710a622044268bcb000207ec0dd80bb038609cc0858dcf06be0cdc4dd854506f21e6c0a58dc3001610b4147880984660b9222dc0431cd10d7e0e181bb0216152c2a4845b1b6e0c1c19a80430a8a2072085c1bb0002001c42a9031005636f401f81c310a620d4139845b1b6e20342a4854b121220246ad833702f60c2c1bd83cd07a20d7c21387bd021636cc0048005018634f425d84cb057a371c6e5929b129520260dd81fb0002001c4268bcb0386214c440827308b636dc05d880d0a8a24246ad817b101224744ddc41f084e36cc0028d3d00c20af417181e31b960a54343894b8d8a2fd248ec1bb06f240640a587bd274a002a404c5490a962db4184829506f619ec40483d0921315142a580430652049a22dc1df0bbe17742a2854b0b161634173833b06aa0e84484845b1ab5243602193de9213152c080817b135e2dea445c5450aa60b2222dc0431039070e003802b1b7a00fc42a8821206200040fd81df19b2016c03e80bb007e06ec2a28273038600141648d3d087a44b20e1c28f19c900ae42a882103f606ec2a2854b0056343401b81c304e6116c4458cd888b715242a292491b86116c6df87310f36371c6e788e18f9a49b222dc5dd0a8a1734248845b22ce136c6e78dc7052a22f63e988b18f8229da445c05b03fa01ec6ad814b0241070e023805119b2356c02d81fc8057215441081fb0a8a01340e18dbf0056370c924940319b211dc018805b00fe213e3fd863182960c463f28d5a838701342a28ffd09ba370c944803b8f36373a015c5451b8a1cc46e34007800e07ec2a2803a800307ec0ef85450b1616341ab83110002216c427802b007719c43358dbd1b8e3714686827324ad00ae000885b109e162c2c681df06ae0c44003d3f7005600c401d8cd9103e356a000c58b0b1a077c1ab83111b720cfc0fd8545000e21bc426800121e6078c6e1863127ee00fc0188dbd24923362000c1fb0a8a) (ReplayFast.packedGroup 6 0x356c049809d005a36cc213858d0afe33640b081510f9a2cf2049c02d1b66109c01d85451b8a36f40008d7713de02746ad858d0afe373c04985531676058401d802d1b6600046bb81b3024902766ad80011aee01f404e83271b9e06ec4458dbc837700046bb803b005a36cc2a2915d1b8a13740dd40939b9e15140a88cd9012636f4924802a812700ec0a88cd90296373c0008d77009601f40168db30bba15142e68553058a371c3e9826f14ee071c0498c2b00d208046c942c5800235dc01d815119b20a3416241c3807600046bb87c11b8e0a342a28dc51b7a154c0e1803d0f7a01f4186810f106e227c7f184bb2521070e2ef85dd0a8a0f2c1db81c3073e3122092c87704460c4469e409d80fa15242a2809d0f7a46ca04ec07d066217742ef83a1000235dc04e81c7085a01842ee85df074236dc0168db30b1616346dc835306720df43e68c3d04de371a04ec0011aee356c03e83310d0636dc20f803b00960c340ec8257085a36e419c837d100a06c2030cdb70b1616346dc835306720df4644403b807611fc0168db300c202741008b631b25027623f854500c249246de803b1a1a01f40008d770b1616340928d5b02f62d942a98dcf064e02746db4125800235dc23f8045103d02769f68d9306aa309a030c0011aee11fc02285450a9620740168db31b86086c01d81251a1a01f40008d770bbe17746ad817b00c20c9c6db83a1013900ee23f802d1b663434136807d000235dc0e382230462370c2408d5b02f6141c193803a8a0f364c2c5858d1b6e0d5419d8b6e8903370c0008d77065600ea23fc125083e00b46d98d0d04da01f40008d770bbe177423f81c70a0e0c946db83a114d6070c1be8db888ff343466c802d1b6609b403e80011aee11fc14985070656373c01580011aee074c240450799b200b46d982191a1a09b403e80011aee16342bf8d5b02c205ec241c151265512060168db320e6201c01f409d96b60df404e447f805a36cc0fdc219149d04960168db31a1a09b403e80011aee04940e8842714d904962a2854b024a04840fd42719b6e00b46d9858b0b1a364c1aa81fd84020cec60241fb824a00b46d98d0d04da01f40008d771ab605ec2138a6d15e6071c0a88b5d19b208046a18d92824b34340928d5b02f600b46d9826d00fa00046bb842714da071c0e98b5d043608046e188071b250496686815b000235dc03e802d1b6609b42138a6d038e336410c8a5680fb00046bb85450a964dcc2a585490bba177c03e83a1060e0e7c20083451b260494686802d1b66109c6ad831902f62dfa092c02d1b6600046bb81b3024a21dc1518d3c824b00046bb804b005a36cc21385450a9633640fd81251ab6054418c8b2283f715142a5858d0afe4cd203ec5490a96162c2c683091b6e01f46dc837d06a60c3c19c8c6680fb15242a5830900fa07f46868db7005a00046bb858b0b1a0c3c1aa81fb19b20114111876483fb00046bb858b0b1a012c1aa847f044a4f8203ec5490a960c246db830f0a92152c1848db703fa34341388cd9000235dc025802d1b66086424093e100f912060168db3084e00046bb847f044a364c19d842d18d111fe0168db3000235dc7eb8dc708fb1ccc6e144218a8a16242bf84a1094613748ae4271805a36cc0008d77009606cc9f188771a7a09c411183118546364a138c0011aee49cc03041fd8a92152c1848db7005a00046bb80bb03fa336402287650446364c19d830f121a356c0bd8b7a83fb15242a583091b6e0c3c0fdc079000235dc2c6857f0186356c0b0817b02a22bb2061c5450a964dca03ecdc300f200046bb85890afe40b46de84a109022ff2016c0011aee15242a581fb03fa08840e38d93005a0c244b48db7061e0cec53d402d818633640008d7703fa08846c9805b045e370c0fd81c703ee0a1c686802d0512371c2ef85dd0a9215142a583a1060e0cdc879885b10be225c410866100fa36f423b903683fb00046bb81fb0512371c2ee85cd03fa373c3e987c114c600046bb81fb0512371c0fe8dcf0f820c6c0618cd9050e343401682570b161634103821f1b26370c7f286950cf234f404f8cdb03e200340ed86371b720d4c21083251a7605ec6ad41fd818633640008d7703f60a1c686802d04ae16342bf92c71ab6058418c817b02a22bb49958327040e087c6db8d931b864fc47f288351a7a20a420e41fb818633640008d770b1a15fc0fe8ff31ab609c49468d0d02f605840a881fb15d109c60618cd9000235dc0fe8ff31ab600bc0fb8221045e364c6e1805b0d1209c46de84810ff6206c5e581e3066e0cec4158db684e3016c0008d771fe6356c0178545206e3f3423b830d064e1fec1388db683fb00046bb8dcf03fa0c44230c0011aee013c6e781d90cf200aa0fec0c31ab600046bb858d0afe05840fe8311845e00aa0fec0c319b205440008d770a8a30fc6de8553161607ee103821f1b2636a46e140c3800235dc0fe80c3000235dc022822d03f600146dc8d5b036621dc68685df0bba162c2c6839f02f60c4493983271b6e0d4c19c837d17150c460618065000235dc022822d012607ec0028db90842356c0d988771a1a05ec1448dc70bbe17741cf85cd1b9e1f4c3e08b9f174e06641f88b5283f700046bb80c300ca08b485340c3800235dc11680c3258e373c0fd82c5983e00aa0fdc0011aee)) (q (ReplayFast.packedGroup 6 0xb400081b70da20cd403080bf01760a5c060869b08ce08dc12b8037061a152c2c5858d185e26bc1ab810b0076215481881c30546412c0bd8d58838734cc213817b085a2d72087cd6d0996359a085cd35054635ca05fc02d00021b440db82cb065a0cd490882f1068e0184136804680c315242a391aa808f08dc2338a4e805b043c0dc806104ba08fc16580bb0a92151c05f802d064e042c3628046821735c42ee85cd1ada1f4c14988b0805b00b4030825d014208fc16580bb061a355c19a828f0076213481f82711ada4ff414e837f1a661af46b140bf84ba0c3408580bf0076215481881c284e31b1433d87cd0ded070e12e80a12301042e05d802d021e06e4030823f059615242a38545064e042c0e381d305261b1402c865d0d360a6c0bd8427024a38d46d3820116ca154c70d84db22b9049610d8b5d0f3610b470a410b821e0c9c12e823f0a8a0a6c0bd842716ee29b421685df0bba15242a2854b073e385418585530016264470340bf817608fc165829b084e04946c04037806e00d46ab402d821e018401680bf1ad206e402c87371ad502fe6b487351ad900b60bd825d0176173411f82cb017e0a4c2ed84f116ea043c18685450216070c193915d03f6388c715802d1c3107ee263868a838700d412e80a10a8a070c26384c92302362c70e8e2d104e492480f8cf5041e06f20e1ce2504ee3612085c29b04ba02ec2e6823f059602fc14985db09e22dd408781c30d46043c030870104ba0b2c10d8335149e08dc11e806903f6042c2648e0883f70d1481141c38d462dd42a28b770b1215fc193915d09362dcc3cd843d1c4102fe08781b900c20974050830d00b202fc71181c3064e1e6c71541c3806a3614997827110a904962168f66817f043c030817b014200d412e80bf10522034413901f0176049439b81b900b21b1418681c30076361a0e1c30d0cfe1bdc3de842707a504960dc80590d8a08fc16585490a8e0a3c0e9865d0d361cdc14c8da6821f0184092825d047e0b2c05d85490a8e35840bd81c31bf207ec362829f051e074c0d9810e853f25fc02c87371bf507ee6fc80bb0bb617346ff829309e22fb20e1c12500c20a6c6f9829d0d7a3512087c65d0d360a646cd406180c20a7c0874061884e0494030829b03860dec0fd41c382f60974050830d038509c6818918083f715242a5829f1c024a2c7084125847e177c2ee82e707060e840fd80610706177c05d85dd047e0b9c1d081fb084e487c198825d059609c434d812484e31d5c2a280c104e20a4c624800b111e067c62542718a92151c5368f6703a6466c14941fb84ba028411f82cb01760c340bd8b71051e071c5ad82d10387460469b83cc824b0a646ac410f853236b2085c1b51c22383434d80c18a92151c8ce409d84462eea049cd710f3635aa03ec83327e1011e14c867f1ab21a6c32e403b806e08340de402d805a10ec05d86790002176c2a285cd0596097401d84f3008e01f467a84cb0126076462b804f0aa6334a049c0bb052501f605d800104ba0b2c14981fa808f00ec0008225038e09743ab85dd0b9a0a6445e8daa8077000412e802d036615142c6857f00b200ec11281c7008e04042a9816116320a642b640478002097414f81c7044a00042ef85dd0b1616346b78dad12260c941d08e010706024a01dc02d000206cc02c803b008e0c94030c29f1add011e01681b300b2000412e80470cda10cc05085df0bba0e8433c81b30a92151c2c5858d053e38041c1874500c21ae432e869506aa36b419d8c0280c30a7c0d78243053a218c14c8d5111ae36b4343880e808f06cc02c8219053e33da01dc7570aa615fc2c6810102c21514198817b05362d9457a854504321f14100836319ae0d145c8402d8002028418681b3008a307c1188257005a0a2402c803b008e154c01c8001014205ec030889f178211dc8c088271066043c0a5809880c320b441b904b021e0a7c6a8814b2525011e01c817b008e2b7c7f14047898e4b146ef403b836600b402c8c1f0512095c118866d0866000405081af0076131c0238deb1aba377c36183250932374c08583830e8a1a1c46d8242808f000414f81b300b208c49628e26807f37ac1588d968077307c118800104ae19b401c80a10d6a11dc220889f105a0302016cc1f046202ec31882928057110423b86b4800300b46d980011aee177c2ee85cd00fa00ec023832b064a373c1d0842700560a346e387d30f8201842168aba805700046bb807d008e0cac6e7802b000235dc092809d005a36cc0d9822500b200fa092c0011aee01f4023832b1b9e00b46d985dd0b9a371c3e9826f116102760008d7700fa011c195846081270cec61e4047805a36cc2138093013a00046bb807d04e2071c53683b51ab6177c2ee858d0afe011c6e18c1f19b205840a881c3058a2cc2023c03b005a36cc04e80011aee09c40d98125008d0b161d083271b9d011e3518d5b000235dc2c6857f19b205842108151008e2ce2138c0930f7a02740008d77007601f40168db30a9215144f78dc704de1f045368dcf03a61dd2049c09d00fa00b46d980011aee06cc2ee85cd0126371c137842714da071c0e98abb0fa60c9c138847d21661a546a641bba662329a049c03b000235dc4f7809d00fa00b46d9858b0b1a109c04983271b6e06ec1118d9306aa0cec3e68c928377) (q (ReplayFast.packedGroup 6 0x151e33480390881141e05880e6899313248038b088993401c9bb44838cfe0a2410284db051240dc61f822f0945085e33282171f311206320874288ff181c278447d8c06423a230c679045e1ac222cc60709d9108e3b98e66883b17842e8924a87a716c48ee43cd801a44fa150c1e706ad09ae00791228387070c15083b704d50d2e2ae835884d71ed453e82a10792070e3da834b16fa070c1ad8b8a83870f343da834b16fa0a84135833f15e21ec43d485d108121d4495e81c30ef20f4c5cd930506da2d6a1e9c75d0d4e0c6477d43cd8f6a0d2c5be826b067e2bc44c7898d0f620d6c5c584091bd21d4434a92bd1cf219e433a82b2869728841d882a084d709ac5bf82a10f6a0ec45cc433f86de2882188c36f15f10b161ad8b9485431ea45198311058a0664150826b0f520d2a162c7a9067e09ac15082c506971ed41d78ca6858b1ea43da87f305890cfe150833f06950d8e33b86751ca50d2e3d487b5075e2f9a19fc31105421ec43d487b50ba21f8419f8793027a0d4c95e81c30b4e4acc4648fd5075e42ac655433f8f521ed41d78c8907ee1ea43da8165075e32242d390f12012231c959431186220dbc15043118f52285a162c3af195909ae1b4826b05431ea4545426b8f6a0da4085420d8f5220020fdc5b10999070e2da84cc837b0a3c8dc8a76821f0e9498c410b87860eac5be40c58a9639ba060c533095a44d4874406186360c64447403b83f61efc71240379f0e3664626402d805a1ca439a8e26805b38dc3978e248057162c2c683528043042c01d802d000206dc2a485470b12162c06286cb041a0084015905b0d424e1c19a402b8a921514470833280430314186802b021600dc01080c1037a21548188853101a00ec01680010bba162c3f6826b00c2358c7fa837b021e50f40e1426b818a0c34015810b006e008406081bd10a6203401d802d00020a9c1548d6f1aa205ec211826a853f15242a282a085370cd43e68dd8841b0314085820d0f9a0cd2106c673066a07162a485450ee9043e8418d62818b0c34015810b006e008406081bd10aa40c401d810f038a1ca439a8d6f1c4e05ec10680c4838b0b2c05d8297006e15146b68e3702f61cbc712829b038a12ec062429b8a8a2ddc2a48e1d042219c433a87750f7a0b541a5410f8076043c8ca426b879a0dec7fa420d8a8a12ec2658e1f038b19dc22c40c1821600ec6c780c10e5a361a060c10b018200ec0e240c1821600ec6c7802d0002030434a82a51ae50086135810b005a000401082570076363c9e3829e821709b414d810b005600ec01680010596293c141820d23310a6e085803b05360b1471887331c6d0b1614d810b00760b2c394919885570a94700429b838e042c01d802d000216242c5858d0afe0494350822302c20a6a150c7cd0ee90a6e2a2826d084e002a107c20f1c5908466b68e3b0aa63872107c79b1c750836085810f807650b2085c0bb041a0974015803b04da083c08781fb02f6042c70e829b0462084214dccf5281e120a108c54516ca132c21e8e2509322d7a107c26d0176173410685db04ba13cc015803b041e05ec6b787291ad9083e5b081c716e908360168001024a1a5491782830d9600ac136940f041a356484382c4841b15140bd9453265500ae100802a838b363c3948d8a8217132c3948e1e805709b4085802b1b5600ec3948dac805700ac0858d5903ee00b40008545050630fc6d08dcd0f9a1c8c6d8402b821607dc2a28d7304d608441078da719ae49246d0802b098e4b146d1402b861a35cc6ac80350ce2071442a90770055042e01d810b053608340fb94051b1e0a7e1558d34818306dc2a4854701810a6e085820d0436361a085c02d0002042c0fb803b043206dc9e5829b19ee203c1558cce8537151c2a58045135509de3e08e3484bb176c2a285cd22ba40dc24784f0824b06dc2a485470d9619fc32e410b84321a54085821b19e1042e0168001008a151c2a581b700d200a405886950216086c6a5410b8d2a00ec10d82ab1c61030636590b8807709b401d802d00021b440db85490a8e030434d865d039e074c3418cdf202a4842060c03b005a000436881b70a92151c060865d039e074c33c80bf149d030601d802d00020c3434780c106f604946ac8da704ee05ec01a888d2062412c69c911f0506042a092c0c10d1e02fc343803b005a00042a38125223e293c162842702f629b49e98b6f05420a8c19d8d4707163512092c0bf005a00040db830d0a8e152c14181c703a209140148057024a019412e817b1ad61ccc6b6425d8afe16340b0858b15d20a843e2838b06aa2d6419d8d6102a23382092c37b058a09740bd8889111a217481882a103c6018419b838b053d030634780bf007600b4000858b0b1a30bc06083d524220a0c0e3829b058a109c0bd82a31a9604941938355053d0b161518d32853f2d6419d82a31a890a6e6d3810b8e6636aa060c02d000230bc347803b0182071c90840c1817e030415082a31a8d03062a4854b0b1616341ab830b1b36367419c837d180502fe100821b1b4d01866b1841d1a8d00ee01680010da206dc16580bb017e095c19a829700c2030434d823708ce042c196802d00020c341bd82f107160a6c01d8d571ae636040bd833f16b10a6e429880d04ee0a8412e8d6284ef356412ec427038705ec1e6410b8596) (ReplayFast.packedGroup 6 0x1aa43a1476b8bfa16c414b82910156113a366cf9f089d165e0f3834e87a71e548a6434b82e217f42d886130a8a0bc40a2840d25c60d2c1cdc7b7267905062fe85b10c2615148ef83d3105e4c7c0b9814106970e6c3ca834a80e3107c3fc83c300e202de1b08a9c80e301c420f80b7172114261b08a8e899b3e7c27644b586c20da453d40b78f6a066ca2d85fd0b62184c2a293d12616103c3c98add027a1a649ae8c5705fa133408c835700ea41642f386cd0a1101c65c8841f0ff2107c0d081710bfa16c430985450f6a10442f391b51cf601c431780b7096612d45b98597001a04749ec84230ed6419c8c48e748b2f184c2fe85450bce12d425985b10b2e04fc070909918b52dce2fe86130a8a331205bc1710f6a104405b4071834201c45b94cd39f9a4fd2038c41102e21ed42fe854500e2333e8478c3c998b2c8465fc1710f6a425c71c930a96e706845b991e10bdd2dce3da81710bfa16c43098545212e1e4c0a28b72816f17f42a286130bce02dc1cf40718c2617f42a281710f6a179c25784b1082239ec8da85b108a604fc014912700e23fbc7938cb58ee64c7a655c2f7208932761b186ae88a704742294c7d8bfa1514309844726be14dc8628f9f27e503fe08980fe98d3005c0bb4c5f8846197262ec6150f2a454228ec45320b112a6254851c98b715141c98423267d2e6e8338e748a1f15142da8add1afa1e4c09e8617041a104c34c935d173620043028c5709ea1c7428784711f5e237480e81191ccd315e09e835297371e4c09e841326ba15142da8add1afa046c0b08b9b01223e744f94c558ee24afa472cfa721210e6e7ee839b0cb9147628e910e8b4b04d42d2852f11c9314608c8452989b0e648e1839e989341643664c3da7d23eba27ac4f50d99141e038850f0a0d30ee2a293492035113622685689867403c37b49c79f8240ac4e34c2d827a0bc48a581c717c6309c6048e4920b202140f2823506aa00142ca9106971f12b446b86f30a6611fc2c480c9018e2e3c2894c0b98160cba615c2f11c920d3c3dd802b048e15746854c27848e091432e80290f2a33fa314c76f0c51309608b81d1065902f605e8acc8f171e2c8c242c1835e0b02224c11703a20cd21c3c38709e2112489840c18bfe030260bc1c71126302e85b832c980b14cc86e4c03921e28da5fec59b0aba504a5fac5ff052a13cc2788537206d2fce0da81b304692fbe0a388e920b24cb222ac6071f5211542754bed8de237425f5c3bf07861f6a5f2cea71d620aec7484be3822e4e02384c7090c7e206a5eec5ff0a6643a25edc1451c652c7e3ab89c8845308a4270c79308262c7a106c793082608343f643a3882205c41d144d189a213842f34bd785224b741494bc18c7a240a5cdc1390c2e2e6c1ab4bbda31203a25d3d02104c12e6e5cd91451db217742ae880e9737104c09c869b24b207c40cb80750bbe2b723b1c1090ec52e461d483c315592e3e070802897074bb411e4b81882250da5bac7a9082645145238b7496ef15ec94f82a711c915ce3d2860f0ae52dd638b8715032e3e9c98090be96e70e4c2cd498588020bc44c28b718f1e0d4a5b7c6a921592d96048892c96bf071c9518b53a3ea0a4259dc6e314ed2ce600694229633495429c4b0b8bc2178c1ce4af580922f3256fc52d0dbe0a9c15f873c9533059409649f388261e4c43a8139032e23742ef808b022e12ac56e49bb811608d24c4cceb289d25fe88888c2929703249aa44ff8e26149c27f491d8c361fda36ec61b034515be2f8856e8db71b7436d49138f0a4e3a486c3fd2821242614b828f26924a72470cd291205236e3878711198915ce89d84a90ae5235e2ff908e872701c42c485e7072630b2181c619060e0c0c9da87532849043e1de810e8217042c5c383a918e122f645e8269246d22f678c826d1d1d22c676d83231e3122067a2825f1101227e3a58796912f097c134831f1dcd22362c185850d41222e74181511c7d22263d783a091033d1412d8f1090f310dc21c8511029921ae435887904b609bc78548799e2a0994782486b84d209d48d2486785ee415242fd2a717ba2f941f78bf290bb02ac129485b98be0762294c2731db5147e28f8c5d18aa14a4628485580260094090921e906720cc93783f317e5214e8db826d04b63a8a427c84f1a26098c6da484f84b609b468741938326096c137826d1d3d1d562a2941a85ff196c3c7802905fe1d52426cc3918762db461988491789212e1f58c9c906f00640068126906749bc5f2424184820fcc7a0482d8b6a20a63028fcd20824f12410c6050ad5207609e81610b0a0d4a406d0411ca5202615f8ed0900b157434984668ff7007c00880ca80ab181402a47eb82b6010c08f47e9a1de094a3f2c64122411f863c4861c8f8b1014358902b0f2245ca3dfc6790d611ec62048de883df242c98582f10d3607ba3b2c55d17751d760b8839e8e871a9c61247238c9a40e2361ca5b0dbe298a35ec39923820e7a359c7af0d17181c9ca46898bc605cc36784f283df07bc0f887932401076e32281da8cef19dc1f983eb181519de60183f9182d19c609d93988427084c10c8f128cdf059498d466b8e420a42332c52d1fa119860918e69065d093e12891a9049e05d42f3463797ae18dc1f583f717c518de9bd8bd88c63181497045ef882217ba2b6c32724e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fea3a5c74b24b533de1408d2899e30034a224cd984ae0942662c0ab0502028a661c367164923de03388f69983095c0654cb18ba65162657d1a90e3e156c88f8cae812f010404b4caf8d32144a42ccc5b10b10c16919830482bf057c0ac859a85a30b4450e4c5f8c060d8a62dc6192869316609f819698af0e5c3a9830a90db21b411e4c51808a350a624c8e906a930b63ad82c897d705449f84bcb8cfe0a241024abf8a5a14bc55f4bb18cfa453a5d5cbab17320fac5c64a95952a0f9e1ec83e717412eae1ec83df17152ea616a8a26952f1c3c54b4b918a562b325bac70f0e22330a425c84b195d2d0652080dd15692cee06e8a2c952f1c445d846d58d961b5406a8254952b2e641f98ba894b3296465e4a5d8e1e28d24f9c9f31676330252dcbb50dbe2eaa52cc6df196127ce37086df18b1271e32286530ded25ce651875b194d257612b8fbb0fa61b4c43548b5823e417c9504895885e06a2436c04122a51f7e5e18bfc8d9b095c36647b38b6a3f3482094488b230ff42c887468e431b843718b408d9b240c8dc934920751a962a286cc8ae702a49f245218a4215ca331c4ad1f1515667ee8c568a4b1e3c17e90e085431e54150450f809a13aa284c7570eb6428416444b585e2305a224c1cb052d05a6624871c816f45f40c24071816e01c40b4440f82220bcc82243db8eae1a2a1dfd259011a237205bc3bf016d0ea60b78196834b0344301920a8257461c14b40b7881e0f6c09581a5075214243c9813908264d7446188cd11de23247ea8071083e02dc3d4850f041a0b2438090ab14fa1d445238a6b1282138422482d50d3621d40e38fa70a4a2a9c7f08527052a1cfc8ea86a713e616ec55144498d360b94851925903e2065c00b801d0ba61c847d387d3064e0a421edc40f07b604ac9858701212e035c46188c710d24ac411f84e103be0b5416143db82e2103c46188cd11de231c45481a500e2107c09584110f6a2e0473d80d7016e12d48a592b101620d8449f8a6905aa091c1b98a530ab21acc2248a9500520f6c0708a968ab324fc2f781710f6a104473d81390ede46ec83393031cea4d9c54944658c064282207c40f08ca01c41d48aaa8a4b1ea48a284e10d36104c3a882f302721e4c9ae8b750e2a037c98084490051122e1b186b088d71ecc2e894650b6a046c62f4465816e05c420690b106d201c4544440f80e20fa61b08a9a870b39cc81e42c19e9e1e6c7aa421d89161aba0f1c05b03290696038841f035104ae0389414816f4c54038c21d02560dcc05b83e900e20dd43c287d502ca0ea43ef82d50e1e06945048a551232246c55388ef107a260406b846515461a9ca0b92df0e76146c55286d9081e4e5a05bc21d02560dcc1c280b70f5e01c4164836107d20dd42fb85a10f0a1f540b287df05aa1c3c0d28915122e246448d8beb1faa229c43688ef107a26048c180d701b6036409981e305820bc43148c1714b629744e392df14b10b065038a9514a62a5c96f84651525078e2fb85a109761acc3ab85590aaa1e7408384330cc61a943538441112a2f2c40181e305810e161b4838506d208743c2812b02ca0fa41ba8a0508d62a0c1768a8506e629443ea87df05aa1c3c48c891b11de20f496f89811502035c232446b86d208740958071016e0b242fb85a10f0a05945f582c90c021bcc35987570fbe069448a8a851faa14cc25691390aa911960488fc6843b02dc3f7821d07522aba207c68d0181087605b821d06d21fbc5468a4705e225844ae87af0256060420f8375143216e41b98a65244a30b45f5421d816e1fbc1b08a9e825704ac10e83a9147d04ae5f5812b043a0dcc1b0840f00e20b242d087850bee11943ef89151faa305c1788a3c88cb087451b440f843a0da451d43e58dd23e9c8cf846a843b066c10e43c38a4a0f0a10ec37504390f0e3538464843b33646288c5b016d04ae05b87ef025507be1b09392825704ac1ba8a188257066c52640b7a6522e441e1812b15ca0da45459081016d04ae6788165078608742fb8369198a33dc1ba840f0b4225cc59382f107ca38cc0f7812b030a210c7ea88b5181533de1ba8b4899e34c5c1e18369198a2a2c5ed8a4a998b0f0c9884c7d89561272259d19f0a6e4684225421d859201c60388cc5205e08741b48385875229f210ec071198a40bc2d885fd0a8a184c3d78cf119ee24ac09e80ff19fe1e1410e8fa321d60da449989371476197463e816506e62a0c528930501220bb4542853509664bbc8b783850d8a3eea176c3e922363ed448d8579107a061210eccff198a33dc038902f06d20dcc5408933126e294410e8a851a160bb45414d0b8b6204f42a28c5d12561ebc2fe861316e614cc84784ad1f52416427584f1273618cc359920a843b0da40388cc5205e33c467f8a3b02ca0872232c70d0e7e23ac4548ceb08c933fe03887ef198a40bc1b48a8c99ef01c4662902f096933c60cd8cc499cb434c4724cc586ea331466cc3a914113316a28807118a2316e0e08361140d31461ba8c5098af2c6c1cf4c5186d2281243cc4b5261d043e43c8f208217043c0854c4f8f26313a1d1c4090ea1085e3da83a2806300c410b45478996151a14fc67b053d071633a81c497e70c9c94045a38bee168a5b9c5b518a12a1e5f992a8905f103ca0447b78b262a1a34ec4010d39185630a93208e87) (ReplayFast.packedGroup 6 0x33ac0a2840700f218642f88933151a24dc3c2837714a20a8449181710f5e425c292839d073e035c17d80b10ab613fc3878a850fae03842e3891f140a05fc05d8a0705ba3e9c9c44a0794ce46a416f82790eaa048c77e4a058f5e0e7c080810505921d546138559235126261db8a7c924729f48668a8c88fb151423e450580f214143f8850d942e0f2450245058a0a01e45038a048a0b28645b88b9b080626240b887af073a0bec84b839f269a01e42f888c3118e23247ea90ab059218643aa86050a8a248c05880d707261c3c27f8a1101c2423c282850d0052283c18c8c551dee283402887eb2839262650b83c900f22c9c59488c31312231a503c35b140d2e6e5cd8a0897d310ec8b64b9b97d22dc43f88b9a97d32fa45044c558636158a5f4c5f1212a28625cdc3b1142d2dc603c8a04967b2d241e48b288d7b419435e4b1780e22cc41db8b3c959f01c464283b7192501e603c8ec8952701c44a3494192222af2095d03d025524ee31192112289248617a8b709203073419a4639a646232c45388c91202169c2f8875b20f916a6892892c81d74ac412385ef05f2467c0e3833509ee1dcc0758b9a890f1dcc08e833487ab095431c40799b0e248446988cb1072228c45388c91faa16a41ea840b18aa071c567894106ce24ec49f8a8f25621ed42f78143048e253417c80790d46467c549852f27ae121c0a98577020247643ce49418816071c16e87f10f2605145ed92e306a621d41508941155a0bcc17a90891b320b243b98be9023a426448f88dd014e0a3a567c7f1159e0edc1b38a9c959f059c1bd840b038e0b743f88793028a4b8c1a98875076e0a8417982f512b236643218d830ce62fb433d823d159e2fa4296810100862c5c48f80bb0379366632e8d639cf2140436886c5052131561ea89211b32358c5ed8c549b330f5449087f1076e0ddc5314b1f963e2a3a6c3c92107aa1fc46c38d9917b60d9c54e83cb14d1366653583cb1559361e1db83b314ed358e1bb836714a531561bb8a549643040419a492187aa2c842058d871b3231540e389231242282450385a7118605c495887b50bde050c3c488cb048e09144a682f9114e467c351879d0eae0cd40218d6298ab361c62a4d998fe2364e1db8a169b0f0f543f88a1717b632fe1db8a0896430f543f88a170796280a1eac61b07a926ae2da89aa8b3f167c7e245c196421702628c14726dd309e3b68d86812f089c04b4bbf84463142416d02f10592ec62738bb08f4f2efc13e4689836e309a22ac64108a90e1e9db83868b1f174c344426784ce1e9a27ac619197d120e06284f485ff196417f43938b1e0e4a23dc48322b907ee2fe81fa829f234c4658839114623247ea88c70b52182c29786a7029e11ea5e6c1d1066a01241474b1f86ca2952553c365140d25867d38ce50c86360a1eac7f71b260f544b08367153d25861ea81c1080e0514553896102ce2aba4b0d2e3148e234c464881312c20ddc6cc8a64954f07041ea89e7955e0ecc53c43d591a6232c45388c719d616a438790cd120e1e1489490050b8e1e7c1ea89e7154e2c7c16e893f151e24ec0b88bcc963f234c4648fd5102618640388a8f02e20e7c8d487550592168ca0f843b001602ec167921704f2116428d91e8954f234c4638ceb06ee241c52949e791a6231c6758785200a0f543879129219a232440981c1148e05149718d9d0542279c4a0879f0b8e23947d382c928d64a8a4f3c8d3118e33ac3c2900507aa4b8c38791290f3e43344f382cf14d5279e46988cd11de4354523894114d62a8c55391e923161b645529091163e279a553c9410a4e14b45538aa50c0e3ea46c74d9d91a6231c6758377219a29526ccc2dd038e0a847d392a31b0602ec321941f19ca0b2258fcb1f0591364e6c98a1912fe281a6c9c7f71432070484d8a0898ab281c1b28a00979b050c1ce839f05ee09145e680430052019462c4bcd838e315495f829b0eae2f343ce804125851a760a2869d212d050e20181c705ba24b496a8143224d36462978aa29b1f12b42988fc3215243a2046c5bb0119361e22b8820890b1a9c2ce85f12306490c2bd84850aa6187223dc541020a168c45b847b02a53616648807117250ea681483a9049935f66d788c29aef36bc7d24d738e1e44a24e8ceeb1ed6154c7bd4217837206dc10b89d0923f06dc38188dc8e23149c388891e9adf0d9460d445182361142232c7570eb611941644d6b8c3a2a8a226c5b30899114630184509ad334fc1644c498d4e14ac9849002811b04f408b808d02c12fae0178bea9357056ca0643d78f0a16420f6c3d703d901ae86c89ab1891019e04a806700d63fba6b1d14118b1356e03889fc9ab30ecc5504d5186ce2a426a3ca9106ca295a4cac071132932de55080711449327e52080711435325655880711451322664a8a0a97bf32245ef83e1193d32561b78a7e858b0b145c341f38e1e32da0f6c1ed03e632521f1c2c90ec229fa0f6c1ed07c52f661888b8687c70f8c5ec4d4380e234f61b08a229a7701c49b64af180e2066c1ba89fc95cf2b9c6078af085a301c416843e780e20f9a69cc3691a6f01c45104d3586ea2be2264c101260d080e10184c89a670adc7834d138a5a2aca687c283187d279636582830cfe216a4cec99d00e22792686c6cb04921ebc1274d0b9c9e3ea40684cff844a)) (q (ReplayFast.packedGroup 6 0x1fc45f34131821a1fc409883af120d04c608687f102620b247d288c7201245640a783b71539053e086814f0262141416484090f620e8c17a83b712b20ecc53b838103ce0b740e38d990c86360c6ec8bed204e056c53843819f4a231c1db83b314ee1ec4204900914c61aa41f891a705a6035c56b8381085e3d8a1c0c6b5110e1a5435883211f86005c59c864307a9054e03c83b71495053e08682c902621fc46c98fa511923f5440988c72012059c2a085f10c16272485e8183283e168c1c083b3007219b444884c1225a209c81280f5088104c60868079076e1fc4525410d821a0efc557409f9f4a232c41c88c91faa204c463900902ca167408289c9025e060ca0f85a306ce0ddc04f40f593921e640a7409f8eb2054c098809f27b600e440d886f10060bac07a43bf859235dc086813380f228fa086c2c9021a04cc42482cd875e2a32099c079149a01e451d90ab10a24332086c2c9059a0f947d28849118e40248ac8a9f081e0efc046843f1f4a233447788cb114e23247ea88c7201221242ce85f1234e0fc406c80dd01b6035c8c18ad90af604cc7e1879d15a21d7c296810c887f1a8c3548a65012229c2086cad112be256c3ce8759021a1cfc39c82d30db229941658b5e821b1c2c383810c877f2124564852f10920edc5728fa51196228c4648fd5118e40240b3859d0be2469c1f880dd090a0efc56c8fcb0aae2b4425680bb0876472a207c3e51092279a1f2c07921362932166c2c9059a3e9442488c72012464450c410d821a204421f8556877f3e9446588a3118e40242429100859b01e452689670591085e2da88bf17c6483a040c3290ce101e6469807902720efc3da84ff0c362e040b8808100e2085c30c89471186231c45482cd0a8a16d41f293131f461d542078ab525fa4392207c7b502e218643aa84a701ae493a1f2c079059a16d42a288d3077e186c27f80711186231c4548b8101ae1ed40b88081042e186455883e5156a11f42078a7f07922aec30284f510f1103e4a38139229642048fc8be31a8d0f962a284fd0952129c9a28ab2859b234c03c8139077e186c27f8071128e1ed45c0841102e2020410b82c9059a452c8408d4707ca16ec981809117c616b46ca91f904724b5455a86a305961c421f2c07911a60efc30d84ff059a01c446190811a8e452c46388a9128e2e0406b8081042e2ac49cf87e10eae1dfc55a91f9022f045c48043bf810213fc0388aa086a310ec59642cd89fe01c41648a7f07c62272114c10121f904360819358810301c427f808101bf0ebc53f408180f20b342dd84770b4e059c1bd84ff0272052c30c85f10c3601c43eb902f05920d44080811701be07dc04888c3111e231c464937f0eae1d643af88a919d6204c7ea81c7112626240bf855705ce02ec219843b228e344c54991570d5a1aac1149233272228143c690e5043a166c086846312862acc55a808122b61c143844229a2ae071c52383e5126e08a43ff40df89fe01c46a3807906a2044408b87d7059a169c1bd84ff0be2186c0388a570d52037c30f88cd11de19ac4a040df928a149c68980df156a03847e1435186a201e409c82cd260613fc0388d4686a301e409c82cd260613fc2f8861b00e2103c0468671243e037c1a886a913660efc4888c2286a301c403c84ff059a103c0468671243e037c46188cd11de04e498187d706f6186c33587fe81bf146c2938d1306a22ad401480df1f850b3603c8a0702360b2408084ff00e24e7c2f885a70c3e23247ea90350eae284448f91010d4e0b3449187a915061a2c5594a8389fe4dfa491c5f10b4e01c427f939f0c3e231c6758922923f01c455842cd940e040403c811b059217c42d3807109fe4e7c30f88c91faa40d43ab82cd131223344778111022e04e430d88d308261e4c106914910ea1c04192873f0596383c506891f11ba029c7b34a1180e213fc507c3b715750b36503807902360b242f8807109fe0dec30d87d70ffe1ea460c81010b4e4e7c30f88c91faa40d43ab88cd11de186c33582cd191a44046b78c8e941b104c3c9840f24e9281e27f8a0f140e1d5c3f0c5f100e232543f08a90940f28345034a0f80f21f5c4698a07243e17c42d3807109fe4e7c30f88cd11de0dec09c861b08260834523914905421c0450687cd0ede0c9c50790d51561283e20982cb1c1e3664536893b10d5283627f92bf26fd281e2f885a700e213fc9cf861f119a23bc46588a711a60dec03c861b0d6a3064400902f0f520b243358a070eae4ba43ce4a07859a14f477a8f910aa605ec7c4916b1d750b36303868b0fa60b348b1466b8272104c3c9820d0ea20d5c92c81970ba605bc38087a90e7e1ce416582cd0db21f4c193866a877f16ec09c84130f2608341ab867102724c141df8160940b01c449149898372431a49bcb53052d248e55e90cb1521234e27f93688faf13fc989466587662ab2324c7251ee114160dc86490366196c3ba832e89ff066403ccec90fae01e428288d309fe0d9c53d44ff924605c403c84ff0fe2070c282814526161e4c38084e125623f8446688ef11923f545459089059211f49338a8315021a9c33249238a0a0dbc27f80790fe2241e4c48a8a89ff14141b7850511a6231c67584ff00f22a344838a7a8faf0dbc28244ff8a0a0dbc27f45259f5e0c2227fc505123a234c4648813118e) (ReplayFast.packedGroup 6 0x2cf457d462187fa4b3a30fc3fd147918765b58b4b16b1115e02188b4819b008c06641db8b6a115c0ed40cd802e003c00f84a8809b113c066804c8c17149c51645d186b62bba235d1df20aa4772227c44f12110336301908d235e49341228011019a24dc33d846a88af40b496392730aca0044926908c809b16d4301908d009a15a408c8f9b24fa24da026c57b08ae0134235457b819a24dc33e846a83b716d481694490ad2423408c81db1f35036e04f80db0c3614a22b7c63513f514a62da85450fee13f609e86170f262ff43d844fb9e5230ea27ad34d039607245f9874b22ee2fbc1a944c185fa4aba25acbf30e9e2a1a23ad34d05260a5c122824703921974211c8e905410e1608d921f0b6a0bc458884f9260e0cb421193d518210ab68a5811b0b6a4284a2a83350662174421a81d1070a19c4254415981b6027c08d85b502a60ab448e8183096a10bc08bc1830f6a101430b811b243e16d42a281170ee611d4045808502b202448f692d7046e2fcc846839d1bda416223ac1170f6a185c2a288bf0b3204ec8b9892d17e60e6484686d1049d045e3da811b0b6a515419a8e73022e10d481e8671012247b423a823a896b027c21f87570cde13042bd9323118e40248c183cb096913062d393231196229c3ce86a914a510fe19a843f06610ab6217809f01b624740c181530f6a1014076811b0b6a1514156840f257e071c4a692a50ee6056496b42ada646231c80490df013e046c24b84050f6a060c8618a53080a027c08d86a905a63d8c2338f331dd20a041568f46892f1ad43e28641092d12d61fb8a6889534d3447d44978f8a09642264485a352402c28c44798d1e45ca23ac867269a00a482c839d073e0be4125919e88d70a3c14b82470de90e1619283850ad1118e125839e887f0c94a1f439b85e20d3c1cd801d25a50e6e7248247048a0bc41cd843f065a0cbc08e81150ee626da21fce49048a30a49a681d103a623a461543a389d6353c2764153826601e452583a302a604cc46188c72012456454e43a3826601e4525813302a60e8c21f81530be22344099809f03062b9221fc1530266230c46390092322285a0a9caad02670edc09983b7029e0edc21f8153013e046c2f88463079629aa231cb1f151e071c95f8789135e1d5c09b93031ad510fe1db809f02a6060c2b78aae8307046c2da9307027a151430b94650f2610243d888fd124215740f8809d1c2e0cd43b9843e82a70edc50488c3119a23bc0a988c7201242f456f818288a3190c3258d6282a7054c552443f8c2e487c204879315ba1ec498388fd0d3e2c7423a41bd966e243c595415382a62ab42d392b31196054c06d809f029e16d430184650236197c2b28aa31b222fa20a9c09f01b6169c0a9884925660edc463900922b22b944ab8a9d037a0e8e1d78a8a837b1ec42da854515ba1a7c09e83a30812185ca33860308a24284490846b17e610bc6cc81a50a0248440de40d981b22cda207c1c705ba19c45b24131a6b61882094d0e317a104363c4912e820f4a3c3ba900124a503662f8884918ea2caa04fc2c902520b24098809f01b21fc46bb8a8c8207181c9b040d980f204a451d409f82620b2452f889d059204c452f840f01b616742a0860b1516417499194270876231c4658101114e027c53d81350f120d9445b879d14a21a8c23c9430813f0b2404f813114be103c54580db080224d499188c71196229c498810d151a4c2c38088cd11de509c08181070202167406c8a51260a2a04897852f16ee4352207c07914761d8c52543d584da14a2098c2c9087e3e94463900902ca027c1ea840f0262437c202809f07aa0b24207843f02ca3e94463900902621fc43da88cd11de232c453859d127224f454e875b284e0f2c0808107020629a406c8a5309ee253206cc6a901b21e7221fc2c9013e0f5420780db00f229343f888ed1faa01e42f88a3d0f12292c3ad861d1486422c0808365146e473c1e58a38881f036c2ce85f10c364204430840e87ab027c1648d7707a9103e178840119d2242c6148b111c9204f41df802b181615743fb83e593ca02747dd832b260d0f562ce80790be2036c1ea8aa914790f6e0e6808b1706045a1eac7850faa167430d82f1080233a44858c291c9204f48498b0b00564f049e1855d0a32188452288c71192232c386852709f633ac7ea88a72252125c1df8c0b0f3e292c51b87bf0d52258c7c7879d14720f6c29c40db80f21b7206cc7810af61e1c3c19173220a1c0416980db01b21b6c39d43bf85e2302c2008e49096a4f4c0118d1a870301140218334857f186c9344131a09a2a7a086c78519d644ac3d0863881eb14b4867409f859204c404f810d0fe203d40a7c3c914f903d60948c70813f04343f882c90262027c7d288cb114e16742f88aad0eb6509c82e8101087603d458f8a8f0f1235ac3ce86a3165903d609882c9155a509c08083cb14d603d416e81c7257e0a6c9478d8281eb0434098809f059204cc7d288c720122ab4465942702020e8c3d8875b114e167452a86a90f3a15ec94f9183085e04f43c9861701ea16ec7ec8a5517762ff416982bf0d3637aa07aca550d521d6c5518d910d6a39f41098219064e3dda04fc10d0fe2053c16481311f4a23247ea830d013e4224504409f93ae276c59a80f5013d053e164813100f204345808105284e))) (q (q (ReplayFast.packedGroup 6 0x114c4e58c9d0d221a540338234881302640e382dd081229c44d2886d224a37649514409838e13dc91585a8811f02640e382dd0b6e023c2fe845307f614dc732865f088e10b48dd83a287f717f4309876b09f62422047c099038e0b741fd8a71011e488c32087e50cc237521fdc1c705ba1fcc27b922b125a1aac2db8613091a023c3308121038a227c07b859a87472c2c1d1839887370e6c5bd43f196f60fec5a643db81b61fcc0ce836307b60f241f88a7a87f3022493d43019fba4164180802887b728841b785d086030e74180855886c7067c06d423780f22a7c52685a51591050e1fc861e823b2a7c1fb8a4c81b7036c204836307b603ae3fb8403269a06640b88099038e0b7495887630f6a17bc2a1894d0286091c17c85ad046e1144301847d236a03ac8cf811d1d1a3162228c45b09ed103e1b38b46880b4b5c92e43db8fee0d8c06d8099080a1ed40d19081055a0b2404f894d0d4613dc08085fb0eb626fc3c48a9a855b42043da84050a8a16d408d82ad129a103c3b983da86c70d8c3fb4449889211d21b1c0db06c610260a9849686c70d8c06d80990ec610241e48a8888171514205440988124b8c3c98875013e01e42a281a301fe102ea3285b500522b74045811909550fc6546890f14750d8e1b187f6846f08dc11a902723920a5a1d8ccc318d50d8e06d804d15360d6c544404d81320b740a9809f00f210143b181a30b6a4d342a281c30c2e01340e581c906c60f6c1d885d302e637b42548085027608ec03a83f10b350d8e2da854508160d8c35583b088174d3430b85d302e637b4254846d07e31e34833824718990ec61ce83b1073e091c9a6861720ce45cc1f8869b0d32057c11d43f1873e0e749a685591fd20c04254813b256d0f6e30b92d70d5e166423c4363873a0d8c1d8c0270cb20c1a1b1c39f048e0e749a686170cba419c180846d095101362da81c30c2e013430183b106c608dc482823c86c716d42a2917b06c64b5c0aa8e6687630244732823d125a29bc23642fd9436288c61b8a34820f0cd407d832e81b7036c3fb40438812051449081c705424b8c3c9887505ba11446cc8d830de219ec3398335047a010c46e91f72379036e06d84090132041c0a282a122924b8c3c9887505ba249c17e8a250762071c49082f308a236646c1867b0ce60cd411e80430052237405391bc85fb06644fe8bdb067d041e0d18a310132036c20482dd027a1d4417e8a250762060c49082c9020e509c08092be87630ec451042fd8812026409e82a10ea2249c971879310ea0b74719876305fa0bec51080290116072411e84511b3212d43398af505650e6e1b38aec81b7036c511819906ce27f206dca1b01b628d41fe87a117ee246c46793231461036e06d8a1b1462288c7208a2481b7068c04c82dd0f6a1d8c2028a311446169c991878906b6232c51088a7129a071c1ed86a30f3a11942bd85be8133026406d839b0fe606740cf8a0114ca209451b40db81320fc41cd80db14c10fc604c8a6301320fc40ce840b090e1e6452944878fe60fc604c83f10296068c20584ff08cf0d9c603440b87e202641b38b5887e302641f8819f033a2c145748afd0fe6243c58743f181320e6c205809907e228da205c19909fe2c321f8c09914c2294c1ad815914a10e6e04c8a1c84530dbc54441db8fe618e205bc2f11c92242c84993c12786145a04cc0b70132076c0cf8377197e285a0edc0b70132076c1bb87f3033a067c4ff8a171432100428682f1073613048d982c907fa08a20fccb49166a303c58141db8132067c1bb8aa683a30fc427040998fee076c05b84ff033202641bb8b44813310bc05b81db09fe13f40cc8099076e4a0a04cc2d30816066430c91e3256217bc34e87630f6a4d3443385ad048e0be44da85290a8a07e43e2855920ce18342338e750132074434c85b310b231620fcc1d30ee6121c0fc84671cca19cc49b452985921d6c29487c50eea2b4c7bb452983a6119c7fc8673268e0a5a27ec4ff03322ffa24bc3b71555076e21784fd016e076c55583b715c1076e0ed81a309fa1fdc3d890812616125c34d82d30ef21f0c5dd88370ce231fc35a8e6d043e3dda27ec0b703b6027c29481a2892f16d42a284fc83b71fdc05b81db02a61e0a0edc1a3016e10143da90c30f06027c21785b50a8a10149a687b50c2e076c156811b0ee6125c306846703a220645f98247211a0e746f6905920ce2b6a0edc4050ec616d40ed804d0f0e119a3ebca2507c30f8451a40b7816e067c40140b78fee1fcc05b880287e34c2c92c9096816f20440cc8827144a286c5198a310fae05ac1f885a726461aa40c188c711960b2480488a70eb602da413d0810fad20461b28a2290070ddc4fe47e1944a286c5198a311a4628d23ebc36d14411e665318c0314c91e1e62f87c48f070d9454d47818f6a41641cf477f87f6187a3b1c4050f6a03323a5c5dd21a61a6462d471186b6326a06ccb331602169c06c470b875e2a221f0c9fd07c2286a384cba1173a2e2c61b8b5088a7074400785b10bfa114a0dec1bd1601114e229844e829f0edc0a743f587ea0fbc5a747078d5a0fcc5cb4705972a0d9c57c46db87f2212a356c3eb07f22e8234fd2c9166519be2f185d309da0a34275466d921a23e2335c7af0d161814a2485671f762ec4095c0510255187630e8b668c73) (ReplayFast.packedGroup 6 0x3ae02187f115c6101c518895503322854971814501d603d45558a47219a24547ea814f06ee298416e82a1038e258408340eb8086066450a81c10451033604c804d09fe010c0cc81810fe204dc07580cd144a425486685ed0bd6246c51582c9119e1bcc93889490a36182c3318a28819b13fc02181c1067d023e2da902d23e249cca244067943628944688a34809b04b406681a30132013407680430fe220cc0d18a4901ea2aac0b2902f059217dc30787a524be246c87a85751172129c48a88830f0a164456a88c501ae15c46e488eb115a255402180670e1e298416e81c718160b9c1c4823f053a0a4436c86f30e7a023c56640ed819a068c096822b009b010c3f880ed1186231c2f8890d009903b604f8043205e0b3455740cd885e026409681f90086068c3f884010ade03343c280ed027a515c9a68a4915120ff40b2890d200a164447c88ad12362b54855883d059226048c185450c0a16d40ed80d70ae231743ab87cd0eda15643ce836d03f641643538a6112522b12066c5a7085e027c07f85b50086181420080ed027a515c3d780cd269a058c0ed851b0f9a1db40fd84a9136e192c123855905220a4c5eb8f290cde15849cd41f9825a02640d181f90457010c3f88ae283f3010c3f8856f03f1058e04f80ff0b6a181420080ed027a515c3d780cd269a076c3e6876d03f612a44db864b048e15641498bd701764e6c080816311a907ee8f891d7052d07e602187f1149a10bc02187f1080203b454688c31192204c04f85b50c0a04f4a2b934d03b61f343b6836d14ca0a8422485590176475c82c88af160d076e07f8605027a515c3d780cd0cd63eec7d1935f0dd226da096ca31025a169c0218a1b121a231c7d2927123f6480c4a482c90a36182c51585e91452111c3798fb8825b010c3f88a3481db04f4a2b82f11c92452c3148c250d110266076812d0132072651180791535026604c81a2829f1d5c3b88d6881d703ac571412d80861fd41b38099025a04de4ff8a1509fe27f2096c09900861fd48c94099825a066402187f501322922096c19900861fc404c8a1b147a25fc526409980861fc40cc87f501321dfc08e40f594621c2c55540ed8fea010a075ca4d016f13fc51a4067894e25444a9894f07fa1e1438787dd123223bc48a8fd500861ef412b82d30d522dbc39d8a2f0a3612f436c86bf0eae199c3ac8acd0dca181c34584eb11be1eb421d863f0aae1a1c08080668133026405b80eb030230dc2d382fd01ea2b4205bc0b701d72b8c02e8a30816f04d40c08c370b4e0bf494f82372762035c7e18ad88133288c54d8d7d153d02568af86351779023e28d852b222e1052033c3350662074c876404d949a425451f4043811e03ac04c804300ce067402687f3085a18ac04a856f016d0256216804300ce026402681c705ba0f6c2298094816f4b8c0e380ed05ba0a7a047c0990086019c0ce804d0fe6100417892f11c922c44971890b0c5e15bc9d5824503ce079405b83fa80cf010c0ce806701d6010c3f9808f025a07e4597412d86ce2f7a033c0eb00ce010a075c19f0087023c09680eb02a627e40a78043026d03ae075814f811e04b404c804d026e053c0dec15315c1053e8a5840105e2392427c92e3121630949314137811e04b40a78153193604dc1b38b44829f03ac09bc14f0332023c096815319361e246568099009a071c07682dd17e20fb409a9159108621147ea887b037a15142da811b257e0cb44d7877305ce04dc1a1930303be10120dec789038e0b7416485f70b42302c173834303be49748c6815b09ed053e026812d0132023c3fb82ad013e2b82021c04d01321fdc02181a2825b023c519406780ce0132075c04d01d6068a026c08f151606f4026814f011e067c0ce812d06de2c0a096c78502ca04b450b41bd809a067c1b781da829f023c0268b87033e0c42026c04d011e051e57081531465013602681a3011e051c641836f1689051e03c8bd8809b1fdc026840101324b8c04787930ea21d8c43a82fb08162b840478141813e28ca026c7f7011e0b1402687111905036e5c3809f1905023e04c8141038e0b7406d808f037a114c1ed842d012b32d40e385fd0b62151430982dd033e18bc0a781c922a6327496b81e7028e02548c641c99cca111c194834f21261274115849a816f4b8c9ea80b70299053e2a283350cbe4a948a98095028e4b5a0a0c0db033a036c3f9856f06c605040a787d68283036c0de808f01320b74200934d033e18bc0fd826b079a05041ed81cb0392108c1804141a69a17f40a092950ac24c741d18457096907ee9a685b103f61114322878f09ea488443a851d07b506f606d819d037a036c28287f30132071c204808f0c260b742b783630c5610b414fc1070fca4a3c3a68d831bb24a1c14f8bed245a1b54490894b11d1041e0e382dd066a041c9168661268e2f3494c92a28813023c06d80990fe610040ce934d0c5618bc0de82f112164bc4724856f2756079c0f2824507f70fec95192870cf60e8c028830087f74d340248f9706021a041d141bd81b6067c3f982c9037a0f24286944d151906f619f89fc811f036c0ce80db011e067c3f983fb076e06f41b38a8e87f70fec5778ae715f50fee1b38b97169e1e8c5c543db8bfa16c41fd800f089d023e06d836307b6019e04c81c705ba023c20485b10bfa)) (q (ReplayFast.packedGroup 6 0x11e02385450b6a04f487580b90ff9011e05c808f05ca011a05cc42f008d023e023813d054210a405c808f034d02e60f3808f09c21ffa047c04701a21e5409e81e706aa0a842da854518ba1944327864d016e40bc7f7869908e6023c13d8287045a066c255800502264af401487ef071a02e431784b115823a1c5a08071152e3cf2047c0b70c8216d42a2813d01a2023c3ca8fef08e6184c34981e70542181411c89ab03ca1e5409e81e706aa0a84328864f01fe0e2ca05829481a30b8c023408f8c0a1f34379845d2891011e3ca864d0c9602dc09e85b5205e1514047882d01a20d5c1aa81eb21d61a4c2cd804708e6084c1c587e88427194432785b50c0a15148dc886b176251242b287cb02263eb20f5c795027a15142da80d106aa0d5c62e861303d6084c52780470d1e1aac2e5853b1c5237841528da4842733546c68d7907160e3a068c7950aba079c3ef8c41149d023e3ca864d027a16d481786050a8a03440478fbb0ace1f4c95e85d703f715741aa408f80861ff405b85450b6a04f43ca859b08e60344328864f0c96023c14b8291015600a407f923e83e32d741d28b5a834b0ebc606408f8a8a16d409e87950b3611cc2ae86510c9e19348178605011e0d540d281f102264af4a0587af0d4907c609e85450b6a1e542cd847321d6194432780b70c0a159487b84d5281603f48fe41e5833642120d2c5b5027a15142ae879506aa0a84068864d0c9640bc149838b057209520a0c1411eda3dcc3938f7482830504398872b1ef105063248f6e8257379439787351f29046639687371f2503463798043016e04f42da86050a8a046414287cd2892034445941198f9a1bcc021813d0b6a18142a28567289204ac068c7fd21d502de302813d03f5022e3258c5d0971019e12d8e810aa63a6a01bc26d04c63b9c2a98f42801702dc30d81a3085a022c005809f008620b4302813d03f6019c05b80370fe20a8421780d1030608f408c87cd25ca3994838400b81161fc451a800b144a00dc05b808b0fe242542f582c9075a07c41f040378086287c021808b0fe229e405b808b0be2010c3f8800b006e33b453540b7808613fc50f80b7080e051427f800b008610bc1d482cf0482289205bc08b0fe202da033c067033213fc4018a1c80cf050404587f1001606940f285a700ce28d450d8a1d0bd61aa416492f703e340bc51041e5834a050404587f107c106960a0800b1449050636e808b013e40bc02187f10016186c0a0884d076629f20a0c043078a23c2045c00b02a6069200bc377164d002e00580170fe2010c85d8a330016010c53b83c51515005e021861b002e1ee404581a308020bc40158b111852242c7248ce9205e04f4164855d0b3a17ac7d288c91faa0efc1f28c0a8117005c02187b90c36068c021801700160e140a04017802e2884045801706de27f2045c01703ca07c40cc808b008620b41648fa5118e0a7c7d288c91faa17ac51a909d0ec204042b193051451022e00b8a21085e10040f8813d28ae06640f280170086287c021811905923e944648fd5213a040498282b30f9a4a94045818283e3005c510836d1439079600b81a5801628ca03ac2631e81005e03c861b0346027c03c861b123a08a4217813d0c0a07ec021882d0f5e1004a2b92e301fe16d400b82a10ade01d40ad80850c62416401484630cb901d620092e3271a08d464e919f03ca41642318028802f04f4302882d0f5e16d42a28a4f17860694402848b008e07c43ef880f0eca005c03a834d02c22c2c1cc839d1a1a156c2428fbb0ac2163c8ab8b190a3e48d41098e7683f716d40fd4229813e2474200813d28ae01e4135842f023304f41508043105a4b8c2da80d102c204642b78229030509ae04f8043080204f4a2b82e10c0a010c41692e30b6a04f42a280d102c204640c187cd289210d411484810f2a139c1ab8cd517f908a63028d0b1f521b32068c605105a16d40ad88ff0ace1f340c1400b84d603441148043083e066400542a7880e05143c9935d00864032135c0d1013e0744135822981a2027c0218a1f0c36068c11480d1013e010c15390bb03a10a9e09e80d105921d6c06882c904521ef404f861b111e04044c287e0853f2d344868b888453034404f8228848b0f1c1da8b7c84570e548d4831c8307240c212886a81a3010c0c184ff143e03440c180430f7213fc0e8c3b5144903460c184ff008603445b68199048903460c184070f7a010c0e8829f057e1e4c0e1914910ea140449d842f0086101c0a282a10c3208ac15386fb01a2064a153c60308fa120c38e422b82de05b4184901d138e0bfc115804b03250a7e0c1826b880e4b8c021900d057d07460c184070f7a074415f81c30a0205142038043189e10bc8a492591f5e0c2432289c703ae091a0e8c18303a20afa123c8e110d509161b78aea846f3f34406422b978221aa0c1c6dd0456010c15f8a1f0306010c1e48a6684570f2c15f818304530f1c51041fb82324c320fcc7070d5a2e2a0edc7cd065d0606628859510e9058e1fa8b9707da2d520a7c6032891050e7ea8813283e4de42d14137921a22b2096c367172d047676b8f7f054e3dba083c36715d103d655f8b91158903ae18b8319061e3b72066c0f5013e2882026c1430239010e02187f5009902667b1879b1ed1013604c804d019a03aa076c2f3069d) (q (ReplayFast.packedGroup 6 0x18845ea408f8da20afa00ac015011d0fee00a874a87eb005450643f1802a502a081c01502050fb600a91f8842f005410b43e5802a12a2035c01500d50f8600a8c5887b700542ac43d9802a23921e6c01519c90efe00a84b2869700541a543b7802a11521dac0150d110e8e00a8bec870b00545c7437f802a4c0209fc015027d0db600a87b686c700544174359802a4f4a1a8c01527e50d3600a89ea867f00544744333802a44f218bc01520b10c4600a91da861f00548cf4301802a462217fc01521a50bce00a89b685c700547ee42dd802a2372166c0151f510b1600a8fa6857f005432e4029802a00a2152c2a51ee50ae600a8780855b3dcc13c8eac853f2e4c1d98c8685270fc45c442919e6209bc78c424587960912123c043048e0432145c0430df10a164f98a5b008601c452c406d802a164c2c6806d20b23fdc014418f802a166c62d818f1fa5070e0e187f684d7376c61a8d5c84a3180c8f2856a84831b8c3708c968453010c69442139332084c2938acc84272664565415980e225da099c793036a06e4209814506b10346099894502660da40684153836e06cc95591b902190536148886b021904ce021810d126604cc0db81b9029a0e641e383ad13b1053609989330086043432d81b7036606e4215886b23ca3c8a099c14d126610ac021810d036e06cc43581b3037204ca0a6c1b703720e644998043021a05341e2898c829b24cc02183ad021904ce3e68f22819f1acc0864095802a06dc381402789864af43a987d28047010c08683cb076631bc3fa8c70803b26bc0ec86450ede054a00ac927012a005412087f1003a002c013902f019e008c4e7835b1389033e04a8015004e40bc00e80790482002c4d34027802a090400e800b0fe2009c0118975139d009e00e80790482002c4d4836712c9008e120801d0016169c64c893e803b025400a82410fea00744ea8023205e3d2c4b78ce912d9008e00a82410fea010c08683c51385007612080430766043200ac241002a0074021810d0caa191c37e9227004627e41e5899e8047025421a93f50425005602180150046032c099401d8b4e00540138023003a002c06789a1139a01e482789ac819f033c4934133812a195432386030451033e02183cb021902561288133019e01c420f82930cb2191c1358775029a195421b86f5057205646028095050a0a2c3f392b1055a2ea47b483d9131d09460998293029a10d400a89ed04a24b6470192ef046208cc49b4251819e0a4c4f680710c8e053458a8993052627b412880cf00e200540138023003a0ab4452898684a326540674133819e04341e0829f019f09ac4ac8c2d04a204cc15c80cf13bd0ae6149814d0caa10dc327871b180904ce14986590c8e09ac3ba814d0caa10dc15c809513da056460287f30dee353c3f3813305164ac47b48f4d06fe274a15cc25112f20a4a128c64704d612ec32a86f5052619643ba814d086a033c15c86df25de2c547078e0304663dea067c64704d6195437a86590eea00540118043021a26e41288f5d04c6033c76042b993c64ce44ee429f80e20a7a149c26b05262002156c26b002a009c011801d13421d6c4c342938526249a152c79b1ef50a7e13589a08527010c086826b013e0f2c4fc426b84d60a4c2b74295885e21aa149c293124e01e44aa42938fea0902135c7f1048102560a68659086e191c60280951fd90956201875c84832a4c49342298dee4eda109c655004609440944193832607c6149810c82b3053421a84392841054e18583308267383c02182cf021904be053913301460cca094c2951b3e043650f810d025204cc0978a76826704a43de87db14e904be1e4812f187104a60868a1f00e229b403c800b02522f1c1ad8bc48253287c0388a6d001604340948c3102660f2453b413380e229b42d392b3118e33ac3f88913188d04a682b8a1e821b04bc0f8810d188a043450f812900f2415c1b38afe8253287c08680791186231c675807114da07c45898bc702521fc468c8c46825301c40948a6c821b04bc0f88a1f00e229b40868c4300f2027c5e3902f0253056453b410d825e043450f807114da0dec53a811782a640bc04f410d825e287c0388a6d021a29dc817809f0fe231940388a6d013e066402e8bce821b287c097810d059204a41098117214904a63de807114da04cc6254117943e01c453687bd025e066408b8129179e243c63241298f7a01c453685a702b204a2086ca1f0bf61e240388a6d025e15342d0875b013e06645e7816506ca293c42088f9115a04343ce908b0aaa314c351810106a1084e038842f14d907c650f807114da002c0978a7483133ec40c4412f825e06740f88a6c825f28e43ed81f114da067c5018a1f025e0edc535412f8fb6287c0b2812f04263f6c53c421386de299c85d8c6283e301c450f41198596046409541698f2604f486c8168834b2d5c0f88071034905a60b48413042505a63c98617045211b409e926728ca011c3d480b70c0a151428081690f2608a409e92670f521404023902f0c0a185c38e84830ea108a6114813d28ca15142da8add016e1fc43f78471034e08342098f9d11b908a62a285b50f26185c09e88f309c2084e3f787f1034d07ae30286ee83cb079403889970e1a268a0f2c9e90e1a2782068c9bd00e2260a05cc9b100e225ea047c1b71635) (ReplayFast.packedGroup 6 0x1fbc0d343338c860cca045c5db011508ae1cb822a8d5b0cdc36d44ff89fe4f4234ed23f0299004e322801286230344188406f836a01ba047c1b7011d1a4642a80d089ff13fc021468b99b2010a147d1b9051d1a264c480d08d0f487c068468188ee31221dfc5b7077d0f6e9a683da8a0b010c3ff43b793121412009c013076d062606e8188852f240c14b467780e20dcc5b4466f8d262fe2335c0010ccf096c1328de68c8f191c1bb8c1c8cb7109c32983770c8d194e2139264870f06dc32586530d960e1a31dc193014605320c4c7850fb21c4c0c445bf864a122a00bc3cb002e300213ac2751af609bc6c5427584d209d46f344979b561f046d842778bba176c13b865a88cb16fc51942e99d7a09bc75540a78162125c2324009a07e21bc17482eb001218ec121406f814e01bc0144663862e0e8232ecccb199a179a32dce2f1c5a179a047c68f011d196617885708cab0da41ad8651992201e45c6464f957201e4513443d85922ac421e8ab2884b186421244df95420fcc55e44cf89be133a324cab90a4e2ad221bd00f0cfa10da323cb1715e50f465be807118d90f3e1e88071079d094e36882528c7b32940388b9c884719fc21a43eb87d63d9412d8f5087d709bc21143df87be0fac652455f8cfe157a31cc66920d11896444839f081a49320a0c74124721892095ccab21f2105a08cc14102321ccc09543338c9612bc19946358a1a13aa1c9d1cd19b1095e1c987951fdd032e12b80ca8673095c19c455f84ae157a097c257025d148e12b92148753095c1d441eb84ae148a086c1eb021908ae12b822a802b0054086423784ae08da0c1c25703050fc61f8810c887f095c21f43e587ca0432021c043021918c612b8d8e8c53095c35e462384ae2b0a310c257215d187e12b8cae8c3b095c678460d84ae34322fdc257182117c612b8d068bdb095c4f945d184ae271a2e5c25726c916b612b93ba8b53095c3d945a584ae20b22cec2572265163e12b8cd287b70f6c086457b984a04322bad2bf021915c69d5810c87b30f6408643cd879a04321dac3b5021915be5fa810c87470e8c086456984ae30ca2b3c62902190e161c2810c85bf095c16f456584ae216a240c2570901158e12b92128ac3095c9fa40a384ae028a127c257049d156e12b88288ab3095c3fd455784ae3cda2aac2571cb9150e12b8d2884e3095c138453b84ae4ab2295c25725d514a612b93c68a3f095c6a4451d84ae4552102c2570409145e12b907a8a1b095c7e6450584ae2f2227fc257217513f68a3810c89f7095c50944f984ae2ada27bc257234513d612b86d289c3095c31144c184ae46a225cc257132112d612b93b88967095c8c744a984ae442a24bc25718c1123612b92788917095c960424984ae0922243c25720e11216449810c8907095c60f447d84ae345a23cc257223d11d612b900a88db095c8ba446784ae411a232c2572051118e12b8ff288bb095c85a445b84ae21c21a3c257068d115e12b863c88ab095c61f445384ae405a228c25711cd113e12b882a8893095c37f42c5858a043221cc6eb02190a36146810c85130a2408641dd84ae0772140c28102190a1e143810c8193032408642838506043213dc27b0219031e063810c838f071c08641d984ae0762170c25705c1093612b824c886f095c37e425384ae094a14bc2970219072e0e5810c83a7074c086428f851e043221ac2570ded10c660b810c88571a2c08644298de60432212c14521d5107e1938325006d1056021810d0ad2075a065ccf101960c5c055839e880f000412d825f1af510164ae80ab02990de630087d2867327d411b411780860434139801104da35ec05d8116840f0bc419741d588ce2c3208bd1b9120633443e88d0c8023010c0088ff30d06486c3b8900118220c343e6842f03aa010c086826d04f23d847358eeb085a05ec7b2811717d5075621780110f9a010c3418d0724361dc4800810d03aa3ad41378ea483ab00443e680430d06341c217921b061a30447f98043021a107c21681d5111638fc7418ea706fa0ce40d8886f10fa0de410f8207055a4fec74841d58086043420f826f1c863a1475b821902a20df419c81b120660de2041c0831d4a096c74b408384da098c79f401d81060074136825b1c79020e0ea826d04c6020a0eac88b04b60544740411786720df47d9883081070544773401d9c7e098c7314011885e010c61f80110cfe07640278821001e27bc08682c905be00da008c42f008604340ea8d070c82191420a842d0fea1fc40088405003a304c1d98b66803b010c0868d070c86217468b804b187e06cc005801d19e245d433b8407022e01e416e91d10105045e00581a3022e187200eccf10ff6429c00e44058086075468386430c82191420a885d1a2e1012211c2651e811016021810d0d52108c2028f728847096c1378f5a882b06cc3d78fbb0206034c21691ae83ab43440088043187e0434217842d03aa1ebc8488d9503af019c16441d5808610bc6c481928023010c9049215002210c421781928023010c0ea8011001e075c3228643241243443d78415060e1004705406780ce09b41378eb91d82154c74244158f5e010c6ba4037806e214a033c9d104f2397a01bc03700ce397a12ac7af04a9102e42f811702c61c22204c3b31461101e7c082651e9d10161328f468807))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec3e982110f821b0c16d8aba81a7000c069420b8d4235320ebcd2f004237ba061c0c300f506965d980711975030e2bf85890416128433c8007000611dc0eb80c30006001c2bf85890416128433c831904d608bc13f81a50395075e18c826b1a5e09fc0d281d7042109fe13f828904c6000218cc2cb0631082e003820b179601ec1b5c26b06330c640108d2e81e7008410d82011a4a03cc684431984d6008406142d19a4e05ec6b6420b8a8a082c164428b8516132c3e08e2085171f04697420b800e069423b821103ae030c00381a5038e010c01082e504d5075e7108d2f0072151c33484cb0042099c135827b0001069603d8211034a09e469741a5842209e4061cd010aa63472003c545000e0a2c06181a5008a082c259848d03ad0ad602181a8841715242a2820b0d061dea105c0c3008634e41058a7e834b0ad402181a4856b15fc2c484a10cf2030c1458007000615242a2837d00021dec91e81d6834b15fc2c484a10cf215242a2877b01860694369820b86360c646b841a5818615fc2c4849d0b1a3f640d085dd0b9a06943e9862f05690696061858d1fb215fc2c484a10506000410581a5044a25a42e0420b8bbe17742a4854b073e0e842068306834b01c42a485450a960c240d282d1041631dc1e8810507063582168c071075e0dac598428b8b1215fc14584a109f608bc0e5428b845a119c0e5c04305c9001e2c4857f000e072c4fb828708ce12820e5c0030a3e3f5c2c4857f0396128424e86790a8a15243bd85dd0b9a1f4c1af41cb9fae000c0d985490a8a21dc069800128820b440e5877b0bba15142e687d305160c8c69c8c7a85a3000c0698001036621dc7eb92dd05163f5c96e85dd0b9a1f4c191854505a10a2e2ee85cd0fa615146ae8de7285609ac1454323853a3552168c2d118f50a2e6f783231901000e001828b0a6e14c42ed85890b1617342bf847d09e619fc24384a1179617ec1be8091044600040928dcd0d4206a43f8871e890f121c11782e0890f19fc1be8001024a1b2c355856488fb000c14584e3090e11f41178cc50cd5121e14584e30096000c0d9854b0b1215fc25084890cd602ac2438028891308b41704487a52e34b2240c37d00010a8e6888d09054633f21bec26304b63442019c5371001000e14585370bb6173400184f3085200ca15ac07100f232f41e48c788067010c4004003851614dc25d84770366152c2c683f1056a021c7ec8043034e0a040008287051a177c2ee85450a9616242c5858d0b9a15fc903832b064a071c3e983a1069e000c7f3803319cd000e3348002869f379c67a80338432194a001c6c1069e237c471903f204a1104001803304860e0c670434f808618e4a1582d10c9d0ad6021828b0a6e06a2145c5db0b1217342bf84eb09da127424d84830519082e69b8b22831f09240214153885e054a0bec52d1455054e0a980430a3e0a2ca218043051e19fc0ee87d10f9a14aa0a9c1532886010a05ec0bd1461054e28f828b056a010c0c78153085a1f341cc80992432020e1be808282a7147c14582b5022e063c021828f0cfe5004364815309020bfc24381cd109e120c11284ab085a1fc43e68fff02fa01d61058074831f0a3c021832511760b248ae841e82fb0e641a7833103f2481436a8545023604543aa85b3278a12240be818f18d2052220fc41f051d0ad621680430df21474145851f0dd61bfc21782b48dff096c750872d1d390ad6021851f05161bf437c851d1d2a0ad475846fd84163a9a375c0430a3e1be428e944309021bac2308011044a0b3c5f246f98cfe1bae145851f085e0a3a36ac043013e02f235acd1104d23412145c6cb0a3e0a2c33f86730cf618d621785bd808622f43cd8e8a8a570a3c02191f300a6013c160c03705910266160825b0131147ea20804289571b5402143218642403c6f0825b1b810c86000825b1bbd097e2468634841709b412d8e988387046ca2e4041885e010c14786f900821f34a2184e3110212a436386230dfa09c42038d790ac613e432f8fab1e121cdc395825e808310bc0218407051e35e437c86d90dfa0394190944109c6139c0a782c900821b7466086730dda3e7c784879f03860cd4080815b271a127c43f8742808310bc021828f2882138c2738041009212ac19a82b30416354c35a92e50d2a26ea105c42f00863c249d6938d04150c8607281a2847b1bf4807856928021f245fd40e580861be4217828f0dfa101c6bc87f50fe6510c31184e71bea08f478492e50a56147c0549385085a187416480e50dd61d6c7af423d8642010c217828f0dfa1fd4a2184e3033e139c44086230fe6101c6bc86a30e6e1cac11e886d0b6e16f431080a91fbe097e786825f1e2d0c86021842f051e1fd4a2184e3033e139c6fa83211e1218742ac86fb268e439c19a849f04151bf63e884e928851bee1868f2320de0aca37cc42f02991456289851508de1c6a37bc7af01951bae46d86eb1d8e097c767466587961992379ca4705e51bc60118b848dbf1b7c2978ae1079628c2377c68d0a391bae56b8a4a8dd30c9495e460b8c1628c2371c0111b990c8602187f50c460c8236fcac7079628a236ed441198213a40548f9f0f9215a236dc67f009e076236ac7f52885093626084e101aa0932369cd3716fd1b36365868a8d7f0b7c00793c88d7b2e141e58c828d67) (ReplayFast.packedGroup 6 0xcac19280390086071c01e80a5014200ec6ed8dd3285602742658d11050200041d08383194e30541e7835d0012221204eccb300e22eb201dc007006a0cac05280a10db2177c2e6803b0186086c10c820104ee125c34a809d0f8233ea061c03b014a02840038039038e010c01a83250656000c2ef85dd0a8a109c60d828b050200041d08c1d181a0e0c702403b8006001c01a83250072071c05280a1008600ec1408001018630840388b688187010c10d8219084e32cc05f8df71bf6338426284991bf100ee21386d91966308410d82190186347470d8ce7093200ea061c4c5099634846928499199502fe02185df0bba08fc1c183a1037502962ee8007006a0c9401c832b0b9a1f4c14181b3007a071c052858b0b1a0d5400080430186016405f805e8187010c2c4857f094202fe0ad8202814b1774003803500720cac2e687d30366152416285890afe1a5406140a1807a001c01c81c7008600d4192832b0a8a162c2c680a506aa028400082831c76379c2138c1d043608647168b6319e902860038035064a029419b803d0072074c195830d000602fc6f78dd31bce1d141c1828d05d6344425280a110ca090c35c86f4817f17742ef8007006a0c9411f83a1014a00e40e3832b017d030e250815b177d02fe2c5858d06aa010c2a28427017e38140618dfb04363072061c58b0b1a0d5434a880f063102fe21380430a8a0e0c1448ca719461d6c71a84931c75029601e80070072010c01a83250656177c2ee8545017e00041d080a5051a38ec6f38dff084e0e0c4b940bf807a001c01c81c7008600d419282831bce37fc21380bf03fa36aa05fc5890afe336c5dc84a0814b06cc0018007006a0c9401c81c7007a029411f81f10b1215fc66d84a1253603ba052c5dd0bbe08fc1d08043014a030c05f8652814b08fc0f8804300b2017c24c80c30532029468440c38bba177c11f83a1014f374ca178383159e2e2a052c5dd0bbe08fc1d084270532366c6d08da30706131c650405f8086017c2ee85df047e0e841c180a500e2109ca178b8a814b3034642942f0676086466b405f9ba60aac6cd403d800e00e40e381ca8073001c01a8325065616242bf805f00fa12845e5803904f2001c01a832b064a017c01e807d8cf20eda01ec007006a0cac1074039800e00d419585dd0b9a1f4c02f8039064a000c2c5858d1a2a349c01e800110460d54684833b0481017e01c803500be1b6c03dc0631a4e09bc688405f8b1615fc003803500be1624250803906fa000402780030a96073c94b8223012a0a8c03181a50249018e13682791bcd017e003803906fa000401a83250656013c00185df0bba176c2a485450a9616242e6857f090619e4047849d247a1f4c090835f033e2c6421680a68073000ca204035800e000c2ef85dd0b12162c2c6857f00f61a0c19380c3006a12847ec803900be034c4fb85f100020e843358dd3044a054c285838306aa07bc598405f8072030c001805f1a220df413c8001247a379a02fc57f0b1200d4250822f05c200e201ec26504c6349a01cc0430b1a00d47ec857f0b12450c24e40358186001c03d8327061a177c2ee8035179635746ed8dd3007a00e40e38283051a00041d08d11070605ec03e403980f6030c01a8bcb0d06000c2c4858b0bf6120c1118d970a3a37ac35081250562000201ac0c300f61a0c01a82051bce19ac13c80d31a2100d6061800700f60c9c186800308ee010c0e38039000209ec0698d5d1bb6374c6f38d1102f600d4265854716c22e8c44d8371106a4fc201cc477000e01ec06181c7064e0c340d985df0bba14fc0d7823f074200e494688771aba33246ed8dd31bce3504078803d08660e0c33480a527fa218c4399025101606c417784430882018c02f833d0e9215442a784bf0afa05e403e40398bba177c11f83a1008611dc01c8d15070632da03ec043042100e62ef85dd047e0e84021830d014200e46b38e1d1bee05ec01a86c10706090c5cc8b5b10c60dc403e40398bbe177411f83a100860c3401c815105a235b46ff838304232e645ad837106ba4fc4004883082a300e433484cb04ce151a061c00700f60c9c2ef85dd0596030c0a880010742084413f8667038e0a7424c800700020b2c3338043064e000c16d83831bee37fc6fc84c5084e2aca16dc00700020b2c33380430bba177c19383a1084e2a8214ec2cb04fe199c0d9887705b60a746a542db85b60c6614e8d4485b7010c1c18289884e086c606427f84b60a32108c5dd0bbe001c03d832702a20e8400080c300420b2c00185450b16163468a8d0103260df41c1842702a6071c6518b99181a0414079821b16620d546928087110d05460618007004201ec34180030b12162c06981511a4e0494141922f0bf6088c0d2c51d0d4105462a485890afe054424d808f0e5234aa0a8c4990e663492061c0070042000c2ef85dd0bb616342e68fd90186034c680865d0432109c0a8923d1a4e09bc02181c71611030e2bf8589093a16347ec800104b6010c8a1407b834a01ec06180d3000237bc003825b038e010c6b8858d042233ec7ec821902a2109c5844211834a01ec06180d3000237bc0d9887706450696061800328820a1a03dc0c3000601ec1359441008617742a285cd051a1f4c6f387c1034901ee06180d30002001c00185dd0b9a096c021828d038e)) (q (ReplayFast.packedGroup 6 0x1a540cb8d4d068a337a01cc5df0bba15242a585890b16163403b8191006b0d5c1cf830a8067000c0048455005e0a042a2915d0366152c1f880430d0a177c2c6842110ee01a40438fc300fa0082017c0030012115402180070f7a151401c402d800611540e540218b12162c1054009800e1ef4001854522ba16242bf8021001208bc116802c8013002400180530a8a45740d985db0a961734019803500b600bc11d8491011213c40558028805f00bc01ac0330042002400387bd000615148ae8685036615240e3877d006a08ec2478d3918f637bc71d87351c5500d62ed854b0b9a124404483f109e100ce01080070f7a000c2a2915d0d0a06cc2a484db0066071c21c877d061e34e463d8def1c6a1cdc71540338006001c3de8dcd00b5008621780430006002400387bd00a615148ae81b30bb6152c2e6805b004208ec2488089005202ac6e684f08043001c04986e100c6379a004c545000645742c4857f0442089411184210946136c004807b008500262a2800322ba16242bf82250446128c29b9343000f0024003802f00420712017c00308aa024c11780a50076379a010c0030a8a49248ae8685036615242c5858d008600d4214877b20020cac0e38fd92166353434a83550405001e004800300a615148ae81b30bb6152c2c4858b0b1a15fc03f84a3000e0084021842908fe0fc406383f9010e15b40358202804316242bf84a3000615148ae86850bb61734102805b198a1f3427840078b1215fc03f84a30012000c2a2915d0d0a06cc2ed85490b1617340038455040a088c02d8cc5070e13c415f82710d41001e00480030d0a15242a2877d248201fc01781c7000e371466280010066378c05f8dfa800f002400186850a9215143be832b0bbe457403f802f248217742ed85cd09e20a0c00083a1000e008401e8d24800f35746888dd302f6001a03fc0090a8a000c8ae85370922163403f832b1fb20ad4001854522ba137429b84db112a01ea03fc0030a961b3c001850d008615148ae8537092216347ec81a880fb0684a038196807b008439b8d20806700cc39987371c4900ce6ef87311bcd00be2a2915d0bb616242e6857f08f60a1c278402d8066128a004c07f001200bc016807d0bba17343e9803d00861514001915d0366176c2a5849109e221dc14383f11252021c81682f10bba17343e9865b014101fe016807d0bba17343e9803d0842030a01ec0030a8a457434285890afe01fc01e866a80ff331403d842f015d01f601780090a8a000c2c4857f08f601f4286805b05e2092203ec0030a8a45740178009036617742a4858d008610ac1d1807d038e0a8487d80c480fb1514001915d0bba10ac02185890afe00b46e2847b001240b419281d701a60272016c02f00121514001915d0bba15242a585890afe492403e86e906124c1c016847b0126010c21581c70cb601fa049c5890a8a15fc001847b08aa016c3558124805b0024017807d0006097467b802c80ff142c58b8af8805b000c12e89f70cd6010c2bf854b00121524017807d0612151492486e9260e173424781c70bba1f4c03f868f005a37bc33b864680ff071c3df407d80061514029915d0bba0bc4286902d008610ac01a83630ff100be00493b5064a01f40178545000616349248fd9038e010c101403585020a0c12e402f80124ed4192858d0006151403e92491fb2123c2a4915d0d0a11dc0d985dd08aa07dc112830f0d5608bc35c8103005e016c092803480b71514000866b1b8a0df2017c5451aba37bc6cb8cdd0a1606b402d802f00fe2cbc4b88b4310361d7c3ac81e10c7d01f600493b5064a000c2c6807d08aa4c0c04981b3000615148ae8053276a0c9422a858d2606152c2a4830b0bbe17742c4858b0b9a15fc3e982cd08f6371426d837d09460fe400082230716025435081970c3e1fc40d040938a8a1c141648093020a285a03ec009276a1514001915d0bba010c21581c70cee324c1b28c2080131514001915d00fa177421580430012034e16a8aba8187010c2a28003007345742ed85cd007101f6004807d014b09bc031407d80061434198845500120b2c029854522ba152c2c4857f1b8a136c1be8001024a1aac25180910241018e00184550596014c2a2915d0d0a06cc2a4854b0afe19ac0318d2709ba02ac01483f9006b023c0164009800615142c4857f006a002428680a508f601f410740a5800600d400484550a8a37bc6f38dc506fa000409286ab013900262a2915d0bbe1774021842b014a37bc6e98de706360a0c00083a1070631c465383cf038e221460a835d001102962a285890afe11ec143825d041d00d62ee85cd0db21f4c2a2800322ba1a142c4857f006a143401d807d007b08142518537085e200201dc00308aa1b64029854522ba1a140d985490a9615fc33580631a2213740558ddf00520fe404787271bd500d62ee85cd0db21f4c2ef803d006a09ec1d0803b0662042a01dc6d9007a151400180530a9600ec093403d808617742e687d30006177c01e8dd301420974140800107420e0c65340a19bde02763cd8de2807b010c2ee85cd0fa61514001915d0bb60a1c13d856f100100ee0e380430db20b9401ac071008617742e687d30a8a000c8ae85db1ba600d401cc03309e100d62ef85dd050200041d0800787062e7a001c5df0bba000c003830d006a) (ReplayFast.packedGroup 6 0x16e72a821500b5030e7d08436817f0d846c2408b82d2022a05bc72d1f0902ce05987310e563cba059cf2b0e4a3cb2052c3690149022e1b4808a814f425c29240a586de2bca050c0a11dde0c7c78e40a1862a0c4c770409d8c1601c432440918b0a0ce2046cb3107e62cfa023c76d0ece011c15f408b86b62e32044cd3f107e507a043c2d9002501f697a85e680ef138ca21406f9da63e1415e8f3880d316642c286210b3a058202ec2970306143ca20405184d20a4200ac5fd0592021c0448ab080271ffc004c7f9001200541644009944e0024548802f00ba2902004c051157a00bc5208a270012004c53f81372155002655e87850a9a289c55886a700de291c00440138b6e289c0178a4102ca01a455a8015059216843fc801300ee2f747e190db01764b4421d84c911b101de3fc8013002a0b240348ab508d214d4513802f1482059404685b7157a2acc4cd809114ae1aa42d087850c1e0ff4486870f200a2dbc16988f911d6245439d879d097a1d5c4c5879f06f101a6513802f148205941eb8abc80271f342db8abd002601443c2902f144e00bc520816500ba2a44046889900ee2ad429a846925de01a4973849b012240aa03bc591157901a609e85b70a6a11a47e0916f25de4b9c24d80b301160244358405d80ba2af2009c02f1482289c02885b70c262af421486e70f92004c548878b0e021c349c28ab48027251409e834d21d6000c1038d588013289c0178a4102ca0b242fb85a10a822af43078ab10d4e01a45508a2f001243d46e48757094e15e4450883b0b3e2acc0098077076610a203bc6010c5e44da009c6010dda18bc009916509d602ec81b8b2102fd01a65138abd0f0a01bc30082f100d21dbc2b392251f76081c36d833080d32af430980510b7204f4513878500de0bc403b86010c5e01a203bc79503f60d5434a869b0e1e38c2034c02f14821abc034406f859217dc53f83e3021226fa034c7af15621a9c16485a1157a1e144a280770f3a1d5c7dd81030db22acc21e8680802b014455e8785005e290451389450bfa1fe48178a7f078a0ebc55087af021a18bc03780b7008e03fc49582c5002a3eec3ab8069156216ac353879d00ef19b455e40698bfa16e430980690d4a04a40c9927308c24c1404886cf093d01be3fc8051205e4c3a035c3fd03110146017802d14822af43c28a99144d00be327819b00a22a84017806a80a3193c02880771522066c0e08c8880a300bc55e8a2700a20b243278abb03365134016402f805e193a028c64f00a22af4017c02f00dd01460288a910c9e0d9c03e802c80a3193c2fe8a27028a02745508171212e10340508a7f078a0f2455d80510ece1ebc086825707b5027651380df013a0292017c64f144e01dc54887ef06de29fc5ed802e81431f5404e87f880d700b455e8a2701be0dec3fc809d059201ac48a80a0814b289c1bd802e8143137c88e409d8ee20142049c02f144d021e2db875b0f1217d409a861106ce00b41b28a570c4e021a044c601157617fc99c8ab2810f168404888150d4626fc8bf8101087631f203bc0770c9d01fe1b3802c80fb2a44513819b00ba2902028c605144e193c2d8805101be32dc3d780771522066c206846a80ef0d9c037c19b00590146513864f00de3e8c222811b005a014465b834b1aa10146222811b005a045403b8e65156617e44a28df500a216c42a287d502ce14841b38ab515220fb429a8a47084a3efc3e486ef07b101de7328ab30bf225142228df500a218147dd87d3154217840b380df0a42045455a83ed1f7901be32784450c0a289c558806f1f762a8406f811b005a0ddc52b83b30c0a1f4c3d685e11f7625142228df500a21f5408a81c70d3a137c16583c322122ad428d83ed0a2901be2228df500a215148c384d30852384c6ac406b9faa204c3d281670c1e050ca0f8d3f0b462acc1d980bb0eae10ec27e40698bfa4d7c2d8854501a2184c29b865f088e3994089815b02aa127c1a8866f0cea12c418884cc80c7011c3bd405f8f5e13d202dc209043e393202cc091047100fe7cf863a807b00f46b0831f1afd00f618a83131aad00be038802e80771ad413682731af500d601a869c807322ac28140358da21b140a64033968201c459d402f941e32da016c02d008600bc50b83cb13f900be016802f0fe22862017c02f13fe27f40388a0b0fea2854005938a805f27f4038807914161fd450a402d9ab6282a004c16b0f4a43fc92f40078a8a152c0cc81208007000c0298033103e000c019854522ba06cc00484550a9200bc1d180531a1e371402180070f7a177c2ee854b0b1600b4034869b00524e149d487f907fe1fb2016c003001240b40168545005e371422a85df0066343c0008043000e1ef42ee858b0b1a00d41d08355014e03cc32940358b161514001915d0366002422a8549005e0e8c01984950b121a846878043000e1ef42ef85dd0a9616343fc87e7006900ce0048003005e343c000854522ba06cc22a85490746136c016902d0086001c3de85890b1a15fc25180590d2a00cc7ec91b304060bc432d803e8067162c2c6832506aa017a017c0030a8a00cc924800908aa00bc140800122ba06cc2a583f1005a40b402180070f7a014c34285df0bba071401c940f064a0e841a7942b100e0a6424b40398bbe15142a5858d02420684198803900de))) (q (q (ReplayFast.packedGroup 6 0x3ec4448417187a0684088816f82ca055e38f8a97125e1b4a08fc0f90a96010c28287a914e6069c0218c3d082606a4088865501ef1b4c69b807918f1039ea34812081831fbc3b787cd0ee2030438f80c9018e1f1c303832901ee055c1bf811f24564d1c073866301f2105c0cb81a0823f031c08883f108e602140f4862f0336047c8834157a5b6056c34840f781ee04841b6815725b505463b88151027a1a4419f415185ca05441aa879506fe24940b2c071002505460da81e706fd053e5d5807100f20f7c328414394ae01c450e412d976e2bec005812c826f04dc03883cb157504de038802f0d650496091802d034601e415383671535048e0168a310352002c1b38a2281bf118c09180df051d02ae6bc84070ac502a605580a91af2101c5fd41238f9a118c6a79443095235e420384e90d8e158a08fd44b095a03a2087c3c5078e2ed204ac1b70a22043c238809480fb182403e4117858e03a40bb908e822b047c0a781268227193432282ff085503be70981a080a319ec06940178fea010c028858f0bfa005c02ec19d008610bc317842d00b901460cf81230592067400b8043085e18bc3fa862b085a1de4028805d80820124077805d01a71b2c21a40518086077427b80511b9a14aa00bc043002e163c33f8683085e18bc315819f0592048c0284017822619ec0a986730cfa1bb42ff80430c5e0124216819d033e3c8c02080d301de13b4310938d002d044e021842f0c5e0124315842d029a0436077805c802f005c510410b9a6e29fa084c0af051d041e35d8f58820b48a416e40f38f360a943928f7c81df2c2c22940e580860f2c0e840c38086012c660922d06610266025867f0db9014628680670096028ca2080ad04bd007602880fd0092007402581b9015200a430e804280a30074021804902a601442df84e924fe139c7eb867f085e0264178838f01ca0b24061823c81cb184c021800b08122aaa04cc01d008601240a980510b7e13a493f84e70cfe10bc1648d4f018608f430986170131030e000825b04d5026604c87f7085a012400e804b0cfe06e402186f703464e4430c823c81331fdc00e8049198a010c025815300a216fc27484d71fae27bc0dc842f0f920c741b68161085a066411880cb0816026200ec0430092030c35f801d0fa2010c02485bf018603940a987c900221fd4028842f039a03bc08280f30592041c1b584ce820f010c2608458820b134c26d8fa10eaa000c8b240ef808616fc30c85930f4e0b2407790372606068a077c0ef04da340c69885531a3d03be6af8df10aa63772061c043085a10bc03a804902a6014400e8481109e1b9c3e487f10fa21fd433f852b091a030c7d080fd01de041417a800b05e605bc4194105808601d408281f900f21ab414f4105808601d4081c40b034503be021842f090200743e4884f02a6012402887d10a5612340618fa109b6134c2df87f50372095418b81a30ce242848b240c3808603cc20f82c8803b10b40218049003a030c07782f10fee06740cf80ff8cca1f5a061c0430846157c3638500803b0124077842f008603fc029815309ca0c9402881b90846157c2e886231b9a1b1c4278481018603f4185831702e200743f991730b0a39cc81b867103450076021842f0902213c3fb8797033e18b447b801c80eb01d437e401d803a00b207fc04902a603bc07983250086014421782c91b9a00da079c60313e103be0a980490086014424694470916143421782c10d7e010a028c4630e9e0c9c3e693bd0a1a0942024c42f00860124028828f052e037e36587cd09510146021944100921d3c0dc842f008601440a68d8d04ea02ac0778397072a336425780de81df10bc02882290299037e32185e70666180c3ba405180921d3c21780430f9a19ec2748051071e35e42038559061615a41c78041033a010c13887cd085a179428087f680a3010c02880e502e20102028c0490f9a10b402193cf095101260288153085e010c06f85450c0610b4077861901e60a3c273927f0092158c729846d0bca4432079c0ef085a01440a980df0c06010c07280f31ca6161c08440ef81be014402080ef01e7010c07281530c06151421784e709a633542f38397031d03be020804301e6037c02881530c06394c2c0804300821b2c2a2824e81bf03bc06f805102a606e4217804301fe1b2c6a78105066a48b4330853b07020e5c17c82f10b7a15540818695046a045c08581d5013e041c5ac410b85ae3a22082c42f00860b2409182b30216002c5c28b25020a0f541dd410b8762027c1cd41098a52065a07fc0ef01be01440a9842f0086010414784e909ae1bec2ac9347066a0c0c0058a8881df01440a9842f008603bc3e884e9051e1b2c078c5550c6903be217804301de0a3c07880f3872e1382078c05101de10bc14786cb0086335401d824e81df01446a78199008103962f285d90bbe174c1ca855681bf1fd4021805102a617fc0ce862f01ca1b2c21a867d0d9a034e055911280a310bc14b804300a21014303944080a310bc0a680d307160e541cb82970156010c2ce842f008609d46c6829705660cd406f85cf0a2e15ac1648a8b0dc227443ad805081bf0cd41598043085e09d46c685e70c56037c217814d052e02ac02185590c51037e021800b0d79034e2178246816f2de405b87330e523e0a05bc0b71f01) (ReplayFast.packedGroup 6 0xae00b83b318e631bc00580790b4e319c64c8bd2804f009c0108017000a181c3e6842f003a01043e4828f015216748e9927f0199009e01087cd003a3c8a010c2950009006e3f886b30032053400287a90c0e1fbc3e680f7051e02ac1594019815e001602184290252053406380c9004a0064002801b0fde1ea421581a7035204e401080d1005614043c98169004e4734172871d138221d40828a728057010c07b93dd029e00c2010c7a90086181c010832d135e4e4407e8cce804304cc1fa82e48037009400d833500860acc085401b803200942148129018e010c30387c7003600843ff819b259a503c08b402180661dc413e830d003610a401581f70eae006401281290176010c01e82c9008e0cb40dc8020808f2a540468d3f011222b42e3816719d635cc65440218f8e001400c842902520324063804309761ef4010403d806609f4186801b085200ac0fb87c7000a006401281290192031c02184bb0f7a0f9c343832d0043011c01e8021174e4dc2010c6071c1a00840d0403d8c0e360401e40478c0e000401ec1170043062c8478333187a0082019c01b0f8e006401280430c0e042c07580c5203a06840c5908f27d1006e0128043003600f4023801b803610a40158005003200940948043037200cc3b887ff034203240638faf07c20fc44d7862f12521adc65840338e9e4f7405381a080370064021801b0216004c1d28cb68037181c214812901921f1c0a6802500320014015805703720db4063804309761ef43b8930322d21ffc86d819b0b721c7c0b086d70c5e08cc113802101da18dc01980b3213e01bc00d8f5280af0cb4021803d81d6042a010c74f004100ce7928f4f1f0200cc778403180623b7c18a8f1a80630c7c77640278c8219340314021861640743b786f280370984471901f19de3be477980310356392c0ff80971dc9001600c8025085204a40a680430c0e12ec3de8021061a09f401380050fde1ea420987e705ca07dc19689af272205b453985e709a24fa426a809d00363b0c76b8ecd1d8a2e9c460401b8b5e006c6998f2c803706fc42b881700363d5c15b8f928037098408386e4800b009c214814d0252009400c80210a0a0634002827d0d0e0cb419a876f0f8e10a402182e5082e04ac1a28349070a0fc4a038929003645c41198c50804f00640218026804300640218021004f42140d340218c3200640128429025205340218005031a00843f787a908261f9c07b842b27ba185401e809d09a20282010c04302161ffc0cd81650149006e36b801b069a00844468026803310a4094801900ae033c3b887af019210a4021886707320f941cf85df0bc605c4077805b0102459c65840578032010c02b82f100e6068469d802e80e7010c03992b103361ffa039c01900ae1ebc1c68043034e1fbc60440578032011e012832c80672e9c677402788e6166c03986a0803310a4094802702e61ebc021839f01a2032400c866305f6011c01992b103361412019c7af004e034421481290192006433182fb00861702013c0cf0086009c0d080cf004e10a409480d107e200940a6804300ae00cc2dc81a680b718bc0d34057819e009c3d7934f0086011e359841a80674e6c17240278f5e05c43124025885204a40648025004e186401980d1024e41b49ef8057019e05c41998889008e46ea02bc0330852010c0138129004a015c07b80c9024e41b41b4804301ee016c3ff80790086022a02dc04301ee18f41d78ba480af066c8364033804e009421481290066015c1f880c7019204fc0cd80e70242033c1978113196a0f341e9830480af10a40198027004a04a406486890336039a019c027004a040421481290192031c05d804300661d5c3b8876f0ed20ca428285ef2292015c1f880b9013a016c05f863d19722e940b385f70b423f3c60540bfa0920b2202dc05b017d02e6070830124d5016e447941880af006c4ce8079111e261a019c043222a10aa013c0270086069a013c025085204a4064814d0086184c3f78027019e039c0a585b900b613743678633061a0ca423b815502b622241cc85df000a19bc7e180b9036a00cc02c80568067195c38c81b5008609640fb81e500663b1c72381e31d9500ce5a0803302b102e6063804307e2112c9df90c080b710a409480c9004a009c06780e70f5e181c31784eb196212bc4448d6523760ca4023812680af016c05c402b808610a4172814c804f010c21487ef004a04a40a6860705ca106401580e90e3e015c0d0815b0182009c0ab810b00e207cc49740c18f5603043e38484818306e4918818107e1015e21481290856130c01287ef029a00ac021816f085204a406480250856130c06387ef029a00ac38f86d701d2010c20c82e50ace1bcc3b481ed01820efc0da81e5055d00ae02182e503ee10a43f78419018e4f940648533095a436c9e681a10e461a340a5815b01f210ac53986cf0c66130c015830d08ee3ef40f680e319c6360402b819481f31eb43e382f3060a0cbc791810a804b10a409480c9018e0064012854b01f2047c30987ef0666044429984ad11ae1f1c0a880e30a2905463f7819b0f5614cc3168151180a11bc15f841d0cc10546346871b0d2e0fea088c11101f200942a5811f0c260ccc02187ef01f605bc21487ef008604a40a682e50192031c0a884848223010c08f87ef01f2)) (q (ReplayFast.packedGroup 6 0xec180853880770c9c192844d0a7900ce217801d0326010c2608479001a0004193832505f206cc00f82130602144c0e78583087d00ae2168001085e00740c983970fee010c006832705e200ac01d8033248a008400c827904da202201dc043000e00841548eaf0f823aca019c04304da010c010801904f20aec79a402b800210bc00e8193072e0e543fb8617008601ec26085e7085a1fb42ca802b0a221464217801d032602c42cc8585001a0c9c192800105ee06cc021841508aa014c26c83ed0c12085c0d1402b8fee10b4000842f003a064c1cb87ed0f2216140068327064a0be40d9841500561a1415f402b803a10b4000842f03260e5c3fb87ed0b0a003419283270c2e1054029804308aa0e5403d84c10bce166417882f70c86092c01580210076117c98180328077166419281b3042e00ce382803304da05ec7754033800e0aa4757402b8002003417b842f003a064c12581b3085a0e5c3fb87ed0b0a0c941938415008611542cc82f1004200ac000842f003a064c12585850fee185c1cb83950086003403d842d064e0c9420a807d09b21c9c00f402b9ce6085c12083670e410086021802112fa09bc75f402184f209b47bc400d885e0084015800d021e010a006c02b001a0184164402b801a008402180db07962882006c00d008600ac2168193004200cc01e800b007500f608786bc807700040158193001a0e5c21680210086143422784150b0a161c2da87f70fda11e489381a2806700041cb80430a1a013c2e585ad08c603ec45a86450cf21fac08a819902ba3e6c9d1800b27820a148ab93ef0dbe0472006c043085a0084000908d0b52003402793e71169003611b87bb0b6607ac286856b096645e4006804503e900ae01080430a1a054c24585d104a100860008043004210b400e86bf0731008600880010086064c010817521a200ac1c940318526027c201402ba1a212cc022800d0ba61ebc25a819307220e542ec807b0ab601543dd824f0c9607d2010c19300021ebc021850d004210041ce802b26ea008a015c6050456156a011c04305924004033402180021ebc021850d085a0e742278fbb0c0a0b249ba8066803f007c13c82e8803f3dbc1368ebc803309e41368f64800f3a9c1378eb68003000407281468003006421780010086004400384510042112447a81cf039a008c2a1802718ae007c02f4027808642443e982c91cb2019a011c02100461fc4216842f0002010c1f583b303f1008600080190086001c22890d100221fc4216842f001600840e6802b004e20cc1f5402b8016008402185430055008601086f08057002c00080190086001c22890d10fe20044216842f039e0734192802700564f0c67f8833016d00ae02184ef0055008e0118aaa8057105472c8e670972068a013c043028a065c1d4846d0325008e51280010032010c00387f1001601e404f84490b4a424406c879f1186231c1b38ceb191641fc5fb4007800e0064021803b000e010c1d98aaa800f008c518842f0002010c216802b07d6002c5128019009e1fc40188033198a169c00381c9208617a4013403380160bf2018c00b05fa0664096402b80161fc40fc40238fe20084011800b006207e4021809f006600aa018c023003200840008043006200ee03c809f0b4a068a019c771066100c600587f1144a00c45c48b9706621dc41648fa5118e0d9c8048afb22b206645aa4031944a010c217842d07d600cc2a18030806717a46764031808610b4217807b004f00c402140238fe210b421780210002010c0118a25170a2edc19887a50f0a1d5c3e787710f8e009c164819300f6168422983f319e62fdc2f38917016a229c129879d0d4602da011c043085e000401087f100460cc4013807b0f9e10b40c98031106618641264031832633cc12640278086150c3e387cf0fe210b42178001008619ac1f588330c3200fa00cc42f048e00060218019085e00740188001004d00c607580df1e45008602183ad078a289200cc0190042009e0a980270062139c27487f70086108c363855f085a1fb404884f88063010c217801d0cfe034c0184027808619fc0698027008610bc00e8031885a01d402180e5037a020c51240278086108c33f80d30abe0074217815309ee01dc2748027066204bc9cb80310ae60c82018c0e5037a2ed42938bae80430074217801900861744010832f048a2a2a010c67b01be0cb43bb401982a6010c303842f0f920004002838f0a76114c01d8cd501a900063e686890fe20074216842f02a61bb437380430022063c00081990032009c0108074804f066430c801d008613dc0618545013100860108079144a07241f7812c80431a7c0e483ef081d00660a2859706a61e3c15f4001831e1f243e6801d085a10bc3f880010032002c419400182a6181c376804300ea13dc0008331004233e42b180428043096c6eb40198f9a1fc40a9804310be006404f8021288e1232010c7f1020500660b18a2480030004021860707d601d46dd801d0f9a1f242b18330800b00140048019003a076a00cc021000b001408480190f921f3400480050c0e02bc055927f0535006600c814c803712b49d940098012009c00d80050c0e00cc3e687c9006200f40438897116100f6055828e806700c40a64009804e002400d87fe8013009c00d8d37001100c60028027015d) (q (ReplayFast.packedGroup 6 0x243f780348013000c0028013009200c40198001038e00e4010803707ee1e2409a90df108a21ec173834303be002417c88a722961ed401e8613002a14243ce85a10b560b2400e85452876016418784b726be020401440098d461a9c02c801c800b000c0028af100890016002802700e2002451a8003074a34dc1d58a331f1a246c41e8917114624544418785074e1e941ee816b013600b481782c90a8216841b98185030e00442bc81c7001628bc3ab8575090a0b9c1c4823f004a28ac17685f30b3e28b497c801c8017003459d4009800a009c038800307561fbc519400580e2002c51a83611446002401d80051466003c1e08d3700320dcc00840198cb2040408d8be0800b002401d804500e20d84511800b146a000c3d7800505b20ee469b902f0f0a0dcc16480110b422974486802b11f223ac516800d0e761e7436c801e801b1a8c35385c50039001601d813d008a01c41b48d37148e40bc8a582f10af60b242b383730b4224341da8011115a071c21880050be628aa005c071001234f403880030fde13fc0118a3280132bc400140078fde000e0068007004201c45188003004e048c01f8411256204e40048a2306c20082004c23f01ae01c430b879326161c0428380430096231c43490d70585000e01080711462249400d837b00161ea400c85bb009a05a402082c90e02013c305817d005e3f0c38b8715069a000c6178008809f17ac2d3807123622334477935100224c140808043111e1e6c098404d9a860082025c9491f4a007472282c88003000409b40498002331a023c0010125005600080148027000400940458002327a021c00117510106000820c807f00045c0403d8002251201dc001034100e60008a90806f0004520403580022aea019c001144d00c60008a7e805f1e4c0a290e4805701ac2e380dd00d61d1c2c885c3108e15dc01c401b80022004000802f0fde006c0388a308037000401587ef00360dec00e83a7074a34dc353852f059246c446688ef1a86083438090d50e724d4416586d90022071c01a402b805601c43f787a9003600741d28d37205e424436c803106ea2bda018c52f0b560b540a0402b8d4e007200dc01b0fde00c401583e9004100c6013802117b634e200dc02b004201c400d8bb5033634d2015c0010042186c013801d00e21a9c29792471752233447783610e7e4c9c0e44027800232da00dc001196e006c0cd80211a762f6c011c3bd1a6d0086000802e803f1d5c1bc401d8002325200dc0012685006600081a8802f000452b40118002050a007c00100260ef4519400d80021ffa005c0011001001e0d380018086001c216804900161fd40008399238a02d416f800b0fea00040038049085a47148f18399016a1ebc8e987f1085e010c14b8f0f030651042ce862116e60cb4075881d0061002e0218007009210bc216800b002e18ac317805d033a0cbc33d810d0081002e0218007009210b400087f707321ed42f7839d034602d4005806908ae1fb2005c00700920004021842f085a0e6414b86cb00a203c2003c043000e1154006800b13de028ca2080ad0bfe18bc275400b801a010c00384550ac20b24008800b003211540c986db09f200da005c00d033e010c00384550ac200446e682e10592010c22a800f00ce013c91681d90c86002a007c01100861a0c94781d9001e002a006c007001a010c22a80110002006c013801d0dc610bc21687f700f642342f7896b0346070c66c8643251e117200ec001085a0e6200dc001000e00440d980430096331430e842d05721fda00cc043000e0b82006c043002e148c006400b8d16064a003c42d000e010c000819d033e1fcc3fa80fe800f002c1ac81cf0032001c02581b3008611b4662861d0ab2510406583990bba175c171801d003e10bc0cf819d0c5e18b40a4801b0d261c7c08c401f8086001c02581b30dee00643fb400b800e012c0d98043002e13dc3228cc50ab20e6437b8307001600f200cc007009606cc02187b50195001e21781b30086006430b87f10fe6008c000800d0732423458585ef0f6a07346e681a3073a219c03d800702ea0c5c015813b117e007c01084f3206e19c4247863108c600ec7f482cf01e60ab2010c00d027622fc217800106b2008c29e85c90ce216ec8ab8101044a0b240218033013e1194447401f836613c400f915d06a203d200cc03f0042067c3fa801901fe010a01fc42f007e064c00e8398807f00843fa8dcd000e005c1ac8019009900ee0ae93a302aa1572019c5ed017a3a4c75a8341153500660ce8020800f10bc0218019000d00ae04281a280431fdc013800d0366000402187af0fe200440e781cd06b210bc2168399211a2c2c8e288670bbe176418b80330076183412787d30042192c54b889f005500ee0ba84748067003400881cd03660004013842d238a0c5c0ba85d90bbe1fc43d78867161642341cc842f06b2073c021860d049e11d43e990910c96027c44f802b16ea0082015c09508e21464036845b00ca087411d4027801a0004011842f002207340e783250f5e0c9c00e802680470004217801d03260e5c021800d00f60c9417882f903661fdc30b802b0da20d1c3f1824f0066180c01184550d0a0afc04786990476057c0924033885e00740c9804300561fdc03d86170da200041cb824f001a0be40d986090066) (ReplayFast.packedGroup 2 0x28003006a00cc00083c90061000600280210076000c0008005002642040234003800a001c0094001800a00e403f80050072000c0008365002d000e002800300261fbc0234001800a01240188039002600cc01080370002437c4218fd5001212142b887570202046c16485f70ba9002600280130006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33713 : (runProg 6 (evenMask 217) (s33713,get4 s33713 0) p33713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h30 h56 h60 h64 h72 h78 h80 h87 h94 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z994 28),(R (R Z4735 u8 8) u72 72),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1599,Z5350,Z1599,Z1599⟩,⟨(R u109 Z2358 109),Z6522,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3585,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1127,(R (R Z4829 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1853,Z5641,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6904,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨Z1299,Z4926,Z1299,Z1299⟩,⟨Z2021,Z6034,Z2021,Z2021⟩,⟨Z2787,Z7400,Z2787,Z2787⟩⟩,⟨⟨Z724,(R Z4132 u78 78),Z724,Z724⟩,⟨(R u30 Z1470 30),(R Z5118 u78 78),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2227 107),Z6318,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,Z7808,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R (R (R Z4755 u8 8) u72 72) u78 78),Z1016,Z1016⟩,⟨(R u30 (R u28 Z1626 28) 30),Z5380,(R u30 (R u28 Z1626 28) 30),(R u30 (R u28 Z1626 28) 30)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6646,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1153 23),(R (R Z4849 u8 8) u72 72),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1887,Z5709,Z1887,Z1887⟩,⟨Z2626,Z6968,Z2626,Z2626⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3974 u8 8) u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1325 30),Z4979,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u56 Z2052 56),Z6078,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z2838 u87 87) u120 120),Z7441,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),(R Z4184 u78 78),(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨(R Z1517 u94 94),(R Z5147 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6374,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1044 23),(R (R Z4774 u8 8) u72 72),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3737,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1170 23),(R (R Z4869 u8 8) u72 72),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1950,Z5830,Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z7032,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4008 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1371,Z5034,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6122,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7570,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z906,Z4440,Z906,Z906⟩,⟨(R u30 Z1534 30),Z5206,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2301 45),Z6428,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,(R (R Z4794 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨(R u49 Z2523 49),Z6802,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z344,Z3811,Z344,Z344⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R Z4896 u8 8) u72 72),(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R u56 Z2749 56),Z7196,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4048 u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z5080 u78 78),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨Z2201,Z6190,Z2201,Z2201⟩,⟨(R u60 Z2962 60),Z7639,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u23 Z954 23),Z4562,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1578,Z5257,Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z6472,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z998 28),(R (R Z4740 u8 8) u72 72),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1605,Z5361,Z1605,Z1605⟩,⟨(R Z2381 u78 78),Z6606,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z177,Z3601,Z177,Z177⟩,⟨Z1134,(R (R Z4833 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1866,Z5661,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6934,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1305,Z4942,Z1305,Z1305⟩,⟨Z2034,Z6046,Z2034,Z2034⟩,⟨(R u56 Z2793 56),Z7418,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4143 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1492,(R Z5126 u78 78),Z1492,Z1492⟩,⟨(R u107 Z2232 107),Z6332,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7818,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1022,(R (R (R Z4759 u8 8) u72 72) u78 78),Z1022,Z1022⟩,⟨(R u80 Z1659 80),Z5402,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u80 Z2476 80),Z6664,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1157 23),(R (R Z4853 u8 8) u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z1892 45),Z5716,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6975,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z3984 u8 8) u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1343,Z4990,Z1343,Z1343⟩,⟨Z2060,Z6088,Z2060,Z2060⟩,⟨(R u56 Z2844 56),Z7468,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z4208,(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨(R u30 Z1522 30),(R Z5156 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2249 43),Z6384,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1078,(R (R Z4779 u8 8) u72 72),Z1078,Z1078⟩,⟨Z1769,Z5458,Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z6758,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3759,Z292,Z292⟩,⟨(R u23 Z1174 23),(R (R Z4875 u8 8) u72 72),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1959,Z5907,Z1959,Z1959⟩,⟨(R u113 Z2713 113),Z7089,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,(R (R Z4016 u8 8) u72 72),Z559,Z559⟩,⟨Z1399,Z5056,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6140,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2911 49),Z7574,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z921,Z4484,Z921,Z921⟩,⟨(R u30 Z1538 30),Z5211,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2312 45),Z6436,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1106 30),(R (R Z4801 u8 8) u72 72),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u107 Z1815 107),Z5588,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),Z6824,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3823,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1275,(R Z4905 u78 78),Z1275,Z1275⟩,⟨Z1989,Z6005,Z1989,Z1989⟩,⟨Z2769,Z7233,Z2769,Z2769⟩⟩,⟨⟨(R u45 Z631 45),Z4076,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5086 u78 78),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨Z2205,Z6210,Z2205,Z2205⟩,⟨Z2979,Z7665,Z2979,Z2979⟩⟩,⟨⟨Z972,Z4586,Z972,Z972⟩,⟨Z1582,Z5267,Z1582,Z1582⟩,⟨Z2329,Z6480,Z2329,Z2329⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R (R Z4744 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1614,Z5367,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6618,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z187,Z3613,Z187,Z187⟩,⟨(R Z1143 u94 94),(R (R Z4839 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1876,Z5667,Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6947,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨(R u28 Z1309 28),Z4953,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2043,Z6054,Z2043,Z2043⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7428,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4152 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1506,(R Z5132 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2236 107),Z6340,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),Z7835,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R (R (R Z4763 u8 8) u72 72) u78 78),Z1031,Z1031⟩,⟨Z1678,Z5431,Z1678,Z1678⟩,⟨(R u49 Z2490 49),Z6678,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1161 23),(R (R Z4859 u8 8) u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1925 109),Z5763,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6979,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z3997 u8 8) u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5002,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2076,Z6096,Z2076,Z2076⟩,⟨(R u56 Z2852 56),Z7484,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4274,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1526 30),(R Z5177 u78 78),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2269 107),Z6394,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),(R (R Z4786 u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1774,Z5474,Z1774,Z1774⟩,⟨(R u113 Z2514 113),Z6782,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3763,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u23 Z1206 23),(R (R Z4882 u8 8) u72 72),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1973,Z5960,Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z7114,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4030 u8 8) u72 72),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1408 u92 92),(R Z5062 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2173,Z6158,Z2173,Z2173⟩,⟨(R u113 Z2934 113),Z7608,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,Z4514,Z926,Z926⟩,⟨(R u30 Z1544 30),Z5221,(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u109 Z2316 109),Z6444,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R (R Z4806 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u107 Z1828 107),Z5606,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z6835,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1281,(R Z4910 u78 78),Z1281,Z1281⟩,⟨Z1993,Z6010,Z1993,Z1993⟩,⟨Z2779,Z7267,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z660 109),Z4115,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u28 Z1430 28),(R Z5091 u78 78),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2214 43),Z6226,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2991,Z7675,Z2991,Z2991⟩⟩,⟨⟨(R Z985 u87 87),Z4648,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1586 23),Z5305,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2333 45),Z6488,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1006 28),(R (R Z4750 u8 8) u72 72),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1622 u87 87),Z5373,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6630,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3635,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1149 23),(R (R Z4843 u8 8) u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1882,Z5692,Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z6963,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z500,Z3884,Z500,Z500⟩,⟨(R u30 (R u28 Z1319 28) 30),Z4960,(R u30 (R u28 Z1319 28) 30),(R u30 (R u28 Z1319 28) 30)⟩,⟨Z2048,Z6070,Z2048,Z2048⟩,⟨(R Z2834 u120 120),Z7432,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4166 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1513 u94 94),(R Z5138 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2240 107),Z6356,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1039 u92 92),(R (R Z4769 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5438,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z6692,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3718,Z244,Z244⟩,⟨(R u23 Z1165 23),(R (R Z4863 u8 8) u72 72),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1939,Z5774,Z1939,Z1939⟩,⟨Z2681,Z7018,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4001 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1361 28),Z5012,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6114,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7542,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4340,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1530 30),Z5196,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2275 107),Z6418,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,(R (R Z4790 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1778,Z5483,Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z6794,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3773,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u56 Z1216 56),(R (R Z4888 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1980,Z5978,Z1980,Z1980⟩,⟨Z2734,Z7160,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4044 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1412,(R Z5076 u78 78),Z1412,Z1412⟩,⟨Z2178,Z6178,Z2178,Z2178⟩,⟨(R u60 Z2949 60),Z7620,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z932,Z4546,Z932,Z932⟩,⟨(R u23 Z1574 23),Z5248,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2321 109),Z6464,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z141,Z3561,Z141,Z141⟩,⟨(R u30 Z1115 30),(R (R Z4812 u8 8) u72 72),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1840,Z5612,Z1840,Z1840⟩,⟨(R u113 Z2552 113),Z6870,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z4919 u78 78),Z1287,Z1287⟩,⟨Z2015,Z6020,Z2015,Z2015⟩,⟨(R Z2783 u120 120),Z7284,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4124 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u28 Z1434 28),(R Z5101 u78 78),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u43 Z2223 43),Z6300,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2995 u124 124),Z7682,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z990,Z4704,Z990,Z990⟩,⟨(R u23 Z1590 23),Z5341,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2338 45),Z6510,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z995,(R (R Z4736 u8 8) u72 72),Z995,Z995⟩,⟨Z1601,Z5352,Z1601,Z1601⟩,⟨(R u109 Z2360 109),Z6524,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3591,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1128,(R (R Z4830 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1856,Z5645,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6905,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,⟨Z1301,Z4935,Z1301,Z1301⟩,⟨Z2022,Z6036,Z2022,Z2022⟩,⟨(R u56 Z2789 56),Z7406,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4138 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1471 30),(R Z5119 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2228 107),Z6320,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7809,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R (R (R Z4756 u8 8) u72 72) u78 78),Z1018,Z1018⟩,⟨(R u30 Z1627 30),Z5381,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6654,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1154 23),(R (R Z4850 u8 8) u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1888,Z5711,Z1888,Z1888⟩,⟨Z2628,Z6969,Z2628,Z2628⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z3976 u8 8) u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1326 30),Z4981,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2054,Z6080,Z2054,Z2054⟩,⟨(R Z2839 u87 87),Z7442,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),(R Z4186 u78 78),(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨Z1518,(R Z5149 u78 78),Z1518,Z1518⟩,⟨(R u43 Z2246 43),Z6378,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R (R Z4775 u8 8) u72 72),Z1067,Z1067⟩,⟨Z1755,Z5449,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6727,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z272,Z3739,Z272,Z272⟩,⟨(R u23 Z1171 23),(R (R Z4870 u8 8) u72 72),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1953,Z5846,Z1953,Z1953⟩,⟨(R u49 Z2694 49),Z7047,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4009 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1386,Z5045,Z1386,Z1386⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6124,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,Z7571,Z2893,Z2893⟩⟩,⟨⟨Z907,Z4452,Z907,Z907⟩,⟨(R u30 Z1535 30),Z5207,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2309 45),Z6430,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u30 Z3177 30)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1103 30),(R (R Z4797 u8 8) u72 72),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1784,Z5501,Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z6806,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3813,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R Z4897 u8 8) u72 72),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨Z1985,Z5998,Z1985,Z1985⟩,⟨(R u56 Z2750 56),Z7200,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z618,(R Z4052 u78 78),Z618,Z618⟩,⟨(R u28 Z1421 28),(R Z5081 u78 78),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2202,Z6202,Z2202,Z2202⟩,⟨Z2965,Z7662,Z2965,Z2965⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨Z1579,Z5258,Z1579,Z1579⟩,⟨(R u109 Z2326 109),Z6474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z4741 u8 8) u72 72),Z999,Z999⟩,⟨Z1608,Z5362,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6612,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z181,Z3602,Z181,Z181⟩,⟨Z1137,(R (R Z4836 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1869,Z5662,Z1869,Z1869⟩,⟨(R u49 Z2588 49),Z6941,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨Z1306,Z4946,Z1306,Z1306⟩,⟨Z2035,Z6048,Z2035,Z2035⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7419,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4144 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1503,(R Z5127 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z6334,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),Z7819,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z1025,(R (R (R Z4760 u8 8) u72 72) u78 78),Z1025,Z1025⟩,⟨(R u128 Z1660 128),Z5406,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6666,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1158 23),(R (R Z4854 u8 8) u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1913,Z5741,Z1913,Z1913⟩,⟨Z2664,Z6976,Z2664,Z2664⟩⟩,⟨⟨Z512,(R (R Z3988 u8 8) u72 72),Z512,Z512⟩,⟨Z1353,Z4991,Z1353,Z1353⟩,⟨(R u56 Z2061 56),Z6090,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2846 56),Z7475,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1523 30),(R Z5167 u78 78),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6386,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z4782 u8 8) u72 72),Z1088,Z1088⟩,⟨Z1770,Z5459,Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6761,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3760,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1201,(R (R Z4876 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1962,Z5954,Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z7092,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,(R (R Z4024 u8 8) u72 72),Z565,Z565⟩,⟨Z1400,(R Z5057 u78 78),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6150,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),Z7575,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z922,Z4496,Z922,Z922⟩,⟨(R u30 Z1539 30),Z5214,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2313 109),Z6438,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R (R Z4802 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u107 Z1818 107),Z5593,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),Z6825,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3826,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1276,(R Z4906 u78 78),Z1276,Z1276⟩,⟨Z1990,Z6006,Z1990,Z1990⟩,⟨Z2770,Z7234,Z2770,Z2770⟩⟩,⟨⟨(R u45 Z634 45),Z4080,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1427 28),(R Z5087 u78 78),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2206,Z6214,Z2206,Z2206⟩,⟨Z2982,Z7669,Z2982,Z2982⟩⟩,⟨⟨Z982,Z4588,Z982,Z982⟩,⟨(R u23 Z1583 23),Z5269,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2330 45),Z6482,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1003 28),(R (R Z4745 u8 8) u72 72),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1617,Z5368,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6620,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3620,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1145 u94 94),(R (R Z4840 u8 8) u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1877,Z5670,Z1877,Z1877⟩,⟨(R u113 Z2604 113),Z6955,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z489,Z3881,Z489,Z489⟩,⟨(R u30 Z1312 30),Z4954,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2044,Z6056,Z2044,Z2044⟩,⟨(R u23 Z2807 23),Z7429,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z764,(R Z4156 u78 78),Z764,Z764⟩,⟨Z1507,(R Z5133 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2237 107),Z6350,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3044 107),Z7837,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,(R (R (R Z4766 u8 8) u72 72) u78 78),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5432,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),Z6680,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1162 23),(R (R Z4860 u8 8) u72 72),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1930 109),Z5766,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u120 120),Z6980,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z3998 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1358 u94 94),Z5007,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2077,Z6102,Z2077,Z2077⟩,⟨(R u56 Z2853 56),Z7507,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4276,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1527 30),(R Z5181 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2270 107),Z6402,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,(R (R Z4787 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1775,Z5476,Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z6787,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3764,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z4883 u8 8) u72 72),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z7148,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4031 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),(R Z5071 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2175,Z6160,Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z7609,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z927,Z4516,Z927,Z927⟩,⟨(R u30 Z1545 30),Z5236,(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u109 Z2317 109),Z6450,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1112 30),(R (R Z4807 u8 8) u72 72),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z1830 107),Z5607,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),Z6857,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3831,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1283,(R Z4911 u78 78),Z1283,Z1283⟩,⟨Z1994,Z6012,Z1994,Z1994⟩,⟨Z2780,Z7275,Z2780,Z2780⟩⟩,⟨⟨(R u109 Z663 109),Z4116,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5093 u78 78),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u43 Z2216 43),Z6294,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2992,Z7678,Z2992,Z2992⟩⟩,⟨⟨Z986,Z4672,Z986,Z986⟩,⟨(R u23 Z1587 23),Z5306,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2334 45),Z6502,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1007 28),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R Z1623 u87 87),Z5374,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2435,Z6634,Z2435,Z2435⟩⟩,⟨⟨(R Z193 u72 72),Z3637,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1150 23),(R (R Z4844 u8 8) u72 72),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1884,Z5700,Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z6964,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z501,Z3885,Z501,Z501⟩,⟨(R u30 (R u28 Z1320 28) 30),Z4961,(R u30 (R u28 Z1320 28) 30),(R u30 (R u28 Z1320 28) 30)⟩,⟨Z2049,Z6072,Z2049,Z2049⟩,⟨(R (R Z2835 u87 87) u120 120),Z7436,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4168 u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1514 u94 94),(R Z5139 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2241 107),Z6358,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u92 92),(R (R Z4771 u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1731,Z5442,Z1731,Z1731⟩,⟨(R u49 Z2499 49),Z6694,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u23 Z1166 23),(R (R Z4866 u8 8) u72 72),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1943,Z5777,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7022,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4002 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1362 28),Z5015,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6116,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7543,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z883,Z4422,Z883,Z883⟩,⟨(R u30 Z1531 30),Z5197,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2277 107),Z6420,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3153⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1097 30),(R (R Z4791 u8 8) u72 72),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1779,Z5487,Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3774,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u56 Z1219 56),(R (R Z4889 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1981,Z5980,Z1981,Z1981⟩,⟨(R u56 Z2736 56),Z7190,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4045 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5077 u78 78),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨Z2195,Z6182,Z2195,Z2195⟩,⟨(R u60 Z2958 60),Z7623,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z933,Z4547,Z933,Z933⟩,⟨Z1575,Z5251,Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z6466,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3575,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1122,(R (R Z4826 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1841,Z5615,Z1841,Z1841⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3859,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1292,(R Z4920 u78 78),Z1292,Z1292⟩,⟨Z2017,Z6022,Z2017,Z2017⟩,⟨(R Z2784 u120 120),Z7285,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4126 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1466,(R Z5115 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6302,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2996 u124 124),Z7683,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u28 Z991 28),Z4708,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1591,Z5342,Z1591,Z1591⟩,⟨(R u45 Z2339 45),Z6514,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z996,(R (R Z4738 u8 8) u72 72),Z996,Z996⟩,⟨Z1602,Z5353,Z1602,Z1602⟩,⟨(R u109 Z2361 109),Z6526,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z175,Z3598,Z175,Z175⟩,⟨Z1131,(R (R Z4831 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6913,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨Z1302,Z4940,Z1302,Z1302⟩,⟨Z2026,Z6042,Z2026,Z2026⟩,⟨(R u56 Z2790 56),Z7411,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4140 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1474 30),(R Z5122 u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2229 107),Z6326,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7812,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1019,Z1019⟩,⟨(R u28 Z1630 28),Z5388,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6658,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1155 23),(R (R Z4851 u8 8) u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1889,Z5712,Z1889,Z1889⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6971,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z509,(R (R (R Z3978 u8 8) u72 72) u78 78),Z509,Z509⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨(R u56 Z2055 56),Z6082,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2841 56),Z7463,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z4188 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u30 Z1520 30),(R Z5152 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2247 43),Z6380,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z4777 u8 8) u72 72),Z1076,Z1076⟩,⟨Z1756,Z5452,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6742,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3756,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u23 Z1172 23),(R (R Z4871 u8 8) u72 72),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1955,Z5852,Z1955,Z1955⟩,⟨(R u113 Z2708 113),Z7076,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4010 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1397,Z5049,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6126,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),Z7572,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z908,Z4468,Z908,Z908⟩,⟨(R u30 Z1536 30),Z5209,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2310 45),Z6432,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3522,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1104 30),(R (R Z4798 u8 8) u72 72),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u43 Z1789 43),Z5502,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6812,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3816,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R Z4903 u8 8) u72 72),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨Z1986,Z6000,Z1986,Z1986⟩,⟨Z2759,Z7212,Z2759,Z2759⟩⟩,⟨⟨(R u45 Z622 45),Z4056,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5082 u78 78),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨Z2203,Z6204,Z2203,Z2203⟩,⟨Z2971,Z7663,Z2971,Z2971⟩⟩,⟨⟨Z970,Z4570,Z970,Z970⟩,⟨(R u23 Z1580 23),Z5263,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2327 109),Z6476,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1000 28),(R (R Z4742 u8 8) u72 72),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1610,Z5363,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6614,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3603,Z182,Z182⟩,⟨Z1140,(R (R Z4837 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1873,Z5663,Z1873,Z1873⟩,⟨Z2600,Z6942,Z2600,Z2600⟩⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,⟨Z1307,Z4947,Z1307,Z1307⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨(R u56 Z2795 56),Z7420,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4146 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1504,(R Z5128 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2234 107),Z6336,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3037 107),Z7833,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R (R (R Z4761 u8 8) u72 72) u78 78),Z1027,Z1027⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5411,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6674,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1159 23),(R (R Z4857 u8 8) u72 72),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1918 109),Z5745,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,Z6977,Z2670,Z2670⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z3989 u8 8) u72 72),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1354 u92 92) u94 94),Z4992,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u56 Z2063 56),Z6092,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2847 56),Z7476,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4246,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1524 30),(R Z5170 u78 78),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2251 43),Z6390,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1089 u87 87),(R (R Z4783 u8 8) u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1771,Z5463,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6779,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3761,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u23 Z1203 23),(R (R Z4878 u8 8) u72 72),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1963,Z5956,Z1963,Z1963⟩,⟨(R u113 Z2718 113),Z7101,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u28 Z568 28),(R (R Z4028 u8 8) u72 72),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1401,(R Z5060 u78 78),Z1401,Z1401⟩,⟨Z2155,Z6152,Z2155,Z2155⟩,⟨(R u113 Z2924 113),Z7576,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z923,Z4508,Z923,Z923⟩,⟨(R u30 Z1540 30),Z5216,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2314 109),Z6440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1109 30),(R (R Z4803 u8 8) u72 72),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u107 Z1819 107),Z5598,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),Z6827,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3827,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1278,(R Z4908 u78 78),Z1278,Z1278⟩,⟨Z1991,Z6007,Z1991,Z1991⟩,⟨Z2777,Z7240,Z2777,Z2777⟩⟩,⟨⟨(R u109 Z657 109),Z4084,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z5089 u78 78),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u43 Z2212 43),Z6218,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2989,Z7673,Z2989,Z2989⟩⟩,⟨⟨(R Z983 u87 87),Z4620,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1584,Z5276,Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z6484,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1004 28),(R (R Z4746 u8 8) u72 72),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1619 u87 87),Z5371,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6622,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3632,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1146 u94 94),(R (R Z4841 u8 8) u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1879,Z5671,Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6959,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3882,Z495,Z495⟩,⟨(R u30 Z1313 30),Z4955,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2046,Z6058,Z2046,Z2046⟩,⟨Z2827,Z7430,Z2827,Z2827⟩⟩,⟨⟨Z767,(R Z4160 u78 78),Z767,Z767⟩,⟨Z1509,(R Z5136 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2238 107),Z6352,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),Z7843,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u92 92),(R (R (R Z4767 u8 8) u72 72) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5435,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),Z6682,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1163 23),(R (R Z4861 u8 8) u72 72),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z1931 109),Z5772,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6988,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z3999 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5010,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2080,Z6110,Z2080,Z2080⟩,⟨(R u56 Z2856 56),Z7508,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4296,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1528 30),(R Z5185 u78 78),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u107 Z2272 107),Z6404,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z87,Z3495,Z87,Z87⟩,⟨(R Z1094 u87 87),(R (R Z4788 u8 8) u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1776,Z5481,Z1776,Z1776⟩,⟨(R u113 Z2516 113),Z6788,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3765,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z4884 u8 8) u72 72),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1976,Z5972,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z7149,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4032 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1410 u92 92),(R Z5072 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2176,Z6162,Z2176,Z2176⟩,⟨Z2942,Z7610,Z2942,Z2942⟩⟩,⟨⟨Z930,Z4536,Z930,Z930⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z6452,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1113 30),(R (R Z4808 u8 8) u72 72),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1833,Z5609,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6863,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,Z3847,Z429,Z429⟩,⟨Z1284,(R Z4915 u78 78),Z1284,Z1284⟩,⟨Z1995,Z6014,Z1995,Z1995⟩,⟨(R Z2781 u120 120),Z7278,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4120,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5094 u78 78),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u43 Z2218 43),Z6296,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2993 u124 124),Z7679,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z988 u87 87),Z4688,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1588,Z5319,Z1588,Z1588⟩,⟨(R u45 Z2335 45),Z6504,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R (R (R Z4752 u8 8) u72 72) u78 78),Z1008,Z1008⟩,⟨(R Z1624 u87 87),Z5376,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2456 u64 64),Z6638,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3639,Z194,Z194⟩,⟨(R u23 Z1151 23),(R (R Z4847 u8 8) u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1885,Z5701,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6966,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,Z3886,Z505,Z505⟩,⟨(R u28 Z1321 28),Z4964,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2050,Z6074,Z2050,Z2050⟩,⟨(R (R Z2836 u87 87) u120 120),Z7438,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4170 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1515 u94 94),(R Z5143 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),Z6370,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u92 92),(R (R Z4772 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1742,Z5443,Z1742,Z1742⟩,⟨(R u49 Z2502 49),Z6718,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨(R u23 Z1167 23),(R (R Z4867 u8 8) u72 72),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1946,Z5781,Z1946,Z1946⟩,⟨(R u49 Z2686 49),Z7023,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4003 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1364 28),Z5019,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6118,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7554,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z904,Z4430,Z904,Z904⟩,⟨(R u30 Z1532 30),Z5198,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2299 45),Z6422,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,(R (R Z4792 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1780,Z5489,Z1780,Z1780⟩,⟨(R u113 Z2521 113),Z6800,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3787,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1238,(R (R Z4892 u8 8) u72 72),Z1238,Z1238⟩,⟨Z1982,Z5982,Z1982,Z1982⟩,⟨(R u56 Z2745 56),Z7191,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u80 Z604 80),(R (R Z4046 u8 8) u72 72),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u28 Z1418 28),(R Z5078 u78 78),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2196,Z6186,Z2196,Z2196⟩,⟨(R u60 Z2959 60),Z7628,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z934,Z4556,Z934,Z934⟩,⟨Z1576,Z5253,Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z6468,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3581,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1124,(R (R Z4827 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1849,Z5630,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6872,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,Z4921,Z1293,Z1293⟩,⟨Z2018,Z6030,Z2018,Z2018⟩,⟨Z2785,Z7287,Z2785,Z2785⟩⟩,⟨⟨(R u30 Z691 30),(R Z4128 u78 78),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1467 30),(R Z5116 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2225 43),Z6304,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2997,Z7685,Z2997,Z2997⟩⟩,⟨⟨Z992,(R (R (R Z4733 u8 8) u72 72) u78 78),Z992,Z992⟩,⟨(R u23 Z1592 23),Z5343,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2356 109),Z6516,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z997 28),(R (R Z4739 u8 8) u72 72),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1604,Z5358,Z1604,Z1604⟩,⟨(R u109 Z2363 109),Z6602,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z176,Z3599,Z176,Z176⟩,⟨Z1133,(R (R Z4832 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1862,Z5658,Z1862,Z1862⟩,⟨Z2575,Z6933,Z2575,Z2575⟩⟩,⟨⟨Z477,Z3869,Z477,Z477⟩,⟨Z1304,Z4941,Z1304,Z1304⟩,⟨Z2032,Z6044,Z2032,Z2032⟩,⟨(R u56 (R u23 Z2791 23) 56),Z7417,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4142 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1475 30),(R Z5125 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2230 107),Z6330,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7815,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,(R (R (R Z4758 u8 8) u72 72) u78 78),Z1021,Z1021⟩,⟨(R u30 (R u28 Z1636 28) 30),Z5398,(R u30 (R u28 Z1636 28) 30),(R u30 (R u28 Z1636 28) 30)⟩,⟨(R u128 Z2475 128),Z6662,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1156 23),(R (R Z4852 u8 8) u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1890,Z5715,Z1890,Z1890⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6974,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z3980 u8 8) u72 72) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,Z4989,Z1342,Z1342⟩,⟨(R u56 Z2057 56),Z6086,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2843 56),Z7464,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4204,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u30 Z1521 30),(R Z5155 u78 78),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6382,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3127⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z4778 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1768,Z5453,Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z6745,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3758,Z283,Z283⟩,⟨(R u23 Z1173 23),(R (R Z4874 u8 8) u72 72),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1956,Z5855,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z7079,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4012 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1398,Z5050,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6138,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2908 49),Z7573,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z920,Z4476,Z920,Z920⟩,⟨(R u30 Z1537 30),Z5210,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2311 45),Z6434,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4800 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u43 Z1801 43),Z5587,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),Z6823,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3817,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1254,(R Z4904 u78 78),Z1254,Z1254⟩,⟨Z1988,Z6002,Z1988,Z1988⟩,⟨Z2768,Z7215,Z2768,Z2768⟩⟩,⟨⟨(R u45 Z628 45),Z4062,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z5083 u78 78),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨Z2204,Z6206,Z2204,Z2204⟩,⟨Z2978,Z7664,Z2978,Z2978⟩⟩,⟨⟨Z971,Z4572,Z971,Z971⟩,⟨(R u23 Z1581 23),Z5266,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2328 109),Z6478,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R (R Z4743 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1611,Z5366,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6616,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z183,Z3606,Z183,Z183⟩,⟨(R Z1142 u94 94),(R (R Z4838 u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1875,Z5664,Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6944,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z485,Z3878,Z485,Z485⟩,⟨(R u30 (R u28 Z1308 28) 30),Z4951,(R u30 (R u28 Z1308 28) 30),(R u30 (R u28 Z1308 28) 30)⟩,⟨Z2041,Z6052,Z2041,Z2041⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7426,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4148 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1505,(R Z5130 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2235 107),Z6338,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),Z7834,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3403,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R (R (R Z4762 u8 8) u72 72) u78 78),Z1028,Z1028⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5417,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6676,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1160 23),(R (R Z4858 u8 8) u72 72),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1924 109),Z5746,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6978,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z3992 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5000,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u56 Z2066 56),Z6094,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2850 56),Z7483,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4248,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1525 30),(R Z5176 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6392,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1090 u87 87),(R (R Z4784 u8 8) u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1772,Z5473,Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6781,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3762,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z4881 u8 8) u72 72),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7104,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4029 u8 8) u72 72),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1407 u92 92),(R Z5061 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2170,Z6156,Z2170,Z2170⟩,⟨(R u113 Z2928 113),Z7607,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z924,Z4512,Z924,Z924⟩,⟨(R u30 Z1541 30),Z5217,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 Z2315 109),Z6442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1110 30),(R (R Z4804 u8 8) u72 72),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u107 Z1827 107),Z5603,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z6833,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1279,(R Z4909 u78 78),Z1279,Z1279⟩,⟨Z1992,Z6008,Z1992,Z1992⟩,⟨Z2778,Z7242,Z2778,Z2778⟩⟩,⟨⟨(R u109 Z659 109),Z4104,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5090 u78 78),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u43 Z2213 43),Z6222,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2990,Z7674,Z2990,Z2990⟩⟩,⟨⟨(R Z984 u87 87),Z4628,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1585,Z5302,Z1585,Z1585⟩,⟨(R u45 Z2332 45),Z6486,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4749 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1620 u87 87),Z5372,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6624,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3633,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1147 u94 94),(R (R Z4842 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1880,Z5685,Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z6960,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z3883,Z499,Z499⟩,⟨(R u30 (R u28 Z1318 28) 30),Z4957,(R u30 (R u28 Z1318 28) 30),(R u30 (R u28 Z1318 28) 30)⟩,⟨Z2047,Z6060,Z2047,Z2047⟩,⟨Z2830,Z7431,Z2830,Z2830⟩⟩,⟨⟨Z776,(R Z4162 u78 78),Z776,Z776⟩,⟨Z1510,(R Z5137 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2239 107),Z6354,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u92 92),(R (R Z4768 u8 8) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5437,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),Z6690,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1164 23),(R (R Z4862 u8 8) u72 72),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z1936 109),Z5773,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7012,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4000 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,Z5011,Z1360,Z1360⟩,⟨Z2086,Z6112,Z2086,Z2086⟩,⟨(R u56 Z2859 56),Z7510,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4338,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1529 30),(R Z5186 u78 78),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u107 Z2273 107),Z6406,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z88,Z3496,Z88,Z88⟩,⟨Z1095,(R (R Z4789 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1777,Z5482,Z1777,Z1777⟩,⟨(R u113 Z2517 113),Z6789,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3769,Z300,Z300⟩,⟨(R u56 Z1214 56),(R (R Z4887 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1979,Z5974,Z1979,Z1979⟩,⟨Z2731,Z7159,Z2731,Z2731⟩⟩,⟨⟨Z593,(R (R Z4042 u8 8) u72 72),Z593,Z593⟩,⟨(R Z1411 u92 92),(R Z5075 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2177,Z6174,Z2177,Z2177⟩,⟨Z2946,Z7619,Z2946,Z2946⟩⟩,⟨⟨Z931,Z4545,Z931,Z931⟩,⟨Z1573,Z5247,Z1573,Z1573⟩,⟨(R u109 Z2320 109),Z6462,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z139,Z3560,Z139,Z139⟩,⟨Z1114,(R (R Z4811 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,(R Z4916 u78 78),Z1286,Z1286⟩,⟨Z2009,Z6018,Z2009,Z2009⟩,⟨(R Z2782 u120 120),Z7280,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4122 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5096 u78 78),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u43 Z2222 43),Z6298,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2994 u124 124),Z7680,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z989,Z4692,Z989,Z989⟩,⟨(R u23 Z1589 23),Z5321,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2336 45),Z6506,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1009 28),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1625,Z5377,Z1625,Z1625⟩,⟨(R Z2457 u16 16),Z6642,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1152 23),(R (R Z4848 u8 8) u72 72),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1886,Z5707,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6967,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3934,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1324 30),Z4965,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2051,Z6076,Z2051,Z2051⟩,⟨(R (R Z2837 u87 87) u120 120),Z7440,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z822 80),(R Z4172 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1516 u94 94),(R Z5146 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),Z6372,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z4773 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1749,Z5446,Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z6719,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3735,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u23 Z1168 23),(R (R Z4868 u8 8) u72 72),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1949,Z5788,Z1949,Z1949⟩,⟨(R u49 Z2687 49),Z7031,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4004 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1365 28),Z5020,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2102,Z6120,Z2102,Z2102⟩,⟨(R (R u56 Z2865 56) u64 64),Z7567,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z905,Z4432,Z905,Z905⟩,⟨(R u30 Z1533 30),Z5201,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2300 45),Z6426,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u30 Z1100 30),(R (R Z4793 u8 8) u72 72),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1781,Z5494,Z1781,Z1781⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨Z341,Z3810,Z341,Z341⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z4893 u8 8) u72 72),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1983,Z5984,Z1983,Z1983⟩,⟨(R u56 Z2748 56),Z7194,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4047 u8 8) u72 72),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u28 Z1419 28),(R Z5079 u78 78),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2200,Z6188,Z2200,Z2200⟩,⟨(R u60 Z2960 60),Z7630,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z936,Z4560,Z936,Z936⟩,⟨(R u23 Z1577 23),Z5256,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2324 109),Z6470,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3237⟩⟩,⟨⟨⟨Z165,Z3582,Z165,Z165⟩,⟨Z1125,(R (R Z4828 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1850,Z5638,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6902,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1296,Z4922,Z1296,Z1296⟩,⟨Z2020,Z6032,Z2020,Z2020⟩,⟨(R Z2786 u120 120),Z7399,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4130 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1468 30),(R Z5117 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2226 107),Z6306,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2998 u124 124),Z7804,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z993,(R (R Z4734 u8 8) u72 72),Z993,Z993⟩,⟨Z1595,Z5347,Z1595,Z1595⟩,⟨(R u109 Z2357 109),Z6518,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33713 ok33713)
