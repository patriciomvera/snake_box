import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 8560036937906308562980) (lf 57349)) (node (lf 8191210140077751713934) (lf 927851487487967304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 116558836072478) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 116011094540324) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869320014209028) (lf 3539291) (lf 1153025970023153712) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 900799095143464976) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 900825483422728232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1062963868517163088) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 774702701744513048) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176328683662) (lf 7526983234382605828120) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707854109071898132620) (lf 1008911881727639616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983758) (lf 6272631652368769122316) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087250813074) (lf 112163272884264) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 927828389891653660) (lf 4362543129) (lf 4362543129)) (node (lf 990910679573217476) (lf 1144037464882528352) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141304291655872) (lf 12617826342) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597587) (lf 3277113) (lf 1062952877159186468) (lf 1597587)) (node (lf 125905692565637) (lf 123159530725472) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197728433) (lf 1008905283181477918) (lf 141300197728433) (lf 141300197728433)) (node (lf 794719) (lf 950373881725190182) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3375473) (lf 1153025970560024632) (lf 2885804043)) (node (lf 130304007577771) (lf 864790094165835792) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 123159530176552) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047028777) (lf 6493893499862860808200) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175854089) (lf 89620801110044) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 7084324427007554584600) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297862) (lf 7379562422871689527354) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 1153018271025725452) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302679) (lf 102266661527610) (lf 1302679) (lf 1302679)) (node (lf 103916399648923) (lf 900814488306286620) (lf 103916399648923) (lf 103916399648923)) (node (lf 974871) (lf 1071933684510777356) (lf 974871) (lf 974871)) (node (lf 3178765) (lf 101166881374256) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 882808892198256678) (lf 10000375941)) (node (lf 26940786663461) (lf 7379382255796850196496) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953832472922519257092) (lf 954873082769113118) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9445746397716005191888) (lf 116011094655026) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 15944059559941) (lf 3219847) (lf 1071984267280367720) (lf 15944059559941)) (node (lf 130304812884109) (lf 954868683783012368) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 9371783753541599313964) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559503) (lf 109964249595932) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740181) (lf 7379535382582227583000) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 1144030866067931194) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 114358739402766) (lf 1040507) (lf 1040507))) (node (node (lf 7969822186296669536392) (lf 123157383241824) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557138605) (lf 918836583665713180) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777753) (lf 950367283447365652) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 127555697705016) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 8707718980185845383210) (lf 10134610055)) (node (lf 31339370061833) (lf 1008885487810871312) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 1144008871808172072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 116011631607876) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 878285499884830736) (lf 1153052362060709992) (lf 918813498284261508)) (node (lf 16040468623) (lf 774702701744455704) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939107644646129676) (lf 8265069181109560524844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833233612) (lf 140750105935880) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12013756563) (lf 116558836293662) (lf 12013756563) (lf 12013756563)) (node (lf 12819308711) (lf 7600977376260437671960) (lf 12819308711) (lf 12819308711)) (node (lf 114912724066449) (lf 7600977402648716738632) (lf 114912724066449) (lf 114912724066449)) (node (lf 14093884496544365527102) (lf 127553281785876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 51129237020685) (lf 1008908577555300387) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691405471) (lf 927853678659469340) (lf 106115691405471) (lf 106115691405471)) (node (lf 761883) (lf 1827004) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 127556503011396) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 7674611236765148987428) (lf 1138821)) (node (lf 417827) (lf 116561923375139) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 7379472335485979164702) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056347) (lf 950373881590972452) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432581) (lf 3440993) (lf 1153035865627951152) (lf 84122371432581)) (node (lf 24741897609229) (lf 1008885487810969616) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 1008911876090232872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 1071984262045827155) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892722831) (lf 98966247596056) (lf 13892722831) (lf 13892722831)) (node (lf 3288703017) (lf 9371657641756916432920) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806735) (lf 116561655791688) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449944145) (lf 7231862344203410636812) (lf 7449944145) (lf 7449944145))) (node (node (lf 1677910035) (lf 878304193461829676) (lf 1677910035) (lf 1677910035)) (node (lf 12416622745) (lf 12079923228) (lf 12416622745) (lf 12416622745)) (node (lf 990909030104334484) (lf 14161084424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227907) (lf 130853024677926) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3162431) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 1026915284114751620) (lf 139652205142142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151800) (lf 7527109338470707314718) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 1071972720931880998) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 3482023) (lf 1153049060304551992) (lf 11476770955)) (node (lf 103915460059277) (lf 116560313319440) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668906121) (lf 864790096044884012) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638249672) (lf 96766150443016) (lf 15638249672) (lf 15638249672))) (node (node (lf 44531361882121) (lf 94568939094044) (lf 44531361882121) (lf 44531361882121)) (node (lf 168229171781666) (lf 954857689203441688) (lf 168229171781666) (lf 168229171781666)) (node (lf 8781650092016033906830) (lf 8265006138411358617658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974951) (lf 882808890453426188) (lf 974951) (lf 974951))) (node (node (lf 31337759285257) (lf 109963243708488) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911211163) (lf 1008900880973791260) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777863) (lf 950350790370050062) (lf 1777863) (lf 1777863)) (node (lf 3211535) (lf 114361021104176) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 8560226090190170095654) (lf 13221666949)) (node (lf 31339370061863) (lf 8264825971336519286800) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 8265069173412979130398) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909264) (lf 1071972721737187378) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 42333143932933) (lf 3441021) (lf 8560172060188781084734) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 8265042144118633463824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634004080183119200394) (lf 8265006130714777223212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 8560036922513145774088) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559497) (lf 14228414492) (lf 114910844559497) (lf 114910844559497)) (node (lf 103916265447589) (lf 8264979098121896673304) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448785) (lf 954873085050814528) (lf 5436448785) (lf 5436448785)) (node (lf 17114816755) (lf 846766899428884494) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080612379) (lf 864793387331960867) (lf 2080612379) (lf 2080612379)) (node (lf 103916332548268) (lf 1144016568389681180) (lf 103916332548268) (lf 103916332548268)) (node (lf 729161) (lf 1071972719723921428) (lf 729161) (lf 729161)) (node (lf 3473689) (lf 12752224318) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3359055) (lf 846777896827027504) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 810734804009205776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6912811079) (lf 112162266251304) (lf 6912811079) (lf 6912811079)) (node (lf 1990819) (lf 127557510332520) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 878296495001272336) (lf 1171471) (lf 1171471)) (node (lf 12819193999) (lf 900803493189877784) (lf 12819193999) (lf 12819193999)) (node (lf 130305886871693) (lf 9371954890327439704108) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 6493893502061884063756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496389) (lf 94560953106467) (lf 15944596496389) (lf 15944596496389)) (node (lf 16577405095) (lf 954876380901392408) (lf 16577405095) (lf 16577405095)) (node (lf 8265082710607389065360) (lf 8265069196502723313736) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141304358985967) (lf 1153022669609173012) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1279072873654468620) (lf 918841539252813888) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114341567) (lf 116562057609244) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 15570985064) (lf 1007691) (lf 1007691)) (node (lf 3195173) (lf 129756331606096) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 7010555471708161441828) (lf 1138823)) (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 175926222979120) (lf 8264916051025648255006) (lf 175926222979120) (lf 175926222979120)) (node (lf 794717) (lf 1071972720797663268) (lf 794717) (lf 794717))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 8781713125362212110384) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 7084324422609508073488) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 116561654906920) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 140753461166163) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 878307490654584856) (lf 10671480967) (lf 10671480967)) (node (lf 35737416572945) (lf 864774695634141208) (lf 35737416572945) (lf 35737416572945)) (node (lf 100948774286038799349235726) (lf 116561924227148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315726385) (lf 7674593209172499939340) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080563207) (lf 918841537910636588) (lf 2080563207) (lf 2080563207)) (node (lf 1531963) (lf 112155286634524) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 950357387037261832) (lf 729111) (lf 729111)) (node (lf 3318163) (lf 101166478721066) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 1324080283297005574) (lf 1144037463741677664) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 950360688256548912) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3375481) (lf 936856487249707076) (lf 13624270987)) (node (lf 97318390243469) (lf 7379535378184181071888) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 116560313548844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 127552476479496) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389073414974177288) (lf 102258473984028) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308936883) (lf 864790094702706712) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 8265042167208377647162) (lf 5436465229) (lf 5436465229)) (node (lf 2089207) (lf 1071960074803331084) (lf 2089207) (lf 2089207))) (node (node (lf 84628054252196339615170568) (lf 113261777895459) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 109963242962972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023635) (lf 1071972719321268238) (lf 2023635) (lf 2023635)) (node (lf 3408145) (lf 17181311024) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 8707655929791062081578) (lf 1006706695)) (node (lf 57728185999399) (lf 774698303697944592) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 98967589584936) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 950373882933149752) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3359103) (lf 8707908152260916215888) (lf 95117487743115)) (node (lf 12819243179) (lf 9371864802941729341456) (lf 12819243179) (lf 12819243179)) (node (lf 42336231399437) (lf 954873083708637228) (lf 42336231399437) (lf 42336231399437)) (node (lf 893035) (lf 8560081958509419560968) (lf 893035) (lf 893035))) (node (node (lf 936845489248256140) (lf 139651063988252) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 6936804533563976614036) (lf 7600923333064909127704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223377) (lf 954875284074102848) (lf 6510223377) (lf 6510223377)) (node (lf 16846250171) (lf 7674638246268285353998) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959676955) (lf 900822184887869498) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 116561117970460) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 14161362986) (lf 14564368585) (lf 14564368585)) (node (lf 3391773) (lf 15839232108) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134925950983) (lf 3490127) (lf 8707691961886615994416) (lf 40134925950983)) (node (lf 10994736873683535806474) (lf 7600770206279531741200) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893165191) (lf 139650057355304) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 17181597884) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794827) (lf 878307490117713936) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583335) (lf 1008889885857382424) (lf 16040583335) (lf 16040583335)) (node (lf 121510062301325) (lf 927843789899939898) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960527) (lf 93467883945996) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108257235091) (lf 102258474024995) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974287270054) (lf 9371954879332323426328) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008921229187940496) (lf 9371954905720602493000) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445881521099197104318) (lf 101166076067876) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 116561118781504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564859) (lf 139652204838940) (lf 1564859) (lf 1564859)) (node (lf 1827037) (lf 2097235) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 17181769832) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 8560118002699601379364) (lf 1204363)) (node (lf 1315073083908046852) (lf 116562058567758) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 141300197744825) (lf 900818892124389406) (lf 141300197744825) (lf 141300197744825)) (node (lf 761885) (lf 950360687585460262) (lf 761885) (lf 761885))) (node (node (lf 900803498022609028) (lf 3260771) (lf 1044938479991849016) (lf 900803498022609028)) (node (lf 11068532859376786243596) (lf 954857688666570768) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311039013061) (lf 1008918473160097832) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274569) (lf 6493884492663606050824) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187857) (lf 1008895936929988632) (lf 1187857) (lf 1187857)) (node (lf 11215908654132547092496) (lf 116558433419288) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967751) (lf 1144027567130394702) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657385143260479536) (lf 6789194529629104635916) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1253527) (lf 1008900885470511148) (lf 1253527) (lf 1253527)) (node (lf 11585104749883086422042) (lf 139646432772124) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 974943) (lf 1044951121154342920) (lf 974943) (lf 974943)) (node (lf 3547567) (lf 127554758180906) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 8560081975002093977638) (lf 9463472261)) (node (lf 1324114368157466630) (lf 6346364587667236257808) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1630403) (lf 954868684722536478) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 936845485086998576) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3473785) (lf 1062963873886077008) (lf 1155085)) (node (lf 130304007577741) (lf 9371783738148436525072) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 7527109346167288709164) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 6493992579054663139336) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389090457605734408) (lf 105564055535644) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308920467) (lf 116560313384984) (lf 16308920467) (lf 16308920467)) (node (lf 44535523123217) (lf 9371864826031473524794) (lf 44535523123217) (lf 44535523123217)) (node (lf 860217) (lf 1153051256375050252) (lf 860217) (lf 860217))) (node (node (lf 101715094446217) (lf 14228553891) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 123157382692892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023623) (lf 950357387842568212) (lf 2023623) (lf 2023623)) (node (lf 3522833) (lf 17181327410) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 1044938479052324906) (lf 9597689991)) (node (lf 57727649128485) (lf 900799095143366672) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 918828887084204072) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 1062965522885083192) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 3473791) (lf 1153051260938453072) (lf 112709673787525)) (node (lf 11879637135) (lf 1144030863249358864) (lf 11879637135) (lf 11879637135)) (node (lf 59928551661581) (lf 954875282731925548) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1153022668803866632) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 878304192522305566) (lf 3422724115) (lf 3422724115)) (node (lf 846776247694688404) (lf 7527172385566955733016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709085573321) (lf 8265069192104676802624) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089087) (lf 8560226076996030562318) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 116560715268131) (lf 12550627475) (lf 12550627475)) (node (lf 1432213955031851066) (lf 927851479636181020) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 14564270233) (lf 14161428530) (lf 14564270233) (lf 14564270233)) (node (lf 3522845) (lf 127556100358206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 1062952877964492848) (lf 40134926016521)) (node (lf 15772000427) (lf 774698303698042896) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 927843783054671912) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062977070777794724) (lf 1044951125180874820) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 87420906365067) (lf 116557896769552) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176731369638) (lf 810734804546076696) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960629901) (lf 900825490670551104) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718443) (lf 114358605185036) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136316053) (lf 105564055535656) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989973884518550) (lf 837756396002066460) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1745107) (lf 1144030867275890764) (lf 1745107) (lf 1745107)) (node (lf 17249059040) (lf 129753378816036) (lf 17249059040) (lf 17249059040))) (node (node (lf 86441664369572064459407374) (lf 1008913531800387648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325179) (lf 837756396002148382) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 1004399484933111844) (lf 1810587) (lf 1810587)) (node (lf 3375401) (lf 6494001601647080685604) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 6494019616045590200356) (lf 155655)) (node (lf 303139) (lf 116561655914568) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 1144001175226744862) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 122608164306980) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3318163) (lf 8560226095687728234544) (lf 84122371432583)) (node (lf 26941055131685) (lf 918813493921382416) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 918839882200645672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1062965524495695952) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 774708756306296856) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 7600770210677578252312) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1144019870549000256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 6493992581253686394892) (lf 7449976937) (lf 7449976937))) (node (node (lf 954862087049461892) (lf 113262784528424) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825541145) (lf 116558835990556) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 116009617580070) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248813248) (lf 114360350015526) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 1071960076413943844) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 123159530176579) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 1144013272002838558) (lf 141300197695665) (lf 141300197695665)) (node (lf 778319) (lf 1044951123167608870) (lf 778319) (lf 778319))) (node (node (lf 5033287691) (lf 3408241) (lf 8560226100085774745656) (lf 5033287691)) (node (lf 103915460059301) (lf 900818891184865296) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595131529) (lf 139652204838952) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 846754804398145544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361898505) (lf 107212987154460) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564995944592) (lf 7379472332187444281368) (lf 105564995944592) (lf 105564995944592)) (node (lf 8191291231262545068174) (lf 7527136375461634375738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126035163082014898) (lf 846777894411108364) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1237127) (lf 107214867431482) (lf 1237127) (lf 1237127)) (node (lf 103916399583387) (lf 918828887084204060) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038938879508502) (lf 140752454778892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3244301) (lf 12617908272) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 936852087726800934) (lf 11074117765)) (node (lf 31338833174565) (lf 7526956208386795044880) (lf 31338833174565) (lf 31338833174565)) (node (lf 1459205866317692932) (lf 954875281792401438) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1013431976714764496) (lf 950367285460631602) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 24740957921293) (lf 3375485) (lf 140753059151976) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 8265006115321614434320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 7379562415175108132908) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 6494001586253917896712) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316510998665) (lf 112163272884252) (lf 97316510998665) (lf 97316510998665)) (node (lf 103915996995749) (lf 7527109335172172431384) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 9371954898024021098554) (lf 5436448841) (lf 5436448841)) (node (lf 1007723) (lf 127552879132686) (lf 1007723) (lf 1007723))) (node (node (lf 972878684850667656) (lf 123158390014048) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864795044787683500) (lf 927843783054671900) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510288969) (lf 950373880517230612) (lf 6510288969) (lf 6510288969)) (node (lf 3375385) (lf 129754720993336) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 7674728333653995716650) (lf 11208351879)) (node (lf 57728186064937) (lf 1143993478645252112) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 102266661453864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 114361826435152) (lf 1925315) (lf 1925315))) (node (node (lf 918828891648401546) (lf 89619861569552) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819194023) (lf 98966247276568) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323595) (lf 9371873825534146887724) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307833233580) (lf 8560226073697495678984) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7748434236364146507923) (lf 116561320067102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308695) (lf 954875281389748248) (lf 12819308695) (lf 12819308695)) (node (lf 123709085556881) (lf 954875284610973768) (lf 123709085556881) (lf 123709085556881)) (node (lf 14093884494345342271550) (lf 129752305074196) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279038238836817932) (lf 1008908582051905594) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117051) (lf 116561923375132) (lf 140200686117051) (lf 140200686117051)) (node (lf 680011) (lf 12751364158) (lf 680011) (lf 680011)) (node (lf 3490079) (lf 129755526299716) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8707628904894762926116) (lf 1204357)) (node (lf 1351843) (lf 116561924087884) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 7527046288075924013086) (lf 175926223028280) (lf 175926223028280)) (node (lf 9224371956932425629850) (lf 1044951123033391140) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3473761) (lf 8707908134668730171440) (lf 110511187370117)) (node (lf 59926403964965) (lf 1143993478645350416) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 1144019866924613672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1071984268823871592) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 837759151089598488) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605713) (lf 774702701744554008) (lf 35737416605713) (lf 35737416605713)) (node (lf 43435743043599) (lf 1008916279774150728) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449944113) (lf 7674584201973245181964) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080579607) (lf 900814494413422636) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 102258474024988) (lf 12953526425) (lf 12953526425)) (node (lf 729171) (lf 950349690455752712) (lf 729171) (lf 729171)) (node (lf 3252619) (lf 17181229094) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3211583) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 1026919682161262724) (lf 139652204838979) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231151792) (lf 7600896314765679738910) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827023) (lf 122608164356138) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 3506545) (lf 8781713129760258621496) (lf 13624254603)) (node (lf 130304812884139) (lf 1008905282241953808) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 900818893063913516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638233288) (lf 101164197019656) (lf 15638233288) (lf 15638233288))) (node (node (lf 44533509398541) (lf 107213926793244) (lf 44533509398541) (lf 44533509398541)) (node (lf 168228701880338) (lf 8264916047727113371672) (lf 168228701880338) (lf 168228701880338)) (node (lf 1712209) (lf 9371810782835944980538) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 936852085981970444) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330428896601853558792) (lf 109964250480712) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610987) (lf 1144008871808172060) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023641) (lf 950357387439915022) (lf 2023641) (lf 2023641)) (node (lf 3244303) (lf 127555160834096) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 1153049059096592422) (lf 13221798021)) (node (lf 26940786663433) (lf 9371630615761105649680) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 1008922875367522334) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 116011094704184) (lf 876647) (lf 876647))) (node (node (lf 42334217805837) (lf 3473789) (lf 8560226103384309628990) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 9371846788543219826704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 9371810775139363586092) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 846770197561163784) (lf 15772246187) (lf 15772246187))) (node (node (lf 792713258540826760) (lf 14227628060) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103916265447573) (lf 9371783742546483036184) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 8265042170506912530496) (lf 6510223433) (lf 6510223433)) (node (lf 17114816747) (lf 7674584203072756809742) (lf 17114816747) (lf 17114816747))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 105565801316524) (lf 900825483422728220) (lf 105565801316524) (lf 105565801316524)) (node (lf 5973286937) (lf 14161313828) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 13154877508) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 7010591507102250238000) (lf 13745036271623)) (node (lf 89464347826477860678565896) (lf 6862900443329807499280) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893181639) (lf 113261777895464) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 129756533588076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 107214464483344) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040583339) (lf 918817891967795224) (lf 16040583339) (lf 16040583339)) (node (lf 130306155323589) (lf 864793395116638266) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307430383788) (lf 846754804666581004) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1243006692703223812) (lf 94568939094056) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819259559) (lf 8265069170114444247064) (lf 12819259559) (lf 12819259559)) (node (lf 941365585509941392) (lf 9371873840927309676616) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141304358985919) (lf 91270471270436) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10478164980977407000588) (lf 927847087293972544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 1008919572671741980) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 15838576723) (lf 614427) (lf 614427)) (node (lf 3227941) (lf 17181573200) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 8560081973902582349860) (lf 1204359)) (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 9371720695450234617886) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321693) (lf 140752454975524) (lf 6510321693) (lf 6510321693))) (node (node (lf 900799099506311300) (lf 3162467) (lf 1153051258790969392) (lf 900799099506311300)) (node (lf 59926672416781) (lf 7379472327789397770256) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 1008916274136809512) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 140753461993582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 918841536568459288) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477609) (lf 900803493189976088) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 1008918478797406284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315529777) (lf 6494019602851450667020) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893331) (lf 116559775629347) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 113254932480028) (lf 34638576115755) (lf 34638576115755)) (node (lf 680007) (lf 950360685572194312) (lf 680007) (lf 680007)) (node (lf 3326211) (lf 12617859114) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 1153049058962374692) (lf 2483200005)) (node (lf 1324114368224616482) (lf 684626310076760080) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 581699) (lf 7379562407478526738462) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1004403883784994864) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476885643) (lf 3408249) (lf 1044942878306795588) (lf 11476885643)) (node (lf 130304007577765) (lf 7527109330774125920272) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 1008905284121002028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 129751499767816) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907429028706310520840) (lf 102265520603164) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 102816485367955) (lf 900818891721736216) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523155985) (lf 9371846811632964010042) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023655) (lf 140750105968652) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560988168) (lf 113261777895491) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150620029098) (lf 112162266251292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728663) (lf 950349691261059092) (lf 1728663) (lf 1728663)) (node (lf 3440913) (lf 12617924658) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 8560118005998136262698) (lf 2617319431)) (node (lf 57727112241161) (lf 98965710405648) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 837764092583575592) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1044951124375568440) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3383707) (lf 8781695128555888640080) (lf 112709673787531)) (node (lf 11879669903) (lf 954876380364521488) (lf 11879669903) (lf 11879669903)) (node (lf 59928551710733) (lf 8265042159511796252716) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 1153018270757289992) (lf 7315742797) (lf 7315742797))) (node (node (lf 936845489248256136) (lf 107214464598046) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 846777897163571364) (lf 954868684319883288) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912858317001) (lf 8265060184905422045248) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144052310303654074) (lf 882808890587643918) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10671579283) (lf 900827140340645946) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 1008911876090232860) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368537) (lf 14966669354) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 15973449838) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 1153022671488221232) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 954849992085061648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8486430125394151096454) (lf 864793387331960872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 950373883335802942) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794823) (lf 900827137522073616) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040386703) (lf 1143997876691763224) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323533) (lf 116560716267578) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 96766418878476) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 102265520603176) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974287270038) (lf 86864103194652) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1728595) (lf 954876384391053388) (lf 1728595) (lf 1728595)) (node (lf 9445881518900173848766) (lf 12617809956) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777399830) (lf 116561117995072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 1144037459110920220) (lf 12819325087) (lf 12819325087)) (node (lf 1810643) (lf 2097375) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 130857722298476) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 8707691955289546227748) (lf 1335435)) (node (lf 1315075282931302404) (lf 1008919579315667022) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 141300197744817) (lf 918833290633904158) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305045) (lf 116011094556710) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3309923) (lf 1062952878501363768) (lf 1006739467)) (node (lf 97318390292645) (lf 8264916043329066860560) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 1144026463994478632) (lf 128107132035269) (lf 128107132035269)) (node (lf 860233) (lf 846753704886501384) (lf 860233) (lf 860233))) (node (node (lf 9346855575561) (lf 1008913529116033048) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460909) (lf 1008889885857480728) (lf 12953460909) (lf 12953460909)) (node (lf 131405666967695) (lf 123159530864736) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385143260282928) (lf 846773496364531724) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671546515) (lf 1008913530458210348) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124557991190806554) (lf 98967589584924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778263) (lf 1062965519663857672) (lf 778263) (lf 778263)) (node (lf 3178761) (lf 129753781469226) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 846777896155938854) (lf 10000343173)) (node (lf 1368199) (lf 810731505474273296) (lf 1368199) (lf 1368199)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1044957720908464176) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 15944059559947) (lf 3506553) (lf 1071971073140834384) (lf 15944059559947)) (node (lf 103915460010125) (lf 7379562399781945344016) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181279307) (lf 7600896322462261133356) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 6789140484234552836104) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 105557613084700) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 1008905282778824728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223439) (lf 954876383183093818) (lf 6510223439) (lf 6510223439)) (node (lf 729145) (lf 96766553096206) (lf 729145) (lf 729145))) (node (node (lf 828746454143238280) (lf 14228553795) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557187765) (lf 139650057355292) (lf 106115557187765) (lf 106115557187765)) (node (lf 1630359) (lf 950360686377500692) (lf 1630359) (lf 1630359)) (node (lf 3178773) (lf 12617973816) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 1062952877561839658) (lf 10134560903)) (node (lf 31338833158153) (lf 918813493921284112) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 927836086473162792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1071972722139840568) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3506559) (lf 1153052360450097232) (lf 112711552868493)) (node (lf 16040468647) (lf 9371954874934276915216) (lf 16040468647) (lf 16040468647)) (node (lf 100344827939109294114947140) (lf 8265060173910305767468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 882808890184990728) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163456660) (lf 954873082366459928) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 114912858284177) (lf 1008922877649223744) (lf 114912858284177) (lf 114912858284177)) (node (lf 69827243728959) (lf 93468420816916) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12550627467) (lf 116560716128314) (lf 12550627467) (lf 12550627467)) (node (lf 1432213955031851038) (lf 116561654906908) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1008925627771322520) (lf 14161477688) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3359007) (lf 129755123646526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 140750106263600) (lf 40134926082057)) (node (lf 12550758539) (lf 98965710503952) (lf 12550758539) (lf 12550758539)) (node (lf 44535120437257) (lf 116560715268136) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1062965523690389572) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 116561319952400) (lf 9731956875) (lf 9731956875)) (node (lf 1071953479747289230) (lf 6862900447727854010392) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898132676) (lf 918839889180065856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943823) (lf 127552744914956) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136283269) (lf 105557613084712) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 864777994168942620) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 9371954907919625748556) (lf 1728707) (lf 1728707)) (node (lf 17249059008) (lf 17181212708) (lf 17249059008) (lf 17249059008))) (node (node (lf 999903581552459926) (lf 1144019869408149568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551866527) (lf 864777994169024542) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056415) (lf 950357388916310052) (lf 2056415) (lf 2056415)) (node (lf 3408169) (lf 6789149506826970382372) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 846770199440212004) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 810742501530239006) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 950363985986175012) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3375457) (lf 8707800048277673082928) (lf 110510650499207)) (node (lf 26941055131661) (lf 927820693310341136) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754491495030974873608) (lf 927847081589604392) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577798375) (lf 140751447679056) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 878296495538143256) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605737) (lf 954849992621932568) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898083468) (lf 918844287226576968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 6789140486433576091660) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087250813060) (lf 14228676648) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1405158271937216536) (lf 1008893184392282140) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 990910679573217428) (lf 116011228192830) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3162371) (lf 127554489745446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3391803) (lf 140750106165284) (lf 872488965)) (node (lf 810742502000967812) (lf 123159530987616) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 869299194305118384) (lf 7084387480700872769566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1040479) (lf 1044957720237375526) (lf 1040479) (lf 1040479))) (node (node (lf 9597722763) (lf 3441009) (lf 8707800052675719594040) (lf 9597722763)) (node (lf 95119232770189) (lf 918833289694380048) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 1144037459110920232) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638249700) (lf 90169080578056) (lf 15638249700) (lf 15638249700))) (node (node (lf 44533509398543) (lf 10939072540) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 7527046284777389129752) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 7600923351756606799930) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 105565197197376) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 927836086473162780) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777875) (lf 950340894765252622) (lf 1777875) (lf 1777875)) (node (lf 3293453) (lf 104465416306736) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 1044938478783889446) (lf 13221601413)) (node (lf 22542605918217) (lf 7600743184681767469072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459208065340948484) (lf 9371864810638310735902) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1153045214564942040) (lf 1044951123972915250) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42333143965709) (lf 3391869) (lf 1071986466303623276) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 9371810759746200797200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 7527136367765052981292) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 6789149491433807593480) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 113262784528412) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996995733) (lf 7600896311467144855576) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510223437) (lf 7527172407557188288576) (lf 6510223437) (lf 6510223437)) (node (lf 1007675) (lf 129751902421006) (lf 1007675) (lf 1007675))) (node (node (lf 972878684850651272) (lf 139650057658494) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565801365684) (lf 116560715268124) (lf 105565801365684) (lf 105565801365684)) (node (lf 794713) (lf 1044951121959649300) (lf 794713) (lf 794713)) (node (lf 3408153) (lf 130854232637496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 8560172049193664806954) (lf 13355835527)) (node (lf 57727649128457) (lf 711647908646338576) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 105565196386344) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 116012436914256) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 107212047613968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11476983951) (lf 837753097467166744) (lf 11476983951) (lf 11476983951)) (node (lf 114912724082829) (lf 1008922876307046444) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 1153049057083326472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 16577454265) (lf 8265060162915189489688) (lf 16577454265) (lf 16577454265)) (node (lf 123709085524113) (lf 8265060189303468556360) (lf 123709085524113) (lf 123709085524113)) (node (lf 115457101795695841518534718) (lf 17181081620) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1008913531397734458) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 1008918473160097820) (lf 1581247) (lf 1581247)) (node (lf 1007699) (lf 13154017348) (lf 1007699) (lf 1007699)) (node (lf 3522847) (lf 17181474884) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 6789194542823244169252) (lf 1335429)) (node (lf 1368227) (lf 116561923375171) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 7600833264370896437278) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810525) (lf 1044957720103157796) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3490145) (lf 8781695110963702595632) (lf 110511187435657)) (node (lf 59926403964941) (lf 810742500590714896) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 918844280247222312) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1071986467847127148) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 878304192119652376) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477613) (lf 98966247374872) (lf 4362477613) (lf 4362477613)) (node (lf 61028197523471) (lf 1144024268595511368) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449747505) (lf 8707601870102859120652) (lf 7449747505) (lf 7449747505))) (node (node (lf 1677910023) (lf 900827139401121836) (lf 1677910023) (lf 1677910023)) (node (lf 106115288703129) (lf 105557411561500) (lf 106115288703129) (lf 106115288703129)) (node (lf 729159) (lf 950350789967396872) (lf 729159) (lf 729159)) (node (lf 3285391) (lf 96768432144426) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3244351) (lf 8560226089090658467876) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 139652205404286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 954865386187603998) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2089183) (lf 140752455024682) (lf 2089183) (lf 2089183))) (node (node (lf 10403045515) (lf 3539313) (lf 1153052358839484472) (lf 10403045515)) (node (lf 130303739125901) (lf 1144013271063314448) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 918833291573428268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 12617580552) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 12080930844) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550840499) (lf 9371720692151699734552) (lf 12550840499) (lf 12550840499)) (node (lf 44535523156041) (lf 7600959380553625829434) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023667) (lf 1044938477039058956) (lf 2023667) (lf 2023667))) (node (node (lf 10330573011789929414664) (lf 112162266964044) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 102266661453852) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 950360685974847502) (lf 1777815) (lf 1777815)) (node (lf 3293455) (lf 129754184122416) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 846773498377797674) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 711647907975233552) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 1144030864188882974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1594332549051072546) (lf 950363987328352312) (lf 1594332549051072546) (lf 1594332549051072546))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 8707800055974254477374) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 954875280852877328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162635) (lf 7527172396562072010796) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 6789194527430081380360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 14228676636) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 7379562404179991855128) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 9371846814931498893376) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114816699) (lf 846767998940528654) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080595987) (lf 878307492936286266) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 918839882200645660) (lf 1564735) (lf 1564735)) (node (lf 729113) (lf 14966620196) (lf 729113) (lf 729113)) (node (lf 3522841) (lf 13960183888) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666164743) (lf 3440975) (lf 7674674293757002055728) (lf 22541666164743)) (node (lf 1400875) (lf 7084261372214724771856) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 14228553768) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 130856045215854) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204103) (lf 878304191582781456) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040419471) (lf 927825091356753944) (lf 16040419471) (lf 16040419471)) (node (lf 114912724033677) (lf 900822192135667770) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674485122781442850828) (lf 1957999) (lf 1957999))) (node (node (lf 1243008891726479364) (lf 107213926793256) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819161239) (lf 1008922874964869144) (lf 12819161239) (lf 12819161239)) (node (lf 1008921229322190992) (lf 1008922878186094664) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445881521099734106334) (lf 93469494558756) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279072873654419468) (lf 927848738507571264) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114341567) (lf 1144027563506122780) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 15839420524) (lf 1007643) (lf 1007643)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 8707655926492527198244) (lf 1335431)) (node (lf 1315075283132653602) (lf 116562057609251) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 106115691421873) (lf 837768497341087774) (lf 106115691421873) (lf 106115691421873)) (node (lf 761933) (lf 1004399485067329574) (lf 761933) (lf 761933))) (node (node (lf 900803497552822404) (lf 3195235) (lf 1153052358302613552) (lf 900803497552822404)) (node (lf 59926403915789) (lf 7527046280379342618640) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 1144024264971190312) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 5239505895649074839560) (lf 1908841) (lf 1908841))) (node (node (lf 13892837519) (lf 927848735823216664) (lf 13892837519) (lf 13892837519)) (node (lf 3288670225) (lf 918817891967893528) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 1144026467618766924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047094321) (lf 846770197829599244) (lf 7047094321) (lf 7047094321))) (node (node (lf 10671562903) (lf 116559775817772) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 14227406876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974931) (lf 116011094310920) (lf 974931) (lf 974931)) (node (lf 3350935) (lf 107763548586026) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 6789194543922755797030) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 5829855753602429288464) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 614467) (lf 7527136360068471586846) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 116011094638640) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 3424633) (lf 1071964476071067716) (lf 13624500363)) (node (lf 103915728511117) (lf 954865385248079888) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443753096) (lf 1144013272942362668) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 17180983304) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750796) (lf 107214866432028) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12550824083) (lf 918833290231250968) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 954875283671449658) (lf 53331750412361) (lf 53331750412361)) (node (lf 974953) (lf 8560226075896518934540) (lf 974953) (lf 974953))) (node (node (lf 10330573028832560971784) (lf 113262785364046) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150620029082) (lf 113261777895452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023647) (lf 950350790772703252) (lf 2023647) (lf 2023647)) (node (lf 3457297) (lf 127555295051826) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3490121) (lf 1153022671085568042) (lf 2617368583)) (node (lf 31339370061861) (lf 837748699420655632) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 864785690750451752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1044957721445335096) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3408255) (lf 1153049061915164752) (lf 112711552835723)) (node (lf 16040468651) (lf 8265069165716397735952) (lf 16040468651) (lf 16040468651)) (node (lf 44535388872717) (lf 9371846803936382615596) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 846777894142672904) (lf 893005) (lf 893005))) (node (node (lf 936845489248239752) (lf 837756396002107422) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 846777897163571348) (lf 8265006119719660945432) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123709085573325) (lf 9371864829330008408128) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007725) (lf 936852086116188174) (lf 1007725) (lf 1007725))) (node (node (lf 10671579275) (lf 918841538850160698) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 1144019866924613660) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272265) (lf 14161412144) (lf 15101272265) (lf 15101272265)) (node (lf 3473693) (lf 2097340) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3359063) (lf 936852088397889584) (lf 22541666230281)) (node (lf 12550774955) (lf 8264852992934283558928) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 900822184887795752) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1044939574134595646) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961376916589078724614) (lf 116557896507408) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 711652306692849688) (lf 16040583311) (lf 16040583311)) (node (lf 130306960629957) (lf 1008908583192756282) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 101164465455116) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190661) (lf 107214866432040) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986675349635222) (lf 774706000279355420) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 680003) (lf 8265069198701746569292) (lf 680003) (lf 680003)) (node (lf 9408965512754617893054) (lf 114360215797796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 116561320345664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 774706000279437342) (lf 17114325179) (lf 17114325179)) (node (lf 1810635) (lf 950350791846445092) (lf 1810635) (lf 1810635)) (node (lf 3227943) (lf 17181802604) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 936852087592583204) (lf 1597579)) (node (lf 99517413499013) (lf 1144027568137027662) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 927840489888661534) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 950363986120392742) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3342691) (lf 140750106329144) (lf 2885787659)) (node (lf 103915728511147) (lf 9371720687753653223440) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912455598217) (lf 116562057609256) (lf 114912455598217) (lf 114912455598217)) (node (lf 860201) (lf 7231754255613330292744) (lf 860201) (lf 860201))) (node (node (lf 26939175854093) (lf 1144003925751349272) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 810742501127585816) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717199) (lf 139652205281406) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657385142991847472) (lf 7674638245168773726220) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1237139) (lf 102266661453859) (lf 1237139) (lf 1237139)) (node (lf 105016045559979) (lf 837764092583575580) (lf 105016045559979) (lf 105016045559979)) (node (lf 974919) (lf 116011094343692) (lf 974919) (lf 974919)) (node (lf 3227913) (lf 17181261866) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 7674674288259443916838) (lf 11074084997)) (node (lf 1892519) (lf 6862873421732043227152) (lf 1892519) (lf 1892519)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 1062965522348212272) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957888523) (lf 3539321) (lf 140751448539216) (lf 24740957888523)) (node (lf 130304812884133) (lf 7527136352371890192400) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 954865387127128108) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 846766899026231304) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 107215269134364) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447603) (lf 1144013271600185368) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750412305) (lf 8265069188806141919290) (lf 53331750412305) (lf 53331750412305)) (node (lf 1693418338057388088) (lf 101164599672846) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 972861642219094152) (lf 14228676788) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115557187757) (lf 864793387331960860) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023575) (lf 116011094409236) (lf 2023575) (lf 2023575)) (node (lf 3227925) (lf 104465953177656) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 1071960076816597034) (lf 11208302727)) (node (lf 57728185999397) (lf 927820693310242832) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 116559775629352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 140749837066296) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3539327) (lf 8781713156148537688168) (lf 112711552835717)) (node (lf 12819243151) (lf 711652306021744664) (lf 12819243151) (lf 12819243151)) (node (lf 100344237589254090412032012) (lf 9371864818334892130348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 936852085713534984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10403094675) (lf 927848736225869854) (lf 10403094675) (lf 10403094675)) (node (lf 12416606375) (lf 8265042148516679974936) (lf 12416606375) (lf 12416606375)) (node (lf 123709085573265) (lf 1144030866470584384) (lf 123709085573265) (lf 123709085573265)) (node (lf 14093884496544902529118) (lf 101165002326036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 837756402512576650) (lf 116560715341882) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575611) (lf 1008916274136809500) (lf 12953575611) (lf 12953575611)) (node (lf 761931) (lf 1540179) (lf 761931) (lf 761931)) (node (lf 3408159) (lf 17181425726) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 8560145030894435418160) (lf 79791760605864921497911300)) (node (lf 15772115115) (lf 837748699420753936) (lf 15772115115) (lf 15772115115)) (node (lf 57729259970569) (lf 1008908577555300392) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1071972722945146948) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 1008913528579162128) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176731369614) (lf 7084261376612771282968) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8117504253868195217548) (lf 927847088434823232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 129751768203276) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 107215269134376) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953443865) (lf 900806791724777500) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990867) (lf 1008922878588747854) (lf 1990867) (lf 1990867)) (node (lf 141304291655872) (lf 96768163708966) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 999903581552459918) (lf 1144021520621748288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564831) (lf 900806791724859422) (lf 1564831) (lf 1564831)) (node (lf 1826971) (lf 950360687451242532) (lf 1826971) (lf 1826971)) (node (lf 3424553) (lf 846768000416923684) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1106053) (lf 3244331) (lf 7010528450110397169700) (lf 1106053)) (node (lf 352291) (lf 927853686511222860) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 6862963501421172195358) (lf 35738356228145) (lf 35738356228145)) (node (lf 1663131) (lf 950367284521107492) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3408225) (lf 8781587024572645507120) (lf 110511187370119)) (node (lf 59926672416811) (lf 116557896548368) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527523827993837576) (lf 116561117970472) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 1062977069569114216) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 98966247333912) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 8264852997332330070040) (lf 26941055115281) (lf 26941055115281)) (node (lf 1695823) (lf 927851486481334344) (lf 1695823) (lf 1695823)) (node (lf 7449976881) (lf 846766899294666764) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 123158389325864) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 94560953106460) (lf 12953526453) (lf 12953526453)) (node (lf 972894631594852500) (lf 950340894362599432) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 129753513033766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 8707718976887310499876) (lf 1409359877)) (node (lf 1026919682631049378) (lf 139652204838947) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9445602264933595545776) (lf 7379535385880762466334) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 778271) (lf 1062965521677123622) (lf 778271) (lf 778271))) (node (node (lf 10403029131) (lf 3457393) (lf 8707908139066776682552) (lf 10403029131)) (node (lf 130303739125925) (lf 927840488949137424) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 837768498280611884) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 93467615510536) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175837705) (lf 13086556188) (lf 26939175837705) (lf 26939175837705)) (node (lf 1378133375235407890) (lf 7600833261072361553944) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 8781650092566125265038) (lf 954868686601584698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1040503) (lf 1153022669072302092) (lf 1040503) (lf 1040503))) (node (node (lf 31337759301641) (lf 107215270084672) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001528610995) (lf 116559775629340) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827033) (lf 950349690858405902) (lf 1827033) (lf 1827033)) (node (lf 3162383) (lf 107763951239216) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 1071960076548161574) (lf 11074183301)) (node (lf 57727112241189) (lf 954846693550129168) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 954876381304045598) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 1062965522482430002) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217707533) (lf 3416479) (lf 140753327587436) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 954873081829589008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 954868685662060588) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 846767998537875464) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 14227365916) (lf 114910844559501) (lf 114910844559501)) (node (lf 99517816152213) (lf 954865385784950808) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 7600959383852160712768) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523833403) (lf 17181032462) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 139651064430718) (lf 1269787) (lf 1269787)) (node (lf 105565801365676) (lf 1008908577555300380) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288921) (lf 1062965520469164052) (lf 6510288921) (lf 6510288921)) (node (lf 3424537) (lf 17181376568) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 8560226092389193351210) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 6346391609265000529936) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 109963242962984) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 127555966140499) (lf 1990851) (lf 1990851))) (node (node (lf 918828891648401540) (lf 774708755769425936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040419495) (lf 864774695634042904) (lf 16040419495) (lf 16040419495)) (node (lf 130305886871749) (lf 1144030865128407084) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833036972) (lf 78074720927756) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 15944596496403) (lf 1144021518340046878) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416508055) (lf 9371864807339775852568) (lf 12416508055) (lf 12416508055)) (node (lf 1008921229322191048) (lf 954876384122617928) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141304358985975) (lf 8560054943508725055508) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1279072873654468628) (lf 900827140743299136) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575583) (lf 1144026463994478620) (lf 12953575583) (lf 12953575583)) (node (lf 679963) (lf 15570108499) (lf 679963) (lf 679963)) (node (lf 3178789) (lf 127557308317776) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 846773497975144484) (lf 1597573)) (node (lf 1400995) (lf 116561924350028) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 954857689606094878) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 1062965521542905892) (lf 6510321741) (lf 6510321741))) (node (node (lf 684626317392527492) (lf 3514795) (lf 1153049059767681072) (lf 684626317392527492)) (node (lf 26941055082509) (lf 6862963493724590800912) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 927851479636181032) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 140753326932051) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 864780748853870616) (lf 13892706443) (lf 13892706443)) (node (lf 3288702993) (lf 837753097467265048) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465414) (lf 927853685504589900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315726417) (lf 846767998806310924) (lf 7315726417) (lf 7315726417))) (node (node (lf 2080563219) (lf 918828892922937388) (lf 2080563219) (lf 2080563219)) (node (lf 105565532881048) (lf 109955994943516) (lf 105565532881048) (lf 105565532881048)) (node (lf 974937) (lf 950356287525617672) (lf 974937) (lf 974937)) (node (lf 3293443) (lf 97867943788586) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 8781587017975575740452) (lf 2483134469)) (node (lf 1368103) (lf 1144037459110920259) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 8264979101420431556638) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826975) (lf 950357389721616432) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3252619) (lf 140750240579646) (lf 11476787339)) (node (lf 103915728511141) (lf 7084387473004291375120) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 927840490828185644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035244958226898321416) (lf 13087703068) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12148170899) (lf 837768496938434584) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 954873084648161338) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 1062952875548573708) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988180) (lf 112163273736268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 105565196386332) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 116011094360078) (lf 1728711) (lf 1728711)) (node (lf 3375377) (lf 130853695766576) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3408201) (lf 7010555475006696325162) (lf 1105927)) (node (lf 31338833174537) (lf 79167521783824) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 9371954882630858309662) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 950367285863284792) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 8707908142365311565886) (lf 81000834017446539126980612)) (node (lf 11879669927) (lf 8265060158517142978576) (lf 11879669927) (lf 11879669927)) (node (lf 59928551710789) (lf 7600959372857044434988) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 846773496096096264) (lf 1941613) (lf 1941613))) (node (node (lf 7674638247921714299016) (lf 123158389325852) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996881045) (lf 7527136356769936703512) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 7600977398250670227520) (lf 5436416017) (lf 5436416017)) (node (lf 16846315707) (lf 7674593210272011567118) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080595979) (lf 900822184887795747) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 927847081589604380) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 14161330214) (lf 15101272277) (lf 15101272277)) (node (lf 3375389) (lf 15570796648) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209159) (lf 3457359) (lf 8560118009296671146032) (lf 40133852209159)) (node (lf 10994520700901422022666) (lf 7526983229984559317008) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13490512007) (lf 123157382692904) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 17181409363) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 864780748316999696) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 116558433320984) (lf 12819161231) (lf 12819161231)) (node (lf 130306960662733) (lf 918836590645182522) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735147) (lf 90169349013516) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190675) (lf 12080930856) (lf 99516071190675) (lf 99516071190675)) (node (lf 855785096216887446) (lf 1144030863786229784) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008921229322158224) (lf 1144030867007455304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445881521099733975230) (lf 96768029491236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 116561117970467) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 123159530176540) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 15973638254) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326245) (lf 130857453863016) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 846777896021721124) (lf 1597575)) (node (lf 10773096719422698307588) (lf 116562057609283) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 141300197744829) (lf 864790095105359902) (lf 141300197744829) (lf 141300197744829)) (node (lf 6241755165) (lf 950357389050527782) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803498022609030) (lf 3228003) (lf 882808893406216248) (lf 900803498022609030)) (node (lf 11068532859376786292772) (lf 7600833256674315042832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 128106595147913) (lf 116561923375144) (lf 128106595147913) (lf 128106595147913)) (node (lf 860263) (lf 76974940848136) (lf 860263) (lf 860263))) (node (node (lf 7600770206283894702214) (lf 116561320017944) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477585) (lf 927825091356852248) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644899552838074382) (lf 116562058444878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657385143260479568) (lf 8707628891700623392780) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10268893319) (lf 116561320181804) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 123151745089564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 679959) (lf 950367282642059272) (lf 679959) (lf 679959)) (node (lf 3514795) (lf 114360618450986) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 846773498109362214) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 684626310882066448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 122608164405296) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1044949475376562256) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 8264979093723850162192) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 7379535393577343860780) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 6125057697579801018376) (lf 8255266859) (lf 8255266859))) (node (node (lf 10035389090457605750792) (lf 105557411520540) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308986035) (lf 927840489486008344) (lf 16308986035) (lf 16308986035)) (node (lf 5436465225) (lf 8265060181606887161914) (lf 5436465225) (lf 5436465225)) (node (lf 974905) (lf 1153035863212032012) (lf 974905) (lf 974905))) (node (node (lf 101715094462601) (lf 14228553763) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150619963546) (lf 14228553756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826967) (lf 950356288330924052) (lf 1826967) (lf 1826967)) (node (lf 3490065) (lf 129754318340146) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3539273) (lf 936852087995236394) (lf 4764852231)) (node (lf 26940786647049) (lf 864770297587531792) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 900814488306286632) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 1062950674377629752) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3441023) (lf 8781713142954398154832) (lf 95117487743109)) (node (lf 12819243175) (lf 1008922874427998224) (lf 12819243175) (lf 12819243175)) (node (lf 59928820162573) (lf 7600977387255553949740) (lf 59928820162573) (lf 59928820162573)) (node (lf 892973) (lf 8560117987306438590472) (lf 892973) (lf 892973))) (node (node (lf 1543675923) (lf 837756396606275614) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 9371810764144247308312) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912858316945) (lf 954876383585747008) (lf 114912858316945) (lf 114912858316945)) (node (lf 208915397443676) (lf 1044938477173276686) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12550660251) (lf 927848738104918074) (lf 12550660251) (lf 12550660251)) (node (lf 1432179870104240158) (lf 918844280247222300) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15101272217) (lf 14966718512) (lf 15101272217) (lf 15101272217)) (node (lf 3490077) (lf 114361960628286) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 1044938479454978096) (lf 40133852274697)) (node (lf 11611234443) (lf 9371657637358869921808) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 918836583665713192) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1071972722542493758) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593089371192508422) (lf 116559172468752) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 855780697633505422) (lf 6346391613663047041048) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130305886822541) (lf 1144016572014116922) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 12617613324) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108257235077) (lf 105557411561507) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974287171734) (lf 98966649946140) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 679955) (lf 1008922878454530124) (lf 679955) (lf 679955)) (node (lf 141304358772929) (lf 127554355527716) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10551960982613777367054) (lf 1008911880586788928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 98966650028062) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 1004393987374891044) (lf 2056413) (lf 2056413)) (node (lf 3260711) (lf 17181818990) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335443) (lf 3178809) (lf 1044938478649671716) (lf 1335443)) (node (lf 125906229502117) (lf 123159530176547) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 116560313434142) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832804045) (lf 950367284655325222) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033271307) (lf 3285391) (lf 8707718987882426777656) (lf 5033271307)) (node (lf 97318390292621) (lf 837768496401563664) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 1008919572671741992) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 78074452492296) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 1144021517937393688) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460881) (lf 6862963498122637312024) (lf 12953460881) (lf 12953460881)) (node (lf 131405532684431) (lf 1144037462735044704) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657384043480219696) (lf 8707655913298387664908) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671546503) (lf 102266662314042) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648939) (lf 864785690750451740) (lf 103916399648939) (lf 103916399648939)) (node (lf 581655) (lf 1062926485121818636) (lf 581655) (lf 581655)) (node (lf 3293449) (lf 97868346441776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 8560118003799113007142) (lf 13221568645)) (node (lf 15503515783) (lf 7084234350616960499728) (lf 15503515783) (lf 15503515783)) (node (lf 42336097181701) (lf 7600959365160463040542) (lf 42336097181701) (lf 42336097181701)) (node (lf 141302345441489) (lf 950360688390766642) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42333143932939) (lf 3187075) (lf 1062977068025610344) (lf 42333143932939)) (node (lf 130303739076749) (lf 7600923328666862616592) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 8264979109117012951084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 7231862342004387381256) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 109962102112284) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973740197) (lf 7084387477402337886232) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465169) (lf 1008922877246570554) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 12617629710) (lf 2056315) (lf 2056315))) (node (node (lf 972878684850667668) (lf 123157382692899) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399665325) (lf 900822184887795740) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076798002143725928598) (lf 950363984912433172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3277077) (lf 114361557975096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 8560145027595900534826) (lf 13355786375)) (node (lf 57727112224777) (lf 116557896450064) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 1008900880973791272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 116011228954686) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 734170311808974864) (lf 1153051262549065832) (lf 774698310208405636)) (node (lf 16040583345) (lf 83565568294936) (lf 16040583345) (lf 16040583345)) (node (lf 100344827939109294114947084) (lf 954876382243569708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 1044938476770623496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 116558836031518) (lf 12013707411) (lf 12013707411)) (node (lf 16577405107) (lf 9371846792941266337816) (lf 16577405107) (lf 16577405107)) (node (lf 123709085556937) (lf 9371954901322555981888) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902398014) (lf 12617678868) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 116561320296506) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 1144024264971190300) (lf 12953575611) (lf 12953575611)) (node (lf 1007709) (lf 1728700) (lf 1007709) (lf 1007709)) (node (lf 3440927) (lf 114362363281476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014209030) (lf 3490139) (lf 8707718983484380266544) (lf 79791760605869320014209030)) (node (lf 8633913990596238000266) (lf 864770297587630096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 1144016568389681192) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1044951125986181200) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 107212584484888) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176731336846) (lf 7379409281792660979736) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707800064226900869260) (lf 116561118920768) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 17181016076) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 109964249595944) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543145) (lf 918821190502694940) (lf 4362543145) (lf 4362543145)) (node (lf 1728659) (lf 1144030867410108494) (lf 1728659) (lf 1728659)) (node (lf 141304291655872) (lf 101166210285606) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 999903581552427150) (lf 918844288233209928) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2089151) (lf 918821190502776862) (lf 2089151) (lf 2089151)) (node (lf 1728715) (lf 1004403882979688484) (lf 1728715) (lf 1728715)) (node (lf 3506473) (lf 7674593222366639472676) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p39785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf292dc5c50c2618da92cc75f23be18da90fc1cb0e8a1d5c0f386d502ca487a873c62f07f6439a92bc1790b0949562e492538d361cf28e1c3d503a2470a319c5c30a9618ca928c1072205493e34486a691330ff40fd48219042193444f8898a49b0c7c213524b87763142924c671044d46ae0e4874107aa079c8d591c2a48f079c8d588d087c318bc1f052458c5e0f9c8d3805903fd469e31783e723d6469c0e98022a487170c2a6863487c30f8487352418212440a91fc61323a947f6419883b11a6223c3ed888d23fa07ca8c2c579230948f68ea818b112207cc3f2c83f0fc948ee30e85630c8548e630985c723aa06bc91bc889246b22dc3e35233918e23143ab521fa43e3162918c8331076234c44787db111a07cc2f08636a36f46dc0f951b3a3662342917c833081148b61fb90e6a45718bc914c3f72351489e31683cd0ee647e68fc842ca44b18b41f781fb0c121dba8f6d1ed0fb5488e3a587490cd54886020817d0032039290fcc5d243b15e430f8584a43715e42c25219888e160290bc6110c4220cc44288c3081a18e43898756a42b19b43715213817207a2908c0e903d202e40a5520f8af21602906c88f1119482e0e581e6a413079c903d1bd0f8946be0e4818b235e07ca04cc18b2395025e04b8007013148163ed88d310661032901c683240319b435351ff8dda1c728fec5910c6d47ee1ff91b0a3f30b6c1bb51f78df21bf433551f585ce0ec28f9c1d10c4e07c407786ff18b547c619683b0a3df0fa421451e78c4a479a8f6c8d31109470e31291c2a3d718bc1f391e9834207ea8f3c637110a234c8e1c7db11a2470a8f2c323062e3e8a8f1c40b23c32234447883aa3bf22148eec8d311a1476e1968372a3b30fcc31781a121cd475e11e8378a3ab171c31b51d38ebe234446991d19066102a8e7c46b0965473646388c4a397189c1e781d103e5472637391c7818a471636a8efc909f231c42751c383e616843af5107a20e23128e0c199037d46fe07781368fc7223c3f151bd918e1f428ddc069026d46e6446888f117546de20591b58fb646ce4698832a36306643988372a35f079c8d6c7db2357234c3e751a9832a439a89bc629226d469e0ea81faa34b187c2238582a3470e042e681b28fe3131c87e469180fa1fc445f879a8d1f1a4434785bea3431d348cfc7310edd467602080e4a33709e433551999176465e44787caa32b1d643bd5193902a1f9a8c8c66d0dc9463e14086e281cf1b0405482ad04fd02ce059860a81c7038c00480e6a31b19b48c5c6890d49462632886590d49461e35a9186846b01541019189046a192c10a9181230d462610187f1117e1f9c10a5187814209c28c2c61b0b09460e34384ac888b10c426c8444a303200c3f34849910621228bfd1510fcd45f627484f90c1545ee020817ca2f30a7c13f517788de008a221c431088545d62e885bea2e719b435251718d761b8a8b7c1db03b2008a8b6c3df07611e163c28004846708143408232a2d7047418c516983b20ed2194c2050651459e33a86e2a2cb08241944463886e13dc2315163886211128b0c20b008e0d3c116515f8f7a22bc3d1515d8f76205645f88148f9b06cc3ccc7990f99456e3028500a2b32064457880680cb01942df5157886e118a8aac1590f0f08244208787102a0caa15dc20b00860aec11251539182204a8a8c8bf0fe12276105804b0cee08aa3fac6830d491e2e3c587f48f2b19343ca889c8a3f10e4032851f0d1611ca8a7c6e1229b1af435f860a847f19ac011823f0cd6008c39981a306ed452e04e828504dd45263f99147918220128a2c159064d206e36086e28f1b1e3440d47a190061e828a1c437009619dc22f5141886e012c33b84608f83081411947918f221f02401c8bf1005205e3f988c1102d000e1048002a27f187c27d400380060caa282c5ad06ed13fe28285f509fd1e9644187a4908b22bc4224239840a08e289ec20b009619dc11447eb915e1faa89dc033043544e636580b504fd225e3c588970c9944de30d85cf0c851bae16086e78dce1944375513591a61f6a899c66f0d4544c62a1869b21a112d602984b4a25f19c4351512d816a182a895c7270e7a103c45a88b7106d44a634d869d17f9449e4548852a24b18a42ea85650c85448e34d8afea2431a6c60c46ab8d56193c354511f8c5215e42e785bea23b09341208ec0a23718a42aa84c10a45446631590fea22f02a414f80de893f127c24785bea22b445438a8713214d4456837870f20e11d463a8874f0cd5444e87482012223075401144b58cfa08da257c4b50b5212ba361c6c50d86182a887c5d9038144362ec81c2a217184c0f2863522131f44883c8c7110d441625c84dc90e318b42df87670c151e5e3cb88708b3716842cd875ea20718ac23584c10aa6148a880c6290ab243fe2358526a1fb11ac31485590a4543ee3a68770a1f318a42af861d0c8143de31687310e9a1dd417683b6a1eb1d34390833aa1e7189c0e8874703ea43c63af90ef8fc6223c46d50ed83960e52875c6cb0c1507160e285ad03750ece1d180b304fd0ec61d98609076143a60cd81d30401439e0eb81faa1cb1c2438290bea1c7183c2a384dc9e1318842a885c70c753afe2e386328157029c055860a9d3b199432880470459085e101821680533afc01780291d393afe78480251d7d) (ReplayFast.packedGroup 6 0x6fa3edc3cf236e16443ed4409a366102296cc55709f54b5e45b8850a5ab48dc0d547d9907e1f62961d2c303654a163128747250922c639e88b111a3234c31288d10ebd4b4e35092d0903322bc40c52d1a3721cf2967c6130e8e072c1ea91e7a3ce16442c78968a44f489c91f52cd8e6218b437683ff0ee94aee03c92baa59717143a383d523cd4b1e0ca862f08024b1a964c62f2591467e3178401233d4b2620181faa1ff18bc08a90fea58f04140ff52c58b02486422686e4a5234a44208529d83664a743e352838c4e4a0a3edc627081e20cc41b88d3116e1f6c45a81f32587168439e52c1a37a20d295fc313257b0dfc20752bba51604dc42888b70f654ae6233848897eb185c5fa52b7916e229295ac0f101e620743c7c00511061e3a92bc3f524ad4ace1f88fdca563184c0e4923d8c4e48f2957c66d0cd54ab60c581aea55701d40d952a98c5a22623e8c887118e1f440f452a783761a7494452a5833216fa951c19903794a862ec808d02aa054c05280e5008a010425685bb03791ec68de87b0a53f449c3e4529d916e492a94dc10921f94a663558ff08f7320fc3dc486991a621a294bc07500f22c8a0dac03901bd06ae0da8591035548a63149228a52b477445052938bda177c0f35291835e48d441b52198af24862947c0c50a6604d2946c57923494a2e35085c900f2119c29c8488a50320f4208526986261042453c8a9114d4966310837f24b60c4c8f95257865a470a925c837082148b637b871ca44f223444788bb243f1a7439e51f3911a223c41d8410a3a71d1439390f2a36f189c8db51c3871246c2462c57924ad22ce45988c4a3430f3c0c5840b236a472a8a9d1cd106943de1fa81d721ee316a879c3d512d318944b450f18c4a474a4b6c17912d93186173836e98bb05ec0b9802298b718bc0d081d70401315e03b8c538d361222628c5bb0b720dca5fac0c503c929e63168a78970f13043054a7987ea48b24b5c96b06ad25b62bc83890ba60d6c4b5d13d0b0d20161ad835d06b11aa60cc838906de0dcc2d5926f047607040ba80228b0b1884308874124b106ee3548629037625ac4b68b8718a2314c0e58c5b18ae20141e4861921e2317489b861b2502191453c877708423184393858517ea0f548e190f31f4a234c08e87cf03d116162bc81a103fe16140bd8345234e018c1b750f18b9e317262dcc5118a61aa431481bb18ae201421484250eee31847e483d517ea06840ff811505c2316c37b8fd298a306ec9258c5098bf0f743148777234122ce46388b298a306ec1ee8c57084a31441968c5987620dc6167836f86de16f41b84c5783760e1c6284b0b8fae223c46646a98d522e1a4b4d0f103e520161f281ba8d5306ec62f85c50c4210144b486130c6e221444388d3118e1f6c41187d1118a49a462981cb18b22fd48e18c610e620fa43a2875703ce07a40b28c5118ba0e1c9438b0b031607cc0f880e901364a2c90f85ad0ba20dcc1bb922718ae0c9411e842107321aa413686b30d360bf41388fab23e620148a98318a51706ec628838718ba3eec90f87390ba24a263558fcea50f066493dc5d3037d470e3a391c298b3072c0dd85c50c42184c31b8887118e23143e8888511a621e4434896b12da18bc0d083e723d607fc2f8860301d21d143ab81e703d205946288c5d070e16142c485ab0ba20ddc62b8063234e115462c80c50a82134c53c85ef020e164c2888c5aa4d306ec1ee924b18a20e1c1968429084a0ec416787790e620dc262ac5f70bf20ed244cc3f5234106ee44c8c55037649ec585838118ba15e42e79137250229e41919269062e0e3c7d1834b0b094a1639383d123a54a0e0f991b5081d4a06892856318ae1aac62c86e724ff1a6c93ec6d51fd949ee0dd85d7033231441c481bf02f2317293cc6250e4e0f443a383170ebe47a68d9840c83772e1c62a8c5f0c42496c442888d11a6223c3ed88d1107606ec585838123d22fd40e4818b239607cc62983cd07a63184316922d8f0646828f4c62f034248b462991e9082207fc082831714f149d608e840c83772e1c62f81bb17ea07240cc862124b6221c46387d10c2649d2936c16503cd48462e9921c83772e1c62a862f033248b4629862124b6221c46387d10c262234447883b2416059444288d311a247a40ff810514f2224441f87b903760dec93041bb94f203a40cc8c55037606fc03485d918ae153418b8136a3d30f342008c610e4e1d1c3af4899a4da2e1c62a860d18be188492d8887111a2224463888f116e1f4441d87c723d229e493c8b0b070222648d184110816049c1e681e90be207245fa51e9970e317c3108c5524b6222445b87c7111a223c41d8887118e1f4444288d30fb6183493c8b0b070222648d180690822102c18183cd0be22fd40e4921103e117c62fc85f123d122660c3818b11322fd293ccb8718be188492d8887118e1f44306819911322fd40e4927583ce059493a81bf0ba6317293bc3f523b549d61c483cb24e71e0c7ea5271811a443244cc5f90be22262937c0890106008a936c61b18b920964638824a4d71be4395487591a621d42d1472b8e561cbc3355269a4d2449462b86ab0d363f02934ca7918aa0c8c18b8fa0907b20fc41e526791b221be454886ea1c7438c932c5eb03d1498e03b81b2a4c30c5c208525f81c6031477f525d818a)) (q (ReplayFast.packedGroup 6 0x62c0e481f0a64f184c31b81c9110a44d40f85325a3be18da991c8870c694c86966931f8a1e1c5c3cbc7971155213e240884f09b5314e2338c52a63b1c9c98dc7410ebd4c663038528a62f1b5438d5315865e058a989c4c10a414c462338514a61f119c25c8510a61b17ac288530b8336058a984c3cd04014c1e3c7887ca60b464c19553038e621dba980c66f08bd4bfe2e8921aa5fb1b5438b52f3a5e610f42c452fb8f0a1eea97cc04b0cee08b297bd1b90c754bce96b885f0d3612042ce873ca597173431d52c58972143a95dc61325e5496e196836ea48b483c90d817b08bd490e26d85e90ead48fe024845e973f2e7c0675239820a316a918c6cf0a0147f637b850e973f1e243d140ff81fe2e7a8e9c165243946be01d803f0b0546ae0d1805f0b7d469e36a8fe8a2f305942c3514b8c3619028a2c0470b0d44ee0ce8022a23b188c91f4b218ba62c82889c5792589442e29c92ba91a706848d348c783424912460c619235522fe3109238916f188491848b58c4e46ba457c62123f922a63179112913f1884885489b83a2474a44ac1d12595224e3109242911f188492d4883841e45e2440c24b223921fe1049144896b094c25a483f840e452a101c203227507d631381f484630814118463b8c4218ea195c20906550c9e104832684e3081c138426f840e09ba139c20704e511062188440842b080c10a421b8406086a288c6230a2118e631086388ebf18943af41f98c4e07e20f8c62703e107de31381f68ec318943b0475d8c4a1d723b2c6250ec9145e31185168a2b188c28a450f8c46143a289c6230a2508661018218900320fc4004877911e21da3dbc88f0f6d1f5e44787d690ab223c42a4789915e1e223dec8af0f791e76457879c90f7230443d48439182210a3f4c8c10fd1218e45488628f6b22a43da45a3916e168a3fec8b70ff9217e45b88b490b3231c42c485b918e217a407c8c7101d20c6469885a9047234c411479390621e4a425c83110951eb644187ac8f3f220c3cf47bf913e1efa326c8bf0c991e1645f8784905322fc41447a7917e1e9a326c8930c9921f644d864c90f7225432645ef910217ba43cc87d0bdd21de43f85ee90b721e42f7485990f617ba2d1c8770b4512fe42c84be8f27216c25f40058f2600123c4c789000943ce393874703a243ca97ac67d046f081411b46338c4218ca0f9c62703e54bce2e386358c4218d290cc5d10c3e48623b1c6250ec548ee314923aa5e300d48b15187840e461a87dc62d21f543d610890f4845b082c116422b841608aa22dc43708b5118621b84608e4715f439143b3841e0eca0b1c57f02c5089e10582268453082c114422584160892323c6290c8d191631486448c8718a432146418c5219022c4c5790b11160e2bc85828b0f15e42c344c98876132222ec43708b9117e21b845e8a4718ac29146498c521922239c43908e509fe107827e8a4b18ac29245218c561482293c62b0a4d14a631585288eeb18b43ba476d8c5a1db23b8c62d0ee10cee108833a83ff18bc0ff41fb8c5e07ea0fec62f03f91dbe316876e8ee718b43b9496d8baa25b262dc3f318b5039e10780e6a273083c89c50f98baa43e2874c62f21d14b4e0d092b787fa08063178200a4fb11b42df523f83e217ac28851d588d6156c25951a58dce3afe36a8ff49997171c31081b3246e3afa664c4c10a01331e3e68890998b10042f8465b8cb61a92243c6a1090d330e315846b0b7d2c860df81c302e249ba548c4970b7d25b6314927c92d70c5438e48998c321f2a446c6192415214695b885090cb2334429c88f10c9213e427885e8f9707240f340ff8c3206ec4b68b2101fe331c2e785d11992330c3e3c62123aa2234444888f116e22ec3e392c28b03188491f40ff81fe1604663861b037644dc892855f15220c8c18a8cca8b0306ec34e80ff12da2c846618cc70c36121e2bc807b0b9a0e0c3e585a10b3a06cc3e488a910a6121c21e858081ff25b459085cd03760e0c4b5862d1992188491f888d1112223c45b88bb0f8e4b0c6618cc70af21e0c34e873d0b4248e444c8165078e469466286e70daa431a07cc0f901fe008a961c5cd070601ec35092c292db25ac31681bb12da175c2ec8cc30d421e0c3558899078e430a93ec61d0abe190a665ca91198a1b9c07186d5018a3c7a4b6c1bb0d3a25b44b5862d198e186c89b8ccb15220c8c18a8fab0d56157c66286e7244f1b547d64ccb83761a7491d9125198a1b9c355927c99530654873496d92d618b4663878311320f1c4b646378c4218da4b6c96d195125ae0dd8ccb0c4a1c9c4b58b210706173466392270b9e17446648cc325a648fa977d2090355474e0c591d2a44f331c913861b0c521dec32247cb8af217341c186a125da1cf42cf88b9117622a444788530f96121c0d5843d02ca160a976c5cd070601ec35091998366466439e522792d62c842e681bb0706332c3938625244e33224b5c96b0ba6331a4b5c96b199218a43bd8cc70c361912975c61d0aaa13ea8d4c629235125ae665896b078e4baa4b5c1bb0d3a171439386250c3218dc654888d111e22ec39e837b065a331c2bc896aa5d732a44b68cc6a5d30e240bc928692d7331c0bc896aa5cf189c0c581f2a5cb2234447883b25c70dfc20852e18a961c72924c20b24914b7e91a81b2a5bb059490d52db82ca) (q (ReplayFast.packedGroup 6 0x94c7fc52d18b8a1a749688636a95700640c154a98156444406f54a78cea089aa52c617019607aa0f6c61b0b9e19120f1c1e30bc207b2a51c5c50c6d52860b2928ca93f1dc43b9872f244552763078634a9370fbc07c54998c1e151431a549781c63bfaa4ac0452927029407050e3910e216c8de861321c5001600284428bcf038c7994433808e012c2c141cf801a05f490d41cda4a633b2013c02725ce07dc2f381c9039e073402885a302da10cc97d52f7879a4ac2929c5c50a964bdc92954918dae1b54656542da85a221a4cfc211041e0ec44cf548f8b9a1a6c03b81b3253e122aa46c5cd035d521e30a9486a91717a4287548983fe181c2dd8528a90f1b542e7861b226e14ac25c935d11aa216c9c184daa79b12e437b84df279a1d72a42c5cf0c36520690794812435520e90d920f02be5206024817ca8ff17dc2fc83b6a8fb09d4162547b8ade4a342b654798a4e14942dd860704014a362e8928ca86b19643515111808201142c140f9a8ea03e40cfd47503fe07f40cf9110a8571cac3b9541d81f604040115409808650aa935c5492811332e1878fac8f231dbc93587708da71534a1a44778b8e18da037c85b246a150430885c70c42332c0d7802708ee01bc23e88750bc615dc26e84db0da621f43c8941c908716b42dd84b08f53110442187a8820711c40818522a00f0a448035477822a2fa2a3ac1d3033607ea3f7c7ef08814c2e0e9930aa8e7221c2c054718972144a932d26509bd51be13a83b0a8db18143b8546b8dfe345a8fec5430972119c8fe5469820a07f2a2ac61d28a9519e2e48b5aa44b1ddc912546587d6518e08281fea44b518c32285ab0b5a4892a31c5f90bee0fbc9b983ef0edd51861f581fea8bf17542b28648a8bb1a6c686545b8d363fc2a13c3bd284d51660e492e6a8af217c39e54558ac6191aa29c6d5289d5146062861703d1513e3a28756a89b1b543ab544b822a07f2a24c4c90c15511e1f68772a88b21dc466544384fe0bb4a20c74b0ee950fe36d8756a87b16b43225437a86e50fca1e904ca87f0a0c1478f14a87b0a2478d5437a01e50dc802543b85060a4482d5439851641e2a1bc2851e0d50be2e2942ea86b01dc66554338bbe18daa18d1df0c6950be2e68b6c8d0f1a1c34285bea85b216c26f542b8cea0afc11651b9a37218d2a14c5cd10be48d439e85a1035d509e1ef942584ea0edaa11c2750585508620f8644a83f1754322541d82da02fc3c7541b839618640f454199dce3a7c0938f3aa82f154431c47cb8c261f2aa02c613280a223aa0ac1cb03d1504e1ee83bb065a31520c2c895163d06060c2800b0301227e2a380c5113d50468e687dc98b30024048484b87ba0e1c19683bb18b100164258004a81f010c06f540d815e008a25fc897097d1e5626081150a5101ae3ca806b0009502e1f383bb070e316c196836f05ca0ec2a04c6d509bd459e3609166a80f44242c05405910e46f43e552ab87064aaaa01c43b0c15500603c8136a7ff22443dc8136a7fb0fb437f8772a7f716f410053f98476008a9fbc3830d3a0c5403a8268a3b716b42d583dd23b54fd633a804304594fce35d866aa7e30fb43b753ef80ea0e0c6654c5998b2109a9f6c32d0e9a0ed29f5c2f306ed4fa627586e6a71f03bc9c78512a7cf03bc0f853e5870606ea9bdc1d126f54f8e36a8ba2a7c30f9421353df8d3a06ea3f7c84b0fdd4f760ea810d256d4f6e34d85c90e4e189425c84670dee143c436886f277e23642f2875ca7b31b549ebc6e71fa14f562e484670c460724077851510da21cc9df87e50b2e07c29e9c6f70e8247749c5876101d20f340ff53d1839207ca9e7c4730b7d4f3642988daa7971d1441853bf90be4b5c2d1873d0912061c1bd93bea72b4e540f853c9a51e1c1c26f53c7a21218da9e2d20d0c6d4f0e05280dea7831d343ba53bf80d2070a9dec19903854eee2358520a77317a426f53b7919a483431c53b5897220c29d9c5bd037d4ec623392c4a75f040c01153ad8402042e085811100454eae39c8fc2a23b119c88e53a98d6220c29d3c6cf0a054e9628a81210e394e8e19b8722a74316a42dd81c0a3ff03a409091ff0a514e7e2608528a73b19dc8ab539b8dda1dca9ccc86f11154e5e0ca81c2a72b167c28853938dfe14829c8c6f70a2a144c2cf938f8bd607c29c6c31503754e2e8ee886927131d0437b875d0b3a14529c3c6ed0ee94e1635d86e4a70710f490753818b7214a28e4c0e323914dfe21e84dca6fb1bb43ae537b87aa4b9a9bcc04508bd4dde28792670eb94dd691a9338a6e716f40fd536d83424db29b8c46701de4ce49b7d2d709114db61fe81faa66f172c2c4843d09164cdc241536b8b3e06ca9b4c03f01214d9e05c8502a6cb1cc42008774a6c7137c9b0c8630fa94d7e02c8090a6bb1d049a7c727269d4476077911ca6b702449acc01302f94d5e20193558e9a1dba9a9c86f0fc14d463a0875ca69f1bdc3ae534d8082037a9a5c72d06621c8a9a4c5e90eb94d1e2f6875ea297173c8a5534590de144a9a1c74126831c9c3ae533f83ae080299ec01902f94cee01c84fca62b067498a53398fbe21b488e53378b3e1ce40d9533580220242999c7470d871c9c3af451d8d86147426445858e4e1612998c4670a214cbe01f845ca277068c89d47f181fa1fc2996c1090a494cae0848152a653) (ReplayFast.packedGroup 6 0x1854a2991530819473e2ea8559239d4a0e1898317146d44ae1e992830b2244aa3edc1d10fb55736189830b0375572e25c80ef03e24d4c28855c986260c340dd51d187a64744ae1d13523ba570aae3c30b082157163ab93b98bbe4ee28e8c38123a14a0e39383d3081e4a0c41985ed11a1570e1e995c18d8617b4973440987a21024ac355bf87e2496aadec5cd07021cf271dc5cd1c7556ee0e89581879e5602671cc1319c603bc54e55b98972119cad1422d84fe194411655b7887215ec2df55b58c1e18ca06bc0d101ae008aad9d1730cda54d2ad8c2db05ae1dd2ad7c2d1059e0ddaa1ac33302c5064e328943482c7064c0b153b38b564ecaad6c19700cd56ae108820d06e956a625984ad295b19bc8ab408192922534011407f8d3652b2000c07f00020202a7fc19929fd569e39395a58dee1d8c9339470a79707449e5543d83fa07fc2fc943cab471c9c3a386f726ed56865ad8b692b3f1b5434d85430972119c98f559d8baa1564321559b83420ff40ff55998aba5654acbc5a90c85565608486ff0a4d564e2ae86430b5216b42918607256d445632f820d041e199438082f896271a7434d8b12a0db445483655918c2a514aa21c0af28854aae2e692aa8dcb1b0437254f1850a53c26b2c53b1ac953de12e94f6a9bb0fd4a6e5439850650e29f6c3f527d91e4e21a8792ab1f1a0c8b954b98c3a52e2ac6c19503f5535605494d4ab1700f411254678b9a519a8edc38723b556260d092c8888b00c422243e1832a0f82aa8c5cf2aa1561e3a383d10d855616192839904da0b241a182c6ab070e2c0cc94eca3cf1d041e991e6ab0348140fa557f8c66152c445957d914e1c7a8bac57922e949de89a86270e8a472c0e885971061147630580b10a39426e3989276a12f075c95b4f23a1363c8c26c9096aad310dc21c865d0caa1744ab4557b87be1092abcc65d0caa1a92abbc6d50dae2642abac38d08494f3629893cca5d710dc21d92eaaae7173c30d920eaae310ec21c855d2adf0424291556d886e10ec30e856309f555ae21b84390cba19542ea85652ad31a94255556786420f04217555d87da10b2aadc5612ab9415e21b8ec98ba6483a75bd0d121061c1c86948819d6e556c440900104ae3b2280ed01d20ad4f8618d93e0aacb0f54ab1c75f2ac316840f943a98752182aaafc62d0af610e4952c7312549281e503852f0a822802503ca070a6a27faaaec437087202342ec84acaab73adc7689013048a40e2aacc1a106ed1b9615086e4910702a4441555787025232428c5372572214438f555581fa131c2915553a9ce1b8435e876ca62f152498b55518c36160aaa7c0c3018a302aaa6c3bf04ea087c161554b861e48f636b871aa3db0e1c2124e378c7247b40fa4e2b8bbe17b491e4e039c6e380c715554987be039a231c0450ce6118a366c6cd0cd512d610284b4aa8f051406f5545841e09fc33180229c070a0c7014dd3808653026e6cdcd1bae0a0c6e955438ce238b602182289b4738b41448da2aa27544c4035541a30253d2a9fc263037554f612c828f037554ee0e892e6aa7319c4a9bc03d045154d632c86e4aa670d141b95531851e4c12a97c34906e5543e202950eaa5b09dc01150a589721d04852552b894e024a9fcc27727f154a6403868100aa1e2c11c55278fd6086aa90c7e702b25482a92d1810435548e0ac832aaa432054195551f8d6609c2982c15923334c1410d5193a5ae4ae271dc18b233138968c9821a9c2b00bc10d4e0d82de4c526fcc03b012537de6fc8e0d1bee09647124e0d849a09047064df99bf238ec1238e14aa3b1de4213551b8b863522a8cc6111129545e3a091e6aa2b0f5464555138f161f02a7ec05329f954461c99164aa1f18b4314877f1be554360508270aa171ad4138550982320382a83c05529f9541602e802284630154118550387a631fa11bc055046d54063f39151046108568c08214a9ff0e240e154fd8d0208da97ac05525e907960e4861303c92a16542853b151153e62e2863a9cab1f4431c4e33a30209c26ffd4f91caa38cc12c8dfea9f7175c32254f9a9f238ec12e8df8a9f309541318e0ca9ef096412f8ecca9eb00bc10b54f3893a450aa78c09d04e151a61f59468a9df175c91d54ed8bae06faa75c11518b553a618f8424a92700e409d94929ac315146b04d658a6214dc6b24d618a76152c6b054e78d761b82a72c45309f5538e251866f007e1182a70c15d015a008aa6fc5c30c7553761df93eca9b716342cf863523da07caa6cc1a128c1429629d86f7214a1d742c7859d0c6a4e6428750a591b2236c437920d0a1e163431a50799e36403c14a9078a0db429483687112145535e34e869b19253fbe7f98faf0e223fbaa6ac2a500860392a69c69b12815346453888aa99f11d435154cd8d3a3242a56c69d171d3b0e34d8c669d6f3b0c12c824d04ca3ada761d4ad04be091c76154ada95a3ae2a5aceb11f0a09147bb505b8076025280ed01d05123caa78ad05b296a3c541458f06a96b0a34a5a505b9e5e4084144905aa997007400780e4a9931a6c50254c783ba182aa62c015002e1caaa61c03d298319d411454bfa97a152c2a289fea97b281429b8a1aa9771ee444854b98aaa1902a5bc69b218552d614a9004a96702ac9a65323a37a4c8aa58cff5051a3e72a57c3931f3946e68dc873ca95b)))) (q (q (ReplayFast.packedGroup 6 0x2fcb7644bb880a0f14b6843c3897602fc1e18a53175a0c5cae743c3817e10141e284bb2da6132c2028a9f018a1b5418b8ef707863f4415c8fa289775bbc30a96c71772171431b8885110e44d441191cd2daa07441e7874524ee472c3488395072e12ec25e818f2deb0cac8acd15904e15b56b6380bf17595b1e05f8405078a5bbcb6980bf080a0f146ee81c90c2a5b1c3138cf50b8a18dca028731110a221c4488165237a473441e81e92de61cfcb6a92b108162cbc1bd9286ade7185441884d30ead5bc634d9288addf02fc20283c52d8e44dc2b284cb1d863f3c36a96291fa15bb620296c72bd65bae3be96e7880a5b961e28fd4a59b101496656d5880a5b52966c3c524e509ce36a8fd0842b1b6c06393b92bc902fe96684052d8e57ac30a80bf1772171431b888523ba5a8c5dd40bfa59a1014b6395eb0efa3f541e582811faa072430a83912dca171431b8887237a473436a81e91fea1d5c05f82ab056e0af43a18f9d1f623dec139831304295b96b678d1ea59b5b34b7296c70daa44dc295874d2dce294c18b96e911464b3438d56e990b64734b3c9242adcf1b5489b852b0c361d342ae9125176a2ec4990c4b908ce1a6c99056e5ad8e5b340e48615226e173c29591852ae6059421e81e70faa1f6443188cf0daa490e30a9242adc7229c465538388ce1a6c2e4861b0b9e4e0c90d87d324d95b7630b96dcadc307b4202877aadbf1a6c2e4885f2706167492a56dd818a07a48de96db906a4982b63d6c72d6633ccb5d88352db34734ac856d782ca06f2b6ac3cd0f855b4e1e796d187fe3f22b67c3d325655b362028a78ad97229c3ea56c98d3a31b29b1c0c526c65142aabd2092aad5b1eb598c6d2d8634741fa873127821b5434e83130dda5b16b488718ad871c9c1e9874121e15b062988b92ad6b1014b5a56bf84ea51fab5ec37f25a15aee1e7840aad730dfc188840ead6f1c9c96856b594f21df2a66c69b299958ae1fa962aad670dfc63656b18d3a1a6c640512da25a182a93ec73324f95abe39896ad87ea4f023edc3130d3a0dfc3ed56ab8ce6116ab4cc0e92d31579630a943eabb303a4aec48678a92031c43395e4ad531b6477e56a78baa1564320568fad1e5102896c74d225a0edcb52c6cb09915a8e1e9931cab9f0f3cae756a18d361b5430a94532d362da28e7c467109d46ee4519316a20344048e780e923755a7e451871ead3b59e4270569b88ce12e42a188c3119a232c434885310aa229c28884df25721c7c07480b900d25a66181814aa2ef10e48bb4867826a1ee443356978f5e04dab4ad35d19f95a4e0638f38ad23574c208568f8ce619b4255568d8d3633e2b45cd491aae1a6c25c9456a7074b5c9c184808f934aac34e87c8ad131814b43c73107fe1dd2b42c69b0e3d5a0e7f496291fcd5a0603b80ef08ce4dd48d1567f870246844ec802687870f0c9eb55e58a925792ae5c6272b9559f62c98858ab9712e407785332b9607c42c988590fb9040e2ae8102acf703a487e548fa91e59e621e9572acef157489b56758e620ffc3b955eb8ef607b2348c6152bd512d625a80530d215706196946e8f871e0c3b740278702062c2e686270e4e0f4c3a0875f2b82235c46d87c30fc6468c01381aeab8344d48ee95c0a233156c88c54578e2e4c7c452859d28ad59ce25c88691062164c96256719ab60f3c69f44cf899e4f2ab37cb55079e2d22b36c3812341589e3279626acd7195432e86a2acd31a1c35156678716579ab32d4911fd9598e3558fe6acc3195c32f86a4acbf0ddc1b7872d0675597658c8079148d596664a96591595596e34e8ff0a73b012c9ce4c959516325403b8eb4acb31a8403d8ee4acaf025c75a56558e4e1d1c1ea88b0aca70d34023822a9c7701d471d5651894e1aaab27c55b26550e6e10382090735593634e8fc0ac9719443298752ac93057c19d5647a0e2406e80d828f1e49591624986aaac87173c8c25641861e031c78f563f8416083c161563da3ba1b0a9aac77707c64d54322563b862a58e634e871eaafb55f4465442f885e10941f18778ac6f10bc21283e90ef13b0e34e8ec2a603126c980563584760de23e4c71f114e1f22b19cca3062a2b62b18c15f07691afe33986bf0dc158be1c18b1cac5b19d4115562b8dfe4f02b14c66d0d46589e32c86e0ac4b0c6caf356238b5616b41b9562181de1442b0fc059011d58763bb930387d24c0ab0dd6171f8558661c18fc6ac2f3d8c0d48eb2ac2b0954845561385661b9aafbd5f7167542ae83890a70e1642aab08c30f20e1583e0c593e6ac1b535c35590deac171cc43b950ada0e642b438590a8ac13169c30556078c5a44e4054860b0e9609fab02c6730b11580e32986610dc1580618d8424abff15247f453cb8c4e4f2aafec5c91ad94ebe034815281fb03f49d755fb82120542afcc6cf059157de1c18c6eabeb0c941aa55f388e214a2af8c27505f957be63792ed1a1557b63038522a1f70f8c87d55eb8e8a50fa282c5ab0a0957a61ea9332abcf0f9421253f985fe4fe417e55e58db6031c26f53558b564d52af1c05d012557861d8835d05f1577e37f87750c0a1494294846b0ae15106a7394410dc144b6316874d225a0edaaeec31b084d576e1058350abb312dc29151138ba2444aaebd2ad246e11daaead1af0379574e4538838aba31a6c34e8a80ab9f) (q (ReplayFast.packedGroup 6 0x1b545e285cd03160e0400a91370a563edc52a83170f922e2a7dbc52b0c36173c49989350aba15945e18bbf0972119c34d96df2436515c452933902e605ec376871f01d20c0c18683ff27f22e727b1c75507860e048d086d502db005419683f5291a1b9c9eb8fb71f860d241a58f791ec600cc0ac887f22ba05b2a46c3bf28dd4816b3c84daa36b113c8d79111009b10cc026475587861d541bf8ade8eab0f0c57786d5226e14acb74883508220c4c56f43c3802a07241e18755240a0e040c591a1236e34d41e6874d0e621dd437686ff1ae65a842fc948d236a2b32a46c381291a4494b4c8d62ad431d343988775065a53741dc8cd90dce0b5436b9708ad331a6c29b871d2b9f0c4c64b52058eaa0f0c5b14e2ba40a07ca3aac75507020dfc0e48e2b146e571636a8619018a15240f495a18faa1f6443188cf2b8938ae3aa8381078638acad08565168e18640e495ceab4318640e495a10aba2d1cae7c3cf2b9e514c18188c3119a44d43eb81f503d203a405c8150ab43519c5a396a116b538ae3aa837b002a0fd4b82840707ea38aa3aac3c30eaa07240c591b7079a46842e695a10daa5b7455a873127821bb437f8ad3097214c4a2b968f8d3a2a1aad0c1c9031646dc1e691a10b9a186400a95a10daa5234b4c87312e0e17542b291250bea17dc94d96871a761bb429892c51fd21194b4757078e621b5469785430d36598c38b855d0dda34ec3ba969b0e7e1d5ab4cd6990aca4494b8385f50bf214c494d874d065a5374b4383b90dce337c16a9709861a3eb2b4cc74d16c25a62b83cfcd2d3e3fa2b4cd5c10a8614c46b355c18e624f0437694cd0e2d52360c586191142228c45588ad226a46f48cb948ca76314b49d855a183161864435886d10e646f491a87e5291b20f48d180692d314fb60b5915d06551d561e181c90eaa5b745235283877e57023aac3c30c321d545a38b15ad76454ca294755878600543aa8b15224a17d42fc874d0daa1cc41fa832d29ba4f041dc86e71fd20bb429890fd16d12c5639883f527821bb437f95a08eab1b542b286ab16263f3cb4f8fec87871d541e1837f07022c521e1c7550b9e4fb41e14fd9a3ee5a1a1e1d1370b9e18640e483c314862d6618b8411106a46f4a468898878714ac2ae856507851d5689b852b0eaa3f641bf838116b21b54b748835250610325acc52b079a0f3c2038b0f0daa5ba4451871b0dda2d62b82cfc9077e5c127ecc5cf1fb24fb62e6948d2705489e19693ed0762083c8b74fd9a26e14ac3aa86d52dd220d494184108eab44dc00a85650eaa489c1ff861b0b9e1ce492295730cde3f62b82c6e70daa3f6a913c75507020dec89b85650a5600541e683cf080e38ac913569f877e1b9a913cb410daa1a6cb74969e9c571cc419693c106de0b9c1d883bf0dce0b6c9134755a26e14ac3aa8e2b2ddb17349c195c38b9e52360b29184a7074ab490388988eab18640e48627236e102c2cb8833106a46f48e696e903d21d54b794e2b8392186489b852b0aba159400a83cd079e38ac5a29383168138ae89b85651c563eec1df86e70daa3f0a715c73127820cb430d85cf2c860d2c0bd93ed076249140ed820f05ce195489d8378937f17141e987270316570c71588852dda25a200ad48d2d46236c9068015017e346cb5188db241a02fc4df8027167623548de96c306f64a1c5dc8165113102fe2e296d4802b523400a80bf080a5c14b83861d2e055c1e2eb96a311aa46f4b61837b033206fc0b2889917655c1600a84052bd626dc0138b38a91b005405f8d152e0e2ab4b828d1f1a3a1714b6a8889246a5234b848b3ca91b0e040c591a3291a01dc0b2928d1a195c1e00a97051a3e171430896d5110a221c4448891226a46f491a883d2e0e2cf468e970997765c24a02837b02ca4a1ab84c0152e0a347c2e296d5112220f4208831318e15c1e1c0818b234601a45dd9699839207a40f8841101725a62b82c015080a57ac68e57038ef653eab80c77b28a95bfe0789306adfb111c25756fb8d3a1a6c64656f981b60552acbc69b0a6e598a25dc3ff1fb9005600a84bb2599442e30e85552b2e4c4a25dc0bf002a12ec1e78cef12da33b4885913719e5442e2b18555153e33c418b80ef2216318a96dc1c903e6079c0c392da802b0054b664de98aaa190a4d6c565226d26a62eb8642802b0fd44d480bf002a0dfc39c8c691fb225b435549a9ad9a0f3405f89ad06f60dfc1c08c6912da1d3439893a327825be44d449ad879a00563a6873127464f0431680bf080a1bf437f89ad12da26a434d96fb2dfa175c0cc955f0d5637a42df84730a3e00547a191f7135e345c0778aa8adfb25b44d486ff2dfa2ce468b8aa90a6e5a02b7ec61d0b9e55cc21b845323ee073e00f81ceadf753bc91d85630b9e345c29b838f1f7d26a64d489ab1a1247dc4d7c4532ae526b639893c10e9a4e8c4d689af1a2247dc89b85cf0c3655cc295844d1a0a5b7c41b8411062631a2b7cc73108ea2c342eb94ef2def06640e181bf06ee5bbe11d8df8addb178431b56d58c2218da3cbc71d0f2e1452b40c18b2d0158d63989634a47b0c3491e56d3880a0e3ab68d6df24970c5c92556c78c5a1cc40cc93c10a3216fa8dac31701de10448da81f096c31bfcb434b598e624f0225ed1370a56290c4b6855514824e0c52243c396b24e0c5b040bf8786) (ReplayFast.packedGroup 6 0x1cee0b68405009a1e0c00a873b25522bcc1c08b6717e145660b2942896cf17345f98b990c225b543e3869d11122f7c517d4a128511cee1968fb925520e447ea83bf0e763f5430c81c904120e040c585cd1f8e4e0c8df834902d2059c43f8f7b103a20543f38219060a10444198835106e20ec89a91bd246a48340f881e9036602fc028809b145e1e3a39dc61916de2dc459685c52daa501418686d71122059441e928d08222d7c39c957e82db45640b68405009a1e0c39d8b67070246845e04b6796861d545b34b1595de59b45e2473b880a01343c1816d22b21b547fa96270c2a1cec39895530cda3fc439c869d162a2e2a8acc16d080a01343c192a922b23fd493ac6d517cd456695496270e751db68b9965a8e7745ccb2d8b9882db101402687831faa005493a873b1fd605b41e3915905023d948df8fc707022d242a28b4282db0efc954816c8e77005402684050f0649d47ea852b0e760f1c14091591eca46fc7e38381168e2d0c36a876d1fea1744b138b412402516a93ac619039237c41e7966d0d623f740f4927507fe2d9a93ad66d0e8a072431391fb017e0ffc5b851fb910a221c8e696f28edb3f548ac8f65243617dc8df8fc707022d245a585c52daa1cc43b6888b0dda229c8fd86d5168547ee39c8716a37f0cf41a48fb91ef621fc0198e24a2b33f540b2834b280a3f1c1c08b488e771e0c53c83bf02db1b9c7fa86d50dae3372026c16d0eb201342eb84050ef607b4a7d860d0c3a1cec1bd96c28e775a8c46d87e311aa47348de874107a64b6ca268be282db1cec0b6804d002a4ba41c48bc517e20f3c1ff8b9506fe3ef239dc16d0e751ac63ec88cf237a20d43e78823226a18640e480a1879e1d1493b91cb072e07d420683950eae1ac40c780a106560a1c8ac473b809a00548fd85d70c3a190c2aa852b29de25b497494ff1ec601a40b288990f9e1f4c3ea91bd226a4b5c3da8835237e0f3cb5d91cb081a1cec39c859f062e122456351bf956a34ec18b91bea3f7072402685d7002a101497494ff07123d8c0b288990fa646f43ec92d7106a233c93a86430c9217dc3bd91fb07fe5a1c8e186ff25660d146b98acd0a7e3f328fdd4ff1ec60e24974808d0d5653347e7834523f549d60e492750aca4f5a93ac1c924ea4f5e9598d35159a0f3c9c9c31708194ace30c94532b8a2ad293ac52b00d215740a486ab299a3eac7e083130e76324495c8c9ca45b17d49c951c18dae3fb27b1c389238105b60268015080a05b430e94fb24ae1dea58bd1270fa905b60b68015080a2c5c7b18d7896b35a7c7ea4b17809a495c00a416d809a4ba400a404d880a01343ac8b1702da57acb3f416d809a5a8c46c88a716b20134b5188d5239a1d043ac84050ef607b40b64fb78616103264ac1c90c3207a493a81f496b310143ac95eb12da2d6c30e877b28aa191c34d8a470a56155418b922d16d12c5e02683d30eb210143bd92b282db2d8c30a944c809b05b44b68405009a1deca2a8b17012e1aac75a8c9500ea596258bcb5f097b1a6c94c404d809a2c5c5ac84bd070246844b68d2f156a1a6c9eb4b59962e013425e83812342158c30e896d1a5e1a6cb3185372b3234ea25ec04d097a2bba58bc4bd009a00545778b590c3a25b43988b170b5a190c295855517b6297cb408be896b300544b6923b0b5616b458bc3f5162d12f6026896d097a3edc1c091a11a5e1a6c5ac8ab527af153cb4096630aaa34ea5acc96d1a5e158c5ac96630a6e34ea7dbc4bd009a543c4b68fb727ae560637f910a9f6f07242aa8b4716d23edc523550f809a25b42b18b5927af4f5c5ad853716d14f5e5899662897b013400a84bd2a1e0e040e4818b236e0f3430c861d12da0cb49eb86430a565604add8317082220cc41a8837226a46f491a81f103d2046c8d155bba91a2a62ac0c6d7061a5a44ae0550f870207240c591b7079a25b491d93d78b5a16ac58bc74d065a0de4a4686ab299a5724ad88faa897b013430e896d002a4f5c58b84bd0c852c5e4b6852b0aaa1d340f7873107ea0cb49e086ed2a1e0dec1bf909b06de068c17383b903b6045c51b8317162e03bc16d8f3aaa1f291c18b84111072229c38e954b0d364a0c591548f818607a29ebc96d002a12f491d4b598c3a566225ec5ad0b560fd419693c106f20b9c35583b1077e2c4cae482db1f5501364b691370ac601341c091a1097a2d640c583810a562efca478a5496b344dc4b68563002a10141fa832d0d5601fca4683232b923eaa25ec04d07025bb2026d1370aaa158c295896d009a12f45768a3315ca03bc18b95ba897b2bb45748a3301de119c18b869b0f2e1bb4b57404da26e15542b1896d002a12f41bd804d16b13ede18b80ef2b012d661bf91370a56173c51b873b0e7255cc8c2843d02ca22643e991bd25ae20d418b840d079e2d045a28467090101362b185cf0c3a543c3a685790e62426c1fa832d2782068c1b7820d05ce0ec41dc83bf0c0e52a402686550cc610dc3718502809b076c8b78c5d08aa46bc02644bd839244dc30c84cb0ac612f42e78b5882db10140b68fb70ef607b46bc515d87e252327dbc16d002a10143bd81ed16de0e048d08d41080a3d8e3bd87c99faa0efc8d24755879e12ea1e1c30d082105b63aa83c315d60e048d08bc1002a0fd4196948d17461b5c0b647558eaa0f0c7b183812342))) (q (ReplayFast.packedGroup 6 0x1be31887830eda005426781c90b0201bc0c58885226a07c407491dd25620f34954910506f60e0c6328c8b065a4d743a0934118a23214376939ea20b005426781c90c26160444391bd00de484c31887830316221489a81f101d2222491a85cd036601a40a6856121fb1aac25e8ff10d3a32023b6c631002a133c03787830392184c2c08887237a484c0c58885226a07c407492b10eda0e0c643873924324a623b6c581111248d42e688bf03663f1c0348fd502960f141e3833d05020a747dc94af237d01be00a8631034a43f403787831f8e142e1c18c82899f18c42e681a5002a5b543b68885099e1e0c6f8850b25522f52285d1dd0b9a062c313935d0e4e2f3c43a855709821194ab744cf8b9a5b5444291351112005431881a50eda18440c58627177a54ec0e88895079a07c45ea8731099e1e0c3b98df11f8e1bfc9e58bcf0a161cdc2d144cf8b9a5b540c58611034a222491a837b035e133c0b28bcb251a2f4287ed0fd00de005488287831f8e4aa41c185c52daa22148ee8c8b0a8a4d747f5855b1909441603780150f063f1c1c184bd190143f62e2876d2daa221c8de8015220a348c6a8888d02ca43f42e8915f1a8944163b685c52daa01bc00a87831f8e37c41c1897b18e52d6636a869b1fea58a47f8476d802a2b9c03780150f063f1c348c383171901be2e280150d2201bcb6a8d5119fe1e0c6f886d512f63fd45ac8d2680df171434896d5110e216c44291dd039201bc30880150c4e1db4882890f12222d3c59887831be21b542a28ff51fd61b9c2ad8b5109724d7426f883116ae02e439f83f90f220c74aa651058eda1a440378611002a44143c1837b2552320cb5b8d54a20b17141bd96d50316072444292b1079a22fc2e891dd002a1e0c88292a90a8a340c7f5855b2d2944162e296d5110e46f4308832d02ca0e4490d921318aa3bfc06591be8edb1714b6a8887239a00543b68b4f2b222cfa3b6c06f0ba21a441bd8015031622fc0b2876d21fb468490d8ddd8bee1f0a3b6c5c52daa00543c18df112f61b547fa96270eda31ca4bdc887237a0724313874523f6506a348c06f002a2f345e885c506f60054573818b0c2211dc4449235036601a493b81650d222ef41bd8611171a1e0c95492d10e4e2f52348c5d10c2200545738477110e473442d8885226a062c0e890f30d2207c45ea80ff01d21f0c18e964f0bee052c0a98bcf0b0602e4882497789724dfa39ac0e902a101be037837b002a2ebc5988cfb19f2160439a87832552494c3e4c7271a051cd644391bd175e072431383c519d61d14a0d8ddd23f501be00a878300de12f400a87c91a8901be1bd806f0c4e2f2c5a68d451a42514c0e485810e8a37c48fd4541879a0fd4958931d16ad133e5c687c715cd01be30885c52a1e43f426785410e6a1a643508635162225ec4bb8885110e22240c5806e899f171430885410c6a221c8e68745099e1d5a87ed0fd169d133e2e286110a8218d444492d710be221439e859d0b2a133c240515fa2be2d3aa87cc730f8e2cfaa29cbcb169a3484a03d407283550d632c86e2a7af152c29d8d2ca75f152c29d8d6687671b041d948b391661cf29c1c8cd241a02fa97dc6ed26854b6e466920d0c654b061c39636a20b10f42959104a56712dc28052778c22575a8d0c18b1a4643cc6aa515f9aa6184487ec7c719053d7601f8154992b1a6c5744b67881a4b040f449e187a622668f49586907f50cc36146b183b250d20c8c563226d013630b804c814317d487e404d819607a2013c6090f85005600a8405009a02843ac877d1be2009cb5188dd107a236c3f188d5239a46f43a083d30c4e072430c81e9113232540f992e703ea21642068757005a026c149818f09a605b60b5915f019d009eb5188db241a02fc01392e907123f1c1bf8ca0804f5a8c46d920d017e05b41968fb90412009c578416dad46236c90680bf02da59b4578416d93c2009c5a440a1814205b40268015080a0e240c8877d1f8e0dfc652419182da005497480a1009a495c41f819102ca22643588d3e832306441bf8b66832318640e4838925d206942028f5d23420f348db840b031e06444198835226a46f40fa81e9013600b40b58a23143e4bea8d0d25707124ba4b388fbc907f0284026883f06fe2e5a5b3d2e9194120fe0b680150712495c97480a1009a1014b3883ff1f790e761fc875481431714b6a8891107a221c8de861102da013400a840525d20e240cc80a116ce495c196877d1f722fc40e4940503d23f540b2887f27661e341b98809079a0e74206883f1f392d9e5b3816c973f3f1c1bf8c7e96cf005405092e916ce0dfc63d4b67802a0e2402684050f063f1a58ac655004528be2a681388f871cc41ff87c28eab0efcb5f473b81d24eba25dc4530b1102862e296d5112220f444391cd110a208c89a861103a202821cdc32506ad05b639d816d080a01343c1839b09760e048d085cd162a2f1c5c586112daa1f1c34e8889145e2efa25dc3811f8e46842e68015080a4e0c7ea83c7050246fa1cdc73b080a01343c1839b15ca1d54579439b8e7605b4202804d0f0600547ea83c705023f5430c81c9099612ec2e296d5280a22144438891226a208c8de883d03d200b45b3837f161e0f3c3a2839b24ee472c64a8435013e063c0c88b9e96cf3f1cb5d91be897710145b8966f0975) (q (ReplayFast.packedGroup 6 0x1d14b5bc6d70ead2e1e03481c08c5718ac5c353958a7a03bc43491350bda17a49ca56a188aa160ab4fc0ef27215a6e2e2869b2a1e152c444915925e55a4627984e90a414e3eb48853d271d5a560779694ad330e0c9685695a71e5a462cf8514a46302e4918568b8dae0c3c38f568380f21222b40c4c10aa64eeaa23c731288d59fe25c967981de4e52b38c44909f51f1630987c50c6940b634d84750d5659c2771cee3205a091482456718a963f9aabfc3ff2b620dda9e3c69b2afd079630993c703c956b611d95acacdf14ec6a3547d863a51f2b2dc6ff1aad07e687781f8acb31a1c35255a98b7656a402484aca3af0fc48eb5637801a007c0be563581560392b0cc54323fa1bdc25c846710da4ddc2f285a2abe3486c2c485d12285575e22a8588a2af19cc8ab55c196620e0c63255bb85163e4aacbcf7b04823e2aab7d429106d5556186840caaa70a547d6554d915e1032a87c54b0c75540e1e79502a5c31a6c970545782ca482aa29c0e90dda0fc4af848b18e4e22c2a11c04704494f6e41e9184907f0f4c41f840a961b0dfc1c08b0ca7730dfc1c08ade8d6305bc35840b18162052a9bfc1872dad20fe2e2883ea6c30c7413a82f6a64317640bb91b4a5bb0c74a11529f82ba057c6a25299a4da486a41fc83310764774906883ea50708441068378a44f0b84b43521386261a748955207a9a21c728eac8af08154576196915c9f7f1c347df4b1ba50a0dfc58d51cf862631f28dfd5c90821068e0d19634a30b5724206515f8d3a0c4c38e50fd88d656525b0c6ff17d11f26108820f076105365b08d3a81071584b7c406f8106005403794ef0f92356c5e885c50c220724b6a8885110e222489a91bd10be484c3c1814d097a35225acc16511190536a778d5b0b8a158404685d91fd6053429d80e91aae07c48ea81870b421a54938837b0e791f26041921929de1e0c00a90fc80df020c037801516a6064403780150f922d343c184bc8f93020c30f806f002a4a34892816516aa501457347c5910e15068de87ca810700543e28d5116b2172423a85410f92175c3e28015299a150c67f80830ef6357432493db0aba355a041c5430daa27c44fa85d70c2a495ca7f8f631a4e01a4044808302de1d140118757119a5a6c42a8d570912157423295549a8b1cc41fa93c106f20b9c1dc4b598a821f242eb87c5002a352404694ff19fd1f263e2806f0f911f1603780150f8a2d3c9748cfa8f8b150489b855d0aca14ac03780150c2a173c8c29573087a2d640bc8cf90f8a33f25acc615169a2d443e2c6d50b921a6c25c91ce8a8300542a08d5b0a8200546a8806f0a821f243c180150b8a5b54444885f16b202342ec94ff0f8a5b925accb591a911f2600a8b528a8300543c185412dca340403780150b8a5b54444885f16621f160cc92a90f8a0dec93884bd19f11f163e4869d18c9150603785410f8925ee339920e8a831e0c6f8801525d22d3c5aa86d50b8a5b547fa888512f61b9c8ee8b3f0a824a0a58bd28710e705943e547c98f921cf23e2c06f002a2b9c9748bae836306c494f92b8899f01040bf41af90e61f940f8406f802a01bc0d7923b0b9e51543bd85a90ac625b426795951aad133eacb8d48873b48043369434835f00540d78383073a321a21fc3f5244d0e761c1837b087e07240378015226e57ac29585650aba0e743e28b171a8a320c34d837b099e33f41fa87310972119c9e086ed263d351667c84cf877e0cb41fa8731099e0ec258bc0ff22be320a3e2c6d519050e7603791370aba15942958383087e173400a839d0f8a1a6c64286d5226e14ac30c84b908ce24eeb3c884e8f8b44dc2b28c80873b17346a28d231a9e119c49d41af887e01bc0c58015162e06bc6a88cff0daa1f1407f91bf28be44941ce877aa37f35442e68d490d36150cb41855d1aae5a2c37686f72d5e35723e2c1c922be013429585310a861f3c6ab8d49226a11ac89281f10bea03a429141af887e01bc00a95eb226e15742b2852b0c36173c30c81c90b9a062c8df87c50d365b7c3ef88a503e61c5c1e686ed27821c9439e88bb232e570c0d747c58b9a35146a384b92c86059495687c510b648128fdc5cf243546fe36a8d45090e320a8d0c34b24352c5e30c81c90b9a062c58b8d511a4e1b543a2875718a2230c46680ff226a1f5c8cb81f1283606cc07480b900d20c740a54b178b9a173c30d8b1725ba24da58bd1370aca186c2e78d21090e31ca49dc5cf0e724614ab98165087a223458b8480926f223490392ac90f319cc371443f80de005421f923b0b9e2f4221fc015087e2f42267cc61278110fe00a806f087e2ef489b95eb0a5615942ae874d179a1b545e59321179d10fe00a8bd100de133c2ae85650a561d140e880150d222f3430d85cf0b9a062c31386150daa24ec49b8bcb179e1a6cb6f84b908ce515c430933910f21bd437884db01e203cc2bb843f260d133e00a806f226e2f42037c4cf00de1e0c00a8d5b1a023f54644961906964a3425e8d4a899f01bc2678783002a354c36a8ff50dce46848df8a791abd46fe0e4818b0e821c9c4b48d01079a4a0a8d0c6d51fea37c430c81c9031634a444d95911faa357c46182b7055644d49e581f103e612e407483cd1ab21bfc17e515f81961b6c882cc51009a4d849dc4c518c321b6c026876d96161d5a267c01517a5) (ReplayFast.packedGroup 6 0x46ce2eb92b32e951666523838123662ad4942859915b146ce523840523662b646a2c74d2d5e1cc41f98c5b03ae06841798d4506ee0cb41c751b387022aa4a75915d15a62a649ae91b307854d1e30c8a5ea56753840fd4599950e0c4c1bf8411106a4734ac88acd0c3a1d1452f86190eae1b3cb5d8a99237a506c05c8837246a217c4198823107a072c34e8aa9268e0e2452392c32b7a2b1c2cc85950abe4acc2f753478e620684201837306ee561416c82db2f29485e31c970d0a5651e22cdcad70c22166c9928ab48b372b5c30892170b36297a90bc3d314e6316ca7580e915a65c3437b853b269222122cdc741242e44d48ee87610b361bdc9e88ad329d629ca992c5c5264a561a45bc833116e22bc8ee858f268d44360cb808722195efe393838121e14fee9fd8774af7b0e0494257bb8f1e202abdcc32d07715ede906888e81ab087c36f82c701aa5ed606e8022af6714bca4e93b511095ec61ef827eae4358142c4921b09ee17449bc46cd8af615f42ff86010d995976b2e972100f601d4563565dacba2d6aa86c6b32a195ebe2eb8648af5b3f241c98f92af570abc1a48226af5319c48c557a787be5232bd2c0110012024abd1c2a72a715e867b98fa304823e02bcfc11f1de55e760ac816a894b1294355579b80660862bccc00904ee08a2bcbd495292612b2bcac1a12b265e4e3048200a8f3100c37f811528f15e462b285d50c81498e2e59262acaf046403b9656a8970faca25578f83a64ada8fec1152b3521ae36a86190e8247f4919886aacff21a489a81c92cfd4f262ae93c8ab4b14c4ad254af9fba52bc7dc47bf82d61efc8b1578780125e1aad3c5312b4d5e360ae81dcaf17589c8b9574f87be5d3a3b2c1990ec95e26307861317c55e1e057962caf0b1b545ff5783883e3fd2bc0c69d18f551f61de947ca37317148dc542d8c2a50b23e2c5c50f895dfe2e293269c6f072471b542d897214bc36a942d0c715df6ba69751a97604d283cd75120f15dee884888ca9c3070c0df80590076538258ac20b162a08aabbcc03d0ce208aabbbc57f0af2060abbac739211d4226bba908f0e124222bbac70d0e164352bb9c2d908594ece333800f0676060c9d98372aee35754a30977111a551860ca9460aee3004c08555d58ba605dcaea576f832a5192bb6d2670a29055606c8154a6471854062932328355dae0288025023601f2bb4c53d29f13c6e62e96429e0f3c6c783512d87f6075c3a6862d22595d9e2c8859f0911069e2e5859f034e1222462c5d3118946d62e891b4aecb1b2413f5763a9f2477cac35761910a2244411883d072a102c192971091a31d041e981c91c5610342d088d0a69321a48ee9348a5cf0f4c3a0876121de4b9abafd1bd2eb55d763e7975bab862232bacc3e7070e10a2ba4c77703d908b61a182a3073e5d2419d801904595d5e12c94f4aeab026c0675753a01a40641268ffaa0f33dbc7b882631eed3c6e78d9079051e3cba78dc29505223c6a783d0211e0e41e2ba8d75104b209547e057519f5609747d053cf8d1e4f3aba7c31b077a1092b3cc869226a59e2ba6c60f0a8e18e2287c8a1115621a490686390c7617742c6850ea76b188c30793b4ae4b05740be5723880a01baac9c7310ee94d2628a85130b3a4d229e4c1072b2617d42fc85230b764ada3b2c38b24e1145e29e9731110a5c8cb9241f783ee07d42cf85a10bd617b428b92670ec906be25c853301de185c06281c903e206bc3ee87e110b61ed49e4574b832a07faba4c00b00120e7c151827f0cc20ceaba3cfc71f4210847dd5745862e47cca0b574383320e2c886808b118d5d063098636ae7f1ddc214573d82ca5cee0d49336ae734ddcb9bc5e3277d2036071925c8f271e4c4065735a4463f62b99c6f71a555cc643491352d295c9631c863b0bba5c92b97c3d326a714f4986d30d110a4d4ab96c887239a5cae30896ba82c707640b153a38e5a4e8aafec5c52bf91afe27386bea7ab14e49ea53bf8b924efa9d2c53f274947fe09191fea5e7172497954a98af252a28f3c61123cd447629c911c90f321e427e5381a7021dcab94c0971d5d5c9e18a869f2c4304dc24480e926fb11942ce937d0a5155963088846aac307448ee91350e8e55929a9c0ef0a7a558431d85e10bba16340fa93532c415c962c881aeae47178431c41af81de06bc289570dae1a18e29c7c0ef0a7a558431c83cd110a1dd489a88690dda4e3aab0c53d0c724c34442523d8a7648f2468c8d110651d8e89a91dd0ec21d8c2f69560a8671bb429248b787a620cc41d88b723ba4834a19859aac5b0b24b1682c29e0f0a4c7835721950e01dc648571f84ea0c74164571d887610dc2814f518e821d5a776ceed024e3d42b8dc6ff0a495c6613d80b6ae2f440c1709680abe71304af9566f8a9659ba93bc5c724ed4c36434913501de07dc0fa859f26195c4e2a89712ae2b1cc41ff92831fb15c4e8f0863aa1fb156c87e52bd860a4af2b88c37b06e55c3e1c08410ae1b14ec569570b8a76345ab84c4c5016d500e2bd9402ae0f1cc490e84530b5a4a0c91157058aa218eab7ccabb0a7a351ab79c54b0aa22aeab76c69b0e2d5b7628184ff098215bab6bc54d0a6a2afa0b1c33502c55b0e16d908eab7f08ecadf55db8422576a292c1090aae130429256bf8706321a423d1070ead1efe3df8846ad77))))) (q (q (q (ReplayFast.packedGroup 6 0x3db2bfccef7050a3e4abfbc7391f315fb6bf697f585021b9abf9c28101c55fb6140976701c65b82bb3d76705260a347c657679f360a147d656e19de63bf41438ef0a79f08ec9e74c9baece498a454c10b115131162028d792dc235ec64d8d552fda005462257f18f4a033abf7d13d0b0d5fb65f397ed2fc22b42bf6cd552fd70c449725389907a498272ad75f10691d8e1e987628fcb184c0e580c31ca91f863f288dd0fc221bc0779388afd30e2c216576183965d82bf3cf7d1ede0914754522f87a61d8c917407386f64a12035c07300d55f967d284211f915f8eac4860926c95f86082959aafbf0e2c39883768d870f4c36157dd88ce14e428a57db8e0e1c44745543f8c3250faba8c61301860c2cba857d987a64ac228ec18b03920f4c4b441fda1ce0fec3a685bd0a3a07f2432c8650ead5a763ea87d910c6233c3ab85e92d39579602685ed2bc951b637f9381a8da4e02bebc17b23695f5605d87851082458abe9c3c12c015f461888136a66f17442c341a7a66e05940d581ad0e72069a8f3c1c923cd4c6e0e483d303d21f3c89a91dd27a2168498d57cf82f2590abe6c31f08594b96972888eaea35d4431c523183d248c43ab57cbacfe1f3abe3c6ff0ee128be03b8a2e8d8b1b1426457c5818e3bf2be0c6070bf2158422580d909f952562769494a36706548d956598ce25962bbac5bf092e070abb6c211041a0dbab5bc1d70e9a0fec1db4ee3ad6e3ffc1298ee2ad6f084c12f8ee2805300ac014568f8c3e111c27d52d5880604543ba86050c1214a42dd82008d871d048f486c2a2734b5431b48f5865a0f7447a925a816744e436080b304fd49361e6924c92d71a744b551e3a3c61602719c56d243215ba569c6b315a6027471954f58afa0ceaa1dd5c901fe0c241878a7ea8733bcc08d8ea8a54b18b495254358e6216fa932d2651edd400e1469002a68f193ca1a52659f1a0a247795107892a017c23950e5841a083c17d50c589e61baa860c01514cd425e1e38fa2a09b0f1c84e502187a607243a090f10b4246da71dc69d070638ea24fc685093e1aaa802d00521ca42dc38190b8a00b42ec860870f218939be737943b28724132737d00f20420a1c8024107820e53626f4c1d5256d2b6631683e90e6216fc300876e95af14fcb984ad3852a53d2566c195212d2b1e37b976d26b92b0630c80c51ea223343eb885324c92ad637b853f0e824c5c4508aa990d24774962859d0eb90dc62118370953318746f44a738c325ada2cdcaa9013f166c560809f14bf0f741dd838724b60cb447ac3b1059e109204fca5f2d1e29cc46b885f11aa47345238ad90e4e2ad43a3859b15822aa447a83c10c321d5c54c809f0e7a0decaf3409f813e2b5c2e48ac712da1b545664a9991ea166c18d8ac094e7291c56c8727156a1d1c2cd8ac1155223d41e0875f079a0e1cb004a47813e2b5c2cd8ac10eee2aa447a88f987820fb418d88f7870e109a47aca9911ee29cc47c8acd148e2b649a388f4948f027c56b896d158e166c560869b0dae187455a87770c8e191429585550b562b4c23383ed0ee61bb4b76931f114617748e696ba91f32ad40e88a990e8a314452f48f795322ad43a2809f15ae166c560922515b2297c0e5861911ea314456648f58e4e2ad43a2809f15ae5aec46191dd0eba4d74376910b15a5027e55a8611013e2a649c196ba813f166c5608aa9078223d453988f715b223e404f8a4708461cc40d0837705b207fa523c6311552166c9608ac091eb39bc5238ab503a223dc56c859b158223e42e286110e8a2aa447a8a5e9cdf2ad42cd8ac10c2218c45548477110e4734b958a99150f0f0418d92c091f323dc56c859b07da2b0204fca5f0b362b0447b8ad90c222ad43a28aa90396027c2e288f58c6e221444391c3104646f48e6941b2d761d5c54c831b220d027e2cd8ac1156a072c30887450c422aa447a88f9148e16044428887237a4734a0d888d2d765644016816715320f047378a871062027c06787a30fd61e24101804f00da4094770803d011d52762d594e0a20f1b3c05c8aa9156a0c94ac297c107314206883949c91f706841f2958d2f8a109247bc6310eb21de42cd8ac115520e1c55a88fb11ee5dd4523908103320f94ac6842d2f8b07fca7082d90b560ddabbac59b15821c9c31887590ef2184455a874714be1604442888723ba47349ae93412b225cac3ab8ad30dda1c143838703159a2a64b4091b906361aacbba570d86365612840d08114e551e63bb961d0bee53ea876c38b236542069678a5ea0d71d148764413a0d6420420a841320e5420683590a1083a4202835c41f082e108483545858b8a16129e2c58f2789166e90b8ad90b32166a90bc59915ae1844be28ab50e8a1cc41ff921715325c344438891239a20f4ac88acd2f9229cc55488fb11ee5f1c1bd947908215f1e0d083ff0e625f1c1b983770df21bf4198832f04760b9c16d80d50cd55f26442913503a20f3c8e581872ec15f1e1ff87310eea0684bca837306ee0444197823d05ca0b6406a9222ae1b18e4319970d0a8a2b1c37f96811599485e2cc8ad70c225cac46688cf241a20f490b9555079e29cabe2c74d0b325f0e20287c2af830a3454c45998b320054539521386fe484a28ec51d0ee951e61898a868b3316640d088fb11ee0ff48d9838915514ace164834f058d) (q (ReplayFast.packedGroup 6 0x3bc1ea81d11319497642e84dea1db26b487651a9a4ba156489b91a8a4bb25b48d489ad152a2a74a438a96a35343b42cd50f3a88a5642876c96d0bae1594a2f92a1011a108c0e195a90389333e07f8ccdab0e5b6446a4ac1832a4b224c5d67d11a916664c58cd50b3203fc5608cb72b922262560cac1199a262c66a8599035e43b4393806f181246a456693c9079a03a4ad28ccea1db333407f8ba11526038cc074ac1931633542cc80ff174206bc2eb861d29de190c549852b0aaa0c5c6678899196e48ac60481c907a603bc4c6c7e103e922661e888989317166407f898b131a06bc00a8c09195232dc56088cf107a43b466694ef15260c5c930840d06f60f348d950ed835e166407f8015181232a41e384cb27b116660d7898b131a16646049225032a0f8466a8cb71582230c8ee931d079a43b2560d59119563334668861d11891666c0881af0bae2b0466785990a5614c4321861d19992b065d08ac11526334489b855521e63332560c55d226e33422ccc1af26ba1bdc46c88db10de1f8cb4a8a9329de3334a438cd083ef1bdc3f080ef03ed102636a8549158106be2cc8409181206bc90bc01501fd10262cc81af242e03fc549831708124764ac4959b0c12489c84b4409835e03fc2cc921715262c8c66a831707021024c0a52178b32485c666819119a1485e2cc925d18125f8490b525da42e06bc03752178b321b5426586e7152657fc2b58ff50b3206bc07f80150ef630248f4c6ff2fc516660d780ff0b3225b45928ae10c2e1b9c36a91e90aca485c5968f511186497457b93c903422c9c29893d2a4bb23443b1870d1fd1485e87f8cc5224947a65708b2501c6497451c51a1a3d21d822ccc96d0baa06bc2cc941f224a1decc0980ff0dce038ca268a950daa3f441c083cb1f86468490b544d8dce03fc8e38381002a498441a8c0b19b25d7ca2658138dce03fc5d18a51062e1b541918facb01f03148e44599835e25b4373861b0b323fd436a8cd88b33603c07f896d0dce186cc0980e3302e1b5492e8598b02f186c66c58138c3625b466c863d12da1b9c30d85f50daa3fa4298929b19bd603e4b686e70bea2e8c36a8ff50c7a57fc52893cd9fd214c494d8ba4a3930c8cae48ef2a1ff005457b41afa3924f3487f81af12da1b9c912980f0daa25b4071925d153a2a3404f861b290e567454b580fb026449287fd3cd035e48944b68cdd301e4d749a18cd70dda156487f580f92da477466c975d289b476465c53cd92da2e8c0d7922517564d149c8c5f923d54d1639386d50e8218542ea959d0c8644945d2852b14a20dc69ae84b90dee4f3455a88d9023a4d120d7c1af16ea25b45d1837114a226b45d3437192da0dc43bb86e71756152436a8fe90ab22e94077935d0fc22364437939086e325b48d241af92da06bc5928371147243ce37391c486e326b459441af835e0dc48798777153a26b4673437192da0dc43bb86e719ba471636a880c86e325b408c80e303da3bfc0628cd8835f06bc8e2837121e725b4a2f86e71d7e2a521b8c18b289a43cc5468371151d51364d6818b21e632f41b88cb0a38b299c4d68c0e835f25b40d788f58232038caa78c0b0dce47120d7c1af039225b430c8741195a51443ec88cf289906be44d818b035e0e1c65e83bb11e906be4b681ed0c3656741b88cbb035e32e21b8c3e5070e0eec19683b106e210928e4cb23239230240c58cd12e9233548798cb714be32aa8e4ccd1244a33545d0980f152644dcc0b935d199e15548e48cccb02f2e848ee975d302b476465b580fb01e302491293c919aa333c668948703223332c09c5f928d1603ec07981199aa5d24668580f831643cc65b831f07be32ac1dd91ecb01b062c0d7580ba3ba1ebac04c1c92f975f2c5fa58078802582a9bac0ef0a72119c0c5937524c54cbeb98932f038960162e591ad80ee4dc2406c11910191a9e8a595730cde1a9a0f9c1c90f9646b40f95803a2125142875d0eb077160061ef842c9f0b3e1412e8f6aafff0f942164ec59d9a3b141208ebaafef09f41dc535b80764d6a5accb592435427e1f48376a07f1b5484f5035a07e096481a51f98b5a47e2b98c04908b9500e00e802103ba500a94bd2971d615a5eb9896968d4f126c35355bb8e723eaa1b4c3690b7d550e1bf8b18a98311d43554f998502550a7cac03508853e3e140913c9edb5ffc77b4f5bab763f42753c2811d4e3db414494c09d4f3e6414097f52ffe3a9ca9c958b227a0d3c1a1834927560a347ca8f5b1f1e5eae8aa84449d4f3acc1468ea69edb3db4140828d2fed3e661408f992f560a3414497f78dce3de2bd5cf9905023db4a60c2950dce3e6aa58cf9305123dca7ccd7f51f314a8e95180c7019628ca951ca4301862baa7ccd4b1273a01a4bff8f99069e0d240e292a3051a586c2cd80c716c54a8e03481c51f363d6c7c88f9503523f8e26c8b629f335fb4a5897ff00d20a0492497ab0cee5304bfb841d071e4a8c2ec8fe3051a3e647ca84d908fa358a7f1cfe31ac6031c2cd57ab85024924bff97ab2fed3f8e7f6847d1fc552c6a5894c18502011cbfe94c12ffd5ff6023834f044952c6bf682810dce52c4bfe97ff08420f2c1a497f7a7560a34bfb53aba7563fb2bffcfd1051a3e4abfec6ab227a4cdabfdcff10e723f1abfbd7f71f213bc6bfd8ef105063bbabfdc28f050a) (ReplayFast.packedGroup 6 0x3d862ea84370872157c742d5790955367e30c81cb0996031436a90f301c21b846cf48fd93ae1e1c48a800f003a57fc47e87830a7e48647198a1101c2031479b49d78f0e25f44eb8613111e221c8de920b02ca281c2cd831725ca2612503c437266d275e2e2894d11ca5c1444391cd2b2248644a149b58e8e0f4437b91a0935752649cc93b092ff1a6c34e897e8f0f1e1c4be87831356289448a897d0f0e1e0c4d5853b2bfa59ac21b843b0e8a184431a8885110e47748e695872b221d5cb5d86cf132e280c5168a0f0d3643542b780db1bba140a4d5d66b086e26d44eb861f2f72281ca64891b21860e044d590a906961622503c619111e221c8de94570b11275e0e5966b122a159ca5f8e8521aa532434d89ff0e8a275a4dad66b136a187c4a794d3140e159c86a49b5936a415c47f49b5acd626d24d5c38113865a6c4d549b5870224544a7894129a614d486a969b0c3e159a3c3c97d122a10dc7fb89b52ae659ac007802102fe253448b87871bcf1a6c5014787870210dc4de861903963f3c7e08f611fc2379c19e816902ce43cc7da878722c543ce3a28623097243ca7fbc6630cba1c0448a877b1fee07b45164ff78dee3fdac02c09100ee3b92becc0791d5d44fe30c8745086e10ec3ab86cf227e2892bdcc61f20ad5a562bd84390ba64a926d0c6ed2fb125f6c0288f11b425ee44fc8915300a23c429e897d2d2a6044488838327de16849685811b00a23c44be89152f7227e42e2853d2d2a18d444492d72516279c2bd8439301f17649525805afc201bc4ad58038172506abecc0e92f2b1004bca57b9886e5e4eab989f49b43245429f89fd0e8e1bdc9a088db241a3684a7c89f89b4324544fe86f70e8e4d0446b92d711b221bc453934513ce2354331865d0e020464311800f003a24f40e5979313d2038425c80c50c2e368442c57938ef643e29a2c53f0b921a6c2339344ad2b184c49e567d8802467c0d09792a577072c30992bb0fa3030c3e853a582ca4e92ae5c1d12c1d557618f97fea76b0fb4aee4a13863e55722c5c53b14261d144a881cb276a56442c59080a8070facac652698316572a904c94329de239250ec7450c32506c4468757005a02743d0c0cf0f42547a50dc61b2805286630e850293db0f444c149d78a5e4ed444294f893071d1c37b876092bb0df49344915acfa24524a2c1c924124ab248aca19143a5a5448a898313da286c4a285812fb222144ae91dd2f7247644eb57b99306561c4f64a199306009c4c189ed002a25724dac5d72abd160e2e985829307260c50c89b523b610dc4c19413241d5b661c1830920d15a5e00780212b06297c0c14a018c36415a4c1d67d14365a5448a89450c26275c21b80bf110e28648de888d02ca161c2e88a010f8e260ab4ad695136930362e98c0cad2b4ba450c567d943257fe21b95729eb73d6c7b955a98c5e0684adb45fb8c0217ec2df55a581de1ebc947557fa2224f0aa45c61d0c8151360c59804a7b30ef437353d38196030c56853cda29a485245fc61325a2168445f53a587820d529b3c5510fc912fe2338469097d4d169d292b89d2f047474b52c9a41a53e293dc38d248f05e493d52179d7a092c7fe51f5863e083c106810507d60bda8f2c6f71551472e3a397be91631a6c45851c7a35647168d7808ea35322ec0d7510988ce14dc37b948b268122ee03b869b0a9e495445c88bb224e465c64d50f7848641ba876c4870375430662d81d72d5e1d3487b82ed2f720f2a85cc7272d3206ea013c4010342009c0fd50978e5a0cdc1b94fd78d9e4d9a66bd8032e99333e062974d2212078a606c1790b0d2b061c593bc93231cc4abf498f87760f8cb57832d070e47d492d48f5a57e06ea2ccc6370b22472a16fc53f259107deb5c81ba835f06bc2cc896d03ee43b437382df1746294436a85491fea3fa43bb863d268a2eaa16fc96d21da038c37382df11ea471c66e974919b123d63738a95153a1ddc75f42df8eb20b7c8d4460da26e166a16fc96d21da038c37382df11ea471c4c8898f2e850b7e4b685d703920e2c0cc9583038606ec0b2806915820b7c2ac959d0be617d4306874119864eec39286ed248e1d72560c0ef0dee0c5429f969685bf1b9c8e28cd683ef16640d780ff158230340fb82df03de2344ae690c085bf01bc60641f7981a25b45d181f7224a15942fa86e70daa4f320fbca5112da2e8c07f83d30a9207dc5d285592b3a3f5c9e985f505be4eea606cccf181a186c5d34c0d81fe3034528896d174656745d283171569333e606896d2172425c54a8a6703ae333c5475097a17230344b680ff2b92038c07f91c90646553c0eb9096a17325b460690b90ab2479407180ff0e82485c6058cd7032a07ec18b86f7079a468290bc759018a1dec77f51e5952a299c54b8195256e07ec07483cd2b4d42e63ac877b2f5d30363ac877b28bd2b062cc81af2172485c89285f928be3034560877aa17316640d7896d242e479485c8a67153a32a41e393d8a17325b490b91e501c642e2a22d22b078d42e64b686e7238e42e41e38272a3cb03fc66e8c0b152a32a41e391e4a7a70c5c7d452c987a607da85cd22b16e9303689285f5011a15944b68c0b0dce42e494d8c0ca1731b542eb8531217253fc1e552a18a621b543a08f510dee2aa4461498b8e821c9c29884b926ba1bdc4c59376931b))) (q (ReplayFast.packedGroup 6 0x14d448a861d0b4648244b6935501de37922d1c9cd0a6a2454331865d11fe28c42e6818b0eee25443808741269e168c46c88db2ad621bc3f188e50a7e23b24e6c9671279268e18586c293131cc49c74953a4ae270a49ac0c3026923b6b4f88e48b4759ac31194d312a2250437b872708ce21b474485a28b17199c47686630ea6162c4a9853503de1de43148a1b13bd23b62c589150a6a254c4e687771bce243449a89e5031614ec2e286110c6a221c8de8885226a198c00e865503924f9c4d188ed063e4b041e089889bcf24d44f2853b0b8a184431a8887237a07246f388ed07da268c18f8663003a19545038989931209fc371976703d1379e29d85c50c2218d444391cd110a4c349ca83cd14e6268c503898893a71c9c28e49cd8b1627344b3c0150a69254e2c589670b1624d44a981650a6a162c48a81c913a643e4ab589d511da14ccbe549d38a6a254c0b2858b122a279429d87c492a7162c4a989e5122a14ec7f589d312ce1584331865513aa1b8475f49d38a6a07bc2c58915003a005c08b88ed01de3d1a4b3c9d32cd6516a4a9c58b086e259a29ac9530b16277c2c589530a6a57fc4f24953a3b2254a6f2c95112821bdc233934311b221bc29b851492cf55444ef486d90da235c884453592a614d42c5896707c247ac2fc905713bd259e4b3858b23b2274c48689350c261f1c4ba4d9f82fa16224b3c967137a17445024967a816259a502c437001e00840be858692cf259c2c589de92cf10dc2e89391241d14d64a985c50b16245421b843923b227344b3890d070214d450280691b3e18dc44489df0ba212c42c3869522b1367e3098934940b24d41c085c5086e184c89c8165266e277a29ac90d13a614d4a6f8889246a217c961897492cf259c4a9497f832a518a4b3d1d90b1627344b391d90b1624d4447888910be06542e2862f12fe1cf439295b70ba6277a4bfc69d12e9259e1bf897492cb18c453c4959865a0e1c1aa495392a624544bf89650a7617142c589592552259c308943126b9254e4bf858b12b21de43c1898f12a525fe21b957312c5183eab68a0512fd163e30a92a08a5f14bc307858f0b3a18d49cc92c4970f03ccb7f49ff811a443a4cbc26304ba3ae24c3c60f214926160b28b8693031a7c95c497f886e10ec2b1861d09f9244e1c683bb29d11e1e03a97d08b1724540078021003a005c4c385c50b1614ec3088635110a477474889510f0e5a540404787801e008400e8017010223fc3088787124e10dc3e3933712811e1e47f85c50c2218d44448165124e1a741c194288b17261c30989150f0e171429d8635110e473432e86550b165aec4cb89bd07821a944c2869d1f9d162e48a89870b16184c2e2853b0c6a221c8e6897f2b22260448948bf870622fa4bfc53b0c3e184c2e28635110e47340e587452d7627fc6cf8757120a238436780db2e39162e48a89870c26171429d8635110a4774748897f0b165ee4516497f8af610e4c078915130e14ec7b08de512fe5ee4318966b0ade379c85b497faab659ac4bf8fce9bcb24546f289869ec3261c48a87871ec23796b4a86130b8a14ec31a8887086e37945074f61af72184c2e2853b0c6a221c8e696bb132e0f044de4e858bb210dc21c8e849d231d1c9a74deb87de0684523d7df14335f8c17981fe93ff16047488886930f261c0078021003a005c4ff95ff010127fe48a87871ec237ac21b843b0c323ed4ab989bd148e1f748de91cd13fe506cac886cf017228645074a478f0e48944b1877707222454ae583e9070e5f345234fb58e8a072c21b95730c32188c516935d13162354507861d1d213d863118a01129a072c30c8f61145a1bdc9ae898b11ae236450792d710de229ca77896d0b364d145014f618eee53ec30e8df121e6283a6f5c4372ae6245a518c8ff001e005c87c966b1282534c29b90d50ac660144724987922a253c0e589870c3237ac5189695144937ae311898b14225ee45124987922a37ac48d894f086e10ec3a28a250c3e261c7b088cd0fae506c44680b902ca51ec27e4f61929e38cc89f4987886e10ec3318655130e13ec27e8a0581b61b8a4c3c6190a561584b3594c9140a261c06d84f32382266a4c3c5cd086e10ec28186cf0eae233442a92b900f6261a748c619086e10ec8de91cd03d23f5c3ab4deb929e072c33186551422185c37086d51bd643ca4ffd1cd289d26063098887237a10dc4468a0f02ca161c2e889ff0f8e26026f2d1cd237a184c0e5874528365ecc3ab84d91bc9367e30985c50c6a221c8e691bd086e10ec3a293232836244c3ab80b90c3e4e9a503c38d2fa5275e1f7958c91e703bc23e88f292fb0e1cbe948fd862e103a3c3c78712fa24542bd843911fa275c29d8a0711fe1764952976312a1281e0078021122a25f43c388fd13ae007400b853b0b8a10e431d9763110a254489a862d0e62026449181a122ea02024ebc613264a15ec21c89d7140e603c5164a07911e224441e89d7122e0e0420883131309275e30981cb111e221c8de81e702ca281a47ec97d0f0e23f4ab58915129e072c51285d12ad2158450884b90c2e367cb4a891b2cda275c4b24d9f92fa245431186630cba1c0451887810e8e561c37b88d51d2221624ebc7312b5123f64eb88fd129a57fc4a748fd93ae1e1c48a800f0cc6007432a88fd0b3628947b08d9f141d) (q (ReplayFast.packedGroup 6 0x4cde05c85f3087a17fc2818579055e39ac7f181a91c954bc61a78e6b0062374404e84d90d664bc4403951ea5e310c43388dd1040e4e8a959cdb7055e36f2805c671041616cc2d282290376011c0e087a11b1236ec6db824f1b6a1a2499b4d89817217cc21e85ff0a0615e45948cd90352136472c47a1817217cc21e85ff0a0615e49798d9a80db4e5421e80b91ba217fc2bc85f306060a1403685030f42366c26c8cd91b36136405c82c925660d0c6c392f11b211e8605c8dd1050a0c0c2bc85b30b4a049c6c482c925660d0c0e0900b04c21e846e3939983522c623d0c2850062027426c87a0a01739646dd97ab1c7d362605c85f3087a17fc2818579037609849798e5880db082c9758dd1050a4e540368d891c964e546e8828504164bac0368d8920160d1c6de500ba72a082c9758dd100da0a146c4900b1b2a049c018809d1cda3904a8583ab100e386c40c879d0d12000c900847500f9402e1308d949b130d3c15e8dbb1b0e09840dd406d850a00c4218809d0af216cc2d281650382402c1a182bd165206ec03682611b1101b61038d931c7e396c03681592f76542a805c1650b4a16cc0e085791c963654805826116314e569cc939508624e9c26a95390502374404e820727e61ad4a8588071cca129c900867b112d0bbe17780b6a7e7082c9758e6ca74f4e64a9c93950062374404e820b25d60a042188671040e39b435a8271100e4e8e4228897088219eca675399a72a54e41408dd11cd6027422288411006547a9cad53906860af42d885b306ea19c410585b10b661a24366936385e20dca978d15525e14d162b0814ea66f0b6c3665323807e455a98cc7ed10924bc2986c475012d4bae34192eaa5e7136466c52eb8afa15ec33693f285af0b5c1b952d588ea024a962c051024201f2950c3d31a394a7e0209776a4ff16c42d98376a01736f40d48d949e2f36dc0d48d8e9e1b1694b044f019e020a3c149828520153c067808f0d05063c5a780c28705223c02933c28f0526383a932d143241d48261bf8b989cf731146aa44d789ae39ea8a4c85f246a4b0a1d5c6b529fa452413843a987560ea20bfc15f02fd477eab2863a9de33bc493251d78c221714a189342a383477c9a14935861e24d245bc3d3116d029605297868a8f151c99151ad8c323d428d0c1992fbd45d61479756a2cf0a9c8b351638d7648528acc2b70dcd00a60348028827b04f4a4a41a387fe068a6e9d571013d0ece15583b2857f0afc6e940b5816a5a9289fd2eb013d43de21b9706a14b43949fc423faeda08fa81cc6252c3140d60ad929e8363172c0d850018a964bca7fdc53f2d3d3fe61fa96c690cf0c3c4334ff78c4659ca7f7c3f12bc13f8629895b89fbf170ca874fd78e66475a7dacb0d2b813d863ae92672fb93d1e2a3977c8edb185c7a385eb0bd21db4a284f478c2e031426f936310c617b446587569ddf0724a474e2b862e38ac20685912e253b160e886112a993ae611e83769d1300e49e14e378e9e4e8a6f3c0390152551a6f2c047069a0892518c02f09ae047c0674a1b85220a4c77749fdafce286c4fe8f6a9437092c1248ec49407187cb5049fd84aa3dfa4e6c9fd139a5d4c1248251202527f64fe903504aa097481c49fd9ff63fe41319000939b090412390f68223083ca3a89892a8a005c088819e9313083c004801d015e067a4b3cfef12ce1c1c3858fec92cf3eb43818faa92b30684b2f465b8ca6196a497c6131c6d245637f92d491e7564450e48eb88061bfc08a938125aa1d9c9fd45a38dfe0654201811525aa08042dc93188b17060c0118197164114d637f9592813f24bc2cb89150a6a168c0e4809f11d6223c442913511e6162c00a863114f217144fe87412f6627a4bdc89f4925f168c4758535122a027c0e4888f110a44d49f3892e92a70c14972492f80de005447848f380de0054488960f11e123ae29a809f11d610dc4b3979291d700544fc409f8b46245404f88eb11e6270c447888523ba4d744e349278ef210a2479c58b11e6244e1c683bb001e1954196835322ba08a2475c8f30b160f8c475891311e65a544de48eb8b46249c309858b0e9a23cc29a891524ae26244754927813e23cc4a9858a91e7162c007802111e605fc4de891787762562479c09f122e23ccabc85d1086e003c21c8017011e12c2479c53503de005c00e8117122a10dc00780912cd615bc4938eaf1fce3d044798fde924f245429d94bc8f13059c3c44917922e249c4c7858a924f162c48b83e30e9a027c21b800f004219540be8a050b1216ac2e885f90c3e51042b394bf284e55dc7f44917813e198c21b800f0042197432a87790e02245c0be8a050b12174430f966b0ace52fc37090d521b21c0c86d4917813e249c3bc858b063e245a493c3df0b15245e1dd88f68fc303bc56387e10b3e4f9a307c6191315027e48a85350b16168c04f956b086e55cc0e4859b0a7e317cb4b8a2d122e1f84b07409f886e55cc29a858b122a5a5c21b9573140610dcab98927137a519c34d8537141e245c0c5860f235a027a307c6630caa183a493c4cb0cc61954370966b24fd168e21b85a3129e55cc4a645a3922a27342d1858b1286261c4a8898f125d168e2d1894f1436253490c894111fe18443e389269437003c010801d002e5ee404048ed802e0074010800f0101168e26589cd0b16) (ReplayFast.packedGroup 6 0x17fc2be857b0af217cc04e81e11c161a0c975866b24ce383c33782358a064bcc70341e180aa0a3c066d501042d027619e80cc80e319f404e833d00e203366d38dab051e548410b40718cfa08dc3f987e922ea01c46fd409d9c0236bc147821722fe08da036c09d06920cfc0008dd1041e1b1c03682ed05ce39046de8e691b5e01c470d409d8002374410786c700da00bc2be8dbb1ca6392c11682ed05ce38fc6d68e1900e3056412692f5102e0caa036c57d0af61a0c338866a809f0b9c70d40319b8e13646e0402f86f600046e880038b6216cc17382eb06ed0006017806d009e000c0008343075600c4038821125d60d0c04e87391c150276142809d0af20b5c12a87e70fda454440187a504de09c432586b70d721f0411a8c870ae60c5c20380cd03c2077c1ca882710ee360c1b58d84846b0f040dd407180da00bc0008343050a1e3c142809d0fce200ca8f8dec80630a1404e8db305ae1f9c401878d04224bac39c8dc4800300bc1bd835b005e0dec000826d00e2398401887391cd101c62bc939d228213ac24d8e6b0e2239a2017c06d005e01c41a1833d1bf901c6036802f1c960cfc700402f80da013c11a8071005e0844142809d058e4bac9c682ef2a4e1e8a177c0cf0daa39aa163d53d1cd101c6038806c846b084c036826d060602e41618071867a376a000c06d00e20d0c19e82ef07560b1c26b80011ca21c4c72c4001850a027416b82550fce1fb440187a50f3e547c142809d0af2371c741812b019e08d42a194e30002366a163c2c71d0e1c4c73f42c784da0c0c05c82c7050a54fc1c944d79c1e1c4c70443ab805e00b46d94393860641b2177c06d00e20cf41a18211009e4bac1c9802d05de39fc39c8e5085df08449758285013a15e42d785a502561c547058e5305ae1fb43d280cf099613541778e788727370c38a8dc485df455cb55803f096501c60388e650e2639aa11ac4d509ad01c6732806d0422013c97587151cd101b60018dd8800306a4000404f80060a1404e804f00e201b41a183491c92385c1778e3e80db000c7208071009e0cfc142809d04da15e470d8e6d1c96092411a83ab1cd2365403694e31cc101c60278003072601c47008303017209b40278003072601c416186ad0482386a356c28503750e4e142809d1c92385c6fd950b04825502038c285013a0cf40388e111bfa37d4177d50b04921a04a894071850a00bc03887e705ae085c1208e1880e30a1404e91511006542c72d8e2904aa53c432587c0809f000c142809d00e236f46dc8dc9009e0d0ca8586ad1b6501c60018285013a00b40388393067e0cf473682ef1c011ab68c082d68727000c0168071041a09b42be857b0af20e4c35683431cd21a24338806d0d9a19ac730939d0dba44f2356c003072600b4142809d0d5a542c40387eb0f76086c6fe47bb850a1e3e16b8dca8d5b0834142809d0afa15ec72d8e111d160b5c34487e7100609c435686b30cd619b47464393805a01c4142809d046a0d0c1c987391cb50e4ea8588070fd6086c39c8dfc846b1ce47254071850a02741368e491c82542c40387eb00e238fc16b8dfb046a1ce47224235841a1a24338806d0d9a390c15e913c80e30d2410d8dfa809f000c142809d1b7237246dd950b067e201c6d987eb1c29000e142809d00e20e4c001802f009e36fc10d87e71006542c6e482f11b6a090411a82f51b491e36a8f8dc685df5494a85404f82b2000c01782852331000e6e580710726000c3c688090f76000c3c6837b00e20c942d885b326c60e4c1c88285013a372473b81592dea1acc74682bd1d26105c1e340038f760a1404e950b100e20643c58003009e548c6da404f849208ca001c09d050a542c40586ed00e20e4c001821f043a013c34487f7057a1c2c3838e86809f082c04e826d040e02e430185ff0afa15ec2bc857f0cd61b3436e82bd22ae36f472f8e61005a0564218878f009e0bbc0114003813a0a14a85880b100e0dec13681bb227a098c13080032a7200c46cb4003813a081c6e28e79005a056400147f78e1639a23ddc285013a1e343dd87f72a16201c40588191b6e548c6dd4db78f4a0a1404e826d040e0c0c05c8579069236f40168159000639849ce913d09960b2406784eb02563992001c8190862000c3c747f780e20e4c3fb83491013397c1788e6c8fef01c41c98e4d05e2396a3ddc78d00e20e4c6fe83611c091e363dd8df51b660564142809d06561e343fb88092a3e542ca788e0f1c22192cac787c11b1f093470547bb864a0a1404e87bb069236f470d815906561e343fb88092a3e542ca788e6b1cda192cac787c1049a39a23ddc5b10b660dd2194cd9306923652038c285013a363c142809d00e21eec19495111b6a0bc46df407180e23724142809d1b1f21fc3ddc78d101209ba16bc02f04aa085a038c09d050a542c403881922c900c603693951ba2027433882071c7a0a04114804705ae16942d981c1006210c42bc8d8f1c6238d46db81a906862c64717815922aa5e747ca87bb00e21e1216bc2d70686377a16bc5b30b620dd42d885b305ad38f603693950ce238f478b82290376011c6ed85a50b6607042bc838316513c5e15e82b31c6938f60369395201638f46c782af1b2938f69ca806d201602e42f9843d0bfe140c2bc85b30b4a4bc40e092b3266e38c471e8f171fc5)))) (q (q (ReplayFast.packedGroup 6 0x186439f85f7017e221c8de91cd03ce5cac3ab81650d9e078465882eb06361764355896689af1514840959089ab080c2fb827105d6174c68d423589aa08d410144d587da080a07ac6190c7203d444344458372091476f440bae5623ca1b5c0f528e50ca6004933c840b06649e7837884071d3415580cd0396186410187490e9618042fb862d040a1d9c3b5836b134e269467f81e10ba603d40b29649110e079c19487d9119e564467d89af03320eaa1b5c2050ed61d9c15580cd0396186410187490e961d3430085f70c5a269c4d28cff06d6173c8fd81652c92079c3ec88cf2b2233eca4089af033a0eae33583938d1e0de21b5c78304090ca605f8d0085df1864a2886d5018a5682102c74d2dc90336101874d19d60aac3a682ef19ea033467985c50e9a18244eb8c152e82221c0e48204819b1d3419480cd18290ca63a682ab05de33d459781c90b02221c6798889246a4b5c8de85c50c3217dc0f380f50ba233b4b4d854b0352069a177c74d0eee07b46794235846a511a16bc8470c690aae1558ae305ae0bac2e98bb685d71d243a683e903320e2c8d89649037d0b5e1018bae858f036c28142ab84062ebc1558bb90eee07b45db42ab8bee2edc0668b7705465a6c93b8bb102ca4bfa151c383171109c63bb94fa846f19bc90742358716468416d842c84671cc49fe4203819a080a116c405004d080e1018217802a2dda104c37f1711080e10486190406085c8de882520d608b40d2920b0463506c0ac802d27d908b600a8af9183e0e048f1975f1841085e1018835002a4afc5fb42098e9a0822101c74d04121d3410b83cf16ee080c1bf8313082220d4baf8c1e842f1d349664209802a3052102c5d301e9080e63183cf17ed07862e9921a81eb18642fb91bd2531033e43c86e6819b1824ac4409d8afe53d2038c3fd236501b636a957d2b2101561fb93ac809f1d1c1e8840b21e24f1441d403199be1bdc673402f87120702000c001005e37b43838dee800300046e880710062013c15581ba809f01b44028e1b009e00c403683ab00e2027410b87e722a200bc11987c10cfa3a2a027c0011ba201b402780550d1219ec01883ab00e2027410b87e722a21f0470d409d80da00bc07a806d013a00bc0f0409d80da00040678dd080e301b40008dd10502499c066828f00da00bc07a406d80da01c40008dd1069202748b38e870e72396204ec071005e5f6a038c03100023744038806d05460d24a9c809d052606ea04ec5a50b6607042bc8dc71b364e6472c406d80e2013e0178e6b0e0e39b2018c0011ba200c4124824b013a013c153806c809f027401882410002374402780cf9c020aac066409d8062090401781e1006209341258249040a00bc0008dd101720ca40678e6b1cda39a43578681013a3984218887d10921112067c2a3069254e472940cd8cda206a036d4c3065100c6018806d1c4e00bc3838e2880db01b4038c00122ce3742036c0310af237d4147825904ae388c6c694e31c3e01b426a96511c4101b66fa8db5005a4c6410d4031805e00046e88579006200b40368071019a0b94344805524ce082412a8257045a538c11882030e0e1fb46d88e7d0f4a026c08e84d9019d08c672c833d260a391a116cd93067a080ca908d9084131a2402a81e19c221c1c7074055841e15f42bd8054819b0c240368071006200b401780cd01eb38443858e0a819b095412c821b1ca61f9c19e88152a463912038c80500db00046e8820f017217fc2bc85f300da01c407a80cd05c609dc89e850303c239ac730829325e507862be85b10b6608b4a9740f580023744036807101ea36546cd82a3052644f43d08d9681eb00046e8806d00e200c42d985a504c2099407a82a3069244f40e08e591c9e0a4c6c440f5805a02e47358e4b1cd20cfc172809d1c8236bc730820902b2026c02884310f0a210422240cd8af615fc01e9504813b17fc2bc85f3273a450424d850080e3083c2be857b0d8219d4335406d8d1201b413082651ca60d24734406d8d1201b46cc8263065101b632780011ba2083c2bd857f007a0174a968228806300046e8806d005e00c46c382611b760d246de4031841e02e430186010bfe15ec2bf85b10b6617cc01e805d00460b94171827b04ee5e643ba82011b7e44f433a8dc70062140c1498cb918160f5466e406d841e15f42bd8579075636cc147825904ae37146c382e50d12538c6d2809b023a086c3f687a5019e00c402ac6c1255d00be0008dd100da00bc6d98055048201c202ac0011ba201b41d5802f1b660a3c02a8da5042e1f9c8a8823100e30b9c6da405580020bb46e8402f80023744176802e809f09046c7402f80da0eac0178071009e01546e582810482085c3f39151102a08c46d7833d2a4636aa02ac2811bfa36b412080550199013e038828100da0eac01780011ba2013c155809d067a0b9c6fa8e171b52389c04d811d04061f9c3f687e90f4e20543d2879f102621fc0678a31099613647108e1f03c200fc6c682eb04ae01448b58e1d079e03d20f0c579260211747118475093a09649628d8c80e301b41d5802f00023744038804f013a0cf41738e172a6237d204ec2e71c3101c603683ab00023744001820f017217fc2bc85f300e20904125824d1c16362c97594e324ce08d470740718d8e083c038809d1c0207846d7409d8172) (q (ReplayFast.packedGroup 6 0x4ddcacf92d70bc626049df8b62815726b42e7861b0322499418f80aa81631b6cb7d40ab8c365d246e991370aba06442e789ad0af218a4b21920f0c02012432886571b6e21f452f964b1b6a1e8430584c9015602c243ec5cf0c3606444d6860112f6194c328920f2c86012468291370aba14acba485790c5221f43a9947d195e488478383a50d7136de89b855d2e92186c0c889ad0c0219442e78657241e590c0248d051ba618a404a80110026132446394810af2297cb2594c6995f32b465a8daf195d34161c589ad03225d2430d91370aba5f3c6d38db10b9e49946db86250a5636e4b7d8d051a1e1c9c3a0886d0dee119cb9c4dbb8bc64dda6dcc9ad03225d2430d91370aba5f3c6d38db10b9e49946db8ec3290e31ac36a90a70daa2b0481881492c2936de68c945d1a2a343463886d50b92429c818825504b621426dac3eb01f136ce8d788c69b63186c2e782370c0136be37b87410c2a1b5425c8aa910ba48126d6c3d5130526062e5807b130136ae05a860a9b53195c3004da78b9e25ec3004da58bae06540de462b8c3a18aa6cfc20f042245b2276d55109da452a123c2472075366e0a9803902a13666bc486369b2f15e488896349b2b001c00880e49b2716a42d58692816f17d42fc80b69b2311f425a4d8f9f260a0c7d14c69815231a26c6c0a904fd2a0e5418cf28bb7176c9e74d898cd21cb46c480229b170ce41bc4d8986721c8a6c3d5971f6136161879746934f1b5c7e1419f8216067a479c8f320f9241e48389a69b070894bfe87f695b3588c90e4aa38dae2b645518fac98d300e40724ad98dae3e6a551c2831ef12a0e60f8d1d112a346a50dca8314363de41478efc95073dbcaa98ef28d733c0435c4a318dee3d824deccbd07aa303a0b0c16103b91ae635c89bd052a400a4decf0305163c4a4d3d01120fe0a2c8274009801252aa484c0a92339241e483902705064182483c287200d23ce867828720bd23ae181812d02423bb243ec3292e4a512243ccff508423eb2397c3e30d4a1fd439793c08dfb1bf439796ac90cb0fa48d0484990923e147bf484990923f041218f769093091c1288f7090833eec75682671f9d20ee03a8ae8904f1554323481b8aa24ffc78448178c3a26a2409c731034228641bb480b82f20712404c8cd0fae078a402c5510a8a2a0a401c0472c92194c11547f7811207123f9c32d04760dba3f6c7ed04b6098480947eda0de095c80c47e98ef6191a3e0c6112b2215149db47bb87824ed23d3c3dd0716495c1dd89268f475644b6f88c88f43180cbc680ab015a052a3cfc5490daa127a3c7c4c125b11e362a292fc8f0b184ca478fb72ea2071c3c247438e864ea43ab478581d24c223b3d351252a1c5a366c6192aad1ae6780901520a20a2478f46b78c32152406286d5093e5142357c7050e1a3eb20bfc18102fe0d4a356d7672dc119f60e883cf23a91806ab9923f2c8517fe20f8fb08907172c96b923526d6120a2f5c5eb024a04b474f45eb9d52048c79d459f9f523abc0938ef88a07193ca9a44b584a6009425a44d586c616fa25ec6710d490af633a82bd22c1127e2f585ed10ca137a22bd0bd21b21bac79b444983965712155c55d265908d6ab989af089a15aa051c0a303c22ce415580cd0406078405186ad039617dc11a8777089212f46844449a1f21754bc88d110c82166c29582ee87571d243a591f7285508d62e689bd039618643a586090c0a1cfc2fb8d1b0b02135c4438d11237a47340f4972b0eae02e465886cf0a02140c295867d046a23aca34859b0ade1124246872b0bf6061c9f78c6c846b17dc302873f0c32346c2c08887239a1d5c36781cb237a07a405c85010a0619f418d8889246a217c2e689bd07da1d242ff818b264e03a41d582ff05ee1da48fb86ff0dfa09dc22b8449227608d21d5c9bd047a488c6368449258634220adc38318d9028e2cf80a3055603342fb815b0756564446688c90fae465c42f888d02ca486c8fd85d11a164b0c63743ab8b3e17340518203019a0aac2fb8d13244a47ec60d8165126e0e0c634415b8b3e028c2fb81e109aa1ab43a4874b0c0218b40ad85a90b5616b42e783ab0b12114c33591f7047a127c34943ab8b9a080c1f680cd05561d243a6860902ca5924b8889372b1230820adc74d0e9217dc90d964903c21354356820307da1d2c300862d2902483c0ad84530e560eaa2cfc0a304060784ba48b3a8147078406686af0b8a135c59a80a324322cca051c1e1019a0aac2e284d7166a242448386210396186430486050e7e17dc319869b0a9622144438889237a473496b87570d9e1b44c018503087a12042cf859308ce20c459b84bf11d6028cbbf8af88d5f080c15580cd0b8e072c30c873f0bee0dac2c084d70ba2221c44491bd239a4b5c91a888d03d21d5c0b280b90d9e1abc2f98d048d5f17dc2c485ab0b520fb430290f70a0208f437e84a50d251ab610183ed03c217dcb1b89b9243616ac2d692828cfb12642ed467b82ca2a8c2a5973b2d35192e50e83988bff072c30c85f71842173426b80bf183e306c4438889243246f496b92351832079c2f9c54b2e7a5a6a2d2d4a71ee515ee2e794808ae75eb47d944d58042003c21b8d9e85d7001c9ac423587d21cc4300862d15b24f3c2398379002643d207ac55101e9078615580cd040608d43b484d50396) (ReplayFast.packedGroup 6 0x20b42cd81310402071ca478cbd198b0f0418d951c82635f842cd89dd13b203a408a8d3b0a7a04c463d4c978a764d22621c18d19e5282e0c68a09080a120c2e3861300c630b40c58cf30b024ac49938887079a46f464b8d4107b220b462189dd13b2018cb8d8a0b1a75325e2c08887237a30b495883cd110a184c5f18c438b363bbcbe98cbc97c747749a186ed0a4a4d7469d4a09870e33ca0c6d1d9141104c62c088910f72222491a85c70c2601d495583830262063489c80bb0f1128263188a0916c7212c507c98f0ef128363bc884a9413120c2c08887237a221489a8405137626dc60f92b12652282468e83d92d5e20b437f8d17141703cc07887cb0f1305a43c44a098b02221c8e686310eb21d045048a0b077a29cc6584a0b87ba249a504c7270c261fda469c1151a751fde1bd92d118d9120e5a3848323b22d4c00a8b0489072d1c8ec8b0516720cb41c383bb0c6250bcba08887237a21cc1aa4073a91e17b4539406380c601ca044c6cf07825c341aa40638906310c5068b63032a282469a80891aee283c5058be323d60e2cba183e71ac607fca7085ab06ee018c4698d1102ea07143fb803d0b3615343f28dfd06b528362418c43141234d40448d7717c606841f381ff1a220e1cbf081152fa6166c6b98cd90a7a4aea241c0891aee120c6bc8a091a6a4b3c5f14a099bde35446e291d9188501ce6a88073090734442418c431b823544504898f1a6928263a280891aee18442418c4303a237046a880bf110a221c6888823237a47341c396bb19b20f0418d8be303ce07a43ab816501721b3c47ed58506a9120e0448d770906354447e8b6317c610044bf859b2fd6325a47ec4831aa20e040448d770b8a3664448883d2b9e104234bd70523c223f2241cd11035706843988387213e0fbc50c40898112310c0d58cc516c506ae0d584830eee35445f18089188628245068db50b3601ac8ec8d3480d70e049308837246a217c41a91cd237a18643a2920b28361d5c0b4816701761b4434b95bd0b421ca403591a28d2f1a5c983806b031a468a6dac1ab0eee370c6a8448380e635440448c431a2206841f3838703fe2f8c0d5808918860414be9859b19b21b9c0718ded05a610847b641ab8112310c6fa8b631c0a35440d58db51af106ae0448c43090634d46fa8b631c0a35441c08fc71faa06aca1e83c5067a52bc176960a8907439c2de9356835702242018c428313498441c87b5106e48d418b807724c606ac09c8483031206340b497d49c0b02246218e052722191a702c08918860faca1e8105022a15ac2f8941e9beb022462194fb0bf2500c6fa4dfd878233626fac089188653ec2fc8195256e04146a88089188653ec2fc819503f64adc2cd831705ba3ec26dfc6d71fe902266df8d51011237d41e08d109beb36fc6a88df516c637ee18d9666811336fc6a880890b36336437384c98dae0c3c43c8fd0811336fc6a88df516c60224a3c8d78811302245f140fdae7221b2044cdbf1aa237d45b185d71582560c3b28c971ac65bec68884c91ae615743218165011218640e48741141e282ca09816f1a6a49bc07e83d5266623548de882503d60e5c05c826d016d37d664b8dbf1aa237d41c18fc7070e34426facc971b7e35443bb8d790b9a0e0c34e96551a6a37be52f8d109bdb046466c86e701c61b5c6ecc30f01863c7a6e5c6d701863bf26ddc5e51b75370e6e28dc29b930c5c8f94dc597c636fc6bb8dc11af2184c45b92cf1a6a0f4c688915d192e4af466c4dc19b7e35dc6e08d352d5e1bb437f8d730a76143c91e8cd922ba34426e0cdbf1aee0f3cae78ec49b7f37046bc8dbf16c637145f14dc1a3a237026e2cdc5079a0f3c69a96af0dda0e04688832d291a325c66c95c91b8f1a7436b83c32ba61c626e2c1c903160e048db4dc3afc2310a6e0cb63198a310c9098c969b7f3704662ca0f141636f46a88cc500e701cc6bc4dbd8bae2b04463803b2b0533162eb86290332489439884012fc656246628d5103fe1bb4301864301d2146c2df852b192e35cc232869d06261e5a118d06b046222326dbc15927d901ce2028dbd1a6a0f440398db70b3601bc6214dbd9b7e2d8c6da8c4317c636fc5b18dbd204136fe6df8d772452370600a8c429b7f36fc62191e717c536fe1fe81a11b6e34d491c94eb267e166c6b980e90a7a5da49c588849b6f0ff41e891cb00e62d8c4bf859a80e701cc2c28d7680e7472c5b18073141e282c0388c431b6e27826dacdb517c536f61be8c969b6b36d46dcd7e10b3536d66da97bd1a6936d66da8db78622325a6dac3fd03424cfc07483810822344441c915d0f6a325c66c8075018604ba46ed34307024a0446e4d058f4235e42ae8d052b3a35bc2a1869b1fce58a48d34d058aba1e846bc85f50daa4a6c6b785431f9a3fa437591592bf51e8630e85550c8616a488d896d1ade130434d8caf2792313403787a11a82476c68e47a183961d1430c87a11af225b430e84c10aaa35bc321869b0b52446c0748caf2792313499487dd237a47349184caf834a166c03b854f1d5e3f9c9af94e326750bbe177859a8f4321f46739591089218043d0487d83961d1462847a18b364f2462646018c32072446188cd226a1f5c0f394510b3601bc0b2958316de516468e83cd12f9178e86a962921b1132629b84670c461c9c3a086f710da))) (q (ReplayFast.packedGroup 6 0x35dc3ab464b8396223c4428887104646f48e687450c951d8601980cd0ec20654bb7859b0f4e28b45148551111e22443dc83e72e8607fc6b780e9194658cca0047a7832a184c318874707160f9c0ff888f110a221c8ee91bd1af24d3c08a8cdf06361fca3b0c63100c60e2c3b087a70b364d9c673831b07ca1de421383c11a391e9e3b0888f110e47341c586130c6234743bc95671b891d863a392cf0b8a223c44288891122477496b87b91b824d049a7859b0dda311c2a884c12d02310434d8c01062a01e4b10418da41a1e9a066c631019a1d840138033019a1f142c08891107a222491a8885226a063404c88fd870210441898c008ec31f142c08891107a22148ee8033019a018c47e876107fa06845418d5d0e8e4d3c8fe8d569507224441e8a8312ba328a3b0cc4d18721d1c1e889ed0ec24e4c62386ed0a4a166a541c88523ba1d1c1e8875f0e4a5d8247ec581110a44d496780991ab91f160668033039618c4688802716a62c141e797231c56166a066c0330c26018c54183ed0f8a16044438889237a48d447e8387019a166c6bc88130b360e1c1f68db52fa6062c95581ba819b160444391cd0c265aec2c08885226a208c44391bd239a0464bf0838703961d14446941b081603340b4816707324ca44ddc32b01365fc440e49b780d24d1247ec0630c2600cc0e58a830f8a160444391bd1116229c8e68885104644d41f680a32b26079cb5d86ed0dfe05a40b3970b1a2e23f42cd896b18d923f63a289b71376072c08c97e1143a307c1cc9329256a0caa3e2ca8307da18c4a178b39070e1f142cd93672fa62ca23e2cb39070e1d140e586132fc20c7cb8d8b0516d218dc29d8885110e477c3e28823237a1b3c36b816528362ca405c88fc9507184c3188b5b0b02221c8de83e51b86166c6bc8a831a3a339c1c38cc49507184c5ad8581110e46f46e1859b1af2222496b888523ba0e443188747259e37b45414def8e4e5a626f6c59b0aa2171c3939341269e5a643768c9d09825a0408a937d299a59742448c9095070f9454183871b69370e2c08887239a22148ee8613072218c4bf08a831b82370c6e2d6bb19cd370e1f28387063e18c41e0951c9b831d1c9679341269e1bb42928c469b6b307cbe98c0e819b160444391cd237a221441181cb0c26307cb5d840b111a303c066839896b718c45b78747259e2c14a1797e10b36154444788851112477496b9341269e1bb45b484c12d0204545ad937d0d3659742444d798396523a6bbc28d073135ce0828d9a8bb70fa439881a12506041c04f85da9ac722144438d51904646f41184d118c262d4c9928b6e91fb0f0447e40cd864a4e92019c63100c600cc0668bc51a222f442e28d510b365c1444291dd14f22fc4b51935d170653ac5f44d518c622f449158b831a6a22148ee8a792d462fc269ad4f91fbe14ec5ed924117d134460668bc503cb297c5db40cd8066018c0f280cd1a4e258e92c8c7a819b277c4ed838b07ca258c6a091a1236231ec11d823d0d3a34442cd8551062a02fc44588a712d65a2c38f86ed197a1b3cb43831b0c1203349118e0d0782087c06a82cd04ee5ed2688cc7b07ca0e2c18f876529d21aac83c834319e5258e4ef89db0c26245c2cd85510c72221443491dd12c630b4a309743022a34bc8848d3a92c7184c48b859b0aa218e444391bd0eb20f941c586310ef23bbc6798cbd06360f0421349178eb20f941c589138c620c7c3f9c779085909f61c48cf283cb00cc0f2827d245630e407dcc1f22ba30044a98c0e81a7034c26281db01f65c623d3c6330c72310429d9241188d09f60f280330c620fc43d387f322ba495c1c4877d04fa0dfc85083d312a6339a3f9c7a70c6229e48f38d1c8f4f18c44478887239a29e46ae874119fe457453980fe84fb479c65141e58066018c1f0819907ba0e2cbb681e512c61e9c19683bb0d6247c43f983731fae09ec13e872d0cd6008c0ba822306a11e9e1f08c1e83cb0e2c1ee976d03ca0eec35891f10fe6244c13d802302ea245a0f2c7a70b360e2c3098d35077a079468894d1111d34d63d3859b07160f743098631111e222c4538d110ef257740f24d118e9a1cc4b57938f0dda1bfc64e855112d51e9e1c583dd0c621e9c18f94e90eca5d3c6c186ab20f231b25b0c529013d07960e48613111e221c8de81e5291e339a0f2c88f1116229c44887b9110a21a489a85c5196215447fd80c3061e24d468b81e5027203a4260816500d2440c9d08d090d3647fa4dfd1bd239a07a43ab80b92bf1120e96488cc806700cc5e2848323b22bbc5e88b83137e01bc5f8859b2d5e1bb428b8b608907120c5f88a0d931e2eda241c6310eb204c65068bb6806718c43098483026200cc6938381111e2214443889123ba473441e8a0b0822009c6a08f5118871c1c9a14a0b9a4e282600a8c2c806704c424191d90c6229e42c08a0b14120cb4448883d0c621df47dc83f11fba5c3c2038fc71faa0d241a58f7b1eca00cc43f88150fce086c1828218941733fc00a8c1e941316044449235031b30e40c5806f0b364aac64341318906184c3188063031a276c4ef8a09141606846218581111248d40988d410e62427c2ed859b18f6336695585a12d31176e39881a10c5e526c08395892f82180c2ed41318b02221c8de83e7034207bc20286130c621d642c283d72fc2) (q (ReplayFast.packedGroup 6 0x35fc29b898119452a0e3a29455145328a42cd4a2d94e65b8caa547bf8bb61ddc140861d03e60e4439883e9288e0f241c391f90c89176e265803303e6176c4578ce48bb7176c0cc84cb00662fbc3df8d810e8e0f9451688d5239a29ca516d5e91d22312c6be8935822a07fa3dfc2810bb606641c584cb00662fbc0f9839107d246c41e483450e8a1b5c53988cb114e3284184869d0e3e1c6429586ed038a06fc03485a90b8217649898d6d10a235f22edc4cb006607cc4578ce517de176c6c087bf03420f9c0ff80e928ca04542cd8d7d0a7e3a44c0589348bb750bc265803303e622bc6728b6d17de0e4439883c90e8a186453983871186233489a87d710aa35e42cd8a2d189606842ed909e945b18646bc859b2652506c07480b9063e5c6c0a581511afa01a4295856118a635b24cac5372dd922be1e08d1a83e707cc457861d132a53bc2eb82710b36190c3a2896d0a56155440f87b1006126de453968a8f630c3c06185d72b062b040b2806903c61ec409c40fd87160f9cbb68dbc8063175c0d78ce70062337c34d87270c4a119c07e4995932a07cc45789b712da28b44bf859b0ac651543bb8b6f1ade1e846bf85371f9928b64ca81f3115e26dc516859b2fc22a0c1ea83e51f912a0e60f8a47870e0302516c7471453072c49749b792da5bc40d7497f839625fa4cac8af12da2f6c4c98fd50da61ddc5f84993a44a06841f38bf103fe1d1c39380e92fc204542cd8a3117d11a5e34b8bf0915f07cc265803319ca2fbc4578a2514420e2c3a2861914e623343eb88fb0182312c777859a92ff1d14497c61914e62c2ca4748af96da2fbc6728d1b0e8a18645398387119a1f5c6bc859b063e5b64650481f97e22f6c5f486250e4e1a6c43684672e6e568a0f9cdfb03e6132c019881f070e028cb0e8d1a903f07cc1f496008fe709b4afc41f995de2e0c16b818b03a207e23dfcb6d1136312a0f9c1f30b330e1c2cc46d395de1a5e44d8b828cff2bbc5c18bdb289a2fa22ccc3e52fa507ce13b81f285af57a45f842779a3a2ce4bf0889b183d07ce2cd84cb0066346c68e8b391136307c1f3896d1a121c9c45d837b2c010206308874505ad00ce0318033009e0202066c5c50d2d02060408bd1019a2e0c06ec7db17290336066859b01022f442a894f9112220f45ca80d5862e4b8a066c081019a2f44b8d8d35020a2fa444597950a76229c376915f1729020631886110102166c06a876517b6152ca6f8887239a5aec5d38bb701b70c841e092c081ab02042cd81f3170607443088aef0b8e062c23b8885110e222489a91cd246a0c7c0f896bb01d22e9c06d8b9507061f1c0d989b717b50206066861107d225244a685510c72221c44591cd114e5aec5d3831b0b322bbc1c591a1236208ec11e8b950d3a0c544b58bb70e3e1bb41e0832f0d9e564c911821f01aa0b3413b80dd010116660f98b830c22154431c8885226a07440c595cb03e22fa4074910317b62e541c186d283e70684a3281a1019a0fa42cd81f3148e2bba0f9c1a1019a1cc478488890ffa2edc1c3909f045e4fdc5ca40cd819a07cc577859917e22f441fe897f0b3619362a897628b3303340f98aef032a25244a6838b07ce56340ff94e10b560ddc31887792ee507ce0668bf10b8e07cc2cd85511e12221444491dd25ae1d1c7488be909820454881937d18ae2f6a0f9d7e1019b2fc4a8c8b8281830f94a74404f8066018c06680c1009e18c40f98731080206543c19807233e18240f0820107124faa0f9c1f30c265f842cd93250cfe5d120f9c1f30c62009a0f9c74513e627bc0d286131aba5f842cd8551031a2214443888923ba473496b87570da21714393935d23ae355c37686f30e061934260811526fa5a048dc881f1a925a0c1c2418fa8ea042c0ff418d8c26505a027c0c10066072c3098063009e063c3df8c0f26ce1d14539859b031a23320c7c0ff0e8a29ccbdb88cc809f00cc06080cd009e1cc40cc81a50396184c3188783031e223c3a28c1f110a221c6b18389104646f48e683cd03d21d5c8e183770ee602e436782db2b09063e0318033019a03040f98199009e06940e586130cfa0f3c2cc87bd06f622bc90581e90b3610340b2802d13fe0c4cb8d94cd19224ebc0c741f3809e1cc40cc863113e227d461c878319fe0e240f983cd23860ddc3b78773065e08ec11e922305ce0b6c06a459184761cc4ac995b12e2a0b9c06a41f3834a184c6b186370c7218cc2c885511a9207cc2cd816513fd1efe1e788af2309063e447888925ae221489a85c50c264f44a6d818f0f7e12023e2d15314e51ef60e58613079e22bc206859903d204ac08e892e8b331f3c8de9135110e16623b0c0a30f85192e60092cf1945013e309864b009e4c9433fc37f1945013e33e804f1899192e61c92cf1ab905ae0938eb4818303343b08deb006603343b081a50396184c31083e9071646c4192864b0b361f142e2888f110a221c4458823237a47344538d79132a264ca0d85510e8a22343ab80c101760e64368951f0376201c4b587bd112e05ac394867f0aee055c43a47c58c96166c01980cd0ec20fa41c591b10396184c4478885110e208c8de91cd03d202e43a287570d9e5c3439886130146307cac9938f28d5192e01980cd0ec20fa41c591b1064a072c30981190c96223c4428887104646f48e681e90e8a) (ReplayFast.packedGroup 6 0x166c0d880db15de024c3bb86968363036c5c180db03a21d1401880630c2a2bbc9348be9113608cc5f840358126036c5c181d10062018c30a8627006a517c89287770bea2fc41ea898b03f259ec5f440358062018c06d8bdb0a862bbc2e586d5012600d45f4855d0212054434d85e30eee2fc41ea965506f603041f286eb219900d606d80930062018c01a83e5085a1ddc7f08bf0806b119c01880630972150c06d8aef0b961b540e887450c2a062c4a5894706f62e5403d89810d3e21340d8884f10d24f2c7fb8035266215dc37886f5170d036e1ca91d901b51e860628617097259fc92e439581b60e543d046018eee18021cac3950b3600c4307c76d00c5180637f90fa872b036c1ca80930062018c3078c41183e1b5489285f50aca018c1ef929b0eaa1f84300460f812600c406d83950bce0f7c18f87f70c1e18042ae81092656366c0a8881f01ca36543f88094903f0c7c1ef83bd04ea0bdca3f805d224a0252307c0630392189c30747f780c635bc68286d50aca449468e8d7f0eaa1f8629886e71fd1179e62f8092872b024c1ca877708ea036c01880630bce21ac300855d0a861efe34d96628c03297c68b45e794be34721cac0db00620f7c18f842b077a179a06dc09301b647ac0e383e7034207fc01880630c2e180431283951316234a1cac031072a018a3d8c4490b3518069128d41072b11246dc40db81b62c145a3803100c6564446191dd2bd20e522f3d1a500c50e5e0e481cb185904c63bb944707d204c4a2f86ed0606533438c40db8062018c1ca80db0b3611241cb8c2c81b70e542f38387018200c403185e707821b9c36a80db082e3fd22f3cc1f113633ca06dc0630dce185c3a086d50eae3f6c46689bd0fae314406d81c918590e56049803100c60e543bb8287070e18042cd80c50f62179a3ddc0630dce038c36a8f388bcf1eec2f347b180620f04a4b46018062018c1ca83e9063e04c21cacd410e8a31340e58c512b22180467341318eee0a1c1c3842c81270e540498a0d02611db636a84278a921db21cac39523b2024a1cac3950f42024a1dac6050c0e0ed21cac395084e160444387b10062018c39d80930c2e34743bc8cb1077a4f8439387f68f63297c049473ba39a46f4af24427872a024c2c0888b114e00c403196af0dda263cb64878c872b312c01880930392018c68d898f1b021d046288394850f028c98140db83960132049c0930f622f12049c093285e00c4031873b0f6200c40318093168e160444391bd285e109c0268cbd050e1de43ac88890ffa0e1c39887bf185a068484f822f01b6166c9fb8c7a8f7f00c40318b470b02221c8e6888513ba27643108615080a4ac41ec882b18f65a642ca87290e8621ea3d8c0930062018ca1784d6850f024ca178287178a00c426b8062850f024ca17803100c6109c143873b89ae33ca213c5ed0a8a1b548ef428789ae2d1c2c085450daa221c44591bd114e013465e83c1050e0c0cbc0871e850f0e1c0ad842725ee30b2049cd3f01262fbc0e5803100c61de4ac888cd0fae51442cd81e50062018c5b68bef0396564446687d7118644d43a2945918a2506c4468d1b079a339405c8165115e0e1c398835b19424e7410f838328823c8a049cbef0062072c0319591118623343eb94510b36024c0f2d7e11895024e8ee8745039657a46c08c511a3623e46724031812600c48ec8a5f183d024e143896d00620794a7785d72b062b0401d8a5f0306004c04941e580620794018873b0f43297c59c473b83920a1c4b680310c3a4d543d0923b0c86166c2aa873b1ade176c6b3473b94be1cea3d0d1db1a12476c39dc18b1a3a1c9c9768c6c8da7181430394268c8f1c9c71d8b948bb714fc3f04413839224ba018c031050e2f1467985db185a47ac0e384128bb70724209c38712da34bc34d83e52fa632f436b84131a821d044978a730b362f8c46144138e621ddc3b98ff124063fd21cbc7271c7631ea1cad15d19c90a1e26580331a3600c426580331a7e283c26580331a36132c0198031109634fa13bc61907161d1c0e583d52bd2235468d8825239a0f041cb875719ca09b43678287120e104c1a78739038a54e447941f387ce47b20adc3e711ed00c636983950bb618740f9815b29de175ca7d859b2842190c20b874512da14ac2aa8031103e0f0468e8727013e175c68489b91a2e1a6c8d986f727aa307a0adc1f3072a1efc2ed864703e6108420b83950da625b4a33873b0782347439382770b36176c4b68d0902b622ea13bc6d304ed1cee4b6861d19a2339c34d889b181e06848f581ff0c0e1cec2cd854f195e15543d8473b92da33442b193c919be1a6c43684670a6e4b5c563873b2571191e2ed81f3072a1b4c4b6861d0c8a191ca2a85c10a5615542cd87a10f7f2ca41e08b388f431ec41e08d1d1a121e8468b47b199a2337c67387a18d3601dc8c9886c8da7176c3bb90f90c3a09c4912839503e6191432394550b5614ac2aa859b0da60f0405193f08da733446078b2919be1a6ca26467f8d3619fa1cac5db0c3a0e54a7785d704e2166c321896d0a5615543d8881e872b176c3df839517e225b45ed89930da50e562ed81f30f7e0a041c883c91506105c3a28387039629cc46188cd1046477442a87a1145248ecb118325072a0f549a18e910dda442cbf08c468f4325b45b78d6f0f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e634e92ab0b4256f206dc5cd00ee314a035c0630062036c6ae877b16de36045138a2b00d651542cd40db81b6018c07c82ab0b361cc43a281cb05de18741b882d7122a0e54311853f062e0f6c93083812a850f6e20081a10c3220cc41a91bd239a07a43ab80b90d9e140425b86050c0e20c49b2820105c238e21cacb69142a285c0354371960a257c4b0806a85df2db450f8a2300d50aae0188d5b18720aac16bc40103421cc4316855f2b125f8c0ff86030c12147c8cf863f0b7d0aae2cd80310e6230e448a8d5716a60aac2ea8731187224546ab853f03961d144978401034218b430c8c8700ea0e0c34e83151d5e4bbc0b3816905ae0f6c7398a9121950b5e3a2882d10561fac40c914704360cac13587f90ff61ffc41191cd0f6e0e643ab950d026d0aae2cd853f16a6352403b972881f3018c07c82ab0ac625b4bf087bf188105660ac832b02d23892155c0630c3a25b4bf08c412b3214dc62341f98c325aec098d153078503e60188027189503664f889f51ab630e430e8563279244940d0958908025f8c6ab8d490c0e07fc07c86ed08ce1a6c29b80e901b21e5c27e83031eb9036e01880db1aba59b45b740db8062018c06d801516a6356c0c585cd12da352403b869b0a9e4dc4ac08d5681b7166c018806e8127260403d87cd10ad00d6b3687db163100c6049803100c6185401a813117060f845e28949129a03f4ba18bef01b62f6a0a6c59d26dd04c6049803502620e345db413182620534ba7809303f2166c01880630daa2e9c37380e3018e3cba0fcc59b012600c403186d5077a4f645d381f901c6031c18781e188423c7a0a6c1310556024c1dd8bb68263024c5e281310b3600c403185490e8a024c36a86150eae232c453963b172904c60498bc5012600d43b28bdb0e8a00c403186d50c2a1d5c06d88c311962fbc8ee88a702620b5a060c72d06e5024e0a6803100c6024c2cd974d110e46f435b409383c2024c018803505de0f7471b838b0eca4cbcbb681990e9a564c398909f0d1a1bfc37c80c12e9e027c3358d830d564f6433c42ef871a0eec155c3df29d109de1c580c0829b05340f0c1e10ef200c403180350126297cb4b95830bae2b0401d8183066a0764bbb81990c520e2c1ee836f0d1e09dc2cd80132e9e37e43738475035e1b64406427787160f74ac18e372eda1d9499786ab2e9e030437397fd0cf21d44bfb866a83c3024c01a83dd071600c4031842d08520ef418f925f0b350536049803518be495c68d41398b8a151a049c03100c604e44ef89db012600d46de81951a7e05346a089871a760fac49a414d9a7e15140ca89d7038e519417741398062018c09c859b006a024c0a6803100c6166c01a81e1018a1524ac181650396185c36a81ebab4207aa0f0c75900c6166c2a480c50ef21e9c5108a250daa115cba18570829b152406281cb032a185c0a692250daa56840f5816529da0e3468e414d8396335c2a486d52b22232c453963b194104e6049976f0069024e01880630126166c1cb95c481cb0c5409c806900f2443c697409381ca024c01880630daa00d448b8d3f0bae1d94697854310d634ec2ae86430bea1c9c34d82ab0dda1d9a072c035012600c40318617063e039436a838b0eca030462080db10d6312c623855d02121aac89886eb02a103960498035072e00c43b2806301ca560c1f281652e621aac1ea87470c4a185caf494cd11aa236c73a90c9237a21dc26881ea81cb4b3c18f838b01820f9413b4093806a024c1cb803100c603946168d410daa09c43bb83ed0bee5ebc3b8814d0a561bb469d87a12b3e166c3b28d2e81cb039401887b100c505361f697c681cb00d40188765063e018c36a80e50aba0424bd781510eee328c3558d6f0d3a44c42a186eb216d039603195911196229c4668853118621a436a87450c2e03946268a27145635fc6b784b921e614c49d8933109be15dc37886f501e203cc064930681cb09c43bb83ed0bee5ebc3b8852b0dda3fdc38b8d670d3e3272049c0310126166c03183970892335c69f4093806a0c7c018809306e20424283839700c6039469f8d411a5e0fb4ada88870e7632f450381e10299039630b80e486e30234b2740e58e8a03941f686ff05fa09b4ac888c310460e6419281b1871646c2072cd811ade036e96d95908127018c0498d7d0f8234ea049c76500c614c418f83970ace024c69f8d2f0b861b544d58fa91fd258a43858fe68127018c298861709721b54ac890f31186164c7318e8110d21bac39a8510806b00d48ec80db178a024c01a922517e200c403180e50b3606c41198be9289617e4ace42338e4e152436a87410c2a0dc20d8c0db012600d49128bf10062018c5ed8fe128ee566a072d7e1006b036c5c180e50b3600d45e28aef012606c41ca877704650e561ef859b01b6024c01880630bce2fc40fc83bd04ea51fc5ca96a7062a2ad45f441b181b62e0c072859b006a2f14577809303621804119c64717e107e62cd8063174e031c3dd41b181b62f6c01880630a9219fa072c0db006a2f145c1831f01b6024c0728bdb224a17e42fb85f50aca00c403186d52536509c3f08be881cb036c577818b0062018c06d854315de172c0498c5f17e21b541ef869b0e4e40e43b38be90dda157408482ab05fa05446cd84c704ea039201ac035063e06c201ac0350363) (q (ReplayFast.packedGroup 6 0x10041774397a37a47341cb45018c3a13c62aa8cc889cb0cf41bc44df8e621004aac44d1880647a4a3a809f033d10262d585ad0811115e3c187728853100c17e44278a661e82207c4e509e2182a204c76f0c1207ea1cac6ff013e47da13ec403031d080e0e5840b0e8a0e620a4d3d71a624f5c29b8d3c826f0a3450e40fb8a6e2602072d4fb0bf2563206ad3dd0226008a038c0770a7204da01ac69d00d900ce01a803300e248a4204803101aa0394600837f01f620d48de91cd0292307a0c4c53f0dee457a0a4c59b22ba0e5c60740fb8786307c8ae8c0e81cb166c18b80fb01ca0dfc4688ca281cb03ec18b80e510721ed40a4921305be44ac9178c9d0d2a1c24a6686ed2201052618b80fb01ca20d468e91cd237a45741cb8ce681cb103c1e180e507a6062207dc3172d5e495c37686ff01f65acc20840fb90662b5c68b40e5a542103a06ac5d729de01bc06a40718066102401a803101ca166c07d814913b6277c616827d00e1052618b88990292328c626837f07fa5d2c93080e9022a20dc41c8d7f25ae1ed4947928b00c625b46b74149862e175c018873107fe557c0a4838904060f1460f974b04d3489c7d141e58c3a0b5c321414983324a0c18b85d723660ddc600822f06fe1a7430c9261106a20dc8de87fd2416261413440fb8b360c5c0cc85d7034a072407d8c7b06fe484c34e8d410e620ffc30c9261106a20dc8de87fd03ce0594679838906ee0704117806904d103ee1e7840d1066354441a40e58bae53bc03797e101ab018c600837f06261a7460f8199071253fc9388c410d56150c8378149214500ce2048035006607941ca859b018a0c5c06a8f4701d2039462d80fa81cb185c062888f110e46f4a0a83170a9222443dc8f4701d20664616827d07fa08040e38bf518f6059407240d5818a185c62580d51a7e53ac62d8d7d01d212e44338ce522ba346a06ac1cb03d246f441a80d519410e5630b97e1189603ecbf08c4b072a30b49928c4c872b4b1c6259259180107960188409006607940e4842709a2223c44391bd009a0e541e98584884f079421484271a82484c63d442783de1f6c32541e594f207944b18d3e83cb1f042134033881200d4018803303ca166c18b84571b021e0444c8d3f09be312c0ca81d707ee080407481151afa1bdc29f93491142457c65044df91325b3c69f445783ca166c22b8c4b0b4635f429f831719420dfc34e84c70dda1c749c488ac898f1e0cc0341e5898e0794268cd8124263282263d2c71896115e53c84299a7e109e3ed8ca0881300d40188409085230e40ca84271aba1deca7d85f90c3a563495b8063079a03a4ad381151aad109e0188409006a10a461c8ca91a4e4b1c2cd8745039624bc22480ff084e018a214c0350812175c01881c900de166c2148d5d0ef6176c6ab94b9098d10a60188035081210a40188456898f57140314457a4ae33fa214cd2700de166c224806303921d1449780ff084f0ffc39881990c3a27d44f88cff0712470c1bb832f066208f42c8860524461b7c213855f2ce1109e2eb96f6881300c46ad803100661714a4c8887239a5644693873b01fe457467f43dba4c222ec03b88370b424b7a1cbc61900e503661fc855d0dfe56542dc93c0806b00d401886310f0600cc318942f09963664443873b239a1f042a286d5235a477c39f80d925520e5668e8189a2ba339a06cc0311a82467c5054035806200d406c87590ef606241ca839723b22c121cbd21316310e560c487410702274c8ec8c1f22ba572460787c5082106260c48b4707a2561c155c8d5237a209411841898e821c9cbde83811a7e274c61697e10b36102445d806321f234ba06cc7590ef62d4c6ad87270e8233fc06c8d270b9a457464380ff07061a744598a7281b31c9c44d8c392fc2166c224806321f23524b5f88ba80d7153c43692d701b500d6018803500d60aac2cd80d90ef62dbc6c08a2714560e0418b8411106a46f435b806321f235bc2a7818886e3068462d82f3071e0dda177d15d21810aae035803501b22dbc5138a2b070247646268d1d039245746738ca307860aac41a88371afe1cec42f92350212018c96191031add036600a91d9160a0e04b5786ed01b107c634e86d70e31036660f915d181e57246e38c0080d700d40188d5b1aba01ac2cd860f2d5e0fd401880d91872075c86094dd19fd03660188b530b3617340c5896d1a9201dc34d854f26e2596a035cd5d00d6018c36a96af0c3248e437f8c391aae072467f853122ba03fc06595a1009901ae6ae8b5301b233fc0e48d5d2d5e1bb430c89f313de0e44b8d915d1aae03fc64386d706120e0c34e87191142228c4529135237a50a4a2c932903d20f6404d80f30f1220b201ac03100d600d469386d503e2109c2cd41f1afc2282201ac06b0f6200c403581f12fc25644467883d05de00d458242efacda23f20f8c1cb1ab6564446188cd119244d43eb919710be51442cd81f12fc230e20f8cb53039651442cd87450b9a062c0f88c51283603a407f80b9063a321c1c192c3036635240348565029d01ae018806300d62d1c6938d4107020bbc2cd9261106e217c91a80f918f50bbebf080311a4e27744ec8397185a5c6c69d8c7b0557062c366816902ce189c30c838106261a742088833106a20dc89a91cd10be4ca4ade80f101e616543948743260d) (ReplayFast.packedGroup 6 0x2c22378c0b52d6919fe29b81d58d3607522bbd63d106514668918ff089cb17c4b8143f3863a0fca222c5372d09101e8ae95cc8743139426f40b5816a00ca13ed5d50ff1075637b871d114221a48ee910883a725dcaa841cfa6b6590a0d1c19904f902d60f68405002a068c1bd837f016a4ba43bd857717ed02d60d1838106f6005430c81ed226e14ac05a81cf0b9e186c202877b0fc62bec51a81cb0aba449491d8b0322462c04879806d080e0ffc6f141a3802a07b405a81cf0b9e186c20281a325d206641e281d30ef61cc43789125247647ec3f58da71b6244a49329045217e407c84c84452f09074e0d1861b0332575450081ed080a1dec2008731250609f20d1c015226e14ac2e7861b03a60754892923b03460e844578bfd2dbe1f4c5ac41a3a26e07542e7923b0c3644942ae81d3002a186429580b5185630a461381a30cfd07560e98015016a073c535975f106a10441898a6483a707b42e7861b0af218a420281a103a61dec3fd943483a706840f691370b9e186c2bc8629080a1decac484010e625f8c16b81d503a64a0c2df85190ad645dcbeb838f0fc5200e29998088bff10742ff47e38802204a145c28b15a51f16bfe97ee8e471cc484f46278a6659fa2cbc2e9288506c61f481b085530aa44844347868e200a28ec13b1d1107d60188bd082db174c3e241578e8218641e9931d11aa47343ab87230c4e072439389690b2e216426988d111b61f8c0fa811d237a079c0168293013614740ab816c834f17240d3402180424eca25fc435097d218630a969c8fc31764bba474f88ea595a391c61926351b161c588fa8d171d3481a44738c323bba1d0caff0f462c02102d7d70ad502d639180b5033247640f691370c36173c3148579080a06444d6855d00de49946d38db122521dec3a687312d5e0fd495287eb040a1a2c239910700221b1430583a1203e3b7c85f9045048a5e12391c0b523b2073c30d86f1802a1bc205ac1ed23b21c8c0c889ad080a01bc3bd80b50c36369c6d88c1b0daa44847f64723a3b2073c00a8a35115e2992378c8c514d119fe3e9886111921bc2283c62912da2a649e7443fa83250e40908e96839f073c974840503da1dec0e7843f002a1864283867f002a046489b852b0b9e1cc41ff96f706f62372283c43f080a0f140f6877b039e186c0ca95d508061344108820f0ae6267a0e7c43f002a073c283874f070218643b392611caa30a2283c43f039e005489b852b12da141c1c088dc8a0f1c8c1bf8af4839f073c08c81ed226e186c202877b0fc247a42b597d709a2083428396428fc3173c0f241cf887e005430c91370a56073c3da88dd0cff25b433f47b587022be20e7c43f080a0f1430d85cf039e28140f681a107fa566c9b6818f0c1246bc8888ead1dee049c7d192270ef510fe21f811903da44dc30d85cf0af210143bd87b51ff24a942b5848d241d1ed620281ed0ef61bf49148015023244dc2e7857912da2a64b5792a50a3e441c89486ab0fc23d0c7e78eb106460ad408d8efa887f005408c81ed080a1ed43bd82ef087e4574aa780e3239110fe20281ed0ef6173c54c880d135e027c21f47b5802a18648ec867f080a07b43bd861b0b9e073c3da47e1a2521aac7a18eb102423eaa3a7c6190ece2c02391c8d315fd19fe3b38c1a87e752341df8275066619fc17e439383ae186c2e786290af20cb40d083f30e460e4c3a7934a87271f843998392805f066401748f387fe470a46ed26111a620d4baf8c2691a7186c2e796d091670dfc5fb48af87021a744ae883710ef570ca144867a3560252429c7270c320e0420888dd106a20dc8e6885f1ea21c0cade484f948629146d78a4a8f774be4ab941a38c36173c29b96de816b0fd4391874d065a03640d1809f016a076c78d4723aeda207c3e4443f8e9a0cb4398872303461eec40f843e909b0e0434e956f12b90ede20183aa816b186c2bc86290c1602d41dc83b7068b0d14b214825875a182a0fec1d703f9207e1a59642901b05ec50148099dc63aba3dac731135e38dc3da47ffa1de36b20b1c17102c518ae89a975c88e318ac238916e8ff710040d091252fc6147c0ff47f983320ff40c7452d897214b23fbc31713c11fc621c843b16c11e4627590c687570eac3c84773ae8a131cacd837b0ee516f62d585bd0e8607ea3f5c61b0af218a48929677279d1f863a890eb0cd51f362cd8cd7009d14b629693308f8b05dc50147bf8e2e4c7c45185e924651eee1ff96872eda0e523dac3952d591ec62bc91c68f4f18643b38d148f4305ec0b9819e86fb01d41be81b28dd7333c3758797818a438cba6477385e6137a3b8c17102ee042a227c44f0b0d1d9e062879f2b891d0e2fc81c725311cd62bc897b229d1bc636a86f10ead1ca6291809e8deb4be48a246f1a4864a4c375c43d22f11b7e22685868d9b4534371412f930a04ba35bc5d7032a0e241fe936d2b365db408a809f29c11a5e1df867e8d1f027ca0e467f8202507406b821d25b919e614a8ef68c97180c1004647832a18fe1fe837306ee0cbc11d88a88c471a0c17d40a181425a9a300c5552625179e061880914e5178e0eb83f72849168608a8acc8b3b19b49274131826229ca2cac0a32f8515de2eb955f03321cc4ad58401236514e6a0a82930ead144685784072139141e0d084010e62137c1a0837885df))) (q (ReplayFast.packedGroup 6 0x20f4185822d04450c2e0ab830b111e224441e812f07020f0c0ac812f194e5ef465a430b82ae223c448883d02b204bc1c091d904470f0c60241e382b204bc05a8ce92f7a32fa0acc0b5080a1e0c140812f070206947e38fd52da60d2c19e83491eca3ee40ac8f7a83bf04bc05a8d43239e214a0abc0b5080a1e0c0ab92a92dcd055e05a812f02ae5ef468f4157816a33d468f815723b230820c4c1a108021cc41d0412f816a146409781890c26223c44391bd03be078c111830b0622482c0b28407071206641ff873106ee27fc20283c70f861cfcbe4878308ae1aac89485112d85101e185831d0a32077c11183ff238606244478887237a184c18894150172072c8e68885104602d420287c30e7e561436787568623088c0f181df0a3202d420283110f861bc463d4311a4b20622185c30b0396077c0c4851925d21f32185c015025e078c5358bf92fd60622111c22302ae088c0f1830b06fe540c0c4888f110a221c8de8823046231fa185c0b5080a1df428c81df07123f1a111c1e30312184c097925918064c945fc41e38446078c0c483cd03be1464a02816507120cb4b118f6284df231401941e383c657240ef8189111e224441e8887239a146420892e506f606ec0cc909b14e61d040c4812f1806254c609422383c6062444793db1121078e8ae81df816a10143b0840503be02d4b7541df83be062405a84050f064aa40ab925918e1077e05a840514f204bc61188b30312223c44291dd2686221c8e691ad112220f438384108313077c0ab818883bf02d40978c4b03be4ba428c41df816a04bc610418983be00540c441df816a10143b081e2831304bc05a851925d2312a097c519025e06240ef922b0c264c9439397e12d7a29f20efd7eb2456077c309932512ea25cc2698c7b0ba648743758c7683bf184c99297eb18c5062609787590a325f840c4822303be0dfc13780b5151231f4185889884df0ff41c4976d05025f8405a84050b422b34196925b013e1df4b118a8905b2134c01780c30616147479041df8446101405a875903120a041c481df0efa41320efc3fd07125db40b785a1159a0cb492d809f0efa588c16c82e50216134c017907320aa00f401c8283050a3c120c4d7e1044606241bf80b5151206ec8ae927918f9062605a87590446101c1fe83892eda5f8431284050efa428484e8e5d07a20f1c55b89e518fa134c18886190e823da42089073106620e441e82b5053a47744538f2720aa4d0c0ef80bb018a09bc35a81890f2617ba203c3892fc20ff42028acd22ba496c3be8a9b05b257348394223816a088c1bf8c6e844702d4942922b19e905be0b7832f261504be28c80b5080a101c2ca895309be4b1c097822314f504be20185a3111e22443dc883d110e46f44a98613032a1e14185948f0a7a153420881c706f60804074812f0bb2323a26fc95309be5f8454544df911e22443dc883d110e46f430981950f0a0c2ca478fb70a7a153420881c7079a0dec10080e9022a04bc2ec8d6a8447100c1c4976d0b46027c0ca87310c7e134c26f823d24ae0a043e183c72446088c1ad44d382ea1fe202ac1d700a9101e28c859507fa065405a8405080e1f0c30480a304020e2447e84de880f101cbf0888f110e47348de88850c26188405a84050efa1fec1c488d111ba2a2c0e5920b282a1d141bf81650b361d5c72e85d3243a20c42698c4491a35fac4478887237a184c2e28c7f2416151c0b288d1009d1fee46d84078ff65f842038a9d22ba2ab2203c7fb11f6457420392e5037523eebf58c708b2b14640ca80b5080a23ec20185950712137c3e18609040223f617984c68b2b02d42ca48fb8a3248ac05a8d432fc22b6c0f18ca506fe498441a81cb016a46f4a288c450f7a36020f1c0b51a3d04be061812f03c523e61408283050a3dcc9fa8ef691ef038c30f94a891bb0e245cf48db816a1014b7548d1a42231123dec61f11891dce11b86a48de317dc46245778a9e5b7a28cc40511a215dc28c86f100de2bdc4a98af48b7b1d0453945778b7a1ef42bb888f112220f43b9955507a60e5c51a47738b7a15dc05a8613264a10143ac87810f7a146457b96cf163d16f63b985bd12a628dc1cbc88f072e221a2dec5bd0a3243fa3b9c5bd016a005458345bd8b7a184c4478887112246f441e877312a655541e681a103f6071ca478a368ee716f430980b5080a14645968773147116f605a8405004e2dc22bbc7bd016a14645958a49160e030c18581c907a62d9c7db85df0aed146637885190c264c9439396bd161e234428c915d07e216f2469c6f7192d234628c87bd8e4e1bc430993252d7a476458746f1816a1bc43de9723160d1ef637880b50a3248e458d8b488de302d428c8759080a1e04524831711322d2437896cf160d1bc605a851914920c5c44c91d9169116f605a84050eb21df47ee83d315f114662de86f1016a101400a87830f7a2c1c57d888f0f82221c58080331ac646f430f9219079a1cc444685192c161dbc0b2868321ee16223dec0b5080a009c2dec6f1016a1ef45848b4b16e2223c9b685f907fa184c44391bd241605948e688890342247448f8b3d2b223114019928d0b1216f45af84552002204e1bd863e8ff702d4b6646f1802a1bc23dec0b5080a2d2c5b887bd00de292a116c0b504591fae0bd861f2bad1bc637892a923b2) (q (ReplayFast.packedGroup 6 0x3f494646f59556069468580771dc200e499a80de89db0a048a587bb204a13b4194934d1e661bd4ab944ed85021eec812914b2aa21bd479984ed01c51bd606180cb052a1e4455246c5816a0fac68046b58042034c13e87790ef60c143bd803105020694b218329269a1eec2e7861b05023dcc77b829529623f4436083cb92f61b8a13ec02105020f2c018827d0042034c0f68d1f09e20a0435a427d80420a041e491d901a609f468f84f198421d040e48c511a26062c0e48619034a173439384f102ca079c3e992352bee4ab2278d28d2bdd09f614083cb08420f24314861b0b9e02ac3dd913704fa23dc86283a5154509f62bc82811de2286c1d1827792f61b320fcc0cb1e4903f6194934c81a7008407e81f904fa2cec069827708270a041e440d381fa09f40fc8b3b07c20084278838b0e8230840e48d1b250e034c0b284131a25139637a822488275294585943e81a70f741c5976d03325ee40698b2083c705940f1427d81fa2aac01084e509e21d0420981f901fa00841408c211386270413e46258e663ae2272c0fd167507e60fc80fd89e2008427280fd0c4a072430c874114e623343eb926d2b0518963a08031039202ac4978a3a81fb189401882810c3602ac0f687bb01fa038c37386c514d252440f0c0c3061e0782362c281032a0f84aea83c91e0e3c5420d811081fb02ac89b852b12da175c54c874114e6230c8ee80fd0d8a4d3c53846c58e8229cc46588a7145a5a2c37b869b187d189601880ab0502189407192a303da1b9c362949103c11b1689b852b0502038c3dd8303061e3c1c51a884f29d60f2235ad1d90791189605585cf14761d044b68a991666075459b45a3816a030c0658abc8a73408c798828920b913c601084f11a3e14e42d18b3c8bdf1b6c79c45a39a3a175c0e480ab226e14ac55684730f4e24bc3e78a990bd259e468c4595884243147794539816a340a278cd1f167a308c05a8d03006202d468189c7032a271430d977081fb280407e41e3893e52920f0c1e11e5d008601081e309e232d465980b501fe1c9c01880ab151a146671d81ba89e30c2c01081e309e2146444d8cf5077a072430c8741063609d44df87dd11aa4ca4a2993428a33072430c85390a3223040f387d30b9a48d4956838318c514e60e486190a32079c45a87cf079a44d48ee932901d20c6c13a92fb05f914660b28511ac8600c2278c30b0042078c68f818b034a0724018861b0b9e02ac55685110a3233dcbae913527ce13c468c451987ba1462288c0ab155a07241de8cf72eba44d49f38d1901562ab4278c5cf15321e9a272c0b5078757ac67f41e383c632cc0f18021078633d468f82ab87aa0aacaf443c389ca078c27883bd07160f0a278c1e3167513960fc81e38042139427885110062186c05585d70c52078c0d784752b062b041c581990af23b2497c85390d0e44ca29cc539037515ee1de957a8a7337e402e88488a23139458e80310c36173c2698b2f07ca09d41de85108a3309d4288d483076113c601084e5167a32d40f18030860b02ac01841e383c60c12272c0b5166202d40e4806f15421394ae28cfa89cb340c0378aa10bae1deca5c85db19f9137e3b38d2289a75584bae44898c3a0adc15a84f0880f5dcc4ac43a1874229fc03d8aba874301dc03a8c80867b1304b47406bae663492010c021061601ac6108cb307425f8430c837b0062101c8ec8cf503960f9c0d08c6f1382270c0d28aab00ea4bbc0b285f11d5a0cf40c7440786f60ef420f8cf503965f841f385f118de27044e181a5155601d43a792ef1d6a342c0b291b5118d0e8665983a107871de49f043a199660ef467a97e1034a57dc68d8c6f03960f9c30c89c113862aac03a92ef02ca06842f8818f1d560cf68da8096862302e43f9421b88463f52050c55908d60284bcb8f3680d7086c61180310c3202ac534806b0ece486460d406b815629a42e7861918321d9c0358c1b1532307210dc03123b2086a185c0b51a0257ac01941d58d3617242a78727146221b423381d525ae048424441df8e4e1bdc0ef84671b75077e39386250d3621b423393be804302d40ef80ff0042266c5958999182209f61f083c90d8900860ef8b1d180a02d407f92290041077e0ef81f918420fac0d08b3b0716500ca30976d0bf204c4018422387fa06542f8827c83f302d468041df83be07e41118af900620c16ac185d715820f941c58199015644dc0b8965f047637e4116c49d2ae5088e018821b87ca51d42f880210af507e60fc80b5182d07e61fe84e5016a2cc20f5c5490f3e07aa0efc1df23b22be40f1c38b2e9d077e05a8c17016a48a45984159918647749ae415787d6512c08a94888263174c82b94e080430e2c0cc83e701fa2804010412f818a320a05ac01502ae02d4097840503be0e040988613111e221c44891bd239a20f420887c314f21cfc0ac89530a722fe20acc0b5025e10140ef815902ae29e43e181310c26301c0dd81cb0f8e00cc1b585d1181104c60ab80b5025e10140ef8159070230443e1873f0261055e05a812f080a077c0ab815907021df47e38fd506960f1c19e83491eca0e447dc8f7b02d221fc40a87e704365e6c4a9830510a6313a0efc1df111e224441e8159025e0e048df41df880a02d4013812f23b20e040f181f923b2077a0abc159025e0e040ab888f1122) (ReplayFast.packedGroup 6 0x3cf20abd1370e4e17344f281570dae16f446188c923ba217cab993430e7a1bb434a93e92155055e89b852b0c36173c0d78a8f2dbe226c46b886d14ce4d0c0ab8a9693cb28048d44471878211c4426887795c228cc36b830f20e21b9c9a3896d240232548374471878211c44268b2d1b0a292a426c5d7158111c61e083bb08e2213443b80310b9e186c89b852b13ca28e42de88c311924774b6f935d1482567452249e5a26e2794500c6d7061e030c8388f1909e61b9a4f2d1370a56186c2e78741035e5b7c0ea88d7164e4d0c0abc6ed02ad21de51a8af70dae0c3c06190711e3200c48629136909b00c43ffc1c90e82134c51e892f163d11c60e28179006105562b1815487f70c3c4f242098ffe4dea0f5c16503d507c6202820900de10143bd820907f611c44ff94ef016a4ee4a778877109a0efc05a96af0dda07c4570830d0dae104441c88a70e321a5464a8a0115dd07c637683bf016a17340c595c908224a4441c8165114e590c5d381f117292136a7780b5109921de05a94ef15ba02d4427c7cf016a20dc5c19219109e21da238c4050ef608241fd847100de27fe05a8b7688e311c44ff838106fe02d45048ade93ff0efc05a87912d5e1bb406c95c9082220e445387190e361a74b608b9088e3282405a8471109b1f9c3fccae50fb62b7a3f3c0b52cda2e2c42681652c862f12238ca09016a2dfc5068add119e20f44ff43fbafc20826202877b0ff21f9c1fd80b5138e294c05a82090e6210141e283f503324a0cb5786ed0bae557c18b80a3016a104423888329403157cb7e4471976e2ddc2bc816d223e2b5c2388bb487f710143f383c5080a1dec1fd8ca90e620dc4b5747e78ff210143bd8a150fce495c4e3c0b5002a267c4e38a4c8fcf28543fc84050ef602d450087e7149928063988a01138f0c5c05a8381002a10444b6883716fa4b5c91a89c6942b10143bd82ef0ff210143bd8591880a0f1c0c497e305e60624bf187692696083416b87290b21282e0c497e30ed24d2c2c8c40103420bcc87485908ff31fe420283c50ef602d4b5786ed14a602d45d98317141646ea3dac0b5002a1ed45bf8a0fa4c220d4505c0b50a9227bc5db4a098bae53fa3fcc4050ff21dea10ad1cd10b602d42a4821513de2e9a500c99f0bae28223fcca0b016a1fe41df96af0f221b9c0718a0113163bf47d682d51d4d1fe600a87fb016a29345bf87f916f100d62a48034941b2dfcac88b78941702d420289ab05de06241178a0b15d628cc5728549062e01b434e8ade94171ff43fd970e8ffb02d441a87fd14aa2f042a489ef17891ff641b87fd106a473405a959114b64fdc5c84a09833200bc1ff8a03869654ca500c0b5061a0c5c52847fb816a1fea4ffc0b512ba2dcc04c8b8a93e71b9c07197c493e302d45d949ef8daa5ba24f2c077035d277e1d28daa93bb03a44eb49db8dee14fcaa547bb8daa1eea4ecd3930daa20d48e687ba8ff70c4c3fd49d78a7e4e2a26ac0b5080a39ec9428bc086cb0d9426a49d397be4a145df49c787021a6c03b854f193527160108bae938305e401749bf816a2bba4dec0b51705268e4d18ba6937304940958e94825304a477449ab8bae36941a59396933f02d400a8adc933700cc0fa49938b9a0e040c5929c931f17d4321483b8d4220ec52c498b816a00545ba49899e96046c78549878a8a2af24c2c18b0b8e4c9a0a3c4f3028d254e140934686d3254c4c2436786ce0da24c0c9811d35261685b8edd08fa42c2459cd611165260676582891d7925de01e822a8337066cbc74729887210ec3944975841e0ba4a4f497380223162000c0011c6925a680f8f2d051241624a6d4b11ded09064a68241206d258e7568ef702363cfa4b0c28101bd2536120894d201d257e2fb915a92b315bcaf98570922b199c21d83951229254e4a990b308fe3b6a4a9c47908f63b7a4a6c2451d9d252e579807717bd252630f8236926b24d479f4375a2760dd2032c6010b5252e2030c11700c201924a3c02500f900060008d9c80c3018408b493582423ab2120d21704ae090476349179ee60a447e8491588722d8222fc47508bd2426028812301ed241e140916291fb11d49004229850208a246ec4a30d55236e25388da80bb017446e42b98ce21fd20a3c1470572038a47dc49b2285237601c81452a550ace33a82b32a6d236e341912e91a319cc9bc48cb949e2b7c03b8b8e918f00e4b0f48c1906e22d642f923501f11dbe2fc85f708064dcc3b748b39aca35a42a18d7490ff172495c4853947e2d3403c8b10909f1a6c5be481580fe430a3fdc317149d1fe62a4806d0d3a2dca3f9c7db172d1f9e52a87db149d1f76b0e838701451f3e4ae8b7281335644a0880988f7718547a847a78daa30d23c9ce7b0f2630a41e88c348f3f54a48c3479387a60f5469147918dae4f8a37ac6d70daa336a102c34f2be1044637a86c70222055c10247858bae1e1454c809e8ec31d84ab947858bae46cc54c91148ec313ac89b47538ca61984371474f8d921d4a37ac98904fd1b161c18bfa8d6b05e401945078a0e0dd20f5c6190daa03140f546798bae06540df44f182fa5c94b1844ed8dae3f42185cfa31dee0a3c7b940fd9fa219e47b940d385020c8a010c30b01a61ad413e8031004203f40558d1f063e13c4362842a81fb069414084ed1556030c79980e30dea)))) (q (q (ReplayFast.packedGroup 6 0x4f2264c4c9006108b609e896d012e187413741f1827a141c0f881cf8062073c11691368a234d6c28841f187821d8407186e70a0e107c210813d0062186c10281f10f434c340d74761827a141c348c96d012d141e3bb841f0842105c09e86310a0e18ac13e8691077a1d843d0958d0cf20654ba594750bf200ec0c1959d1b5204c23d0c5d7177600c430d91372b3a14ac6d88da70f422efc5be8bd707aa40fa3d0d6df0d36235c8538c4320dd1d8601886c5a26e08b42b546918dce1e447e1462baf9e00c2283c5d70eee18c430e896d1532190c29583fb04fa2eec5d881df83be2ed2219c1df26ba296446c88a713b50fee974803083e31b5cb2341e19a56348c0358aa91a49075637f96890a41061e5998b3d14762cdc0abc74103a904f60c3815703c204f40f897e100de1b120f0c1572fc2061c0ab813d03e20dec1fd81e0854701bc5fd41e180de2bf20c3c30502af04f40f081570ef60dec3f1415782ae078409e8fb506f60fea0abc18703c207c409e869103e207840c38ae7030e07c40ab81f4830f07840c3813d03e20e0c3bd8a7f006610cc1518bfa8867186c2e78629077e1d3407f94a90ec2372a151c76d18e6062c0e485cf2eba44d49f38c83153232120f5c1c91849061e0f0813d03e21dec1bd861903d62bf451f8767169e25b45a6869b0a9e0a8c07f83bf167e1cc401985790b9e0d14bae8a990a0e44d44348b51030e4472151c4732d965a2a0f5c80b0065078609e87770c560784318802105460dec0f5863100422b8a0f5c5d7272d078631581e1027a26ac21983c1070606ec36b81eb061e293a0f5c3c103d517c60d48ea888670f045198ae10dae0c3c0f5c0310ec221e20f0c13d03c20e0c3158421082e0dec0d091eb0be207fc30483c10c5200c42e783450ec252a41b782e50d5a06ea0f0c3c10c5626ac3bb841703d62cb4525891f123a1b5c0cf80310b9e186c3b0911103c107ae1e083bb0c5626ac21084170062173c30d91370ec207ac51c88e111be067c40691110866044608886b883d71ffc2e78741035e07545938a992c8607ac592462b8eee04f4426862b0c6200841518ae28c5700c41e08761077621343bb8421082e04f4264862b10ee1e84531886d175521de5268b750fff1b5c66547a191362e744368a548c5728cc56e8ae515e62b841ea86d7061e41fa264c62b07061e842648a77186225fc60944c995161db43ff84c919811ffe0e485cf0e8a5d74497913519ba4ca454c8ce28f43173c3d08a650ffe301c436c6d7061e21e23ffc741039624bc0dd47a1913629f40e487410eda24bc2ed8cb9153232ea315d1370a5618ac59684c9149518ae30d85cf0e821ffc51a8af7018628b436b830f1e3e1bb488880df278602a417e45779d523eac12f8f6e84ef2feca8a8c72846f3aac77a811b1e79079e2bc8276827b079c0f88237027a2eba0f3c1f1027a08dc318827d03ce0f1467f861b0af218a4037819103fa305a244cca900de305a0f3c13d046e12241c7813d046e07c4550813d0c6209f40f88237078a32a430c85d7182e1d9c0e48cfb0c3a25b454c864319f233f429580ef08ce33fc2bb87d326724dfc0f34489827a08dc0f883fb154218643b38eab19f62cc44b6807719f10fee2eb93bc846f0c1409e8777083e108420b863100422eec3188021109a08dc5bb80310b9e186ca3a9480846f08dc1de887714a65d1c1fd8eaa846f3ef41ea8bac83f330cc2438bfa82af173c4e0413d82ae08dc09e415783f204f60f88157027a5f840378b7a81b303644ef41f98066186c2e78579027a055c3bd81f10c5201bc0c884890c561d341df81fd1b2e03fc3b08c350f4e07e2315c13d0c36064410289ad02ae01bc1a285cf0ef607c43158c24891304f401991370c360644102852b135a055c03783450b9e1dec0f884890c570d5c922817b0cae1342244cc330f4630d2238d7e115f90ade5a79219169904f60f8813d0696590c0fa82378696590c019413d82ae1dec0f8813d14ae28245738471133608dc15b8fc30daa2f344b684890c562f2c5e7937516f518ae2e789390f4111c652b8fa1062a2e3209ec1f102ae1dec09e8471006644dc295861b0b9e186411b83bf056e0abc15a829d126e072c315886d12962af436a95911cae232487996df157e567455d494b91de173c3d0c80d09a118ae7e18eab1ee23bd47c88075051511c6019880b147e08dc15b8fc30daa2d3c4b68b4d0d362c4435580791d6108de07f8761134d04f60f881570ef608dc0198471077e24dc09e87a1079a100c536862b2a7524de30c8aaf1d561d9c03b8d2312da34823d0c1f102ae08dc019813d10da590c47788f10f4121b62e68a6d2b8624da09ed1371f423aac09381211dea3cf409e957288e3173c31480ff078e1d8436b874d2c3641c447b834f203508de0f88033101628fc7d083151621055e1828777083e10841e083bb08e206940ab823714c62eac36b830f20e23b34373896d129508de1e080310ec208dc52886d720e20c245274237878200c43b083bb046e1b5cb0847618ec21b9a11bc61b0b9e15e42e68629173a06bc23a869b00ee595476b8b75046e0684b34415782ae00c42e7861b226e21b42958ab9153a1d1436b8a7311925b7c565896d27a61b9c0718f2482af055c018419fa8ea067a436d7471d56049c0908ef52afe) (q (ReplayFast.packedGroup 6 0x2d4088922901b20efc5db411183c6044457380650eda2d3a088c1e3022208543b68bd4842b044410a81e300ca00d4191899b2296186c29582c1068a01dcac888cd232e21540d343458c2a1d9c5e543238582266c8a58559089208cc5e742c185822ef2088c215078a078c08c8065006a2f34691899b0b9e186cbae881f068a477408883cd19060dbc1c180750476471476c41e3842a078c05a8af315ca561c46a91cd00ca1eec57541e380ca08541c084d5006a078c8a5852b13de5b6a10ac21500ca0c8c5a7876d15cd0c8e10a8631138a019408c83bf01c6085407f803506e21b6c191437180ca046407180ff006a2f342d1899b103e142c793421580ca08545868a0f13e10c8e3739692842b02d418b811900ca00d41df87910dce0c8c84941f983a22ef2032c61d006a53ec01a945500c907764de8b7a83130ffc1d5414d80ee172c1c0814c80cb019401a81ed006104f605a89d280cb077409e803503121bfc032418983f20f1404f80b5027a00d400a8189039e238c2cd89af076d062601a82150312267a10ac9c7070217341ed8214829b153c93088bb0d36053441b4215816a43e45ed82d722950626c03967d05e606220fcc13d006a4aa209ec13d03bb00d40f6899a827b187401a8827006a43e409e852b03ba02d45ef8af314c62fb406d83812712215a0eec1dd006a07b20eec03521f2077209ec03521f2452c09e81e3816a2fc43a080b5137e5efc1e88bc4827b02d404b87fb0d5604f41df8323211e3b4c41d88ca83bb02d4393859b137e0e0445d8bda827b2c341c7965d1db104466aa93331a45037602d805f223d036605a89a3040900d60f181dd022200d41e291d913fd00d60fc91d903f203743a6821503c602d40ee813d0c522484491873107ea0cb401a8b830af2173c30d91af235645bc06c83b8806b03740f180b503ba1cc401a813d0c5218745c185790b9e13220fcc2152fc2078c0fc80b503ba0dc450688cf107a02d43e74371816a0e04427421581ba044410a83c507ea5abc39881e303ba00d41b881cf138e1ed210ac1e303f20e0406e80b503ba00d40888433077e0bbc5ba81cf138e571c5bf8215106910ce06e81e303f20e040ee803502220f1c2198189045e11c424487fd0ff61042244c1e3016a239406e8731080206849418a0a88e30374088803503ba078c0fc8433031208bc1c092610b221ff2219c381016a073c93089c7086507e606e81e3016a077401a811115ba35140f18035016a077456e80dd02220f1439884010342280c05a964315dd07962b184fe83c7077408881e316f65f8408880350ef604f431481e503ea078e08881dd03c60f148ec8c1683c704443bd81dd0c5207e423883bf01fe00cc2bc861b03fa1b5c0888c350196218430d85cf0c3244dc90d852b03c511c608884c303ba07e4bf08c25186a564401988cd0fae5d6a0fcc4c32fc20444238861d03ba00cc2e7921903f111c6261811103ba00d423841e58b9e186c24441dd83ba079409e806913260c4c05a8b8903ba079409e80691326137c1df95c889bf07743f381e583ba02d401a8ae3006a03740ee81e5016a0efc57086d7061a5abc3768adf06fe1a74b6241e5806a077405a87f883bb044426f8baf022201bc08884df006a04f452b81dd077e03fc36b869103c9077601a84df0222295c573818b177a07745e69591119a465c9558b8c83bb137c06e81ef006a04f40ee81f489bf044403784c2899346bc90c88668987037401a813d0066186c2e7862909131cc43d841dd8c36173c8d7857912da26bc4b980910026016c02f81dd10e2447c26194c483cb27cc5e64035806a04441e2877b1952079405a8b77002a07960f2803502220f145d78631091200820f2c035022204f41e281e5175e1dec01985d70af244dc7fc85d70af244dc2b584952549079601a8111175e00d4088877b078a04f430e85d71532190c01985790dfa441c95240dd82221dea01ac1110ef600d4be7806f258e081201ac1110ef6495c26480b501ba0794be78bc50ff602d4031859b006a2e5206ec0dd068a0444479877a81bb132405a8111040a03745e244c989925f3c0fa41e582221dec2eb81e489935f3c0194433a2a62832160c0b50c32137a116c4fb058213f2102c9bd187107c605a8b7883bf2abc05a8a54839f29b405a8a4c830730cc05a8b7c82632aec05a8a5882230c143bb8631022209f45dd87770c62044413e841f082e04f40ef81f1077a073c10285d72b1a19e40ca974b28ea17e401d81830c861b1409885591b5108165d987bb118647745d695e916ed07c60ef87770c62044413e84211736038c52987910dce59045d941df8eee18c4088827d083e108420b813d12da07c41de851112da18742eb87851532190c295820503be2962102c1df177e2df44c68bd883e325b45cd809712da18742eb8a990c8614ac2198bb482231ddc210813d00d20f040f881111756298c36b82050dce038cb208be6840b0c3c36b896d17be172434d885117da2a642e7803083e304441e083bb084204f431581f10dce08b41e080e30062186c1028a1a845b2e74494892b15c2226c0188b750b9e186c6d941f18c561a4409e4111878208b407186e70776108420b850703e200c430d9137040a04420f8c62b078208b437383bb03e21ddc21084170991141e31583c10f42) (ReplayFast.packedGroup 6 0x10847c640f78dae0f0418788790dce00c401a92190c3e2f7434d854f03822294b45406580ae0eec01a806515e20444572406580ae01941dd838703662e2a032c06500ae1d14049803501ee107c5cb81b387060c24ba340bd8c2a43ca032c0350316015c1dd8065178e295405f8889246a4aac5c5406580ae1d1403280938c2208ba032c03514c20c3c2ff974707062e5a02bc06500ae024c1e0803516561714482890307762c7c08c84d7164a02f457b949b02731fac01840bd878200d459585c507762c7c26b8b250e8a072cba08885110e00c441191bd239a0fa41c381390f96102c0b2839b0731024e032805701260f0401a80bd07820eec0d997e1180d06ce1e080310b02222491a92d7110e46f430c8745111a0524bf086d51816486430f85f3181102f6bf08c108127015c032818b03920f0430c831f0126171c2c09327110e222407491bd246a07a405c814b00d24f940d940938316072430c8031017a107c1e08035050a5c6c90c8ce119a6024c0dd4285806a1b9c37a93e51f8502f61dd8035078232fc4cc83ed017a0a1467080350dce1bd466d8e8f21e5015e02b806507760c9c21083430692171430c834b2fc22bea1a5d72b09ae233490686350a5614ec1a591f51ae613421a5cb012e362c0a1a4c0352fc22c1a1a1c32700ae01941a180bf110e222c8de91cd0e76229c3e58165082e0eec36b972b14e62d0c39f971b00622d1490c921d168216ac9c3899486870c9c02b83bb0392108403283c10e62186401a8b492d76233442a87d70e8a246448d8c5128362d9405c971b16d60d0c2cb8151029614ac2b0806916ba2c4c43f434381725d9c77893470ea619d4b9a432781ee0192117c6d70293211c05f4139869e0d0c56c40938a6e1734049405780ca015c09c40f7870e284a05ec10928d9015e0a48031077610143ac831f00ae5f841174057817e222c4538889246a221c8e691bd110a171c310861902320724958818b264e1f2c0f480e902ce02e405e8151029614ac03481b307b220b441788190f5a0c9c1a487570bca1ce439b887500ae03dc2868716869302e4367829314360d0c7cf422f817e222491a92d7110e1cec8e691bd185229cc90c861f252617cc6134149817e221c8e691bd110a208c30c83c103961d14a0d888d0eae0a340b28293073217fc1928357063e17fcba385f12a7256ea09cc3c10272132c36d86e702920eec01a822f10f1052643e81398c3201941dd8035027234dc018803507764864698869b0dae0f040a48421073a08be1848c7c829300d41dd92191a621a6c36b83bb006a4864698861f13c65c6c1f6822f029234f42298467241e1efc2d5939a827304e4032428587da284c117834b00e504e630c8139050a02e4a0d87d9119e5aea142c3490062486420f83ab0e8a1b5c53988c31046107c20b921903960f0401a83b7051e0a141cc83252c461aac3e294d71eed0ede21083c1006a535c1ce43ab9dea1ce43558efa86933bfc18f8a131f620d241478f7a845f5c6c04f83aa82730f0401a86e70dea21e41848c9880cb0f041dd803500ca08bc1918b2b163e04e451c4323806a0c8c2c08887239a1db4ac88a8e86472a6c2248cbe845f0f0403284cb0dce032c07196a88103174436f40738c3e12ea032c06500e618641e083bb006a08bc5958b1f147224043108551111e17140e5874501022214443888900621b3c36891bd25ae486430f941b164602e405d869b2dba10f42408593097e20c2117c3c1077600d41178a9b151e223c4438889006246f496b92352432187c44685f3152508be1e0822f1e12222444391bd0aa20eec01a80312432187c0e08cb7111a059490e8323083e4e349f29746864716ac7f593fd1c6508be1e083bb006a32fc2e680312432187c66980770d36153c1c381c10fa622340b28589243a10f42d6848b0e46215c117880127ee06ea0e0c54f00ee0c8a039c065077600d41db81c10c320f0c0c68887237a473403943c3806a0eec4bf8b48876f0eec1db861907860edc01a83bb156e00c490c80350c325aec464885f159223348cb92c315110e7643c839d1f550f0e2c08887111246f48e692d7246a5aec53992930062486430f85f315610ede1db830f083e5d1c06184210dae21e42ca8fa90a9e154401a83830062486464943b78dae0c3c1e08ff50bfe00c49a3921924025fea1b8c0bf0a9a01dc4448323a5ae48d40d341c19492044451e416bae5a1602032c3c1077600d430c80e30dce00c4032842102d62a5466d855103820c8c8f4856c86474e347d441c1952a2c94605818b27de06ea0b5c6d71bb22acc5678111a7065caa032c0350dce038c6df8a9519b632e405f8551110e3fac8de8571111a17440b28587093612740b597fa806b00d4088806481270e0c0494065806a01940f681f480cb005403241758dfe59d2045c389033205d404581c080cb00d40f6806506462e0a1a2cfe509b23fd2191c4030ede102432242c187aa28f210ac745039620c20eec1dd119601e4574416b8bfe05ac77f41e387a22762063c0c70bdd07760d28075119501960328035022307b401940d983da166a032c03503da00c401a81ed01b2077403780650b35036601a81ed1b72019601a81ed006203641e181112f9e019406c860f03e9036601a81ed016a2fc405a806500c603646668bc481b3))) (q (ReplayFast.packedGroup 6 0x41c5e98af10e820f442e683812b0e22c45f788d517ba473490c87bb17c9041e01a806b01ee02d408391d91a51041e01a806b01ee02d44fc89f70c320e441e38d5b03420ff49b697e10bf2181c56191fd0ece063c6a9817b08aa51ec11640f787820eec317874100d600d407b8bc7197e186436b8107156e0c3c2f38767125e21e40b28d37038e00c430f85792c0a1b32083c03507760f0465f85bd11864774083935d1a7903de1e083bb00d600d407b8b2b17521c9c01897e115360c8c66d921919a64f9445d40f7806a01acbf081f515e203dc53041f58e8200d42de81cb11862334464892f18a247748cb885f14922b3c9ae934315aa1bb4b408a8925862b2209ec833116e44d48ee85e10bbe558a035c13d03ea01ac05a87410c221c9c0a496bd0dae06ec1df8b8a80d7015c09e81f500d61d04308820507760f040a486d70daa0d0c65c420580ae04f40fa806b027a1d0430881490dae1b5407f83bf07b6349c1ce8d2280d701ac05a87410c221c9c0a494a30dae2224102885f076e1c44ade406b8e821844035822f07760f040a494a30dae1b544438889173a2c7c6038cb9237a4b5c91a80310f96486430f85f3196d08be3a086110292528c36b86d5110e222407f91bd25ae48d44cd83bf07b62cfc6128d230f96486430f85f31a4101ae3a0861100d60eec1e0814929461b5c36a888511122c7c65c91dd0062486430f935d196e32ec0e08107151d01ae3a086110292528c36b888501fe47741df934123fa01aa0fac13d07da08bc1fd822f072204f43088057112a07d42e2858509ae0d5c3c941f58c2217142c294a309ae0f3444291dd26ba07d40cc826f006617e430f8201022a353a117c13d05160f0415781398e82184444a8139045e2bda09cc29d027200c214ec32715c104e61c383e72eda06843a086110b8a052426b83c30dae2c940b2890502720a7490e42af827a18442e396d5110e4734b9583c121710a762d5863e851704f41458ae70b8a135c5a792cf15fa0684393890f12220f0c5a98165056e187c90e858924a616ac22a881285170e441e3803500ae1de409e86110b8e5b5444391cd1ea222148ee87410e4e4d04b4c87071f620a7415a82af1f3a3bfc1458f7a827b015c16380b5027a2f241df8bab061a02d42e296d5112220f49048410876f17141c083f4827b02d420285c509ae39ec09e8af30f7a2fc209ec405016a171426b8e7b07220e045f892190c3e5a6c09e42c780ae0b1c20183b707764ba46a043b7880606942198bd5076e03fc61e81c906961022201c4330c22100c1dd8bc9169633042c086d7110e22240a491bd0e764b5c91a8031252634e490c861f0be634ca201c61117aa2d5c07f85810dae221c4448149237a1cec96b92351aba4a4c2018d5488670f041df8d2a858f1d141c8861100ae0b1c21983c70b8a135c117834319b910ce16383c117aa171426b84099aaa09bc30f8d5c858f1d1430882c7078210241178b2c8813171c26b96d5110e22248e692d7246a5cac5d58cdd0786013c90c861f0be63352163cbd516ae1714163858109ae0f0c4448d5525ae48d4201d2190c3e17cc6a643f5a3e65b521f6c61126490f6e1df8bbc87875decb6a41a7834e349a1dbcb57245634aa1d5c195248d0e7630f826e86e70e0c90f436b806a2f1c1df8ba886971b5c065854522090b1e2e384d7009d085640088bc840b2b841df8ae4834f05e42e98c0d243a10f43cb8d22831301dc0d340f5886a15d410a405781ea015c01a802681eb03d40c48057006a08146ee88c481eb015c07a836b0312184405a803514f21f0c2fb88c5178a2e541bf867c8313015c07a834b06d6005430880b516ea2b741df80bf07022de444388910e8a473441e81490d9e081493081cf006a1f0c30285f71242248c3c18189141a114c163436b816a005411dc035170903d61b5839d0696015c07f80f5063a0efc01a873103320e243e183ff25060ddc1b985f70e7e08ec19788c50c2202fc0a488850d9e349c61c882313ea074406b958486d70e741a5805701fe00d405f8889246a217c07a806f077e30945bd8c3903962bf43e1836b0ba20eda1cec0f500ae00d40378c3a81eb0d2c02b80ff006a0e7405f88870c220efc3e1873f0292266c1d58c25177a072407a43ab80ae00d41ce80bf110e1f0c39f899b0c2205241d58b7b039603d21dbcc3325862fea1d5c057017e221c01a87c30e7e266c308814903a203d602b80350f861cfc30886210f0637c40ba88591c663facb7984cd243217445e680f515790e7601a80571876015c01a8bd31ab6072402b80350f8618142fb8ac3069603fc5e989f913ee1e0c0ba81892b8a354c7198453045907d60fa87bd17990e6e5e9801517090d5e3de8c38809b186405a803501961b6c0268c510faa17a443184e1087a30346ad434f806a02d436b8ac301861db47fa8eff1aa613e4137434b80ae0a041e38349806a29e21a1c7bd0061019630c87d1017d015e1fd83c100ae0194570803507822ea42e383bb173a135c5d183c1006a2ea4308803124322e84049c7c7037501960328057012600d45788add07762b94193c5c50c225cac26b88cd15d6483431a86330aa214ec5748a3324a22bb2049c06500ae0eec04981ab16f10a162e8844e81271d140328057012600d45c2803501ee5f8453041b39f3a) (q (ReplayFast.packedGroup 6 0x2d409c81ef02265f84019810d0c6a221c8de9457251904362a882af251a05b40b8810c87230aec93941138c6207bc35580b52d620e4415d83be821b23bc29d82af021a2afc0899102821b14ac2a8853b055e3a1455f8023021a440a118c1390d6a08c2157c551130d08c609c83c10bb206540d28613071205bc04582af111e22144438823237a08c401983cd181a1d0c21b93ac878302d40f7804d0c625ac435583bf8f06430a1ddc6330a961a7c90343b7abaa13421a9c5ff0355067e1f5819e851700f458a4285800e004c145421b8e06421a0f7c13907161f8c09c83e107160654318818787ce07fca3a877906a6101a09cc1870c62009c0c380b50272340c0c380b502722cc42c088852fc22a848fe959b13ba33f20c3d1d9030d0626946861f243a16242d584550eea4d7c2cf851b1c65061e0c4813901464c0c0c397e1076e00c414283c1077e0c941dd8581111248d444391cd237a22144118613043607ba1e0c4230fc50efe39881a107de05ec1bc43bb81464c0c20f87e2850b160444391cd072e329cac88cad2432187c2c08889072e070465542018e4e5a6453e41ef99b2318a0e3caad1bde29ea0c4c189038e0e440c3813903de316ca7580e904020efc63842018b02221405a858507ae20ac8ee934311a61bbc37989b1136621ea0e3c1870b022214bf08139155a316ca7580e911a62a9a0c4c3bb030e160444485c70272071c67b85470aa234540c48d1c838f0eec0c38581110a47742e3813903de02d40e383c3134226741ce41c7834204e40c3803107d61604444923525ae221c8de888523ba05941e083c521d208042fc81c7027a4d0c2f981bb0dda319c18d8284878b477408a8c631d2231aa1e0c3c1030d0a16142822c8783160444492350c2633621dfc075062a206a1ddc1872fc204e41dbc581111248d496b8887239a171c54f83c32b222a9401892190c3e19ea0c4c61f246a4b5c90c81891a19061e8ec81868757120c3dd4187afc204e45978a3b0062061c05183ef017e1714443888911160f0c2a391bd25ae229c0b28b352836487430f92190b5616245998775087a153437692e10d36049c2454187806204e459e8727165e1d1cbf08613294622148ee875d0dda28ec2e283c30a8e059459a921d243216a43ca8186873b16141eb882d26861bcc3778896827304e431880270efa0e360268fd481830cc4060436ba97628ba1adc387064d0c4618a81aa8437072ca0d87450eae0c441cc41ab84363e8a044c6130396506c44687450eae02e40b28088827306ac3188138829318440a443598a6247921abc0351f750d56026841284fb013413e41f3809a07ca0bdc40102f50d4e026975886a304ec463434f809a47c21a1c04d06b10c9e0268354864701341a9430d809a0d42163c04d07910aee02683c4856f13dc46842b5809a4a7a157c04d2bb50aae02682ba853b01346f0428b8b1605f211dc3890c8d08d630d8da6845f0134960422d8fe24292111c5e1093d0826026835a83fb18bc0fe4205806a3f220fac0351f45036e2a780da831f199c6c4417b834228620adc2351c6504f630c948e827304f409c815b0b02222491a8613072e33640dd413d82f604e409e818f28162ae20c7c581110e47348de88892b2222340188ad10c3e48640838aca827b056c09e410b822a027c085415b86361de40ad413d82f604e4a058581110e47348de88851046013409e8a8f03961d1c446840b02ca0e641c395f482731de4425877902f604e418d815a827307d42a8818f0fca04e459641f5949604e451e418f872e2c7a0bdc3eb063e05ea0adc04d02b505ee0268779085504f62c08887239a05ac1cb85bd1571022e2ec808a820f48d496b85f281ef0f4c09e4099929e02d44fc406580ca2aca035c0b51791015e2108ef0809b01ac02b8035009a02646a183bb01ed026602b803500d6013407b80990e8a015c01a806b009a0f046748bf30ef229cc46687d7071a041c239955d15b5041e1c68c4f0756360204cc057006a01ac026809901ef357c05a8bf28133013401a805700d62dc43a283c119d22fcc0e58a7318a223246bd8031243235c48a48ca4809b00d402b81070efe03dc0358099031e08140bd804d03ea0c34361404d831e00d405a81c90b7a230c393834f23ba4d44026935d0dda354c2928d58840b01ac07b81070132063c1028035034a0aac3f94205806a06941558bd283eb00d45e94099806a041c07b874100d602640bd818f073602d40e4892f00de2b0a0c7c035187602d45c2409980d603dc083818f03ea074401a8af117a608243fb809925ce2fac530943317c907d611d818f806a02d461d889b16a9041e1fd83c1077603dc3a0806b006a041c5e38cbf185e16f40e48c51125e230c69b8ab723ba4d0c9ae86ed0a4a34f2083c03500ae1de41e080f700d6063c0838af111362e120c7cb2b11363042083c5bd118655842de88cd0fae230c8ee86d70c324d0c9ae8d790dda312453a81090a4a4464373960c81ef03dc0358107031e05ec1409444831f041c07b806b006a063c05a83d1263a23545f791cd118a1eec30f8be4831f00d44fc89f70446356a0bdc03506d602d407f83bf1a51041e07b819500ae00d41c6877907d65184a01842d022a0b6404f976d293a0dda07bc06b006a041c07b91d9178d03de07b803500d6) (ReplayFast.packedGroup 6 0x33645374065805a01940278c1480cb18c4027802d017e015461488870e762a1c603402d805a02240c28030805b022496780650392015431885c5017e0f0c4428887226a208c8de91cd01922cd468a802d26521cc41f481192c1e03a4aef8d0e81931f04044402da83600b459a816b02ce4ca44dd820281272194398862d03321d940834089865601540328cef111e221c8e68b2f25620f344d0899d0e76184c05a80890eb2028c39883d92b2620b441486ff102233c49c780c881131eec67b406587f601943e0805500ca024c1c38745017e052444288870dae208c8de91cd01122c92049c7450392184c31085c7280e062c2c083c3264e221444381650136208c07a91bd239a0d6c3ab83250732081c146951f100e1e24076840a80cb019444788870e76024c2cc8b1e8127223c44588a700ca221c39d885b110a44d444481a700aa024c99440c98f3a1b5444291352652062c2e38889246a184c05a942d01e203cc07d8789063206b49e38946812703a41c383e90e6218c404995df2fa632ecc068a8e812702d43ac92b107b220a4408882d246a0e1c1f4861302320c7c08580c9197643f40498cb6819348d4064410baeda03a409c8119016a1d6495883d91052204441686130daa03240858c79063243f49e38c7482175db408540c98daa15143ce88450316171c30980b5097250b407880f309b6032421881ab12e20c643c484452ed606b20d5c7c7088503ee42286d50a8a222496b888710b6184c25c942d01f6136c064844280cb069c02a8b43070e0fa40e481ab00ca5f4c65c41ab870e0fa4026831f035632e4b6c8c7683572754bb68c77021722fc0b2810a834f0f941c3804d0c62249a0c6c5450f1a5344a7c41898a8a0eaa060d585064d02ee02787c11601015606080bb06aa0b2402a80a30c261cc41f481a6818302ec1aa81c90592015401880b519ee26744d087270e8215442ed818d0b8a475c67888851112224437686f30dde13048ee92d70f725a040608ced039a087411841078dfe4f3a05dc031020e0b24018861f00aa0d5496792190382028c98180310c3e028c318811924321d140e486130c421cc41f4938f2b260dc4449854d0b86221444388890fca477c1e1823b104603d48de92d702ca506c2c480b9017610f41c2841f0846025c0d5818912690e161f49623064a0e64103951f0d66201c44b84690d3212021b8c6ff1a0d070668681c116790d56164804f182a0d54083803086ab0b2402a80310c3e013c90c8c1906e22be20e0c18d03822222197c04d070e47ba164c031243201341c38fbb009a1ce4944405585920154195c0310b8a5d0444391bd07162c5a164c2c900aa013c01885d3243a05e460a42c9806201540c2c5c50c265d0444391bd0716515c94341078ba6171411d40c1911e22246319149243233b202ac2c90182041c4478889246a4b5c44391bd00aa00c430f832b065e0614558432f80624a340b288bf14f90cae018832f24320caa197c88f111248d496b8887237a1f2c018861f0be50cae4478885226a4ac444391bd0c261f2c0e481e913a2273c9948759016a026c1ec971b105a34b4079878881830b240838055165e0e1c1f4888f110e46f401888731216243406042c9809e041c57d804f00620b249468165117e2fe2164c04f0c26309c3e38bf8830b17cc3e540c1a43a01cc2d680c1026f1894b9a4107820e1714ba08885226a221c8e691bd1046072c02a84cb00621d14a0d823b0786052401683e9030a4ca40b3813707320c94195881d0f4a5d541aa82930356588a0c2c02d0e8a221c8e691bd110a208c0e581371b6e0e62083c5c50062187c0278107009a00c402792190d5644a47e74055816a184c02782c9111e22148ee832f030a015455c4185911e221c8e686310ef20614447888523ba33dc39387410eba4d3c376852519e106160268387030a49349584185870e01343098b4b0b7a4f840c2432f9862255c4aa839c8593171416492cf2e82222491a92d70c621de42e280310c3e48641e1838d167a17cc68642c98b8a00c430f804f0592041e44792190786222457c810718310b26318877907190abe02695748477474c1e1421f859a0b2410f919a846320841c24185830a2cb2116d2070c6d087603c972684030c54a0041a7ab264e3c37f8cf082e30fa44be416f87ba5fa2089c3090bfe044a09cc6551229044e18481aa821b00f401d820882170824193821f043a0cbc198941d072a08b2045c5610d5501561008a3c809f013c08581ef12c9013e02a81ef016a27ec02740558116015409c85510b42184c31c888500aa1d640f78139016a013c4f58acd01d2234a02ac10d03de02d44e58759009f022c31881ef0efa013c0858139159a168404f877101d2174c08c81ef016a02fc442886900aa33f40898cf9251a1bac67d41138a5a021e9088cfa80ab04e42d0809f03de0654358805502da021c0268631016a044c2b490bc8217022c0f7810d027202d40d38cea809f022c085804f0272168404f81ef016a021c67f404f83de04e42d08acd01d2046405a81130c26546c31b888510d202d46ab804f261e3522085c1ef021a02d4693408b827248ac0f7810d2fc2077a043c08b02de06541fe823b021622a42dc80872b59044eb6b96f8821b04342e280b503de5f841188aa10a8e33ea086c6130b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec9ef9033215203c4121904b2dde4a1a07ac5d30af2001c318813701ea1d9497486ab00ca1de407d82c7102903ee318857901ea174c97480650ef20c7c0b740f5826e174c0cc85790c2203d40a483e925d21cc40518cc32b261bb407d85c50c6a222c453954b14a505269748007026e03d43188779018f294c90c86e701c6031c5d940f58ba606642bc80f50c5a0fa4974873110ca028c29a93ce81eb04dc3188149019203d403f80bf111615444db41cd8c22293c5c786d7061e4f1a09bc02d019218c40408779039a1d9409b41cd805a020406486310ef2174c00384e50292486437380e303873dec7fa82951dfd05263188779026f1aac7618ff081030e2c1ee976d0332425c00380c90ba615e431680a30e620194b4a8865026e5abc4c888f70dfe0b9c9e7921901021b9ca1186b8813b184404e410b97362e245d88309077502760a484771465022644a8baa800f02240e1809d006a0c8400387792ffd027604497e10386013405183e92b26027401a8007039a088430c8c21167631bc68d95f70d3a17340858fc08443013401a8bb8839b070c026809d077a00d401681cc83630ae425e86850ee902760e1804d01120ef40d8809d00ca174c018421d8c3e3b22103c53106b21bdc45087168403042434741db8e924d2a0e8c55b2ad1073605183e92b261bb45bb8bb915c62eb43088745017e074444286ff176a14ec7fb8bb3171218441c187c724ee00c4a508bb0835b17341b941878aa60cf20c2c6310eee00820a4c55129f103c681990a904b63b92044c00701120c6c2bd81c3006a01340a481c3009a2e24044c08901e2001c0d6802d03b502260038185035a03c4003808902e306840c3408981ea02245c28bc717e60c541ea831b07ca3e92044c0070c220f94be98089175903d652a8a4d14c2546453140f181ea001c1f48203040206b401680f102e20e0c0e6417187062aac0268fba81e300b400383e9040603c418a974702e257da078c00701e22922101c0352e7d080600380f50402080c18d831507063e82101c17114a508060b88ae2839b0c54ba341c3800e58920e0c54f040103d607a831b035a001c1f28425055e00d40a48b8881eb001c07a8185806a589207ac199035a001c07a87e3030d03d61f281ad000e03d401681db035a03d40168199000e18b40d888650e620c6cb128a0701460274ac982f303862aac83c82ab068e10fc0df803d0bb2578a07ac1c101ea281c0c240f5940e028cac986ed0d3a294c18a8bb90b8a184407a41c1835a001c0e0802d039a076e13e9624839b2adc0cc80070c5a1cc434e831506363eac6ea81c38fc21aaa0e0ca07175906b6003974e83572524397418d8d563d0a080cf8b1ef6090c7e340838b5216ec0e1400782020c140c6800701060e1c0168020831b001c041802d031a0e1c637418d870e028c0418101000e0e2c143873107d2107c3ba97e1005a0dec30c869d1676308468d8fcf0b9a042e4a286ab0fea05940404083870e0404bf0810b010606165dc861101132eec44a8b7681072ee41c583e90146564c376810106420dec5c4861115c62ddc34e87c7011206345d8806901062eca085c387000e2eb2080c3870202042c0aa87dd02030404003810b070e05260168c6e82170e1c5c48101821604040a4838702ab18c401041498fba0402085c31b070e042a09cc7271c75042e08081f5062a294a080c10102160e1c0108387050e107c1888aaa82170524080c00707ca04041c58387000e00b43088ae31bde2eea080c387005a028cac98a530dda18442e283150201040e784923719b1040634e80f58aa208b206bc57702163a941328f76814b0d34af840619d86042c7bb4007877a0f7c13a83b106361b4c6cf800700c204e46e980a506660cfc34b83f305860b149b080d70d761a340818700814b001c1de831b07be09d46e983b11b3e3fbc19a835d05ee029408080f5283a035cb8f92dd29ce0a2c0aa4061a3b20ef41ef827507620c6c00383871fde0d7c1ae82f7014a00c431485790b9e44dc28d806082730f8c3bb842a81831a74a5a4007800e04e40c280c128160082060c18501822ee20c2c139000e06141de827506360f841c3804f1fde1bb457185c723825b520c2c04f28162eea09cc0070272052401080c1818200c20a4c387177104e6003813900620e2c06083bd07be09d41d8831b1fde0d7437682f701d205240b5d1c1111d05266118985167904e61c3838b077a09d418d80071fde1bb43088bbb15c6470423b40bb8ace22cc05d4117807613c2085c57704b2095c7584007800e00c207dc53b0aa22972003c3bd0e9a178c1de83e30f921d341c3838b25525abc21186d304ea1bfca13947f0762027c0ed81d906ba0cdc17b8fd901ea045c00382eb2c5a5814a3d94e501c103d6080941d01ae088496e40c186360302079d48322d25202078d74f005903260bc85d32826486a049c0930d55030602683df04ea5e9c3aa8341067e486c2c482c50586174415b40bb9fce3e0c1268fa88127020439740898b8e062c663847680cb0fa405180932b250156318822e805b02240328745005a015402781490daa306a044c03125d20194016805501761f043a28149017e221c8de941b0396221441185c5078605941ad832507320a341c380b9111248d4367804f0c26302c060832117fe) (q (ReplayFast.packedGroup 6 0xf9c0d081f32ae6590ca3a81ff0606012406a867f152d018607880550c36262c07f80ab2e92299c5288a9d01ba018454740dd951a226c1378a3880c301540558a8d11d2239c030405581e6037402a97cf180903ce06e861b032a5754079827101fe02d449484d081e7037430d81952baa415c31880f301fe03d493d802081eb24a40cf40f38c36173c05a80f3243503760d7805501ea04049128af70eee01dc23a8119006a55cc77093690e620372080c0ff016a2b840a680fe81eb01540808af723fa03d2080c5cf0c3643b207acb2d02ae2c9a02ac01501fe04642e7861b00aa1ddc1f4961d0fba1904a23976d0e9205d40ad839480ab005407f863101ea0154ac181790041015600a80ff00aa2cb465a8387006a03ee0dd83831f75015607a801501fe134c02a8903120a2c7c0aa806187ca173c30d8387065a0d3c03095bf061a09ec62e40f5802a03fc5d5872701ea146457040f5ab0603ce0bc8b9a81e300c407f80b5174d031e6a980b517c902ee4d280b5125902de5c78b930cfe2e6204ec979016a2492049cbfb016a2dca044d089212a438438a90da80ff01fc044908321161c14846408981121c3c38490908113086c842407f80fe3adc386871321b901fe388870b0e2a435a032cda31c25015609c81ba805b00b40184043922e0d4a016c02d00860e1c3f1802d0086502c1c38064808700b40f78007173600b40d083e7000e0154163807f0e620a1c3f1842302f651d41bc833b0ca61d4c113804280ff07bc03297e114a62e24183835280cb18c40b84055a3b200b2021ce6f1e0e02a413f97650df25a1a016c043063e01540164061a27a483a016c007005a2e6c030802d02262e22030c02d00c204445d64061805a0194308800700c2174403f96af0dda042a03fc6ab0c621de45c48ae3070601fc8544061800e1394021863101120c7cb57862d017500b6049800700c2019405b8287083e00b42e892a6805b00b41ee809300ca001c03080b7050e107c3e484230376027406382731959031e00384e501461cc431683dd0af2187c0d580d7022e46ac8d7928d0129024e003806500c206ecb1780930ba21aac9ef8fc0812700b4032800700c202dc0dd8043063e001c27296af20f2024c0d5868b02fa488401d814b05e627f204ec6e70c3e28143a9934712f6520ca40866b0ea2076436083b880c3019401683dd0c22001c318809d06a601843bc841f0146031c2e085d12daa1aac4438fcf237a44a40e481e9052654f42d28fd0818f13947b9828f05223bdc7e886e709f203ca030c02d0c22001c7ea80c70b821744b6a86ab110e3fc48de9129039207a4149953d00c23fd2063cdf3000e13947bd828f05220a0c77f8ff51f3a4f6427c83a303cd027601683dd00861844003809d0c5a0a1cb5780c70b821414b6a82e705e6221c36b91bd239a1d5c2f681e901720324ac594a70296108427640c980ae2532063c00709ca00b4318831f01770f740038425018e02c455193d909f21aec1e540b1873e318204ec02d01130f74489804280c3529c7bd404380ca18440038631008601845b1802d011206ea030c04300ca184400381bb01122a3403084e52b1649242e893df252d0226528810315c10186021800703760224032802d151a018418a835280c30fa40519593050e1cc403084252b620b54282836f28fe520a030c0070376108483c80930d5648640b2888f199e221c2a08c0a8087022403280430c622d8c016809d110e4734117832f070e013439883e9000e02c42e88061227a483c2fb861f1322489c0d895df0ada16ec25540b18d56073404b884080c3001c31686110c6201842fb873f0c121d2c0f38f5b11063dcc77b82950ead01861f4862d0162564a021c08900c20fa40519593050e1cc431680070c6203c4211841f01924be46f284e5044a529c92485890ba2010c356861f039a0b9c17695df017503263768611019223dca1b8a1b0d8e1b9c371861f12f503c61f480a32b261bb4143862d0c22001c31880f5016203262e8810a8163001c47b80b101921092058c00701e20b1a030c08901460a1c316800700c20d4c20f80fb1ee64be46f284e5294e49242c485d11fa23f3c30f80b081f715e414782911dee3f4407184f709f252cc2c44061805a02241f480a32b260a1c3168631000e03d407885d100c103d6ac9873125f21394a1185890a0a187c17395b12fd9018603280970d5600b404483e90146564c143862d0c62184407885c10a0a5b5417388870dae46f48e687570bda07a409e94b114f6108403040f1800e23dc063842101930b544a640c7800e10bc50d8ef127b20e8c30f81e6811301940d38089016f184400381bb163a37bc65a4089800e02243188779018e1aac03f8ff0811301943088397038e28ea032c579000e18c42e980f501121d9497486ab27be01943bc8ff0811303d404492e901464ba42e98007016e139443285790e6218b40cc838b000e06ecad887e120f102de1f4959310ca15e42e987310c5a0664083408981ea184400380b7019200b45ce808916e902de07a80071736174c00384e5005a001c07a80f10c621de40dd838b07ba5db40b185d3033215e400381bf221a05bc6f98fc71ef604040bb927d04ba0b6416d82cf1fe21fc43b986a51292008c07180b681e303d431887790ba60e2c00386ab09ca) (ReplayFast.packedGroup 6 0x3cb9a4139801e25d209bc00f06e9045e00781a28227003c1c94111801e44ea086c00f0d51042e007872a820f003c9114103801e19aa011c00f004504061828021177103ce182802d17e600841828bf304fa291a070c0070dce03841828779218e001c07940f7821a0acc0bf820880230c7c00840f584be3dc2040c08104ba091a040cffd04a2405a008c38b2bce0f942168007058e00d40248779005a020400840df85d2054a058c2750091019661a80b516fd015eb378d4b0a6e356201bc3490575004602680351a35000e07b8007006a0b1c3bc80030cea1b8c35d96ae800703dc00380110006015c0244011800e0b1c07b80350ef25abc07b84170161000e07b841701c200d427c84e900220ecc07383a5006e1de431693c10006182a01bc5b10b6a45f2008c04d2812038427b84f300ca001c07a92150022038426580371f4e3dbc7d48fa101be3eaa01bc0e10996001c024810102060a0c7cb80370e2a414a01bc28304aa00dc06f8f66806f00dc98c821882073dd438a8f768203040481587152051040614190650e2a418a008c04d01ee00d400880fb81461de2008c00f000e0b1c15a8041009a502407084f900ca003407d801081eb003c35e80e109f2001c032804d28120b1c00680fb01ea010415a8011a96645f4008916e81eb13dc07a803081f7001c6e6804881ef001c0329801058d037e01b825d08f21fbc10c40658062001c070804d0c3e037c032960501ea1b8c97c86c101ed019606f80e10c3e15e4210800700920af407d80650b4e4f3421097fa80cb25ec0f386e30d82019207dc2bd01be0ecc07bc4210606001c0248eff1ef60a240d940f58c3e162206fc04d01c213dc30f80070b1208740208329063e037a070c0cb01ea0384003804d2cc90386003804d2492038207ac04d0d2a001c06580f5083e52449d540f5800e0134a488ff481e31714a4c40e1819603ec06580f501ee0384003804901e202e4003804d0092524491081012c2e31a45514101809a00d459d8ae3166a1514111834a81ef032c07a8007009a52447e140f5800e0134a4880cb2f0503ce01686f481e32a8c1548c690389038e0038aa30091038618f80cb000e038c07d40dd800e0b1a065c0070dcd02ee2d585b9096213ac259409f816a24ca04ccdc92e090246398820d042210040d08378801b003405d401f841e082cb1f94370091006e1628e6f009100360078665003e024404c841f001a006c32b8669082e08fa04cc00f0cca007c0488099083a003400d86570cd2105411f4099841608346c3896e8123001c0248665041e082c32b86e31eb50076007820f2819005e68080b51771004600780110509003e00b80cb013e198c32e86550dc2003c04886a3003a279c4f485430d361b54868809921bd007605a86550cba003c04886a3002e198c37080cb013e250c36a8941003a44c404cc55d0f05024608081d1013d007632e86550d46534c86f400f820210dcab98655002e198c37080cb0f06024405a8017086e003c00e80e112860d1477f409181961e0c32a80170cc61b8475f89e8802f040404f80170b9e2a6200bc1012f72032c07b861f013e10dc007843b0cba005c04c80dd01e613f42ab85530f0603d490080911dfe3fc475a811b01e2534a079c0dd0196026408097b901ee173404f843909e65a4439486ed01d203c4b6a888523ba4d0c37f895081e302d4027898512b5037606581010c3e5ee404f84370cba19540c3878f2e3a1e0c35180b91fe20374a698303016a03ca065c0f1005a001c02486630caa1ba4a658103129e284436d80cb1e5e01344e14103abfe0402078c0070202027c21b800f0cc6007432a861f01e2037c371878e81e3040433186550c3e03c207dc007009203ec21081c2820300c44fa80b511d903fe18e804881f7001c50d804881ef244405a88fe81eb239405a88f081e723c448889f913ce0dac78440f18dc65c7206ed13f013e3ec47fa80dd016a23c44fc85510e223fac7f885532cd5037649e831711c9035636b8fd11f2623e47d140ab85963c54024406187e20d3a02ac8650ef1012602a804900c200840248055016a03fc051961d009232cc030c055016a0182024c04900aa02d407f802d01562cac1c3804d01f502ae97480f080ab015405580f301e902ae02a80ab2fc22dd2055c0dd079a00b45d480ab01aa2eaa055c055005a2ea405580dd07aa2e7452f8cb081bb03dc01680dd01ef01245d440f580de2dd2079d7e100a9037606e805500de2dd402a853b0a8a152c5d28ba324a22e8206ec0ff29f2224441e88f480ab03cc5d580dd02ea0152079c049175229440798b75005a03fc1e980f703ed03ce0248ba914a200b48ec80ff0c9a2e7206ec049175201840248055080a1e0406e91e916e9037606e8b9d0fb606ea06ec7312c560156024805481ab1f74101405597520154030c02d01fd01565288ba9174a14f4a7c888523ba01845d580552b0e2e7202acba514a22ea402a91d916e901865288ba5175201545ba80610dda5f8a030cba514a22ea429e850f22be06ea02ac5172e5e4d4c3768bab079e5abc5ce404981e201842e7861b0af206bc0f691370a56012491d80ab01fe1dec05a81fd17462e7434d95c900d9012602a804901fe02d4528404980aa18c4912804900422942024c055244a2a740d788e911ce))) (q (ReplayFast.packedGroup 6 0xacc257408181025fd4053cfc31f0e09441278243039a3de204bc009063e025c295860c812f001c36b800901920c7c20d8423000e029c0dd8185012e3bf4169811f1e89029e2a785490a561aac05380b7191a141454c40b784a22124bfa82bf04d1029e2a7853f0a5644dc6b34097863e108400381bb030a3db2041c54b0a9e2a22040c80519321524544400983520a6c00440558d82086a004c0550352108c21080070102253415988410352001c02a842101022534064841b04f219d4137961312a608ec1598f8f0012108c041884301760dda041c0c9063e0c0c04187772216025c05b408388421de4003894d041604f2040c1a90d82001c13797f509de10848b384230192212404081b3030a13ac0048779005a1c8c63780f71085020600397f509c613bc16982d5063e108c146916705aa442c0924055884206a40a38fcc801306a4064831f0836108c003828f00aa07fc88b8961038e5fcc0a3830109ee0874040808300120714bd289070bb212ac2dd81be81070a74104927f0d765fcc27c80a70446193c3b487008103131488185232f4a020a02ac0550352108414d8fce80ab06a404080c9030a0152137c4211f990616142800681030a440d484211f9a0b4c16a831f084602042b789590ae24e7c2d485bb010637e40df4081800e108c14780c90842175c31e97f51532138c04081258eee18a416982d50192106c2118421060602dc0c28323024a377c412826e8537001c14ac95322e50a462108007084606a44a6828f8566011c0e2425184a23f0a127cfc31f0e093c75942519f0e09447f6428d8ade4e7c2dd85b92b5d06ee4b697f2819303240d4c42109da001a064c2cf051a108400380c905662532064c00712a6108414682d912c60b3c106831f0836108c181800729b25f940648fbb1d5a06ec33a804704763d7c0e281a914be04f451a82c114950a3616d84211fa6032c2798fcd0e1246347e740a7afe6258427c80a70459011e33a804704510a2ebfa97f325461b5c797428992a6480208bc117175d0a164b697f484d31874280910b09821bec06742178d8207ba0fdc1fb000d07fe01c8041038907ee05481b4822f02d410b80b52fc2294c1fe81a1080a47640ff828101d204545da853f022e2eec1e889830dee4e2c46c888510de144c98894710bba2ec45d9941712da2ee208bc1a107fa07ec30481ff016a5f845298317002e09a2048c091022d0496390812483df07bc00340d1a86e03420b8cf0702e107766a380b517b106260198bc4825b046409580b503b904ae1d08852824b0ebc3a7401d80b2007206ec0dd024a3b9c0958f3a824b0494bcf41218bd63ea47a081211d5d04a60948eaf03120a147504129825a04a2057c0af041e00740888d8a850f013c5c6428591d626e2141cac3009e295a04ac475012909fe083877484eb09547684189824a047c74c412d824609fa094ceed025a04a208ec7ed023a097c806409981320bf20b5c57f0045047613287ec81bb3ea477c811d1e81015e02b80b504e902fe05a8a3281330d8417d408782ea040a01bc0b515e5008634f871e802f00dc01a804d002e00dc0268035000e1b5c0438021083e000cafb8fc2804300dc026803517720a1c0104087806a013401b801105162aaa01bc04d013200b4142804d005a026401b8d0319fe02fc44391bd01ba2a8414185d3175e1f2c3758165010d00de016803681bb00b406e8099009a00d43c1816b2552340a0b5c04d013200b405f888523ba0a240b5935d03121bb467e852519f50a26026809905110a2e003830f0dae0d4c001887881bb037415d4285850a013c5d74099816a1014026803505160aec04c8285107e29e45dd4099880a0aec05a804d0516171491c809914a50a2e026837f016a2e22144c02d175d0a160268285009a00d40168c20850b27fc60b4283805a1d6402680350efa0a0c7da8fc685070134016838e85032eb405a8cea84ff23ac776811b1e3909f669480b5178d09e633a824684eb09d45f5853717b909d62a5853b17b109ce38f94d10c7509c6349810284df0bfc18080b302f509761408d8c848f0a048b84049a8de0122003c007009106d614081b483cf0a040f3423f850238b211dc2810ea508c6140934c845b0a0436642278bc60122112c2810a05088e14094b284430a04a07421f85021472059c2810165086e1409214819f0a040674219850250ea108c2811bcd080e140919083fb0a049c241f7850254da0f9c28127d107be14097b083d30a04bb241d98502581a0e8c2812b6507361409538838f0a049e141c38502562a0ddc281294d06ce140911283630a0491041af850246720d5c6dd0091069e1408e9c83470a94024419f856201220c3c2ad009105fe153804882fb0a6c024417b854201220bbc29f009105d613c804882e30b3402440d185860122061c0d10091003e0078048812f001c024803509da3e0437384f309d645cc4b68ef71f963f3c04b80c31b223ab20b7d15d0091058e1f8820482b7186c1db41579bd2008a0aacdd11c6a0a0c7004149800e0124184802d18dd04067e88f7305223e8a079c2eb20b50386070802d063e03cc0a4800700921d0439381010ebe23548e685bc820304041828387009a0f34a8e4149860a004457880f32fc22e145cb818b0e4e4bb45ee92190061003e007821e827b) (q (ReplayFast.packedGroup 6 0x1e0a00bc01701650a2600b8538824b005c09240b7802e02da143c01712d10a1600b8980844f005c113401f802e007a007c017001d0a0e00b97a084f3005c4b14277802e15ca138c017296109be00b96b684d3005c8024267802e44b20b8c01702e1097600b901c81a3005c0684251802e3c3a127c0171e59090600b8e66847f005c794423b802e3d4a11ac0171f9508c600b9040845f005c7aa422d802e42d2111c0172175088600b90468157005c055421d802e3dca10bc0171d79084600b90168037005c00d4209802e38d2103c0171f91080600b8de083ff005c76f41fb802e41da0fcc017213107be00b900e83d7005c83a41e9802e410a0ecc0171e55074e00b8ef6838f005c7a641c5802e3e020e1c0171f4506fe00b8eac837b005c76741bb802e3d5a0dcc0171e9106d600b8eea8367005c1d841b1802e3a8a0d7c01720d106a600b8ed4834f005c86141a3802e3b82001c0170005063600b907a8007000c7ea4185802e42da08ec3950239060600b8fcc82e70dfc1c18ae682db31cc05a8b8a82b7005c8574147802e051a0a4c0171f75047608584568203005c12040fd8a12242207acf99034503ce00b8fd081cf101400a8027039d038607097030c36166a070c0b511c606540ad859a81bf005c1b440cb8b62061205fc0171ce102a600b90bc8147005c7e74097802e13b2039c01701f9012600b81008083005c7ea4035823a05b2018cfc101ea3aaa008cb911726163c5cc40098d82463a003c5cf0c3600d4a4180488007002400b8fa3012e063400880cb09f21b0400181b1231e001a001c0170012063404b8011019613cc0038de1041e010405482310006054c100815d0afe45f40d480e08023000c04b818d0152002400380170202377ca6a822100225f846f0803100e610940f780e70d921b2c05184cf02ba103c06f40a38c3e05cc1d494c680e7001c054822100220c1400b834d01461de2018c097031a002400b80070202535405f80730061039e003821703de069c0804003800e025c0c68017001206bc0809549084a000c0dc80e70196297c0c0921901e5000e0c68097035e000c0fd8305068605220d8d605006106be0c680970012001c00b82bf035e106405f81c3067e194433b825d076a3154a6a821109f506be00380a9084a07bc0e682bf0d8e259a0c6c0970012001c0afc01709da363c15f8f72812f002400380170166005c0038009012e459c18540b3aff23e8a04bcfd11f460a4c77b4043a73a25b48a040038086032c01880030012001c00b80b3012e579a059c4f70615025e30f858902be0d048bd830a8007010c065800309f2002400b80968007005c0018009012d000e02180b3019613a400180e701520ebc78681af22fa16dc0c641af8b6606360088007036a08c40de40b3800e000c30485fd0c0617e41d680b28087005c0038043031906a63a681e8831b002400b95e6830b16bc2be827082db3b5ca7b8eba82b3158c8a5415582aa072c0f5415583f22dea0a3c96d0d563f3c0a380072d61051e0a38fa312da1aac7e7830f0e2a3f342b195d0828f002427697f501a625b43558fcf2fc201bc894412f825e29fa08fc533023d04b63a086d5040d028e0c080a9035e187c02097252eee028c0ec83f909e104ae64480b5172d0496105820f0035036606c812481f7166c0958ac501f600b465480f682571d6406c828281f70a0c2e7861b15420bbc55780fb157a486455d848714fd03663bd80d8824b005c93940f7955e295c0e580f715861f349748aa081f7295cac888cd241a1f5c07d975b0b3503ee52b888f158503de2cd964302f22a82078c61b022e03dc67e80fb224a4c84550853f12da33ec08f8c17290e03c4681411f8c2e0314401862702ca21740e940fb81f603dc67e8cf908ce14dc08b8619023e064467d84b90daa5a342e4893a823f03dc30d811f0ad626a208fc63102da047c05189c4823f2a8407b8cfd0b9e15e4b46877b01224a9460b968701de147c0c640fb8c3653ea07bc5cf0c36567454c8cfb0daa5a3411a8db11fd903c600684d081c709dca81809280f704b4095802d026202d403d88ca81ab3a941338f7681930a1c64440bf847e001a05bc6c70d76006a026c0b5149e22bc2cd402d809a02dc525802d14921ddc01a800705161b5c87c90c714820a24a5b40bb910a03c205bc0bf147e001c36b80b70176291446191dd26861bb49c180bf147e2924003801722160a2a05dc159016f3d4430c8a32809b02fc51f4001809a0002053c0171bbd025e1858006810705e42c1408184ce265a001c009000e000c04b808101a2029c04181551c06109405b82230c121dac05d964b074e0c8c06a40bb814e08b205bc20901a9025e1c380070012000c06a40838012020c182822e81070c140088009000602040038097000e0204004800301a2020c053c4f92fe9025e0aa80d11c0606c48bd815d01f645f2041c0d12e4200c2001c081083e000a040c0e30013001c36b80970012032418f8423000e0204041853f0aa2153c0538c932e2e327a053c00708460324004852b014e254c05d9173016d02ee0648423084203da041c00708460c7c0648009012e108405d8083014e03de355884905662102041c083150102ee0038423063e0324004809701025c5c542800708460324004852b014e0a6c05bc8491f1e) (ReplayFast.packedGroup 6 0x1b640a5806f020a01920e7c1b11f1e05c20d8c01722ce015406b8010835f000c0d7828b03ea049e09381d2835f0c3c0de41ad837e028c23e823481bb054406e80028297052c21f8002835307ac38382228337066c0d481bd04b607ba0d4c26104aa085a0cdc1a90422095c0d741658022050c0e18165057e04d48c6828282cb050c0e180f302ca06fc0a28713030105960a181c30022095c132824b043a028cbd481c48287050c0df801102ca025c07f4165857e087412f8245014646340e241598daa07b20abc1b1038e09140dc4135843a096405140fb8336055a06cd137008500b623580268007000c09a828b0006036401685cd01f609ec0ac86190b36590c0b2894501ef0e0c00840d98006036492b80f681cf1a740084003851600540e780030b3501360d68010800f0dfc0084003800e077c02680030059001e0eb862f07ee48a4073816f000d039e2e7861b03ce025a026c381054e013407342a7816a4a1453142a58baa009a151c207016a2e02070caeb016a07b2001c00301c105ce0018172823b000c08e41558006055207bc00301ed03ee00180fa81b3000c06c40f1800603c208bc003022d09f6001827c80cb000c032428180060a0210cc0030431031e00180c68543000c1cd41df8006077a0e7c003039d078600181e0853f000c3d3429b8006115a149c0031cf5034e00180d28523000c6a7428f800633ea146c003186909ee0018a6c84cf000c6ab422b80062d42103c003186d08160018d5883db000c5a741e380062d5a0eec0031779065600189c88323000c691418380062cfa0b6c0031395058e0018bd282b7000c5e641598006295a0a6c00315cd051e001838e826b000c550413180061e02097c003187104ae0018c248227000c57e410d800634aa005d65300164c54115408d811a009a06fc0df095e009a083c003178602d469240f992da009a071c6272b49036e26080c9a776009a048c003012101be001806e813b121c008408781b6215c893879911724b0c008407bafea01ea02bc6d501e5009e0018027013a02d45ef808700ae005404e4087813a00540018183004e027405a8bdf23d2021a02bc18323d2015a013c003013a02d43ac877b004e07b45ed409d80065ac435580a280c34aac0084027800602d403086110b0a4c941e98bbf030653ac01340618006352c05a8bdc80af000c05a806117ba0324442809d17be222c4538057098e1bb48af8010819302d45ee805729f1027605a91dd11a627b40748c5b177d024e4ae8010804f000c0438183000602d4049802717bd024e05a8bdd0c224c948ec8bbe810f02d45ed80870006186c05a8ae9127e060c0ca94fb2baa134405040878006173c30d80b5070224fc0c181ed01262f5c050809d119e1b5441e80f324c25fd4b01962712f6539c52c810501fe021c21440a180061dea04ec0b517ae186c2bc82672b222efa049c00307020644098924b00060644098885f246a03e4008407b8db603ca030c00303b900460018061016a01ec5cc809302da0f44008812b0c2222545b983fd0efa056a049c00300c202d403d8b9907e2476404983d3040d01ee00180110722000c0088a7880c3000c030807b162200443e18c870de23192030c003002203245fd812b171a184c645889518e601ec58881c9013a223c44391bd2a2e0f34632806102de1ac4196827b08e6043453f407b800600440648bfb171a04ac2c092b100de221c53f8c65237a01ec071847302dd01ee0018a7f130a03bc64280e925620f3437f878327010046001807b0eb21dec00181130baa01ec00880b5020e29fc87c8c83025e15242c780a11909044e00186ab002202d4b5881a70006465403d4107800601ec3ac8011016a041c643877b02b1041e0018011016a320c08380030225041e89b800300f6004405a85650aba32044358c8480f7000c00880b500f6320c0838c812d621aac2a18185000601ec09a8011016a322c08396b10d56051c30d8579190615741518c8504ce05b40e582410179051e0018c86826b000c00880b500f6320c3b68a7e820f000c00880b500f6320c64581350daa186c2ea809d01e625ecb1394e7020e5a1a09ac0030022044e05a8c8680f725b40018011016a5ac43558147034d00460018b8d002201ec00a87e316e501c6bfa80f28023000c03880110aba2e543bd914a8023000c03897010021024630e87e880e3000c5c687fb00e2034c3bd818c80e3044c001809117222e343fd8a4f17322e4c29f82df0dee2dcc0a68c5b245203a456f89d70f5e228403881350e362e3c05c86cf0abe257c113414d80062e345cc8b93136a05b2089c00301222e4430e85550fd102460018b8d0ff6293c5cc8ab51726024408a809307a627840b18b8a8123000c5c68a4f173202445c8811303c605b2089c003171a316c1f8809307a60812048c0030c3a446c2d485550ef6190203dcb950122000c5ca861b06f655cc1c4828f16e601ec8ec912502da0a3489b407b80062b7c1478b73149e053408982ef18b61164226877b2c3e01ec0d1414d80062e340b6814d24c22e3c41a8447239a56445c8428f800600545c6409180062e341c78091002a024a048c0030332186ca7d95d501221dea146c0030a560e241bd8b8f171a2e5456f861b0b9e05343d18a4f0ac62e4202bc00300ad0a2e02080b38006)))) (q (q (ReplayFast.packedGroup 6 0x14ec965888523ba013402785bf0e624d74035404f80de02dc9b68609009e09f429d92cb110a21a4232851501d2566a027c6ed0dee4d94035404d81ee0622002c087009a0014037827d03ba02dc02780af130a03a42a2853b01a6041c045c4c10375021e0028180809b0014037902d04f900160ee800500de09f405b86130f8e0042002c52b00de09f40ee80b7009e02bc4c280e90b02221c42d86130b8e026c043804d03da03bc07680eb020e00b40c9852901a612dc0f380c502ce05a4002404d810e07740b6816501a6041c03780b704fa013c05792b1079a1cc4026829b0dda14ba043c06b010e01bc13e81dd016e013c0578581110a21a489a81551ff6041c0c981e4810f01bc05b827d03ba013c05792b100d614ac2c0888502da05940f0875b009b01bc13e80b70b0201344444081839e0454af6406f810e01bc1528099010e01ac037808b0052041c040823301a501be34d808700de04b404880d30a86530405090d4812304b40438090825b1a6c043806b036a057c069812d020d01be043806b0e4e01bc05b409d825616fa04cc0a10c91013642f804c810f06242e7861b010e02dc89b809d0115021e0c481d323d2041c31480b70b9e0a04ab980870af2026409b81a10e62076c09e80d70b7d074e0c480b7015e074c30d85cf226e027405b80290102041cc0680d283a707740e981dd23d2041c29f80b7002222d43d988a50f0e36844b541e9862a004205bc1e9016d07b637686ff0a2e041a0f4c28125d206220f3c1dd02aa227a0f2ccd701a5078e8d585bf0232053a0efc02d02ca149a0ecc5d313810416082959a83af06d440b41d3802a02ba002c4dd086200120e8c02d0a4d073e08a92d2838f009ca568194837700b4291411982324b52047c119011d06e608c856c82a30464986400382a2000a0a9c153000505b60b6800282cb05940014085810a000a046c08d000503fe07f8002836b158c001415f8aba000a09fc13f000505160a28002821304240014105820a000a09dc13b0005030e0618002802f057c00b407b899601ea0d7c6712ca506b623a8460835711d422e40278966009a0d4c4ab004d065625680268327154c01341918936009a0c7c49d004d060e223802682eb112c013416d8ac2009a0b2c55b004d055e24a8026829f12440134143891e009a0a0c48d004d04de226802682631144013412b892e009a094c4a9004d049624980268247128c013411d894e009a086c499004d03f62508026810b021401340f78ba2009a06fc46f004d035e2368026801b003408140d3832202d45e040b7830602d457240af83e204aa04fc22b016a2bb201bc03703c501ae035810c8137065405a89308133027c0b640978e5a02ba007c125001d022e0138565000502062af802680fb04a40a7800280e716cc325402b8a7e152401580b5052101be07b88ba80a70b840e140298ab2009a00cc1750051004e396803d0026006419c813712ee594c0c786092629014614d8131011100d62ec80268057152429f8be08053198432c86510cca04f405b80d1003600a401580990036004405b865922e6028434e9033215a0954847402ba926087c0d540298036004432c917301ad009601a80810fda09d4760402183523fa2004c06f01a600240a1806e80130094004827103a500260e981bf00a2009401481b90236000c037802b00121b3c181826d052e203c45186c1059e004406080210405002601586c10012086c06f4029802200ac02986c100a2074c0df8009004a00a4037824501a60b3c16a80c102ae08c411082030136132c045816503d1014e0e9802504e1014603781af0056002414a80de808f0464069402b80e6009600481cf004a037c0c9828a804b14ac03783030426025c36780250532203c45181bf024609440298009047e00ac08c8141036a011c127847d04a601f43cd91512a0e1c6a012c06f001206fc0918097004a014406986750416064c020811d07fe04c2028c00900de037c0698119028208ec0dd8d91038d00960df8123004a01440e2811b096a028a028c0090359011e04581d0804b025c0e88097037e075c091805100de03a418083cd0d2a1b3c18180250e3e22b441e86ab243210344cd402580de03a418083cd008e1a5436780090606009438c88ad107a08b423d840d004e4a344cd4051812e19d43fa40258996026c028802501fa1eac3c5884503b21a0411c41d9846211ec22041d7a2ce025a010c52b0ac2008401341938d5612f42b285d52305047632d813123120472091c123012d059623d87a901f9048e004812300de5fd406980110ac2009c34f859d0145048ebd480de801301bc00480d2819f3abc091822e801301bc0a18f8f00e6033c00481650ce65fd48c784eb088e11540c982290509064e0138f8f0326097423f8286839f034c03740cf801219cc03786e5088e01bc1678f8f039d00260b2867300de00248a0845b09d613d427380cf059e073e00886ab0181033e013825d050a11fc0678193050d00260f98008835f0504069400982ca19cc0d784f5039e139c0678009048e0974144870923120a1a0e7c673035e112c11441238246046c0ec41af82ca19cc03781fd044a1b949ce828904ba1c248b9828682cb13dcbfa406f80de05940d741b1840a02d45f541af8432070a037c28b039e06c407981af03ca) (q (ReplayFast.packedGroup 6 0x530401080110d3e00240fc400b809a0084040804b041601a400b817d00220024037800b05ba08dc1b08363037e00e407d400b82de005c0be8021010201a4008800900de012c33b807705ba01bc10582372e12002c0df836106c6008c01cc079007101be037833f029101de0be808104f202b40b082dd00dd005e040801700d300840a8829d014e03f4025808f2356060ca17806904261c94008800100120c0c34e80768103067c007407784d6085439e402180420a2a017c4850b1a122a010c02f0cee012c01081d701f206b408c8073032e491a017c28b0cee012c010802f02f2010a03ac54f2fb101ceb29921c80e302cc0444009801205ca035c009022d019e004927480bf0024150405b8012058a024c00902b5011e004814c806b00245f94033854a173c0d64021806a174c0d64009806600840044033a982002614580f90011008634d80a280130a2c0198009016a03c402386d50041011e00480b5051d008614580330c36173c004862901e61cd4b21815d29090026145804900120c3c02381f48013004400080550042016c00480b500d6019c09740558516018407c402185160184038805f00b60184016828b00520a940108055004e04c403987f503a101ce14582e1131e1482010d39d264601cca49802080e700b41458029054a263c2914071805a00a404582e10c01017e030828b00be03e4035c05b00c5017e1818009016a017c008806b040e12e40248549018a185c2658009016a0a7c935885b114658e2035c05f06060a2c03082a5005200b40ca81a900d21a540248549018a185c2658009016a0a7c38f88a31156216c3db926b2bb204ca033c3030092038c02d80b504cd017e181804901c6016c1458061016a017c133405b80c2016c0248009051602d430d80670106044c89b80f902b200a407084270455019e030805b0092002414580b503064ba408980e1226e047c014809e80c3004435094c10145016e02d80490892017202fc0290a92060202dc28b016a016c15280f900be0a44014802d0c8648b404c405f8092002402d80b5051603e4146818b03924f9c3ef923500c1016e0248077034a05440df4055854a00b40e34049851601240da803b009b03fc0074049851644dc019403b8dae01c201cc0df00cd006e05880048013006c0d0828b0c52041401c800902de0044002869d0076028405f81a3034e01e415286870d4e00ca01dc0110d3a0a2c08281a10c521cc48f4803b009a530402482a5007901360e5828b048207fc03a809f0a7e02f40c282d701c1012614581432ae600ca01dc011062a1a74145862903f608240de94c100ea0a9404f85bf0a7e04940f540398516041400d81a10c5200e401d80a10e6200440a8869d062a0a940fd8209013900ee08281e9031900e61458105003618a405a801102a21a7415280390142013401e814f00be055c095808f030a00ec29f955104cd00f639883fd034216fc2fd922700e500e614582a5020a069c095811d0102522c01580a880430b4c055401d8c8606042a782a480371adc14540178386049c0df4013803613dc068400f802200060e180010092092c0e24001801e000400d81bf010e0ae4b2880210d5e3ebc3898ff28003021ca608001001e005c0098315018606fc01c8049010e0214b30816b062a02340a2866d2b1e1a9402d803d053a051a009c001057e004c0df8039010e19b400780171bae37547d096511f52007409486a50d0a1a1c01e91ab036e023a01ec0850252197c02a8686803b0004043866d037e003c024854f299e04ec31140018386021c0df800f01a25de400f866d000200f434186bb02060cc400e806e807b012418a803d00b7016c1248f890e1a3e0a02dcfbf1f8900f60df800f009204fc17d4001810e06fc00780d12ef206bc19f800100de5de414e94c1025204ac1b2401d91b60bd406e400f801e06fc02481c50496070a007c00f00920a0a009c04900263df412a8f6a802709241218f6e801f01240358013001e373c6ea82491bb5004e04394c10251003e0439779053a00f4338800f003a0664009401d810e025402d80138d0e533a007c087007a03d408e80dd003a5e8c107819d010e5de414e81cd0ce201243438013001d02468d5809480d7021cb2880872ef20e2401e829d01ea037402c801d012a15fc0ce81292cb1012604397a9009101760b7800480ab00e40cc8111011e030a024c1c3010e01248c6801a8093021c34482e50092052c06e806b0239012602482e7030e021c02a805d00421c4c3868ff280ab021c172805503361294b22804e80ab04840a94049810e01540244087838604d40438093012202bc15f86750136005c17281f70295026e0bf809a815f0244049896705e20b9c037409b86c201ba048c0910385024e0e1808706ba02460e2824d0145021e0e1814904c6028a037c27703660012035c8fd02e1013e10080a706cd0136016802903a9001605b806f04fa00140268fdf1112217c96b923501660e0492a869b002a50a439380af031217cc3b7806a809b01bc00280b704fa0134083853b2596224441e8092809b01bc13e80b7009a013c00285c7015e062cb828889246a0df4008404f805a0134057800500de09f4084816503be148c37686ff098201ac06987630175013602691fd020d013603780b726da180c0d0862f04fa) (ReplayFast.packedGroup 5 0x14c0dd4023933e011a002c2270009008637e8004803f09bc0024019a9d6001200bd2a90009004e3a68004801b1a74004c0b3034d000e00f8009000603fc00c80f901d210f4008854f03821ecc03c869f25ae00ba004c01f001a002c00491370355002600f800300320b4c00b800d01fe002c0048013002200ac0108809292602ac89b9156804344dca56401380060064169800d01fe002c004810f005a1484a848012803f000c07f800b003e153c2a4853f0aa2031c06d81b0803f02cc00580a88033002c0c08019000603fc005854f0a7e15440e881b08033006400b800301fe002c004801f060205ec0bb801104d223747578021048a2622010cf4f02363c4200fc00305a2006400b800b0012004400f902f1e963ffc3cf9008803f00643148017001a002c00f866f2982050c01981231d5e091412d8e2106ca40f200fc00305a21a7400b800b0032434c8248f590f3e419a00cc00301fe153c00581d10031005e00182d9001603fc00b854f03a2154429f81b10033153c07c802a802f002c0c0400d800603fc0058009008a00fc00682d9059e02ac00c8eaf002e004200cc54f02ea07440154017a31a1a747ac811b1e69003601f800301fe002c008800d00ea05d2006c0090016000c07f800d007e011400b978b01560b4c06740178a9e00ac0a181d10a420b4c009c6bf0155003600180ff00160024008803f1012153c2a4855102ea00ac0168027054a031a001c00b0012004401c8003007e00c44404003807200440048019001a08f432f800b002e00246fb8881139a364c06587330d26000c04880d6800706dc6c9800b00fe005c004869303c6035c22f801309ee205c00180b30272008a006c0090072004401089cd1102002c00b8019001a15f400f80d1004a0bfc02c8096804b00e400583ff0045007e0048039002227344408df7001601fc00b84f708c6061c22f82f901ee053c1b2400d8206003400f90e507120d42010c00b002e002400c820d02061cb4004800b002200e4020801700320834081857d00e200cc012802100450096171836d06c2004c2df802508be053a020c6290b6a37fc1b080508073002c00b94c1231600440048123020100c6022803f01a20b9403e402381420222010c10b04fd005e339866f00fd002e00880610322063c00480c100120184086818f02820644010800b1d62096c00b402181aa005e02780308017097c0df4009913a0104059800b273a002430d86770096117c07b80a7002e53cc0a78641254a028200bc00b273a0764004c0110012002c1458011273a186c06c80a511f65932005c04b0cee002c019801700e6010a00bc00b01f2))) (q (ReplayFast.packedGroup 4 0xa002c00f0606005c00280010a924c5c30a8014802f002c0074015915648344cd86392ae6016a009c0570059002e02080fe800f000407f4005805a0006008837f0d3a00140038317003a0004b5c8839114e1c7c36a806b2f9e00c2002c0e7000a0e0493088c100210016017801d062e1b5438f88a3239a00143dd8036800b0074005802500260014011400b80220dfc00083172d7220dc45a806d005d000600080110d3a028a000c0190002051c0088007004a0c5c0c0800b00ba55cc34e806d006100060088001000e0f3407280150072015a00ac69d062e009c89587db002e00aa000c00729820a94008869d0c52028401c8181000200540148125007a009418b802705461b5430a806d09721c7c010801b114612f4055885b017249aa00cc357000f0c5c00c85510022001c34e80cd079a53e444588a71112217c2e282730e3a1cf437687250e4e0a6c01d4019803200fc2a4873107fe0a6c37f8043016602a200cc019062e226401a4019807e01ec00f8035046606c400c805e803f006c00f805e808701540dc404180aa5fd201fc055018d00ee02a806680730154bc5403380aa539a018c05500c500be02a80e0805b0154024402b80aa0a4a013c05500c9009602a803a803b01542a4852b0aa2153c0158049018e0c5c00e85f50192) (q (ReplayFast.packedGroup 1 0x9400380130082001437680030022000401c800c8003000407380392ae6266c189800b03f50006000899b2ae6039c01c8008800b001402086730066) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39785 : (runProg 6 (evenMask 217) (s39785,get4 s39785 0) p39785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h58 h60 h62 h64 h78 h80 h84 h87 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have u57 := (R u62 (R u60 (R u58 Z2947 58) 60) 62)
  have u50 := (R u62 (R u60 (R u58 Z2957 58) 60) 62)
  have u42 := (R u62 (R u60 (R u58 Z2958 58) 60) 62)
  have u26 := (R u62 (R u60 (R u58 Z2959 58) 60) 62)
  have good : Claims4 f s39785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,Z7406,(R u1 Z3 1)⟩,⟨Z776,Z4596,Z776,Z776⟩,⟨(R u91 Z1617 91),(R (R Z5202 u42 42) u84 84),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2323 109),(R Z6314 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z167,Z3741,(R Z7666 u64 64),Z167⟩,⟨Z1095,(R Z4790 u84 84),Z1095,Z1095⟩,⟨Z1858,(R Z5373 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6657,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z332 87),Z4061,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1200 87),Z4929,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1993,(R Z5612 u26 26),Z1993,Z1993⟩,⟨(R Z2834 u120 120),Z6933,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4284 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1432 60),(R Z5066 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2202 u122 122),(R Z5856 u42 42),(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R (R Z7311 u16 16) u30 30) u80 80),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R Z7457 u30 30),(R u65 Z32 65)⟩,⟨Z928,(R Z4674 u42 42),Z928,Z928⟩,⟨Z1666,(R Z5242 u26 26),Z1666,Z1666⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6378,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R Z7747 u64 64),(R u1 Z206 1)⟩,⟨Z1125,(R Z4828 u26 26),Z1125,Z1125⟩,⟨Z1878,(R (R Z5403 u42 42) u84 84),Z1878,Z1878⟩,⟨(R u60 Z2648 60),Z6736,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z359,(R Z4122 u78 78),Z359,Z359⟩,⟨Z1241,Z4956,Z1241,Z1241⟩,⟨Z2043,Z5708,Z2043,Z2043⟩,⟨(R u113 Z2937 113),(R Z6981 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4427 u26 26),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1498,(R Z5093 u78 78),Z1498,Z1498⟩,⟨(R u43 Z2224 43),Z6089,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3372,(R (R Z7333 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R Z7532 u30 30),(R u65 Z66 65)⟩,⟨Z990,Z4742,Z990,Z990⟩,⟨(R Z1753 u42 42),(R Z5279 u42 42),(R Z1753 u42 42),(R Z1753 u42 42)⟩,⟨Z2482,(R Z6498 u30 30),Z2482,Z2482⟩⟩,⟨⟨Z258,Z3868,(R Z7788 u30 30),Z258⟩,⟨Z1141,(R Z4862 u42 42),Z1141,Z1141⟩,⟨(R u109 Z1918 109),Z5463,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z6788,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z389,(R Z4156 u78 78),Z389,Z389⟩,⟨Z1336,Z5003,Z1336,Z1336⟩,⟨Z2060,(R Z5742 u42 42),Z2060,Z2060⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7062 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z615,(R Z4450 u26 26),Z615,Z615⟩,⟨Z1556,(R Z5140 u78 78),Z1556,Z1556⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3418,(R (R Z7357 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,Z7608,(R u65 Z125 65)⟩,⟨Z1006,(R Z4763 u78 78),Z1006,Z1006⟩,⟨Z1781,(R Z5326 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z6574 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3976,(R Z7847 u64 64),(R Z295 u78 78)⟩,⟨(R u87 Z1184 87),(R Z4906 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1968,Z5489,Z1968,Z1968⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6855 u30 30) u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4231 u42 42),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1391 91),Z5029,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2088,Z5789,Z2088,Z2088⟩,⟨(R Z3235 u64 64),(R (R Z7183 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z689,Z4533,Z689,Z689⟩,⟨Z1601,(R Z5165 u78 78),Z1601,Z1601⟩,⟨(R u45 Z2301 45),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,(R (R Z7378 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,Z7417,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4625 u42 42),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5213,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2327 109),Z6326,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z178,Z3760,(R Z7677 u64 64),Z178⟩,⟨Z1101,(R Z4794 u84 84),Z1101,Z1101⟩,⟨Z1862,(R Z5377 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z6677,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4071 u26 26),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1214 56),Z4936,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2006,(R (R Z5619 u26 26) u42 42),Z2006,Z2006⟩,⟨(R u56 Z2846 56),Z6939,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4328,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1442 91),(R (R (R Z5075 u26 26) u78 78) u84 84),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R Z2206 u122 122),(R (R Z5966 u16 16) u80 80),(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3321,(R (R Z7317 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,Z7468,(R u1 Z38 1)⟩,⟨(R Z932 u84 84),(R Z4690 u42 42),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1674 u80 80),Z5260,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6390,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7762 u64 64),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z4832 u26 26) u42 42),Z1129,Z1129⟩,⟨Z1883,(R Z5433 u26 26),Z1883,Z1883⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6767 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z366,(R Z4130 u78 78),Z366,Z366⟩,⟨(R (R (R Z1276 u26 26) u27 27) u57 57),(R Z4960 u42 42),(R (R (R Z1276 u26 26) u27 27) u57 57),(R (R (R Z1276 u26 26) u27 27) u57 57)⟩,⟨Z2048,Z5712,Z2048,Z2048⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7002 u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z579,(R Z4434 u26 26),Z579,Z579⟩,⟨Z1506,(R Z5097 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2228 107),Z6114,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3384,(R (R Z7337 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7552,(R u65 Z70 65)⟩,⟨Z994,Z4746,Z994,Z994⟩,⟨Z1769,Z5293,Z1769,Z1769⟩,⟨(R Z2486 u80 80),Z6522,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z265,Z3876,Z7798,Z265⟩,⟨Z1145,Z4871,Z1145,Z1145⟩,⟨Z1939,Z5468,Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z6801,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z398,(R (R Z4166 u42 42) u78 78),Z398,Z398⟩,⟨Z1344,Z5007,Z1344,Z1344⟩,⟨(R u56 Z2065 56),(R Z5755 u42 42),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u109 Z3143 109),(R Z7073 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4513,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5147 u78 78),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6222,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3436,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7643 u30 30),Z141⟩,⟨Z1014,(R Z4771 u26 26),Z1014,Z1014⟩,⟨(R u43 Z1792 43),(R (R Z5344 u26 26) u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2519 113),(R Z6582 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3992,Z300,Z300⟩,⟨(R u87 Z1188 87),(R Z4912 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1979,Z5502,Z1979,Z1979⟩,⟨(R Z2785 u126 126),Z6889,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z470,(R Z4253 u84 84),Z470,Z470⟩,⟨(R u91 Z1395 91),(R Z5036 u42 42),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2097,Z5797,Z2097,Z2097⟩,⟨Z3239,(R Z7256 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4560,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1605 91),(R (R Z5172 u42 42) u78 78),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2309 45),(R (R Z6274 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3489,(R (R Z7384 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,Z7426,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4632,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5217,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6338,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z189,Z3764,Z7682,Z189⟩,⟨Z1108,Z4803,Z1108,Z1108⟩,⟨Z1867,(R (R Z5384 u42 42) u84 84),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z6705 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4084,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,(R Z4942 u84 84),Z1218,Z1218⟩,⟨Z2018,(R (R Z5626 u26 26) u42 42),Z2018,Z2018⟩,⟨(R u56 Z2853 56),Z6953,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4340,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1466,(R (R Z5080 u78 78) u84 84),Z1466,Z1466⟩,⟨(R u43 Z2214 43),Z5986,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3326,(R (R Z7322 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7479,(R u1 Z42 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4708,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5267,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z6454,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R Z7776 u30 30),(R u65 Z233 65)⟩,⟨Z1133,Z4850,Z1133,Z1133⟩,⟨Z1887,(R (R Z5437 u26 26) u42 42),Z1887,Z1887⟩,⟨(R u49 Z2687 49),(R (R Z6774 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4145 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1284 91),(R Z4981 u26 26),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u56 Z2052 56),Z5720,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7006 u30 30),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z589,(R Z4441 u26 26),Z589,Z589⟩,⟨Z1513,(R (R Z5118 u26 26) u78 78),Z1513,Z1513⟩,⟨(R u107 Z2233 107),Z6158,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3393,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,Z7574,(R u1 Z89 1)⟩,⟨Z998,(R Z4753 u78 78),Z998,Z998⟩,⟨Z1773,(R (R Z5314 u26 26) u84 84),Z1773,Z1773⟩,⟨(R u113 Z2507 113),Z6546,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3880,Z7833,Z276⟩,⟨(R u87 Z1176 87),Z4882,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1950,(R Z5475 u42 42),Z1950,Z1950⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6824,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4188 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1354,Z5014,Z1354,Z1354⟩,⟨(R u56 Z2069 56),(R Z5762 u42 42),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u109 Z3151 109),Z7112,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4519,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,(R (R Z5151 u42 42) u78 78),Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3452,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z151,Z3686,Z7648,Z151⟩,⟨(R Z1065 u23 23),Z4777,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1828 107),(R (R Z5351 u26 26) u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R (R Z6598 u30 30) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,⟨(R u87 Z1192 87),(R Z4916 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1984,(R Z5601 u26 26),Z1984,Z1984⟩,⟨(R u56 Z2790 56),(R (R Z6919 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z489,(R Z4269 u84 84),Z489,Z489⟩,⟨(R u91 Z1408 91),Z5050,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R Z2101 u120 120),Z5810,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3261,(R (R Z7297 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R Z4566 u42 42),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z5182 u42 42) u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2313 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3498,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,Z7448,(R u65 Z28 65)⟩,⟨(R (R Z907 u26 26) u50 50),(R Z4652 u42 42),(R (R Z907 u26 26) u50 50),(R (R Z907 u26 26) u50 50)⟩,⟨Z1658,(R Z5238 u26 26),Z1658,Z1658⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6362,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z193 u84 84),Z3771,(R Z7736 u30 30),(R Z193 u84 84)⟩,⟨(R Z1121 u30 30),(R Z4807 u42 42),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1874,(R Z5392 u84 84),Z1874,Z1874⟩,⟨(R u60 Z2636 60),Z6719,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,⟨(R Z1222 u23 23),(R (R Z4946 u42 42) u84 84),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2028,(R Z5637 u26 26),Z2028,Z2028⟩,⟨(R (R u56 Z2862 56) u64 64),Z6972,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4350,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1491 u30 30),(R (R Z5087 u78 78) u84 84),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2220 43),Z6010,(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z3339,(R (R Z7327 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,Z7507,(R u65 Z62 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4736,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5271 u42 42),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6469,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3862,(R Z7783 u30 30),Z247⟩,⟨Z1137,Z4858,Z1137,Z1137⟩,⟨(R u45 Z1892 45),Z5456,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),Z6781,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4150 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1296 91),(R (R Z4985 u26 26) u42 42),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2056,Z5731,Z2056,Z2056⟩,⟨(R u60 (R u58 Z3067 58) 60),(R Z7033 u64 64),(R u60 (R u58 Z3067 58) 60),(R u60 (R u58 Z3067 58) 60)⟩⟩,⟨⟨Z605,(R (R Z4446 u26 26) u42 42),Z605,Z605⟩,⟨Z1518,(R (R Z5122 u26 26) u78 78),Z1518,Z1518⟩,⟨(R u107 Z2238 107),Z6190,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3399,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R Z7600 u30 30),(R u65 Z115 65)⟩,⟨Z1002,(R Z4759 u78 78),Z1002,Z1002⟩,⟨Z1777,(R Z5319 u84 84),Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3884,(R Z7839 u64 64),Z286⟩,⟨(R u87 Z1180 87),(R Z4893 u42 42),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1962,(R Z5482 u42 42),Z1962,Z1962⟩,⟨(R u56 Z2750 56),(R Z6847 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4212,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1358 u122 122),Z5021,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2080,Z5769,Z2080,Z2080⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z663 109),(R Z4529 u42 42),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5158 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u107 Z2277 107),(R (R Z6250 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3458,(R (R Z7372 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3733,(R Z7656 u30 30),Z160⟩,⟨(R u87 Z1072 87),(R Z4784 u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1849,(R Z5366 u84 84),Z1849,Z1849⟩,⟨(R Z2574 u122 122),Z6634,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z328,(R Z4027 u42 42),Z328,Z328⟩,⟨(R u87 Z1196 87),(R Z4924 u26 26),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1989,(R Z5608 u26 26),Z1989,Z1989⟩,⟨(R u87 Z2828 87),(R (R Z6926 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z501,(R Z4274 u84 84),Z501,Z501⟩,⟨(R u91 Z1412 91),(R Z5062 u78 78),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5827 u42 42),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z7303 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z750,Z4572,Z750,Z750⟩,⟨(R u87 Z1613 87),(R Z5197 u84 84),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2317 109),Z6304,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3508,Z7399,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7411,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4600 u42 42),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1618 87),(R Z5207 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2324 109),(R Z6316 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3756,Z7673,Z172⟩,⟨Z1096,(R Z4791 u84 84),Z1096,Z1096⟩,⟨Z1859,(R Z5374 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z6658,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,⟨Z1201,Z4930,Z1201,Z1201⟩,⟨Z1994,(R Z5616 u26 26),Z1994,Z1994⟩,⟨(R u56 Z2841 56),Z6934,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4288 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1433 60),(R (R Z5067 u42 42) u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2203,Z5899,Z2203,Z2203⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7314 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7458 u30 30),(R u65 Z34 65)⟩,⟨Z929,(R Z4675 u42 42),Z929,Z929⟩,⟨Z1669,(R Z5246 u26 26),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6382,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3827,Z7754,(R u1 Z207 1)⟩,⟨Z1126,(R Z4829 u26 26),Z1126,Z1126⟩,⟨Z1879,(R (R Z5407 u42 42) u84 84),Z1879,Z1879⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6739 u30 30),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z360,(R Z4124 u78 78),Z360,Z360⟩,⟨(R (R Z1253 u84 84) u120 120),Z4957,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2044,Z5709,Z2044,Z2044⟩,⟨(R Z2942 u122 122),(R Z6992 u30 30),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4428 u26 26),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1500,(R Z5094 u78 78),Z1500,Z1500⟩,⟨(R u43 Z2225 43),(R Z6100 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3375,(R (R (R Z7334 u16 16) u30 30) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R Z7533 u30 30),(R u65 Z67 65)⟩,⟨Z991,Z4743,Z991,Z991⟩,⟨(R (R Z1755 u42 42) u50 50),(R Z5286 u42 42),(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,⟨(R Z2483 u80 80),Z6506,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z261,Z3873,(R (R Z7790 u30 30) u64 64),Z261⟩,⟨Z1142,Z4863,Z1142,Z1142⟩,⟨(R u109 Z1924 109),Z5464,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z6794,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z391,(R Z4160 u78 78),Z391,Z391⟩,⟨Z1338,Z5004,Z1338,Z1338⟩,⟨(R u56 Z2061 56),Z5746,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7063 u16 16) u80 80),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4452 u26 26),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1567 u126 126),(R Z5141 u78 78),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u43 Z2247 43),Z6210,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3432,(R (R Z7358 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7612,(R u65 Z126 65)⟩,⟨Z1007,(R Z4767 u78 78),Z1007,Z1007⟩,⟨Z1782,(R (R Z5341 u26 26) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6577 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3978 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1185 87),(R (R Z4908 u26 26) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1972,Z5493,Z1972,Z1972⟩,⟨(R (R Z2782 u120 120) u126 126),Z6869,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z455,(R Z4232 u42 42),Z455,Z455⟩,⟨(R u91 Z1392 91),(R Z5030 u42 42),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2090,(R Z5790 u42 42),Z2090,Z2090⟩,⟨(R Z3236 u64 64),(R (R Z7184 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4534,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1602,(R (R Z5166 u42 42) u78 78),Z1602,Z1602⟩,⟨(R u45 Z2306 45),(R (R Z6261 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3465,(R (R Z7379 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7419,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4626 u42 42),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5214,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),Z6330,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3761,Z7678,Z182⟩,⟨Z1102,(R Z4798 u84 84),Z1102,Z1102⟩,⟨Z1863,(R Z5381 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6678,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4078,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1215,(R Z4937 u84 84),Z1215,Z1215⟩,⟨Z2009,(R Z5620 u26 26),Z2009,Z2009⟩,⟨(R u56 Z2847 56),Z6940,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4334,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1445 91),(R (R Z5077 u78 78) u84 84),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2210 43),Z5970,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3322,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3608,Z7469,(R u1 Z39 1)⟩,⟨(R Z933 u84 84),(R Z4691 u42 42),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1675 u80 80),Z5261,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6416 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,Z7763,(R u65 Z227 65)⟩,⟨Z1130,(R Z4833 u26 26),Z1130,Z1130⟩,⟨Z1884,(R Z5434 u26 26),Z1884,Z1884⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z6769 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z369,(R Z4132 u78 78),Z369,Z369⟩,⟨(R (R (R Z1278 u26 26) u27 27) u57 57),Z4961,(R (R (R Z1278 u26 26) u27 27) u57 57),(R (R (R Z1278 u26 26) u27 27) u57 57)⟩,⟨Z2049,Z5716,Z2049,Z2049⟩,⟨(R u107 Z3037 107),(R Z7003 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4436 u26 26),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,(R Z5101 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2229 107),Z6126,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3385,(R (R Z7338 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R Z7560 u64 64),(R u65 Z71 65)⟩,⟨Z995,Z4750,Z995,Z995⟩,⟨Z1770,(R Z5298 u42 42),Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z6534 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z267,Z3877,Z7803,Z267⟩,⟨Z1146,Z4875,Z1146,Z1146⟩,⟨Z1943,Z5472,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6809 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4167 u42 42) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1345,Z5011,Z1345,Z1345⟩,⟨(R u56 Z2066 56),Z5756,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u109 Z3145 109),Z7076,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4514,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5148 u78 78),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u43 Z2251 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3437,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3682,Z7644,Z146⟩,⟨Z1015,Z4773,Z1015,Z1015⟩,⟨(R u107 Z1815 107),(R (R Z5345 u26 26) u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6586 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,(R Z4000 u26 26),Z302,Z302⟩,⟨(R u87 Z1189 87),(R Z4913 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1981,(R Z5598 u26 26),Z1981,Z1981⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6892 u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4254 u84 84),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u91 Z1397 91),Z5037,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R Z2098 u120 120),Z5801,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3241,(R (R Z7293 u16 16) u80 80),Z3241,Z3241⟩⟩,⟨⟨(R Z696 u30 30),Z4562,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u87 Z1606 87),(R Z5173 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2310 45),(R (R Z6277 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3491,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,Z7429,(R u65 Z25 65)⟩,⟨Z883,Z4648,Z883,Z883⟩,⟨Z1652,Z5221,Z1652,Z1652⟩,⟨(R u45 Z2333 45),(R Z6348 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3765,(R Z7684 u64 64),(R Z190 u84 84)⟩,⟨Z1111,Z4804,Z1111,Z1111⟩,⟨Z1869,(R Z5385 u84 84),Z1869,Z1869⟩,⟨Z2626,(R Z6706 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z344,Z4092,Z344,Z344⟩,⟨(R u56 Z1219 56),(R Z4943 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,(R Z5627 u26 26),Z2020,Z2020⟩,⟨(R u56 Z2856 56),Z6959,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4345 u42 42),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R (R Z5081 u78 78) u84 84),Z1477,Z1477⟩,⟨(R u43 Z2216 43),Z5990,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3327,(R (R (R Z7323 u16 16) u30 30) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7482 u64 64),(R u1 Z43 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4733 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5268,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2456 u64 64),Z6456,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R Z7777 u30 30),(R u65 Z237 65)⟩,⟨Z1134,Z4851,Z1134,Z1134⟩,⟨Z1888,(R Z5438 u26 26),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R (R Z6775 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z376,(R Z4146 u78 78),Z376,Z376⟩,⟨Z1286,(R Z4982 u26 26),Z1286,Z1286⟩,⟨Z2053,Z5724,Z2053,Z2053⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7008 u30 30) u64 64),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4443 u26 26),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1514,(R (R Z5119 u26 26) u78 78),Z1514,Z1514⟩,⟨(R u107 Z2234 107),Z6174,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3394,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,Z7592,(R u1 Z91 1)⟩,⟨Z999,(R (R Z4755 u26 26) u78 78),Z999,Z999⟩,⟨Z1774,(R Z5316 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3881,Z7834,Z277⟩,⟨(R u87 Z1177 87),(R Z4883 u42 42),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1953,Z5476,Z1953,Z1953⟩,⟨(R u62 Z2742 62),(R Z6828 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4204 u26 26),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1355 u122 122),(R Z5015 u42 42),(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2076,Z5763,Z2076,Z2076⟩,⟨(R Z3153 u126 126),(R Z7138 u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4520,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R Z5152 u78 78),Z1582,Z1582⟩,⟨(R u107 Z2272 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3454,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z152,Z3688,(R Z7651 u64 64),Z152⟩,⟨Z1067,(R Z4778 u42 42),Z1067,Z1067⟩,⟨Z1833,(R Z5363 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6606,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z318,Z4016,Z318,Z318⟩,⟨(R u87 Z1193 87),(R Z4920 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1985,(R (R Z5602 u26 26) u42 42),Z1985,Z1985⟩,⟨(R u56 Z2792 56),(R (R Z6920 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z495,(R Z4270 u84 84),Z495,Z495⟩,⟨(R u91 Z1409 91),(R (R Z5057 u78 78) u84 84),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2102,(R Z5817 u42 42),Z2102,Z2102⟩,⟨Z3262,(R (R (R Z7298 u16 16) u30 30) u80 80),Z3262,Z3262⟩⟩,⟨⟨(R Z747 u16 16),(R Z4567 u42 42),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1610 91),(R Z5186 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2314 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,(R (R Z7392 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,Z7449,(R u65 Z29 65)⟩,⟨(R (R Z908 u26 26) u50 50),Z4656,(R (R Z908 u26 26) u50 50),(R (R Z908 u26 26) u50 50)⟩,⟨Z1660,(R Z5239 u26 26),Z1660,Z1660⟩,⟨(R u109 Z2356 109),(R Z6366 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R Z7737 u30 30),(R u1 Z195 1)⟩,⟨Z1122,Z4808,Z1122,Z1122⟩,⟨Z1875,(R Z5396 u84 84),Z1875,Z1875⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6722 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z354,Z4104,Z354,Z354⟩,⟨(R u87 Z1229 87),(R Z4947 u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2032,(R (R Z5638 u26 26) u42 42),Z2032,Z2032⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6973 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4352,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1492,(R (R Z5089 u26 26) u78 78),Z1492,Z1492⟩,⟨(R u43 Z2221 43),Z6014,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3351,(R (R Z7328 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R Z7522 u30 30),(R u65 Z63 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4738 u26 26),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5272,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6476,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3863,(R Z7784 u30 30),Z249⟩,⟨Z1138,Z4859,Z1138,Z1138⟩,⟨(R u45 Z1898 45),Z5457,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2708 113),Z6783,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,(R Z4151 u78 78),Z380,Z380⟩,⟨Z1305,(R Z4986 u26 26),Z1305,Z1305⟩,⟨(R u56 Z2057 56),(R Z5732 u42 42),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u60 (R u58 Z3068 58) 60),(R (R Z7056 u16 16) u80 80),(R u60 (R u58 Z3068 58) 60),(R u60 (R u58 Z3068 58) 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4447 u26 26) u42 42),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1546,(R (R Z5126 u26 26) u78 78),Z1546,Z1546⟩,⟨(R u107 Z2239 107),Z6194,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3412,(R (R (R Z7353 u16 16) u30 30) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R Z7601 u30 30),(R u65 Z116 65)⟩,⟨Z1003,(R Z4760 u78 78),Z1003,Z1003⟩,⟨Z1778,(R Z5320 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z6558,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3885,(R Z7841 u64 64),Z289⟩,⟨(R u87 Z1181 87),Z4897,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1964,Z5483,Z1964,Z1964⟩,⟨(R u62 Z2754 62),(R Z6849 u30 30),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1359 u122 122),(R Z5023 u42 42),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2082,(R Z5774 u42 42),Z2082,Z2082⟩,⟨Z3224,(R (R Z7175 u16 16) u80 80),Z3224,Z3224⟩⟩,⟨⟨(R u109 Z664 109),(R Z4530 u42 42),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R Z5159 u42 42) u78 78),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R Z2294 u124 124),(R (R Z6254 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3460,(R (R Z7373 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3735,(R (R Z7659 u30 30) u64 64),Z161⟩,⟨(R u87 Z1082 87),(R (R Z4786 u26 26) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1850,(R (R Z5367 u42 42) u84 84),Z1850,Z1850⟩,⟨Z2575,Z6638,Z2575,Z2575⟩⟩,⟨⟨(R u87 Z329 87),(R Z4028 u42 42),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),Z4926,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1990,(R Z5609 u26 26),Z1990,Z1990⟩,⟨(R u87 Z2829 87),(R (R Z6927 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z505,(R Z4275 u84 84),Z505,Z505⟩,⟨Z1413,(R Z5063 u78 78),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5831,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),Z4586,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1614,(R Z5198 u84 84),Z1614,Z1614⟩,⟨(R u109 Z2320 109),Z6306,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3509,Z7401,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z7414 u30 30),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z5209 u26 26),Z1625,Z1625⟩,⟨(R u109 Z2325 109),Z6318,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3758,Z7674,Z174⟩,⟨Z1098,(R Z4792 u84 84),Z1098,Z1098⟩,⟨Z1860,(R Z5375 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z6669 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4064,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1212,(R Z4931 u42 42),Z1212,Z1212⟩,⟨Z1995,(R Z5617 u26 26),Z1995,Z1995⟩,⟨(R u56 Z2843 56),Z6936,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4292 u42 42) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5068 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R Z2204 u122 122),Z5923,(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z3317,(R (R Z7315 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7460 u30 30) u64 64),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),(R Z4676 u42 42),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1672 u80 80),Z5258,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6384,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,Z7755,(R u65 Z221 65)⟩,⟨Z1127,(R Z4830 u26 26),Z1127,Z1127⟩,⟨Z1880,(R Z5411 u84 84),Z1880,Z1880⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6764 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z363,(R (R Z4126 u78 78) u84 84),Z363,Z363⟩,⟨Z1254,Z4958,Z1254,Z1254⟩,⟨Z2046,Z5710,Z2046,Z2046⟩,⟨Z2999,Z6997,Z2999,Z2999⟩⟩,⟨⟨Z565,(R Z4430 u26 26),Z565,Z565⟩,⟨Z1501,(R Z5095 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2226 107),Z6102,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3378,(R (R Z7335 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R Z7534 u30 30),(R u65 Z68 65)⟩,⟨Z992,Z4744,Z992,Z992⟩,⟨(R (R Z1756 u42 42) u50 50),Z5291,(R (R Z1756 u42 42) u50 50),(R (R Z1756 u42 42) u50 50)⟩,⟨(R Z2484 u80 80),Z6514,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z262,Z3874,(R Z7791 u30 30),Z262⟩,⟨Z1143,Z4867,Z1143,Z1143⟩,⟨(R u109 Z1925 109),Z5465,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z6796,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,(R Z4164 u78 78),Z392,Z392⟩,⟨Z1339,Z5005,Z1339,Z1339⟩,⟨(R u56 Z2063 56),Z5753,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7064 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4466 u26 26),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5142 u42 42) u78 78),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6214,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3433,(R (R Z7359 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,Z7613,(R u65 Z127 65)⟩,⟨Z1008,(R Z4768 u84 84),Z1008,Z1008⟩,⟨Z1784,(R (R Z5342 u26 26) u84 84),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z6578 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3980 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1186 87),(R Z4910 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1973,(R Z5494 u42 42),Z1973,Z1973⟩,⟨(R Z2783 u120 120),(R Z6877 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨(R u91 Z1393 91),Z5031,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2093,Z5791,Z2093,Z2093⟩,⟨Z3237,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4536,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5167 u78 78),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2307 45),(R (R Z6265 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3467,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7424,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u42 42),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5215,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2329,Z6332,Z2329,Z2329⟩⟩,⟨⟨Z185,Z3762,Z7679,Z185⟩,⟨Z1105,(R Z4800 u26 26),Z1105,Z1105⟩,⟨Z1864,(R Z5382 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6690,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z4080,Z341,Z341⟩,⟨(R u56 Z1216 56),(R (R Z4939 u26 26) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2015,(R Z5624 u26 26),Z2015,Z2015⟩,⟨(R u56 Z2850 56),Z6942,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4336,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1451,(R (R Z5078 u78 78) u84 84),Z1451,Z1451⟩,⟨(R u43 Z2212 43),Z5974,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3324,(R (R Z7320 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,Z7474,(R u1 Z40 1)⟩,⟨Z934,(R Z4692 u42 42),Z934,Z934⟩,⟨(R Z1676 u80 80),(R Z5262 u42 42),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3832,(R Z7767 u64 64),(R u65 Z231 65)⟩,⟨Z1131,(R Z4837 u26 26),Z1131,Z1131⟩,⟨Z1885,(R Z5435 u26 26),Z1885,Z1885⟩,⟨Z2681,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z372,(R (R Z4138 u26 26) u78 78),Z372,Z372⟩,⟨(R u91 Z1281 91),Z4965,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2050,Z5718,Z2050,Z2050⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7004 u30 30),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4438 u26 26),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,(R (R Z5116 u26 26) u78 78),Z1509,Z1509⟩,⟨(R u107 Z2230 107),Z6130,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3388,(R (R Z7339 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z87,Z3652,(R Z7569 u30 30),Z87⟩,⟨Z996,(R Z4751 u78 78),Z996,Z996⟩,⟨Z1771,(R Z5302 u42 42),Z1771,Z1771⟩,⟨(R (R (R u49 Z2505 49) u50 50) u57 57),Z6538,(R (R (R u49 Z2505 49) u50 50) u57 57),(R (R (R u49 Z2505 49) u50 50) u57 57)⟩⟩,⟨⟨Z268,Z3878,Z7804,Z268⟩,⟨Z1147,(R Z4877 u42 42),Z1147,Z1147⟩,⟨Z1946,Z5473,Z1946,Z1946⟩,⟨Z2731,Z6819,Z2731,Z2731⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4168 u42 42) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1347,Z5012,Z1347,Z1347⟩,⟨Z2067,Z5760,Z2067,Z2067⟩,⟨(R u109 Z3147 109),(R Z7086 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4516,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,(R Z5149 u78 78),Z1572,Z1572⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6236 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3439,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z149,Z3683,Z7646,Z149⟩,⟨Z1042,Z4774,Z1042,Z1042⟩,⟨(R u107 Z1818 107),(R (R (R Z5346 u26 26) u42 42) u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6590 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z305,Z4008,Z305,Z305⟩,⟨(R u87 Z1190 87),(R Z4914 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1982,(R Z5599 u26 26),Z1982,Z1982⟩,⟨Z2787,Z6895,Z2787,Z2787⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4256 u84 84),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u91 Z1403 91),(R Z5042 u42 42),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R Z2099 u120 120),(R Z5802 u42 42),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3258,(R (R Z7294 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4564,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u87 Z1607 87),(R Z5177 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2311 45),(R (R Z6278 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3495,(R (R Z7388 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,Z7430,(R u65 Z26 65)⟩,⟨(R (R Z905 u26 26) u50 50),(R Z4649 u42 42),(R (R Z905 u26 26) u50 50),(R (R Z905 u26 26) u50 50)⟩,⟨Z1653,(R Z5236 u26 26),Z1653,Z1653⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6356,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z191 u84 84),Z3767,(R Z7686 u64 64),(R Z191 u84 84)⟩,⟨Z1114,Z4805,Z1114,Z1114⟩,⟨Z1870,(R Z5389 u84 84),Z1870,Z1870⟩,⟨Z2628,Z6713,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z346 87),Z4096,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u56 Z1220 56),(R Z4944 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2021,(R Z5631 u26 26),Z2021,Z2021⟩,⟨(R u56 Z2859 56),(R Z6962 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4347 u42 42),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1489 u30 30),(R (R (R Z5082 u42 42) u78 78) u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2217 43),(R Z5994 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3328,(R (R Z7325 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7502,(R u1 Z44 1)⟩,⟨(R Z959 u23 23),Z4734,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5269,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6458 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z7779 u30 30),(R u65 Z239 65)⟩,⟨Z1135,(R Z4853 u42 42),Z1135,Z1135⟩,⟨Z1889,(R Z5442 u26 26),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4148 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1292 91),(R Z4983 u26 26),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2054,(R Z5726 u42 42),Z2054,Z2054⟩,⟨(R u60 (R u58 Z3054 58) 60),Z7022,(R u60 (R u58 Z3054 58) 60),(R u60 (R u58 Z3054 58) 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4444 u26 26),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1515,(R (R Z5120 u26 26) u78 78),Z1515,Z1515⟩,⟨(R u107 Z2236 107),Z6178,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3395,(R (R Z7348 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3658,(R Z7596 u64 64),(R u1 Z100 1)⟩,⟨Z1000,(R Z4757 u78 78),Z1000,Z1000⟩,⟨Z1775,(R Z5317 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3882,(R Z7836 u64 64),Z283⟩,⟨(R u87 Z1178 87),Z4884,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1956,Z5480,Z1956,Z1956⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6839 u30 30),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z405 u80 80),Z4209,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1356 u122 122),Z5016,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2077,Z5767,Z2077,Z2077⟩,⟨(R u62 (R u58 Z3163 58) 62),(R Z7139 u30 30),(R u62 (R u58 Z3163 58) 62),(R u62 (R u58 Z3163 58) 62)⟩⟩,⟨⟨(R u109 Z659 109),Z4524,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R Z5156 u78 78),Z1588,Z1588⟩,⟨(R u107 Z2273 107),(R (R Z6246 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3455,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3716,(R Z7654 u30 30),Z158⟩,⟨(R u87 Z1070 87),Z4779,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1837,(R Z5364 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6609,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4025 u42 42),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),(R Z4921 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1986,(R Z5603 u26 26),Z1986,Z1986⟩,⟨(R u56 Z2793 56),(R (R Z6922 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z499,(R Z4272 u84 84),Z499,Z499⟩,⟨(R u91 Z1410 91),(R Z5058 u78 78),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5818,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3263,(R (R Z7301 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R Z4568 u42 42),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1611 91),(R Z5193 u84 84),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2315 109),Z6294,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3501,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,(R Z7455 u30 30),(R u65 Z30 65)⟩,⟨Z926,Z4672,Z926,Z926⟩,⟨Z1662,(R Z5240 u26 26),Z1662,Z1662⟩,⟨(R u109 Z2357 109),Z6370,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R (R Z7740 u30 30) u64 64),(R u1 Z200 1)⟩,⟨Z1123,Z4812,Z1123,Z1123⟩,⟨Z1876,(R (R Z5397 u42 42) u84 84),Z1876,Z1876⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6724,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z356,Z4118,Z356,Z356⟩,⟨(R u87 Z1230 87),(R Z4953 u26 26),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2038,(R (R Z5642 u26 26) u42 42),Z2038,Z2038⟩,⟨(R (R u56 Z2865 56) u64 64),Z6976,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4425 u26 26),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1494,(R Z5091 u78 78),Z1494,Z1494⟩,⟨(R u43 Z2222 43),(R Z6066 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3353,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,Z7525,(R u65 Z64 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4740,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1731,Z5276,Z1731,Z1731⟩,⟨Z2475,Z6478,Z2475,Z2475⟩⟩,⟨⟨Z255,Z3864,(R (R Z7786 u30 30) u64 64),Z255⟩,⟨Z1139,Z4860,Z1139,Z1139⟩,⟨(R u45 Z1899 45),(R Z5458 u42 42),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),(R Z6784 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,(R Z4152 u78 78),Z383,Z383⟩,⟨Z1334,(R Z4990 u26 26),Z1334,Z1334⟩,⟨Z2058,Z5733,Z2058,Z2058⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7058 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4448 u26 26) u42 42),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1547,(R Z5138 u78 78),Z1547,Z1547⟩,⟨(R u107 Z2240 107),(R Z6198 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3415,(R (R Z7354 u16 16) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R Z7602 u30 30),(R u65 Z117 65)⟩,⟨Z1004,(R Z4761 u78 78),Z1004,Z1004⟩,⟨Z1779,(R (R Z5321 u42 42) u84 84),Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z6565 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3886,Z7843,Z292⟩,⟨(R u87 Z1182 87),(R Z4904 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1965,Z5487,Z1965,Z1965⟩,⟨Z2770,(R Z6850 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),Z5024,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2084,(R Z5778 u42 42),Z2084,Z2084⟩,⟨(R Z3232 u64 64),(R (R Z7178 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4531 u42 42),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1599 91),(R Z5160 u78 78),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2299 45),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3462,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,Z3737,Z7662,Z164⟩,⟨(R u87 Z1083 87),(R Z4788 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1853,(R Z5368 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6642,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z4032,Z330,Z330⟩,⟨(R u87 Z1198 87),Z4927,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1991,(R Z5610 u26 26),Z1991,Z1991⟩,⟨(R u87 Z2831 87),(R (R Z6928 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4276 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1430,(R Z5064 u78 78),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5838 u42 42),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7308 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4588,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5199 u84 84),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2321 109),Z6310,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3510,(R Z7402 u30 30),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7415,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4624,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,Z5211,Z1630,Z1630⟩,⟨(R u109 Z2326 109),Z6322,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3759,Z7675,Z176⟩,⟨Z1099,(R (R Z4793 u42 42) u84 84),Z1099,Z1099⟩,⟨Z1861,(R (R Z5376 u42 42) u84 84),Z1861,Z1861⟩,⟨(R u113 Z2604 113),Z6674,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,(R Z4069 u26 26),Z335,Z335⟩,⟨Z1213,Z4932,Z1213,Z1213⟩,⟨Z1996,(R Z5618 u26 26),Z1996,Z1996⟩,⟨(R u56 Z2844 56),(R Z6937 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z512,(R Z4296 u84 84),Z512,Z512⟩,⟨(R u91 Z1440 91),(R (R Z5073 u78 78) u84 84),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R Z2205 u122 122),Z5962,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3318,(R (R Z7316 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7464,(R u1 Z37 1)⟩,⟨(R Z931 u84 84),(R Z4689 u42 42),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1673,Z5259,Z1673,Z1673⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6386,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z7759,(R u65 Z225 65)⟩,⟨Z1128,(R Z4831 u26 26),Z1128,Z1128⟩,⟨Z1882,(R Z5432 u26 26),Z1882,Z1882⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6766 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z365,(R (R Z4128 u78 78) u84 84),Z365,Z365⟩,⟨(R (R Z1275 u26 26) u27 27),Z4959,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2047,(R Z5711 u42 42),Z2047,Z2047⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7000 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z573,(R Z4432 u26 26),Z573,Z573⟩,⟨Z1505,(R (R Z5096 u42 42) u78 78),Z1505,Z1505⟩,⟨(R u107 Z2227 107),Z6110,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3382,(R (R Z7336 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R Z7536 u30 30),(R u65 Z69 65)⟩,⟨Z993,(R Z4745 u42 42),Z993,Z993⟩,⟨Z1768,(R Z5292 u42 42),Z1768,Z1768⟩,⟨(R Z2485 u80 80),Z6518,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z263,Z3875,(R (R Z7793 u30 30) u64 64),Z263⟩,⟨Z1144,(R Z4870 u42 42),Z1144,Z1144⟩,⟨(R u109 Z1931 109),(R Z5467 u42 42),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z6797 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,(R (R Z4165 u42 42) u78 78),Z395,Z395⟩,⟨Z1341,(R Z5006 u42 42),Z1341,Z1341⟩,⟨Z2064,Z5754,Z2064,Z2064⟩,⟨(R u45 Z3121 45),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z618,(R Z4468 u26 26),Z618,Z618⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5143 u78 78),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u43 Z2249 43),Z6218,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3434,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3679,Z7618,Z139⟩,⟨Z1009,Z4769,Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R (R Z5343 u26 26) u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z6581 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3990,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1187 87),(R Z4911 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1975,(R Z5498 u42 42),Z1975,Z1975⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6885 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z460,Z4252,Z460,Z460⟩,⟨(R u91 Z1394 91),Z5035,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R Z2096 u120 120),(R Z5796 u42 42),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3238,Z7222,Z3238,Z3238⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4556,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1604 91),(R Z5171 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2308 45),(R (R Z6273 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3488,(R (R Z7383 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7425 u30 30),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4628 u42 42),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5216 u42 42),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6334,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3763,(R Z7681 u64 64),(R Z188 u84 84)⟩,⟨Z1107,Z4802,Z1107,Z1107⟩,⟨Z1866,(R Z5383 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z6697 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4082,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u56 Z1217 56),(R Z4941 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2017,(R Z5625 u26 26),Z2017,Z2017⟩,⟨(R u56 Z2852 56),(R Z6950 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4338,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5079 u78 78) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2213 43),Z5982,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3325,(R (R Z7321 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,Z7476,(R u1 Z41 1)⟩,⟨Z936,Z4707,Z936,Z936⟩,⟨(R Z1677 u80 80),Z5263,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6450,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R (R Z7775 u30 30) u64 64),(R u65 Z232 65)⟩,⟨Z1132,Z4849,Z1132,Z1132⟩,⟨Z1886,(R Z5436 u26 26),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4140 u26 26) u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1283 91),(R Z4980 u26 26),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2051,(R Z5719 u42 42),Z2051,Z2051⟩,⟨(R u107 Z3042 107),(R Z7005 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4440 u26 26),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1510,(R (R Z5117 u26 26) u78 78),Z1510,Z1510⟩,⟨(R u107 Z2232 107),(R Z6134 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3392,(R (R Z7340 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3653,Z7570,Z88⟩,⟨Z997,(R (R Z4752 u78 78) u84 84),Z997,Z997⟩,⟨Z1772,Z5306,Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z270,Z3879,Z7808,Z270⟩,⟨(R u87 Z1175 87),Z4878,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1949,Z5474,Z1949,Z1949⟩,⟨Z2734,(R Z6820 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z402,(R Z4172 u78 78),Z402,Z402⟩,⟨Z1350,Z5013,Z1350,Z1350⟩,⟨(R u56 Z2068 56),Z5761,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u109 Z3150 109),Z7089,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4517,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,(R Z5150 u78 78),Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R (R Z6238 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3451,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z150,Z3684,Z7647,Z150⟩,⟨(R Z1063 u23 23),Z4776,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1819 107),(R (R Z5347 u26 26) u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R (R Z6597 u30 30) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z4010,Z309,Z309⟩,⟨(R u87 Z1191 87),(R (R Z4915 u42 42) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1983,(R Z5600 u26 26),Z1983,Z1983⟩,⟨(R u56 Z2789 56),(R (R Z6917 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z488,(R (R Z4262 u26 26) u84 84),Z488,Z488⟩,⟨(R u91 Z1407 91),(R Z5046 u42 42),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R Z2100 u120 120),(R Z5806 u42 42),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3260,(R (R Z7295 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z724,(R Z4565 u42 42),Z724,Z724⟩,⟨Z1608,(R (R Z5178 u42 42) u78 78),Z1608,Z1608⟩,⟨(R u45 Z2312 45),(R (R Z6282 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3496,(R (R Z7389 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R Z7444 u30 30),(R u65 Z27 65)⟩,⟨(R Z906 u50 50),(R Z4651 u42 42),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1655,(R Z5237 u26 26),Z1655,Z1655⟩,⟨(R u45 Z2338 45),Z6358,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3769,(R Z7734 u30 30),(R Z192 u84 84)⟩,⟨(R Z1117 u30 30),Z4806,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1873,(R (R Z5391 u42 42) u84 84),Z1873,Z1873⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6715 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z348,(R Z4100 u42 42),Z348,Z348⟩,⟨(R u56 Z1221 56),(R Z4945 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2022,(R (R Z5632 u26 26) u42 42),Z2022,Z2022⟩,⟨(R (R u56 Z2861 56) u64 64),Z6967,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4348 u42 42),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1490 u30 30),(R (R Z5083 u78 78) u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2218 43),Z6002,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3337,(R (R Z7326 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R Z7503 u30 30),(R u1 Z45 1)⟩,⟨(R Z960 u27 27),(R Z4735 u84 84),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6460 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3861,(R Z7782 u30 30),Z244⟩,⟨Z1136,Z4854,Z1136,Z1136⟩,⟨Z1890,Z5455,Z1890,Z1890⟩,⟨(R u49 Z2699 49),Z6779,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4149 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1293 91),(R Z4984 u26 26),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u56 Z2055 56),Z5727,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u60 (R u58 Z3056 58) 60),(R Z7026 u64 64),(R u60 (R u58 Z3056 58) 60),(R u60 (R u58 Z3056 58) 60)⟩⟩,⟨⟨Z599,(R (R Z4445 u26 26) u42 42),Z599,Z599⟩,⟨Z1516,(R (R (R Z5121 u26 26) u42 42) u78 78),Z1516,Z1516⟩,⟨(R u107 Z2237 107),Z6186,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3397,(R (R Z7349 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3660,(R Z7599 u30 30),(R u1 Z101 1)⟩,⟨Z1001,(R Z4758 u78 78),Z1001,Z1001⟩,⟨Z1776,(R Z5318 u84 84),Z1776,Z1776⟩,⟨(R u113 Z2510 113),Z6553,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3883,Z7837,Z285⟩,⟨(R u87 Z1179 87),(R Z4889 u42 42),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1959,Z5481,Z1959,Z1959⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6843,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4211,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1357 u122 122),Z5020,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨Z2079,(R Z5768 u42 42),Z2079,Z2079⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7140 u30 30),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4528,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5157 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u107 Z2275 107),(R (R Z6248 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3456,(R (R Z7371 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3719,(R Z7655 u30 30),Z159⟩,⟨(R u87 Z1071 87),Z4783,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1847,(R Z5365 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6618,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4026 u42 42),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1195 87),Z4922,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1988,(R Z5607 u26 26),Z1988,Z1988⟩,⟨(R u56 Z2795 56),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z500,(R Z4273 u84 84),Z500,Z500⟩,⟨(R u91 Z1411 91),(R (R Z5060 u26 26) u78 78),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5823 u42 42),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3300,(R (R Z7302 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R Z749 u16 16),Z4570,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1612 87),(R (R Z5195 u26 26) u84 84),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2316 109),Z6296,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3503,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R Z7456 u30 30),(R u65 Z31 65)⟩,⟨Z927,(R Z4673 u42 42),Z927,Z927⟩,⟨Z1664,(R (R Z5241 u26 26) u42 42),Z1664,Z1664⟩,⟨(R u109 Z2360 109),Z6374,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,Z7744,(R u1 Z201 1)⟩,⟨Z1124,(R Z4827 u26 26),Z1124,Z1124⟩,⟨Z1877,(R Z5398 u84 84),Z1877,Z1877⟩,⟨(R u56 Z2647 56),(R (R Z6732 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z357,Z4120,Z357,Z357⟩,⟨(R u87 Z1235 87),Z4955,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2041,(R Z5646 u26 26),Z2041,Z2041⟩,⟨(R (R u56 Z2866 56) u64 64),Z6978,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4426 u26 26),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1497,(R Z5092 u78 78),Z1497,Z1497⟩,⟨(R u43 Z2223 43),Z6085,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3357,(R (R Z7332 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z7526,(R u65 Z65 65)⟩,⟨(R u91 Z982 91),Z4741,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1744,Z5278,Z1744,Z1744⟩,⟨Z2478,Z6494,Z2478,Z2478⟩⟩,⟨⟨Z256,Z3866,(R Z7787 u30 30),Z256⟩,⟨Z1140,Z4861,Z1140,Z1140⟩,⟨Z1913,Z5459,Z1913,Z1913⟩,⟨(R u113 Z2713 113),Z6786,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,(R Z4154 u78 78),Z386,Z386⟩,⟨Z1335,Z5002,Z1335,Z1335⟩,⟨(R u56 Z2059 56),(R Z5738 u42 42),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3105,(R (R (R Z7059 u16 16) u30 30) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z614 u80 80),(R Z4449 u26 26),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1550,(R Z5139 u78 78),Z1550,Z1550⟩,⟨(R u107 Z2241 107),Z6202,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3417,(R (R Z7356 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7607,(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4762 u42 42) u78 78),Z1005,Z1005⟩,⟨Z1780,(R Z5322 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R Z6570 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3974,(R Z7845 u64 64),(R Z294 u78 78)⟩,⟨(R u87 Z1183 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1967,(R Z5488 u42 42),Z1967,Z1967⟩,⟨Z2779,(R Z6851 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R Z4229 u42 42),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1390 91),Z5028,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2086,Z5782,Z2086,Z2086⟩,⟨(R Z3234 u64 64),(R (R (R Z7179 u16 16) u30 30) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z676,(R Z4532 u42 42),Z676,Z676⟩,⟨(R u87 Z1600 87),(R Z5164 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2300 45),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3463,(R (R Z7377 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z166,Z3739,Z7663,Z166⟩,⟨Z1093,(R Z4789 u84 84),Z1093,Z1093⟩,⟨Z1856,(R Z5372 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2587 49),Z6654,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,(R Z4052 u78 78),Z331,Z331⟩,⟨(R u87 Z1199 87),Z4928,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1992,(R (R Z5611 u26 26) u42 42),Z1992,Z1992⟩,⟨(R u87 Z2833 87),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4280 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1431 60),(R Z5065 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5842 u42 42),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7310 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4592,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5200 u84 84),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2322 109),Z6312,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3514,Z7405,Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39785 ok39785)
