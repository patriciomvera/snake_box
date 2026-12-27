import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 25636487230) (lf 107763548586026) (lf 57349)) (node (lf 1026915284114751620) (lf 12885426211) (lf 9003083072441500418116) (lf 1026915284114751620)) (node (lf 12953559227) (lf 105563719991326) (lf 12953559227) (lf 12953559227)) (node (lf 680011) (lf 1080987063388209228) (lf 680011) (lf 680011))) (node (node (lf 79791760533807327459983364) (lf 3326259) (lf 134156257230956) (lf 79791760533807327459983364)) (node (lf 25841543503883) (lf 1080987068958376032) (lf 25841543503883) (lf 25841543503883)) (node (lf 1663171) (lf 7600923341861002149928) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1044957720908464176) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394321764486) (lf 3514795) (lf 8560054953404329705510) (lf 927828394321764486)) (node (lf 35737416622121) (lf 7379562399781945344016) (lf 35737416622121) (lf 35737416622121)) (node (lf 1053955576127045770) (lf 983086) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846282987) (lf 7010591485112017682440) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252196339615170568) (lf 107212048367632) (lf 8707709976285125509168) (lf 84628054252196339615170568)) (node (lf 135801968418983) (lf 123155503644696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898621072) (lf 16107044940) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057856721) (lf 8781451897892126474254) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597579) (lf 3293449) (lf 134152230699056) (lf 1597579)) (node (lf 1384489) (lf 15033983072) (lf 1153055660864077932) (lf 1384489)) (node (lf 34638576148511) (lf 8855274911780210950174) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 140751649439752) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001391241) (lf 3473729) (lf 6936741473815424745508) (lf 92919001391241)) (node (lf 33538393350187) (lf 711647909048991760) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302198343) (lf 927836086473179180) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 6789041405042750504968) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3375473) (lf 1153049059096592422) (lf 114908697059465)) (node (lf 91882494649641645491191848) (lf 8855446040869469945872) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12322920481182758518798) (lf 105561169854510) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507057823917) (lf 1153035862943596552) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080595987) (lf 13087522846) (lf 9003074054247129382960) (lf 2080595987)) (node (lf 66524816023593) (lf 900803493458673688) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002018649834406084) (lf 837769594302578742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 1153055654555844622) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1351813) (lf 3424537) (lf 130854232637496) (lf 1351813)) (node (lf 57727112224777) (lf 107214598504502) (lf 57727112224777) (lf 57727112224777)) (node (lf 105565935550622) (lf 8855392005370522796062) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401323098192) (lf 14966734898) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1663115) (lf 3490121) (lf 8781442902787499622436) (lf 1663115)) (node (lf 11879686309) (lf 774698303832293392) (lf 11879686309) (lf 11879686309)) (node (lf 44535120437257) (lf 8855256905078282829868) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 114358336749576) (lf 15503777959) (lf 15503777959))) (node (node (lf 1243006692703223812) (lf 3539321) (lf 1153022671085568042) (lf 1243006692703223812)) (node (lf 1080969475564830864) (lf 756688303369289752) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 44535523123217) (lf 105565330604086) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192058063) (lf 114358739402766) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120958896783508) (lf 1080956280485314600) (lf 8707908139066776682552) (lf 120958896783508)) (node (lf 34638710399027) (lf 92369580261406) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 864793391090106426) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 91270471270436) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 17181425726) (lf 13355786375)) (node (lf 128104984289445) (lf 954873085252239432) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 102265856147496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 950356289404665892) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3424597) (lf 1153024869706203172) (lf 25840603766799)) (node (lf 34637770743847) (lf 105562780467216) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595131529) (lf 94566053675052) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 8560036922513145774088) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268893331) (lf 878285499884830736) (lf 9003074050948594499626) (lf 10268893331)) (node (lf 1499191) (lf 819738698689396760) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298454544) (lf 109964048269376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 6494001589552452780046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 352291) (lf 107215269134382) (lf 9003074060844199149628) (lf 352291)) (node (lf 138001528610995) (lf 7822194193255813709854) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 954868682172563520) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164312) (lf 97867675353126) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248944352) (lf 130853293113386) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 13423108168) (lf 1153049061915164752) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 954876378753957966) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869320014209028) (lf 3178809) (lf 17181868148) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 6198790635077291409424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412128261) (lf 7822320299542938452008) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1062965522885083192) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 3309923) (lf 8560081975002093977638) (lf 44531361898505)) (node (lf 62126769446959) (lf 900799095412162576) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114947140) (lf 927841584031383598) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 8707691939896383438856) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462613) (lf 878307490654584856) (lf 8781505959779352690736) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 7822239225953552613400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 131955220676686) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 7010609502809062080526) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1089541) (lf 3375377) (lf 107764085456946) (lf 1089541)) (node (lf 57727112241189) (lf 1335416) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228341791) (lf 7600923336363444011038) (lf 4228341791) (lf 4228341791)) (node (lf 794717) (lf 14966489108) (lf 794717) (lf 794717))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 8707628904894762926116) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 7379409277394614468624) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503794375) (lf 105564659515436) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 8559928836122088685576) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 3482023) (lf 6936768498711723900970) (lf 14027202705)) (node (lf 132503030833321) (lf 6346391613663047041048) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 109959216431150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957302050988) (lf 1153051256106614792) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1269907) (lf 107212987531294) (lf 1153055656837546032) (lf 1269907)) (node (lf 11511308769138242404392) (lf 1008889885857775640) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 729159) (lf 8855337975369133785142) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 96766955749396) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 107764756545596) (lf 13221798021)) (node (lf 57728185999369) (lf 900825489529700416) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260913) (lf 94569274638376) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345441489) (lf 12751364158) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624500363) (lf 3490125) (lf 6936804524210208047140) (lf 13624500363)) (node (lf 15906250925) (lf 774698305845559312) (lf 15906250925) (lf 15906250925)) (node (lf 99135164195684672269221896) (lf 7600896322462261133356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 134149546344456) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268876947) (lf 3391869) (lf 8707709972986590625834) (lf 10268876947)) (node (lf 11289668611578869858322) (lf 7822176175558769311768) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 116560447045686) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436235982) (lf 134149948997646) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1288063580369010702) (lf 13087637548) (lf 8781713129760258621496) (lf 1288063580369010702)) (node (lf 33539064487963) (lf 756691603917439006) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023635) (lf 927843785873408058) (lf 2023635) (lf 2023635)) (node (lf 991351) (lf 101166076067876) (lf 991351) (lf 991351)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 134153572876356) (lf 11208417415)) (node (lf 101716705222793) (lf 109964249989192) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 113260972589096) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 950373881590972452) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3408215) (lf 8781505953182282924068) (lf 81605370723237347941498886)) (node (lf 61027123585067) (lf 116557896908816) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107668906121) (lf 8855392013067104190508) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 6936741458422261956616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546515) (lf 107212047761424) (lf 8707664940288851722288) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 927825091356901400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858284177) (lf 123158187999296) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312604388730732592) (lf 6789167509130851991566) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1400995) (lf 116561319460910) (lf 8560226103384309628990) (lf 1400995)) (node (lf 7010609527555859234970) (lf 819741997224280094) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901705) (lf 109959216463944) (lf 8120901705) (lf 8120901705)) (node (lf 13872496542763149099064) (lf 107763280150566) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1335429) (lf 141303352131776) (lf 101166881374256) (lf 1335429)) (node (lf 100616656707719) (lf 1597516) (lf 1153052360450097232) (lf 100616656707719)) (node (lf 4362592315) (lf 6863008537417445982238) (lf 4362592315) (lf 4362592315)) (node (lf 1810587) (lf 1080980466855444564) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325703) (lf 3506491) (lf 6936723459416915230756) (lf 92919001325703)) (node (lf 129205167038635) (lf 684626313297985552) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377215173) (lf 1080956277062467624) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 140750642372676) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750792) (lf 3309929) (lf 8560118003799113007142) (lf 10035389090457605750792)) (node (lf 62125695672361) (lf 927820693310636048) (lf 62125695672361) (lf 62125695672361)) (node (lf 12249124504285601153092) (lf 864793387331960878) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194661) (lf 8560136001704948105224) (lf 7584194661) (lf 7584194661))) (node (node (lf 119309428007049) (lf 1008913529116033048) (lf 8560226095687728234544) (lf 119309428007049)) (node (lf 9076653868811560468630) (lf 8855274908481676066840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 14228062292) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419117745) (lf 8560172033800502018062) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 134152364916786) (lf 2483200005)) (node (lf 31338833174537) (lf 878307492667850806) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 7822320294045380313118) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 14161330214) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 6567833613938326896676) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 8855148803294062952464) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486430125394151096454) (lf 116559775957036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 91268592222216) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3342709) (lf 8707655929791062081578) (lf 10134659219)) (node (lf 106114751733905) (lf 6862900447727854010392) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092016033906830) (lf 954876376337989678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 90169483231246) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671579275) (lf 107212987891742) (lf 8560136028093227171896) (lf 10671579275)) (node (lf 106115288604825) (lf 927825094175735832) (lf 106115288604825) (lf 106115288604825)) (node (lf 974931) (lf 927841586850152502) (lf 974931) (lf 974931)) (node (lf 7852679253) (lf 127553281785876) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 134153036005436) (lf 2617319431)) (node (lf 101716705222823) (lf 927848738507571264) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806208975238779568176) (lf 837761893560336424) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942032) (lf 14161576004) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1187973) (lf 3457359) (lf 8707691955289546227748) (lf 1187973)) (node (lf 26941189349415) (lf 9664053264) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 7600959372857044434988) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 6789140484234552836104) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 117108257235077) (lf 3506557) (lf 7674728333653995716650) (lf 117108257235077)) (node (lf 102816619585683) (lf 94568200896536) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395921) (lf 105565599039546) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 6493992582353198022670) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014031999119) (lf 927848737165393964) (lf 8707718990081450033212) (lf 105014031999119)) (node (lf 11584834534455803985946) (lf 8855193846986918133790) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 2023623) (lf 1080966173204283450) (lf 2023623) (lf 2023623)) (node (lf 7986896951) (lf 114360215797796) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13745036271623) (lf 3391789) (lf 130855843250256) (lf 13745036271623)) (node (lf 6789194545579406164104) (lf 131954482479180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151800) (lf 11275272232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 140751649669156) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431687) (lf 3359067) (lf 8781587017975575740452) (lf 113809185431687)) (node (lf 61027123585039) (lf 6863008529720864587792) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262138234951729288) (lf 12482723886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 6789194527430081380360) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12282159239) (lf 13087408144) (lf 8560118009296671146032) (lf 12282159239)) (node (lf 101717107957911) (lf 83570937151512) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353737) (lf 113263120072776) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 6567833601843698991118) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88255274378863047984037892) (lf 13087211566) (lf 9003074061943710777406) (lf 88255274378863047984037892)) (node (lf 9224218816401005428890) (lf 86866519244830) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 8265096218100487585864) (lf 14564368585) (lf 14564368585)) (node (lf 7852630109) (lf 130853024677926) (lf 7852630109) (lf 7852630109))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 114361021104176) (lf 1335431)) (node (lf 1035927981128999074) (lf 14228676692) (lf 1153051262549065832) (lf 1035927981128999074)) (node (lf 35738356146207) (lf 819742001653530654) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728667) (lf 950356287525617672) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454789) (lf 3350935) (lf 1153012775078117412) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 8855121781696298680336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1026930679425286276) (lf 1008898683561574440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 78074452492296) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956873) (lf 3162479) (lf 9002866883166711824422) (lf 9731956873)) (node (lf 35737416572945) (lf 8265069165716397735952) (lf 35737416572945) (lf 35737416572945)) (node (lf 61028197523471) (lf 900825483422728238) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315693645) (lf 7674728314962298044424) (lf 7315693645) (lf 7315693645))) (node (node (lf 7969822186296669536392) (lf 774708756708950046) (lf 8707908134668730171440) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 7600923333064909127704) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 7084387493895012302902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464106941382832) (lf 8781695092272004923406) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10000343173) (lf 3293461) (lf 107764488110136) (lf 10000343173)) (node (lf 26940786647049) (lf 1008913531129298998) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911309471) (lf 1008893184392658974) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 11811840048) (lf 1827023) (lf 1827023))) (node (node (lf 5033517067) (lf 3342663) (lf 7231916400593078714404) (lf 5033517067)) (node (lf 11611234469) (lf 756683907336044560) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874311) (lf 6863008545114027376684) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 101164197019656) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 8707664936990316838954) (lf 7748434236364146507923)) (node (lf 864788446778294416) (lf 7600770210677578252312) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62127843434573) (lf 116556286296110) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 97866064740366) (lf 7449927759) (lf 7449927759))) (node (node (lf 1548443) (lf 900827139132686376) (lf 8707718987882426777656) (lf 1548443)) (node (lf 101717040758936) (lf 8855446045267516456984) (lf 101717040758936) (lf 101717040758936)) (node (lf 974871) (lf 1008906380142968886) (lf 974871) (lf 974871)) (node (lf 134706416615636) (lf 1153022669609173012) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 127556100358206) (lf 4765048839)) (node (lf 128105521160359) (lf 105564055994432) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187618913452080) (lf 927833887449923624) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942187) (lf 16376389748) (lf 942187) (lf 942187))) (node (node (lf 94567664795780) (lf 3211601) (lf 7010609514903689986084) (lf 94567664795780)) (node (lf 26941189316623) (lf 1080943082922688528) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013061) (lf 900814491527741484) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487591464) (lf 8781388844198808289288) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2080579607) (lf 3441023) (lf 1153035865225297962) (lf 2080579607)) (node (lf 1089973376620322978) (lf 7822194189957278826520) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843385361) (lf 116560715481146) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 8560027918612425900046) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 999903581552427150) (lf 1335342) (lf 8707800054874742849596) (lf 999903581552427150)) (node (lf 138001394393267) (lf 6862963501421172195358) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 927847081589702720) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 134151425392676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40133852274697) (lf 3162419) (lf 130857453863016) (lf 40133852274697)) (node (lf 8560118009301034123400) (lf 113260637388878) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 819747499211669544) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1044957720237375526) (lf 1990819) (lf 1990819))) (node (node (lf 711647915559436422) (lf 3408225) (lf 9003074047650059616292) (lf 711647915559436422)) (node (lf 26941189365801) (lf 7379535378184181071888) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302231115) (lf 13825065006) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 7674638242969750470664) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759285257) (lf 107212048007184) (lf 1153022671488221232) (lf 31337759285257)) (node (lf 135802505339063) (lf 109961363914776) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898670280) (lf 13422755912) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363537) (lf 7674638246268285353998) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 774711505958748292) (lf 13087719478) (lf 9002947964452679057476) (lf 774711505958748292)) (node (lf 4094124077) (lf 1080950779504082974) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1080973869785677896) (lf 14564270233) (lf 14564270233)) (node (lf 208914994659388) (lf 97867943788586) (lf 208914994659388) (lf 208914994659388)))))) (node (node (node (node (node (lf 90119) (lf 210014640652350) (lf 114360618450986) (lf 90119)) (node (lf 1368103) (lf 12886237248) (lf 1153055658179723332) (lf 1368103)) (node (lf 12685107373) (lf 109961766567966) (lf 12685107373) (lf 12685107373)) (node (lf 679963) (lf 123153356161100) (lf 679963) (lf 679963))) (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 17181802604) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 123158389522528) (lf 58827831877675) (lf 58827831877675)) (node (lf 1613893) (lf 7822284270745919422504) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1062972119417978928) (lf 7047258181) (lf 7047258181))) (node (node (lf 927828394254614662) (lf 3539297) (lf 6789194543922755797030) (lf 927828394254614662)) (node (lf 26941189333009) (lf 864770298393133072) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535388921925) (lf 837769590141796398) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560988168) (lf 10939990040) (lf 9002857881465015205936) (lf 10330573028832560988168)) (node (lf 105015642742935) (lf 131951596797976) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 983116) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 6936804512115580141582) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335443) (lf 3326217) (lf 17181311024) (lf 1335443)) (node (lf 26940786663461) (lf 16107462768) (lf 1153055660998295662) (lf 26940786663461)) (node (lf 4228341815) (lf 837756400163045406) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 140752454746120) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3506497) (lf 7010528450110397169700) (lf 110511187435657)) (node (lf 59926672416811) (lf 86871082516496) (lf 59926672416811) (lf 59926672416811)) (node (lf 6912860231) (lf 94566053429292) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 6936615357632695353352) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 3408241) (lf 1153055656166457382) (lf 114910844559503)) (node (lf 91882494582086001678942224) (lf 1008885489422041104) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12322920480632667160590) (lf 109956263641134) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131957302051044) (lf 8707908112678497615880) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2080595979) (lf 819744752982736926) (lf 1153051258790969392) (lf 2080595979)) (node (lf 66524816023577) (lf 7822320290746845429784) (lf 66524816023577) (lf 66524816023577)) (node (lf 8117540287063797563540) (lf 7379562420672666271798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 90169885884436) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1613957) (lf 3473689) (lf 134152767569976) (lf 1613957)) (node (lf 31339370061833) (lf 900827140340645946) (lf 31339370061833) (lf 31339370061833)) (node (lf 105015844192414) (lf 954849990474891294) (lf 105015844192414) (lf 105015844192414)) (node (lf 193520556802136) (lf 14161477688) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 11476787339) (lf 3375437) (lf 9002803831672416895012) (lf 11476787339)) (node (lf 130304007577765) (lf 94567664025616) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 819749698234925100) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 7010609518202224869418) (lf 10182981044251920580612)) (node (lf 8855301943827363070096) (lf 92369177608216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62128917192783) (lf 109963377180726) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 127552879132686) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1302559) (lf 107213658980392) (lf 8781695115361749106744) (lf 1302559)) (node (lf 34638710399019) (lf 6715371534432717832222) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 900822188109135930) (lf 2023641) (lf 2023641)) (node (lf 16443539668) (lf 93469494558756) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 114362363281476) (lf 10134610055)) (node (lf 101716168319113) (lf 1008916280780783688) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744825) (lf 105564391079976) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 1004399484933111844) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3473749) (lf 7674701308757696561188) (lf 43432789811215)) (node (lf 25841409253391) (lf 109960827043856) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 8265069181109560524844) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388457) (lf 8781397851398063046664) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671562903) (lf 878288798419763216) (lf 1153051258388316202) (lf 10671562903)) (node (lf 34638441930803) (lf 837753097467314200) (lf 34638441930803) (lf 34638441930803)) (node (lf 101553901350691461164236816) (lf 12885524544) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 6936723447322287325198) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 417827) (lf 109964249595950) (lf 1153051259596275772) (lf 417827)) (node (lf 105015911211163) (lf 8855211861385427648542) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 927851479636213832) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164280) (lf 101166210285606) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1106053) (lf 17248944320) (lf 134151828045866) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 13423370312) (lf 8781713142954398154832) (lf 88859811084653856798556166)) (node (lf 35738356244535) (lf 123155906297886) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 8855446074954330406990) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432583) (lf 3277113) (lf 6272640672762163413028) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 684626311284719632) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681079912863791333380) (lf 900812292504485928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1062972120223285308) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398543) (lf 3178857) (lf 8781442903887011250214) (lf 44533509398543)) (node (lf 62125695688721) (lf 8265042144118633463824) (lf 62125695688721) (lf 62125695688721)) (node (lf 12249052440094493458500) (lf 954863182198259758) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9224444023324234301610) (lf 8781478916191355863048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094462601) (lf 900827138058944536) (lf 9002866888664269963312) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 8264961083723387158552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 13825409102) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 8560136005003482988558) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1409359877) (lf 3408145) (lf 114361155321906) (lf 1409359877)) (node (lf 31339370061863) (lf 983107) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638307647519) (lf 7822284265248361283614) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 11006533668) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 8781415881189735350308) (lf 7379382255801213173892)) (node (lf 33538393350181) (lf 711647911062257680) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512007) (lf 109962706092076) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 8781289765007005958152) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559497) (lf 3506545) (lf 7010555475006696325162) (lf 114910844559497)) (node (lf 106114751766673) (lf 711652307095502872) (lf 106114751766673) (lf 106114751766673)) (node (lf 8191291231262545068174) (lf 116553870311470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307833233580) (lf 1153052355618258952) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1269899) (lf 954870333990141982) (lf 1153035865762168882) (lf 1269899)) (node (lf 106115288719529) (lf 1080947480969445400) (lf 106115288719529) (lf 106115288719529)) (node (lf 974937) (lf 900819989085880374) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 97866467393556) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1105927) (lf 3408159) (lf 114361826410556) (lf 1105927)) (node (lf 97318121824421) (lf 900827140743299136) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356228145) (lf 774711502937882664) (lf 35738356228145) (lf 35738356228145)) (node (lf 9445746397716005191888) (lf 14161526846) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1187979) (lf 3359055) (lf 7010591500505180471332) (lf 1187979)) (node (lf 12684992677) (lf 7600833256674315042832) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485877768) (lf 8855274919476792344620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 17180983304) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295408787) (lf 3416479) (lf 1153024870108856362) (lf 14295408787)) (node (lf 11289920815357227327522) (lf 8855193843688383250456) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843418185) (lf 123157516910646) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407344877774) (lf 17181032462) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1288063580368977934) (lf 819749701120606252) (lf 9003074058645175894072) (lf 1288063580368977934)) (node (lf 34638576115755) (lf 7600815249972386922526) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 8855392020763685584954) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 103365099356196) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 17181474884) (lf 13356032135)) (node (lf 128105521225897) (lf 113262784528460) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728433) (lf 116559507521576) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 1044957720103157796) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3424599) (lf 9002866882067200196644) (lf 87420906365067)) (node (lf 61026049810447) (lf 123154966773776) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769540) (lf 954857687056285740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 7010528434717234380808) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12282159251) (lf 9663963152) (lf 9002812845468741419056) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 954846689523777560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353743) (lf 131954281152576) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 6936741461720796839950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1466531) (lf 131952334995502) (lf 8707800055974254477374) (lf 1466531)) (node (lf 9224227824150620029098) (lf 837756396002197534) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 8265069196502723313736) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 114360350015526) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 103365904662576) (lf 1597573)) (node (lf 127004935774343) (lf 13825761358) (lf 1153055658985029712) (lf 127004935774343)) (node (lf 35738356211759) (lf 7084369466302363254814) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056415) (lf 9127485448) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370119) (lf 3178813) (lf 7674593222366639472676) (lf 110511187370119)) (node (lf 837764100167843978) (lf 7600743184681767469072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117111478853765) (lf 92367030419496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1062977069569114216) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023082331250702) (lf 3342697) (lf 1153022670817132582) (lf 1225023082331250702)) (node (lf 35737416605713) (lf 1008885487811264528) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249124504285802504260) (lf 102259682132014) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7584194637) (lf 8560145008904202862600) (lf 7584194637) (lf 7584194637))) (node (node (lf 828746454143238280) (lf 1080971123154092056) (lf 8707800048277673082928) (lf 828746454143238280)) (node (lf 1515577) (lf 837753101628162072) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014896) (lf 9002893891570336563214) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 17181327410) (lf 4630683653)) (node (lf 57728185999399) (lf 107214598144054) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405495) (lf 8265042151815214858270) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 14966636582) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 6789194542823244169252) (lf 7379454317793767399556)) (node (lf 11068316686594672508964) (lf 711647914015047696) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1646665) (lf 123156845821996) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 93467615510536) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403094675) (lf 3252619) (lf 9002803834970951778346) (lf 10403094675)) (node (lf 132504104607913) (lf 7084261376612771282968) (lf 132504104607913) (lf 132504104607913)) (node (lf 1712209) (lf 113257751363630) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 91268994875406) (lf 7584210991) (lf 7584210991))) (node (node (lf 12550660251) (lf 107213658374184) (lf 8707709980683172020280) (lf 12550660251)) (node (lf 864792845495894168) (lf 8265096191712208519192) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679959) (lf 8265096208204882935862) (lf 679959) (lf 679959)) (node (lf 8121131093) (lf 129752305074196) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 17181409340) (lf 4764803079)) (node (lf 97318121824393) (lf 954870336271843392) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047702584) (lf 864783491727212584) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564909264) (lf 15839420524) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11611021445) (lf 3490127) (lf 8781478931584518651940) (lf 11611021445)) (node (lf 34637904994347) (lf 819734300642885648) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035271) (lf 7822320301741961707564) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 6936714436824497684488) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14295408773) (lf 3359103) (lf 8560172049193664806954) (lf 14295408773)) (node (lf 133603213631667) (lf 6862963498122637312024) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418129) (lf 109963645616186) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 6789140487533087719438) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999886538786652302) (lf 1080958479508570156) (lf 9002866895261339729980) (lf 999886538786652302)) (node (lf 105016045559987) (lf 756691606870229022) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 900825483691229248) (lf 1630359) (lf 1630359)) (node (lf 974951) (lf 127554355527716) (lf 974951) (lf 974951)))) (node (node (node (lf 40133315338247) (lf 3457327) (lf 134154378182736) (lf 40133315338247)) (node (lf 8560118009301034123428) (lf 10939727948) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151792) (lf 6863008542915004121128) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 140752454975524) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3391835) (lf 8707908128071660404772) (lf 113810124972175)) (node (lf 91277957943850287122169894) (lf 8264961079325340647440) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262142083443769480) (lf 12885426222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 6936768480020026228744) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 878301992559493136) (lf 8707691961886615994416) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 100065759117336) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085524113) (lf 116561655005256) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363561) (lf 6789194530728616263694) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10773348921001831055364) (lf 12214255651) (lf 9003083069142965534782) (lf 10773348921001831055364)) (node (lf 1548349) (lf 927828389891784734) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 8855392028460266979400) (lf 14564368537) (lf 14564368537)) (node (lf 7852630077) (lf 134151559610406) (lf 7852630077) (lf 7852630077))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 127555160834096) (lf 1597575)) (node (lf 1035920284480454790) (lf 15033172003) (lf 1153052362060709992) (lf 1035920284480454790)) (node (lf 4362592303) (lf 7084387480700872769566) (lf 4362592303) (lf 4362592303)) (node (lf 2056395) (lf 1004399483054063624) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325701) (lf 3375425) (lf 6494019616045590200356) (lf 92919001325701)) (node (lf 1053944578863022218) (lf 684626316250775568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670170696942895236) (lf 1080956277599633448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 6051171642093026263048) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879456911) (lf 3211631) (lf 8560226090190170095654) (lf 11879456911)) (node (lf 62125695639569) (lf 8855364976076177129488) (lf 62125695639569) (lf 62125695639569)) (node (lf 12322920481182758551622) (lf 105558217064494) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315497005) (lf 9002893888271801679880) (lf 7315497005) (lf 7315497005))) (node (node (lf 972878684850667656) (lf 10603487262) (lf 8781695110963702595632) (lf 972878684850667656)) (node (lf 66524279136297) (lf 7822284261949826400280) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311307415701) (lf 7379535399074901999670) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818463007429755056) (lf 9003056021156922195982) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11074084997) (lf 3326229) (lf 114361557975096) (lf 11074084997)) (node (lf 57727649128485) (lf 1080963977066709046) (lf 57727649128485) (lf 57727649128485)) (node (lf 105565935583414) (lf 86869472280606) (lf 105565935583414) (lf 105565935583414)) (node (lf 1826975) (lf 14161412144) (lf 1826975) (lf 1826975))) (node (node (lf 1171595) (lf 3408201) (lf 7674638258362913259556) (lf 1171595)) (node (lf 130303739125925) (lf 7600815242275805528080) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 7379517379178834346028) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 103363220307976) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3449251) (lf 6936804527508742930474) (lf 1220629)) (node (lf 1080969475564863656) (lf 8264852997332330070040) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 44535523155985) (lf 123153356161070) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 103363622961166) (lf 7449731119) (lf 7449731119))) (node (node (lf 1548437) (lf 107213658619944) (lf 9002866893062316474424) (lf 1548437)) (node (lf 864792845495894168) (lf 1008889887468552216) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12618104419557378146326) (lf 864793388137316410) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443654372) (lf 9002866873271107174420) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 129755123646526) (lf 9597689991)) (node (lf 128104447402121) (lf 107215269593152) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421881) (lf 1008898681950552104) (lf 106115691421881) (lf 106115691421881)) (node (lf 942147) (lf 2097363) (lf 942147) (lf 942147))) (node (node (lf 1171471) (lf 3244369) (lf 7674692301558441803812) (lf 1171471)) (node (lf 61026184060967) (lf 79172890640400) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 927836086473424940) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 1153011673687425032) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3691192343) (lf 3473791) (lf 8707908131370195288106) (lf 3691192343)) (node (lf 1089971177395601554) (lf 8855211858086892765208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192721) (lf 123157785346106) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 8707601871202370748430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140077751713934) (lf 548910) (lf 1153035866433257532) (lf 8191210140077751713934)) (node (lf 103916399583387) (lf 7379472335485979164702) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288981) (lf 1008911876090331200) (lf 6510288981) (lf 6510288981)) (node (lf 135805928259766) (lf 17181212708) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 40134926016521) (lf 3195187) (lf 134155988795496) (lf 40134926016521)) (node (lf 8560118009301034107016) (lf 1008922877850550356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 581699) (lf 8855274917277769089064) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1004403883784994864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 1153051257985663012) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 837748700628860944) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181295691) (lf 14227767342) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 8560081958509419560968) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428896601853558792) (lf 1008913528579162128) (lf 7010609521500759752752) (lf 10330428896601853558792)) (node (lf 101717107859607) (lf 10201169944) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322158224) (lf 13825065036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419363505) (lf 8560081961807954444302) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1026915284316102818) (lf 12482723875) (lf 1153035866970128452) (lf 1026915284316102818)) (node (lf 4362575917) (lf 86869472034846) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627771322520) (lf 1008919572671742028) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 208914457788476) (lf 101166478721066) (lf 208914457788476) (lf 208914457788476)))))) (node (node (node (node (node (lf 155655) (lf 210014640652350) (lf 127554758180906) (lf 155655)) (node (lf 30239724216359) (lf 12885450816) (lf 8707908152260916215888) (lf 30239724216359)) (node (lf 12953559213) (lf 10603823134) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 131949449314380) (lf 614427) (lf 614427))) (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 134156391448686) (lf 79791760605869319544422404)) (node (lf 32438747488267) (lf 131954482544752) (lf 32438747488267) (lf 32438747488267)) (node (lf 46734412161093) (lf 864783495485456424) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 140751649783858) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3162467) (lf 6936768496512700645414) (lf 1187857)) (node (lf 62125695688745) (lf 7600923328666862616592) (lf 62125695688745) (lf 62125695688745)) (node (lf 59928551710789) (lf 864791188308672558) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 7674674271766769500168) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560971784) (lf 13087473688) (lf 1153024870511509552) (lf 10330573028832560971784)) (node (lf 135802505322663) (lf 10201530392) (lf 135802505322663) (lf 135802505322663)) (node (lf 942163) (lf 116562057658446) (lf 942163) (lf 942163)) (node (lf 141303419347153) (lf 8781478919489890746382) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1597587) (lf 3293455) (lf 103366038880306) (lf 1597587)) (node (lf 31338833174565) (lf 16107724912) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576082975) (lf 7379562407478526738462) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321749) (lf 950349690858405902) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261177481) (lf 3522881) (lf 7674611236765148987428) (lf 110512261177481)) (node (lf 33538124898341) (lf 6715326490739862650896) (lf 33538124898341) (lf 33538124898341)) (node (lf 98531217785703672605851654) (lf 100067101294636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 7010402333927667777544) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879456905) (lf 3441009) (lf 6567833617236861780010) (lf 11879456905)) (node (lf 106114751766697) (lf 1080943083460100112) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858300559) (lf 927851479636181038) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152620) (lf 8781695088973470040072) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3959676955) (lf 878301993499017246) (lf 9003083061446384140336) (lf 3959676955)) (node (lf 66524279021593) (lf 8855337958876459368472) (lf 66524279021593) (lf 66524279021593)) (node (lf 9003002018649834406036) (lf 7600923349557583544374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 91269397528596) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 17181376568) (lf 11074183301)) (node (lf 57728186064937) (lf 954870335869190202) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581121) (lf 1008893186003435550) (lf 1581121) (lf 1581121)) (node (lf 193520556802128) (lf 14161510460) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13624270987) (lf 3391821) (lf 1153018272636338212) (lf 13624270987)) (node (lf 12685025453) (lf 6715389541134645952528) (lf 12685025453) (lf 12685025453)) (node (lf 57729796874249) (lf 7379535393577343860780) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 129751499767816) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1243039678052057092) (lf 3219847) (lf 7674692304856976687146) (lf 1243039678052057092)) (node (lf 1466419) (lf 7379454317788934766616) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 12214435894) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957436268774) (lf 129751902421006) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1288046537603203086) (lf 94568939110444) (lf 9003056044246666379320) (lf 1288046537603203086)) (node (lf 34638710399003) (lf 7084306415907579953182) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777815) (lf 1008908577555447866) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 96768029491236) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 127556503011396) (lf 11208351879)) (node (lf 128105521160357) (lf 1080973872671359048) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 109962437656616) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1004403882979688484) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3490133) (lf 8560145024297365651492) (lf 43433863553039)) (node (lf 61026049810471) (lf 9664299024) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 8855364991469339918380) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108474212521) (lf 1153012773199069192) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893319) (lf 774708755769425936) (lf 9003083058147849257002) (lf 10268893319)) (node (lf 31339772796967) (lf 900803493190025240) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 113262583201856) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 8781397854696597929998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1351843) (lf 113262784528430) (lf 1153055657642852412) (lf 1351843)) (node (lf 138001528610987) (lf 774706005379743774) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 1008916274136842312) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466033208) (lf 103365233573926) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1138821) (lf 17248813248) (lf 17181261866) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 622627) (lf 9003074071839315427408) (lf 88859811120682653817520134)) (node (lf 35738356244527) (lf 131951999451166) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810635) (lf 1080977168320561230) (lf 1810635) (lf 1810635))) (node (node (lf 92918464454791) (lf 3359035) (lf 6494001601647080685604) (lf 92918464454791)) (node (lf 90068884532267569981440010) (lf 83572547584016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115941660810297348) (lf 954855485617045544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1098994320306765886) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398537) (lf 3211625) (lf 1153018272770555942) (lf 44533509398537)) (node (lf 35737416605737) (lf 8855337954478412857360) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249124497688531386436) (lf 1008906378532012078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 9002839845076273135624) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 107212584878104) (lf 1153025970023153712) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 819738703118647320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 123159530176596) (lf 1728659) (lf 1728659)) (node (lf 141303419314353) (lf 8707709957593427836942) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 2483101701) (lf 3440913) (lf 129754318340146) (lf 2483101701)) (node (lf 26940786663433) (lf 1597560) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309039) (lf 864777997927317534) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 14161313828) (lf 761941) (lf 761941))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 9002776810074652622884) (lf 7379454313395251101828)) (node (lf 59926672416805) (lf 7600770206279531741200) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503843527) (lf 11543347244) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 81372987424776) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256136) (lf 3178869) (lf 7674638261661448142890) (lf 936845489248256136)) (node (lf 132504104607917) (lf 86871619387416) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297806) (lf 123151745384494) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957302001836) (lf 1153055654153191432) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1532059) (lf 1008913529518686238) (lf 8707908135768241799218) (lf 1532059)) (node (lf 106115288719513) (lf 83570937397272) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 100063611813942) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 107762072190996) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 127555966140476) (lf 1006706695)) (node (lf 101716168335525) (lf 107215269232704) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738222010417) (lf 11274666024) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714764496) (lf 14966833214) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11611021451) (lf 3408207) (lf 7674674287159932289060) (lf 11611021451)) (node (lf 15906218149) (lf 8855211853688846254096) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485861384) (lf 837764096744439852) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 6125057697579801018376) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268876933) (lf 3441021) (lf 8707718980185845383210) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 756688308335345688) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535388905489) (lf 131953610063926) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 10551816850382935736334) (lf 107213927055404) (lf 1153051259327840312) (lf 10551816850382935736334)) (node (lf 32439015923739) (lf 7822176178857304195102) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023647) (lf 954865383637680186) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 104464611000356) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 127557308317776) (lf 7305658333200028598407)) (node (lf 128104984289417) (lf 116561319460940) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 123156577386536) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 1062972118612672548) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3473751) (lf 8560172045895129923620) (lf 113809185431691)) (node (lf 34637770711055) (lf 131951059927056) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 1080958476622889004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 8560054936911655288840) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671546503) (lf 10939924496) (lf 6936804530807277813808) (lf 10671546503)) (node (lf 105015777091763) (lf 1008889885857529880) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573265) (lf 12885884992) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363565) (lf 8560054940210190172174) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1351717) (lf 131954482479150) (lf 8707908142365311565886) (lf 1351717)) (node (lf 9224227824150620029082) (lf 864777994169073694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 8855365006862502707272) (lf 8120901657) (lf 8120901657)) (node (lf 16846250171) (lf 127554489745446) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 104465416306736) (lf 1138823)) (node (lf 127005875298439) (lf 13826023502) (lf 8781713156148537688168) (lf 127005875298439)) (node (lf 35738356211743) (lf 7822239229252087496734) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 14161084424) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111943) (lf 3244349) (lf 8560036937906308562980) (lf 110512261111943)) (node (lf 1053944578930204834) (lf 7822104113566684741648) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1026937276696404162) (lf 8265096200508301541416) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 140753059340392) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3178861) (lf 7010609516003201613862) (lf 10035389090457605750792)) (node (lf 62126769446957) (lf 1080943082922934288) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 927843783054671918) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 8781505937789120135176) (lf 7584194605) (lf 7584194605))) (node (node (lf 972861642219094152) (lf 89620399194136) (lf 8781587024572645507120) (lf 972861642219094152)) (node (lf 35737953558553) (lf 7379562404179991855128) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 15033368672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8892402629997261095088) (lf 8560226076996030562318) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630814725) (lf 3227925) (lf 103366441533496) (lf 4630814725)) (node (lf 57727112241161) (lf 954863187500105782) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405471) (lf 8855337962174994251806) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 14161362986) (lf 1810645) (lf 1810645))) (node (node (lf 1138699) (lf 3162439) (lf 6936768495413189017636) (lf 1138699)) (node (lf 97318390292645) (lf 92368640737296) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 131952938975276) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 96766150443016) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3375481) (lf 1153018273038991402) (lf 12013707411)) (node (lf 132503030800529) (lf 7379409281792660979736) (lf 132503030800529) (lf 132503030800529)) (node (lf 44535523156041) (lf 1008922871206674478) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 93468018163726) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269909) (lf 11275624488) (lf 7231979461982978293816) (lf 1269909)) (node (lf 105565532897448) (lf 8855392002071987912728) (lf 105565532897448) (lf 105565532897448)) (node (lf 974919) (lf 8855392018564662329398) (lf 974919) (lf 974919)) (node (lf 7852564565) (lf 130851816718356) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 107764890763326) (lf 2617368583)) (node (lf 128104984289447) (lf 1008913531800387648) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702576) (lf 900812289283047464) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 15839518828) (lf 843877) (lf 843877))) (node (node (lf 1417361) (lf 3539279) (lf 9002839860469435924516) (lf 1417361)) (node (lf 26941189349391) (lf 864770297587679248) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614601) (lf 8265042159511796252716) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 7010501413119470108680) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 954846693886673028) (lf 3383707) (lf 8560226092389193351210) (lf 954846693886673028)) (node (lf 133602945163411) (lf 7379472332187444281368) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192777) (lf 12482871354) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 7010501416418004992014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581552459926) (lf 1080971124496269356) (lf 1153029269363392572) (lf 999903581552459926)) (node (lf 105016045559979) (lf 94568603549726) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 7822320312737077985344) (lf 2023575) (lf 2023575)) (node (lf 974903) (lf 129753378816036) (lf 974903) (lf 974903)))) (node (node (node (lf 13745036271621) (lf 3211569) (lf 17181573200) (lf 13745036271621)) (node (lf 8560081976655523119240) (lf 13087211596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231119024) (lf 819747496258879528) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 1004399485067329574) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955787) (lf 3318163) (lf 8781695104366632828964) (lf 113810124955787)) (node (lf 91277957943850287122137102) (lf 8855256889685120040976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443753096) (lf 13422362670) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 7010555456314998652936) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 878307490117713936) (lf 8781478938181588418608) (lf 1253401)) (node (lf 105015777091751) (lf 102264782405656) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178546321) (lf 123158724870216) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 6936768483318561112078) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773348923200854310916) (lf 12215148598) (lf 1153055657777070142) (lf 10773348923200854310916)) (node (lf 35738222026797) (lf 954849988058660894) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 954873080219074632) (lf 15101272265) (lf 15101272265)) (node (lf 208914994790492) (lf 17181229094) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 129754184122416) (lf 1204363)) (node (lf 8486322021408760414342) (lf 15033720928) (lf 1153055660595642472) (lf 8486322021408760414342)) (node (lf 4362592287) (lf 837756397210255390) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1004403881100640264) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370117) (lf 3408193) (lf 6567806592340562624548) (lf 110511187370117)) (node (lf 1417261) (lf 6198817656675055681552) (lf 1417261) (lf 1417261)) (node (lf 1026937276495052932) (lf 11543101484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 6272532570977943535624) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026940559) (lf 3285391) (lf 8707908129171172032550) (lf 14026940559)) (node (lf 62126769446929) (lf 927820696129224720) (lf 62126769446929) (lf 62126769446929)) (node (lf 12322785372643846045710) (lf 927847081589604398) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 110016382146554406048989228) (lf 1153029265873731592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 972878684850651272) (lf 10940039198) (lf 1153049059767681072) (lf 972878684850651272)) (node (lf 66524279136281) (lf 8855301930079440338968) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704738771093) (lf 7822257256844736544822) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 1153049057485979662) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 3375385) (lf 127555697705016) (lf 13221568645)) (node (lf 31338833158153) (lf 1080971125167358006) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144299327646) (lf 927828392710619166) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 14966718512) (lf 1843297) (lf 1843297))) (node (node (lf 1269899) (lf 3424585) (lf 8560081973902582349860) (lf 1269899)) (node (lf 15906218155) (lf 7822176171160722800656) (lf 15906218155) (lf 15906218155)) (node (lf 57729259986953) (lf 7600878308063751618604) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 104462731952136) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074131) (lf 3473785) (lf 8560118005998136262698) (lf 46730922074131)) (node (lf 1080961228892078224) (lf 8855148807692109463576) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53331750412361) (lf 131949449314350) (lf 53331750412361) (lf 53331750412361)) (node (lf 110620845065368920025317422) (lf 104463134605326) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1810581) (lf 954870334661230632) (lf 1153029269094957112) (lf 1810581)) (node (lf 105565532782744) (lf 1080947481506611224) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777875) (lf 7600923351756606799930) (lf 1777875) (lf 1777875)) (node (lf 16443654356) (lf 8707800032884510294036) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 130854635290686) (lf 10134560903)) (node (lf 101716705222821) (lf 109964249628744) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421873) (lf 92367030173736) (lf 106115691421873) (lf 106115691421873)) (node (lf 106994141370981130044981282) (lf 2097375) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204107) (lf 3375445) (lf 8560136017098110894116) (lf 17043571204107)) (node (lf 61027123601455) (lf 100065222246416) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912455598217) (lf 1008900880974053420) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 6494001586253917896712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080563219) (lf 3506559) (lf 8781695107665167712298) (lf 2080563219)) (node (lf 1089973376418857106) (lf 774702706844860440) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 101553901350691461298487368) (lf 131953878499386) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722695729) (lf 8781388847497343172622) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 303139) (lf 1597486) (lf 8707908141265799938108) (lf 303139)) (node (lf 138001394393259) (lf 774706002426953758) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 105561169952832) (lf 5973385289) (lf 5973385289)) (node (lf 66528440295481) (lf 93469628776486) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 17181769832) (lf 40134926082057)) (node (lf 1400875) (lf 1080980471888609364) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 837761897721184296) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1004406082808283184) (lf 1876069) (lf 1876069))) (node (node (lf 927820697673220230) (lf 3473761) (lf 6494019617145101828134) (lf 927820697673220230)) (node (lf 26941189365777) (lf 8264979093723850162192) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772278987) (lf 15033172014) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 8707655911099364409352) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573011789929414664) (lf 1080971122617221136) (lf 7674692308155511570480) (lf 10330573011789929414664)) (node (lf 135802102669479) (lf 113259898847256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080978823360086160) (lf 14227767372) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507191877809) (lf 8707655914397899292686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8412490009117514285188) (lf 12483584058) (lf 8707908145663846449220) (lf 8412490009117514285188)) (node (lf 1423172670715281452) (lf 100066161770526) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761931) (lf 1080977167783411788) (lf 761931) (lf 761931)) (node (lf 25636552814) (lf 103365502009386) (lf 25636552814) (lf 25636552814)))))) (node (node (node (node (node (lf 155659) (lf 141303419248833) (lf 129753781469226) (lf 155659)) (node (lf 56628540203047) (lf 13087801408) (lf 8781695128555888640080) (lf 56628540203047)) (node (lf 105565801365676) (lf 113260301500446) (lf 105565801365676) (lf 105565801365676)) (node (lf 1558296054108602394) (lf 8855392031758801862734) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 79791760605869320014209030) (lf 3506487) (lf 17181818990) (lf 79791760605869320014209030)) (node (lf 90068884532267570048622626) (lf 5829855753602429288464) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 55531042086981) (lf 900812289551695912) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1044957721445335096) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854089) (lf 3195235) (lf 7674638259462424887334) (lf 26939175854089)) (node (lf 35737416622097) (lf 864770301345923088) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928820162629) (lf 100060658843694) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122774184073) (lf 878301993096364056) (lf 8707718983484380266544) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 819738700165857304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745107) (lf 123159127523406) (lf 1745107) (lf 1745107)) (node (lf 141303419347121) (lf 1153022669206519822) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 104465550524466) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 983075) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341807) (lf 864777994974527518) (lf 4228341807) (lf 4228341807)) (node (lf 6510321741) (lf 14161182740) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261243017) (lf 3547567) (lf 8560054952304818077732) (lf 110512261243017)) (node (lf 59926403964965) (lf 7084261372214724771856) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893181639) (lf 102266124582956) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 7674485120582419595272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14026940553) (lf 3457393) (lf 6789194546121779052586) (lf 14026940553)) (node (lf 97318390276241) (lf 6198817661073102192664) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405666967695) (lf 954873077803057198) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 1153049057083326472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1302683) (lf 900827138461597726) (lf 1153052358302613552) (lf 1302683)) (node (lf 11511056563710617518104) (lf 900803496411463704) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002017000365523092) (lf 7822320307239519846454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846348531) (lf 93468420816916) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13221666949) (lf 3522841) (lf 104466221613116) (lf 13221666949)) (node (lf 57727649128457) (lf 1008913531397734458) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356260921) (lf 1080950780041494558) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556769360) (lf 14966816828) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 11476885643) (lf 3457357) (lf 8707664933691781955620) (lf 11476885643)) (node (lf 130304812916909) (lf 6862963493724590800912) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135754527527676485877828) (lf 837764093791649836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 130851011411976) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1243039678253408260) (lf 3375485) (lf 8560136020396645777450) (lf 1243039678253408260)) (node (lf 63225610002451) (lf 756688305382555672) (lf 63225610002451) (lf 63225610002451)) (node (lf 62127843434513) (lf 113261912113206) (lf 62127843434513) (lf 62127843434513)) (node (lf 131957436268750) (lf 130851414065166) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1288063580369010710) (lf 11544059948) (lf 1153049060304551992) (lf 1288063580369010710)) (node (lf 33539064487979) (lf 7379454321087469649950) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 1080966172667117626) (lf 1728711) (lf 1728711)) (node (lf 8121147507) (lf 97867541135396) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 129755526299716) (lf 13355835527)) (node (lf 128104447385737) (lf 1080973874818842696) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171377) (lf 11274911784) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 1004406082002976804) (lf 1876131) (lf 1876131))) (node (node (lf 43433863667727) (lf 3359063) (lf 8707718976887310499876) (lf 43433863667727)) (node (lf 34637770743823) (lf 113259361976336) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107132035209) (lf 927836089292013612) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 6494019600652427411464) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282175639) (lf 878296495001272336) (lf 1153055656434892842) (lf 12282175639)) (node (lf 34638441930791) (lf 83567984361496) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 116561118134336) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 6494019603950962294798) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1368227) (lf 116559171977262) (lf 8707746012778725933118) (lf 1368227)) (node (lf 138001260109995) (lf 10603577374) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 1080973869248512072) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543862660726840) (lf 104464745218086) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1204357) (lf 141303352131776) (lf 97868346441776) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1335372) (lf 1153051260938453072) (lf 88859811120685952352403462)) (node (lf 35738356244511) (lf 10604183582) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 1008922872817385556) (lf 2056413) (lf 2056413))) (node (node (lf 110510650499207) (lf 3391803) (lf 6789149506826970382372) (lf 110510650499207)) (node (lf 102815948431499) (lf 7379382255796850196496) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681115943859833552900) (lf 1008898681950797864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1099000917376532542) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080250851336) (lf 3228009) (lf 7010591501604692099110) (lf 1225023080250851336)) (node (lf 26941055115281) (lf 900799098364952592) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249124504285802504266) (lf 100063611633710) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742797) (lf 1153022668803866632) (lf 7315742797) (lf 7315742797))) (node (node (lf 119309428007061) (lf 954870333587488792) (lf 1153029268558086192) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 837753098675372056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 9002866869972572291086) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 130853829984306) (lf 4630585349)) (node (lf 57727649128487) (lf 878304194132918326) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309023) (lf 900806791993557022) (lf 4228309023) (lf 4228309023)) (node (lf 761933) (lf 14966620196) (lf 761933) (lf 761933))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 1153014974101405732) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 8264852992934283558928) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165191) (lf 113261241024556) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 90169080578056) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3277173) (lf 8560081977201117233194) (lf 3422724115)) (node (lf 132503030833297) (lf 6715326495137909162008) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125265038) (lf 8053686318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 1080971123556745246) (lf 7010609525898806263864) (lf 10671579283)) (node (lf 101717107875993) (lf 7822347312344609701912) (lf 101717107875993) (lf 101717107875993)) (node (lf 680007) (lf 8265069186607118663734) (lf 680007) (lf 680007)) (node (lf 8121131123) (lf 114359142055956) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 129754989428796) (lf 1543577607)) (node (lf 92919941079177) (lf 927847087293972544) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238779568176) (lf 819747494782418984) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942040) (lf 13154017348) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1417355) (lf 3440975) (lf 8560118002699601379364) (lf 1417355)) (node (lf 8707709976289488486564) (lf 774698308798349328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 900814488574951468) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 6493992579054663139336) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295441557) (lf 3473789) (lf 9002866885365735079978) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 774702701878804504) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192781) (lf 12214796342) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 6272631653468280750094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014032031887) (lf 927836092177694764) (lf 1153055657374416952) (lf 105014032031887)) (node (lf 11584834534455804051482) (lf 8264898036627138740254) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1826967) (lf 1008908579166224442) (lf 1826967) (lf 1826967)) (node (lf 974963) (lf 107763145932836) (lf 974963) (lf 974963)))) (node (node (node (lf 1122313) (lf 3309867) (lf 129756331606096) (lf 1122313)) (node (lf 128105521160329) (lf 123158389325900) (lf 128105521160329) (lf 128105521160329)) (node (lf 869299194305118384) (lf 131952670539816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1071972720797663268) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 3490135) (lf 8560226089090658467876) (lf 87420906365063)) (node (lf 61026049777679) (lf 9664659472) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 12214255662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110232232) (lf 8781415865796572561416) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12282224791) (lf 9664225296) (lf 7010591507102250238000) (lf 12282224791)) (node (lf 101717107957927) (lf 1080947480969199640) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595473) (lf 13422395464) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 8707628892800135020558) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10773348923201055662114) (lf 10939727918) (lf 9003056047545201262654) (lf 10773348923201055662114)) (node (lf 9224227824150619963546) (lf 900806791724908574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272277) (lf 927851482454802504) (lf 15101272277) (lf 15101272277)) (node (lf 138004951548090) (lf 129753513033766) (lf 138004951548090) (lf 138004951548090))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 107763951239216) (lf 1204359)) (node (lf 819747502366670982) (lf 14228414548) (lf 9003074085033454960744) (lf 819747502366670982)) (node (lf 4362592311) (lf 8264961087021922041886) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1004392885984198664) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432581) (lf 3277117) (lf 8781397866791225835556) (lf 84122371432581)) (node (lf 1053936882281627786) (lf 8264825971336519286800) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 954873085387358340) (lf 954855488033030184) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 140753059438696) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023082331250696) (lf 3244397) (lf 8560145025396877279270) (lf 1225023082331250696)) (node (lf 62125695672337) (lf 79172890886160) (lf 62125695672337) (lf 62125695672337)) (node (lf 61028331806735) (lf 102262634922030) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 9002866866674037407752) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972878684850667668) (lf 107212585238552) (lf 1153035865627951152) (lf 972878684850667668)) (node (lf 66524816023607) (lf 864774696439644184) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 16107110512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107209818288) (lf 8707908115977032499214) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1122437) (lf 3277077) (lf 104465953177656) (lf 1122437)) (node (lf 31339370061861) (lf 954870335600754742) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691372703) (lf 900806794946347038) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 14966669354) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3293511) (lf 7010555471708161441828) (lf 2885804043)) (node (lf 11879686315) (lf 7084306408210998558736) (lf 11879686315) (lf 11879686315)) (node (lf 40136939708425) (lf 11543707692) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 97865662087176) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3408249) (lf 6936777505910978658346) (lf 12013723795)) (node (lf 132504104607889) (lf 711652309108768792) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412365) (lf 1080980466318344238) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960495) (lf 96766553096206) (lf 7449960495) (lf 7449960495))) (node (node (lf 12684845205) (lf 13087604776) (lf 7674701319752812838968) (lf 12684845205)) (node (lf 105565532897432) (lf 954846691940007960) (lf 105565532897432) (lf 105565532897432)) (node (lf 581655) (lf 8855446061760190873654) (lf 581655) (lf 581655)) (node (lf 13724918087124272316500) (lf 17181081620) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 114361960628286) (lf 4764852231)) (node (lf 101716168335497) (lf 1080971125838446656) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047669808) (lf 92364077383720) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 16376291444) (lf 942183) (lf 942183))) (node (node (lf 1417349) (lf 3178833) (lf 1153022670682914852) (lf 1417349)) (node (lf 61026184060971) (lf 900799095143514128) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 8855337969871575646252) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 8560027915313891016712) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1237015) (lf 3408255) (lf 8707800044979138199594) (lf 1237015)) (node (lf 837769598262853778) (lf 774702703892070424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750363153) (lf 113262180548666) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 7674584203072756809742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 999903581552459918) (lf 376867) (lf 8560226102284798001212) (lf 999903581552459918)) (node (lf 138001528627387) (lf 6715389548831227346974) (lf 138001528627387) (lf 138001528627387)) (node (lf 9076798002143725928598) (lf 900825486644019264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 130852890460196) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 22541666230281) (lf 3260721) (lf 129757942218856) (lf 22541666230281)) (node (lf 8560118005452542083208) (lf 1080977171206242382) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620096901296) (lf 8264961092519480180776) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 1004403883113906214) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955783) (lf 3375457) (lf 1153049058962374692) (lf 113810124955783)) (node (lf 1450033) (lf 819734305072136208) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 622638) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 7231916385199915925512) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759301641) (lf 900827137522073616) (lf 9002839867066505691184) (lf 31337759301641)) (node (lf 105015777091735) (lf 105563317338136) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353681) (lf 131954818023496) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 7010555459613533536270) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 125905692598437) (lf 12214362166) (lf 8707800059272789360708) (lf 125905692598437)) (node (lf 4362575931) (lf 1008893184392413214) (lf 4362575931) (lf 4362575931)) (node (lf 15101272217) (lf 8855446071655795523656) (lf 15101272217) (lf 15101272217)) (node (lf 208914994790460) (lf 96768432144426) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1335435) (lf 3227913) (lf 130853695766576) (lf 1335435)) (node (lf 1035927981061849222) (lf 15033172035) (lf 1153052362329145452) (lf 1035927981061849222)) (node (lf 34638576148527) (lf 8264979101420431556638) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056347) (lf 1044957718224109576) (lf 2056347) (lf 2056347))) (node (node (lf 110512261111941) (lf 3440961) (lf 6789167521225479897124) (lf 110512261111941)) (node (lf 26941055131685) (lf 6346391609265000529936) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 819749693805674540) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 6493893499862860808200) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015049) (lf 3342703) (lf 8781695105466144456742) (lf 97316511015049)) (node (lf 91880723694654925561987088) (lf 8855391997673941401616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12322920481182758551566) (lf 954868679756480558) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057873069) (lf 8560226073697495678984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269787) (lf 10603749406) (lf 8781713125362212110384) (lf 1269787)) (node (lf 35737953443865) (lf 864774699392434200) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470204565) (lf 8264979114614571089974) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 1153051256509267982) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1220741) (lf 3408153) (lf 129754720993336) (lf 1220741)) (node (lf 57728185999397) (lf 100066497855542) (lf 57728185999397) (lf 57728185999397)) (node (lf 105565935583390) (lf 8265096195010743402526) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401323098192) (lf 14161428530) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1400971) (lf 3457353) (lf 8707655926492527198244) (lf 1400971)) (node (lf 103915728511141) (lf 756683910288834576) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 7822239236948668891180) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074117) (lf 3506553) (lf 8707691958588081111082) (lf 46730922074117)) (node (lf 1080969475564863632) (lf 711652312061558808) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843434569) (lf 102266795671606) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 107761669537806) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1810621) (lf 1008913530189774888) (lf 1153035866164822072) (lf 1810621)) (node (lf 1531963) (lf 756691601904173086) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 7822284280641524072506) (lf 1827033) (lf 1827033)) (node (lf 134706416615636) (lf 8707908119275567382548) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 134153170223166) (lf 11208302727)) (node (lf 97318121808009) (lf 927851487487967304) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744829) (lf 100066832859176) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892581) (lf 1004393987374891044) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204103) (lf 3391829) (lf 8707709969688055742500) (lf 17043571204103)) (node (lf 61026184060943) (lf 102264245534736) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 1080958476085723180) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 6789149491433807593480) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691241495) (lf 3539327) (lf 1153049059365027882) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 10200924184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 101553901283135817486237712) (lf 12483231802) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722499121) (lf 6272640660667535507470) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 319523) (lf 107214866432046) (lf 1153049060572987452) (lf 319523)) (node (lf 105015911276715) (lf 7600833264370896437278) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 927847084408291392) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 96768163708966) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 79790579942186610048679940) (lf 3309875) (lf 130857722298476) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 116561319755860) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630403) (lf 7379562412976084877352) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1044951123838697520) (lf 7315726437) (lf 7315726437))) (node (node (lf 927828394321764490) (lf 3490145) (lf 6936741474914936373286) (lf 927828394321764490)) (node (lf 62125695688749) (lf 837748703581650960) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893197963) (lf 16107044910) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1153018270757289992) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988180) (lf 89619862323216) (lf 8560136023695180660784) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 116558433779736) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898670224) (lf 15033172044) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419347177) (lf 1153018271159943182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1026913085091496068) (lf 13087752250) (lf 9003056050843736145988) (lf 1026913085091496068)) (node (lf 106115557187757) (lf 102265185058846) (lf 106115557187757) (lf 106115557187757)) (node (lf 761883) (lf 116556286296140) (lf 761883) (lf 761883)) (node (lf 25636552766) (lf 104465013653546) (lf 25636552766) (lf 25636552766)))))))
set_option maxRecDepth 524288 in
private def p39193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cfa9b1c89b11462554480884911fe4d8c0e35391a66a05649c7c903038e214e4538852a71b0da4442c93b11094e2e0bf938991f64e1e49d8840a70b1c4c91053838c6616929a9c453034a4d4c44d538191b24ce29a5d34b08a54dfe4a589490ff54df62dd883d12aa239a9bdc89b11462554480884911fe071c9bcc5ff0c854dde20b9331a6624cfa981d30312a54d660d2864111ee25540ac842526b14d6e9ad8848a6eb1524320485190a24d2c22a537381e614aa2d2c5870b494dc60af9320a6df40dc2269014a6db04ec0bf45a18b0e16829b5c90111fd4da637c876b25e94d9e09a83568167056499040b18162002c0595365872a115a9b1c5ad0c854d861fb87f8a6bf1ccc400535d833602ec02d9328a6b7255447b53599092071a9abc63b086e05bc0ea53558c8623dc9a9c9551092254c988528382da4a0a9a8c1b101d6074a9a7c63303814d3691e845311fe4d2e48088a2a6934c5446f5347a47a4d1699c934391ee4d064aa8952a67f1f5420b87fea67b04ec0e0533b829e070299cc7d5085e1ffa99bc43902de491a99ac5e70c854cce3ff933192a64cbe4aa889b08a54cb631487f9263225242d5894b265723e43215329829a052401353278c6e18cc3275325894e13ca991c94b12914c8620781a5038d4c7e472890112a21fe298ec4cd2637237c45dc94b1175238649d88e0a6331fe43ff931792924c564a58956a627237c4a5883ea62349740e3530f82c6065a986c7f90c8649ae9358948a617240442853098fca4c1e47f8901127d4c16424930392aa226a980c163248d1cb631b872c83e300d40f852ff8be218d42d152fd874617b40c146c1817e4a6a35fc6c10d7e175a498c1e70d8224c297dc93f108b240442252f98d261baa97bc69709a21bb297ac6930e4d0a1e0ee83cb054e0a1a979c6ff017e0af414c52f1818e1882977c78d06754bb637f8294a5d71e0c34986bb04aa1baa974c6bb04aa4b12973c0630bad225e48e8896a5cb07ac3d2835aa5c707ac3d5835a916323d445841f583ba07d2970c2b7017e0a4a96fc6b70cf54b7623c859309194b6e0f5801706b507be0ee868f03dd216642c8933112a0ff296cc74d0dd54b5e2f885d6926301ac10e459f808e167a40bc8171261243e499890ea5ab1a6410048138ce21d12004c81300114b4e35a87730e894b4634f8724906b20d44998894a59f1d5c36952cd8e0e1882914c4790d1a164c247487983ca48a2423c94310f120760c1881d108d21f643e893310d907fe0f2869903fd4b2e34f92c983ca07fa24ec47d09394b1e03585d6925f22bc48e892e83f3079402082cb03f14b16032821aa5871a8c0fdc1e503f521864a18860a583079402486a503fd245648a871c850f1bd414352bf8e464af637d86fd0c41085633d8027042a19ec01387d902e20e3a95dc7a50f7521ae4a2886aa55f092c0f292bb03fa197c33092aea577002c006821b0cd20a5a95cc83302894ade37f8296a56b04bc1a452b3835a0fb2100c1e5040120e623e80490d4a126240ac81510714ac60f2869903f521a64a1886890f7218c4a2887aa55f086c00a8296a55b17c4955c6350b4922b649988aca5530974953c1e503f14a960f280490d4a07f2951c917254324cc42c529f8d1600c40fa529d8e12032414c529b8e0a0a5a396c6310bde1932394c7290cc21cb294cc2c70e494a5e0f0805505c6082a94ac8292527255442452918d6a1ba2947c6970dd104060e585bb109a24ec47540ff81fe00540804f159e2a4872946caef170a4a2e03c8d78a5030144357820a9897312c3668cd89e2b48843a792229ddf09e413886990dd13bae2df85bd03563a960648620986b30d47528eab05ce3bba752c2f105d23a7261aceeb1d4a0bac78a48bf88ae24e449d889e90374a045e38c370d9630d240cc93d127e206440d88bf108a132c2db8180a51324a445f52878c6e17d42b9864ca50b2cd459e86c9167d4a0e077927aa5034a045e986c917a14a0636686cf188d1bc63c586ef8de2197c377527f8c6e161c2f785d6a4fb08bc1118ed6a4f7069c0e952598c724962268c4df09a2175a1e6c707052d0f261e683c922751c063808742a4f30fc493bc7ed0fd619ea27ac1b1004d13be27a85c109dd167e23e859f0d421272938c1e50d4a0802381c0e124e11c0638187010c4149d627e86210e0214c2939c5f9033149c659580e5167149be0d481ab004d49b62fc819a8db723e436cc94b11bd195636d86550db149ae4a588f8a4d31c4c6db526789f2142a932c4ff0a61498e7e7825d202d49860f281e704ed234e40d88d2a4bf17d42b284a724ae496c27984fd0d6a1b9c3a2525d8b721ffa92dc6370aca4966253852ea4af129c31b85650a5549561d88bd2a4a73b7477882331df51d26382829a8e8f1d243348746a4a3060c927c84912aa20f2926c7ff11b32144480895c8ac70a4c14b81ad0e0e06763848620832706742e2819287d7130424585631156251446c43e987d6187c1f4524b8d561bdc39e52498d2a1ba2923c1b303a949162e885c32487029c2785241945a28a433d523f8bda0e743f2523d8bb61894321523b834e075291ccb851ada0e546a7523782be071a91ac6270aa2142a919c6270aa248c62f3863ea45f02f4916c0c10c4148ae33a8661245301141005227826a0d6a912c1dd03e1) (ReplayFast.packedGroup 6 0x24a60209270923f18e49cd41f18d2207c248ec1e925d9246637d9298922708b493e490983c64ad2483c235250124060ee929e869b078c1a6434b83c60d2a1a7c1e3069d0d260f183488417077c105420f83be083a104c1df04110a260f0828885170784145428d83c20a32245c4790915123623c848c891f11e424745998b0616622cac5830b2907ce0ee81f291d3240447448c19202230240fc933103d23be4a288ee915725144554857928a215a463c929118d20be494882e91d724ec47548ed927624e2462c94b11d922e64a588c490e3252c438460792aa181a446c9551119226644c88b8920b226448f48f59132244a459c899116522de47a88b6904b23d4412482191ea2082445c91d111520de48e88368cbb250c32e44a592861292004c943001123ce4a189188cbb241432e48f192121972477c9070cb9181e478860691db23cc30345bb91da16ea475c8eb0b7523a647785ba916b23a42dd44a5916a129245bc8b7094922e645c84a4a8d31f249f2c1a527c9519e357820d83be0832a32c6950f75518e1ef82950ce20a4c00e835ca8c31e9409b837106b5517e0d3941f82c6075291fc7cd247d4d9e2fc941ea60307ac9b352ff8c764c02979c58725fd48a60199228a58b079c96246c183d21b02941c63b250549ee31d927a879b07a41e652658c7249923a4c1e90e91125623e8494893711f424d41398b1a04e20fec1e503f908760f3821c843f079c10f429383d20a4a328c6370ca1193e31b864e8c9b18dc326464b8c6e192a10dc1e7043508660f38218842f079c10b45a78b0e169a2d1c5870b4514062408500892f11f424b449988fa1262295c6390a55194e31b8652896311fc258429b83d20a6a14ac1e905290a660f48298852f07a414b452d8c7214b2294c6390a5114be31c852e8a6318e4298435d83d60d721afc1eb06bd0d6e0f5835a86af07ac1ab435983d60d62913c1eb244d076631d81d883a718ec0e952478c76491a0eac63b03a9075e31d81d683b710e40ed52e983d24bca957c1e725d14a760f4929c856b0ad4957545d81a2032ca2dc027265205840ca54138a9a504a9d6c63327595166204923b8c7648ea254c4a90bad515e31d928301960464013816924f551560e294538c0a1472a28c4a70ad213caa27c7132105513600b8154a897056ca24c5e703064e24918481d903a240aa23c8e70fc9511634a87b90cd61baaa21c6290f9250d2a20c6350382054ca1fc14b287b032c013543b8c72129c2eb53518c764d42a1cc9511193240446448ff914e254245dc4a124ce132445d88c490834cd447f88fb120224ec49f8841282103ae07580ef004d50462f683a500fa1b3ca0854378aea028c0ca85d309e550d62f28948a8670e6c3e687e4a8630e243fc53e982b24fa2a17c5ed074a01f4367942d83064bec3f3494992921fe2a15c9370fc150a60ac81c6a84f4c0c22b542582761692a11c89b08a922f649d88bca8434e240bd5411a822060aa0fc1630146065266ec53519b950763f3893512a725544a987fea8374c1c3f3541988464c563ea87fe911f4c544475355a6aa16b42d593dca75b18dc9d654178bca10a49aa53738c76129c2b49372a82b1f343f354138d9e01ec24284cc8b2f160c2cb54118b721f9aa07c3a108ad503636586cf19ad502e4658828924b1da449c893b1249502624284c6a53707a494d540782b205faa02c0770305500e1248edaa803064c9fec19502ce0ed2472d2891085229e48088e49063229c4184ee382f64e1c4164ed99e4a3b641148ee29197255446552b78f924ff20c2c1e9256d05ee0c285ad02f54ffe21693eca7fb1ccc3b3880327f74d0449053f9883632729fbc88311354fd69c3889ea7e7229422c510b882e114a493c929124d3d8687e8f6105d6442a9f8c30127df106c22b5253a212092492953ed840a0daa9f5c56724b121ce4948872a7d31f249f249498fca0e261c48948a60b103c0ac8453260a4c829f3d32311394f9621493dca7bf17b49ef53e3a78e1f920edc63b02de06cc0ed53e189ee18829d8c6292761237e31688dea7bf05fc97d87e48713252c49b4387870e17541c448df8f92160c2ef87b311bd4f7692681c6a7b7053c0b385f3032d4f66307861107d94f5e2c187b30b314cde31d9336a7ab0fdc22953d38f92104499953d1a60a115a9e7d30308a94f36051926ca79718dc40393ac91bf166446f88e51296240449b895712a24f263f087fd0e9e1fd29e3c6d9126d4f1604b808b004d4f0e19b8476a7831f2498c53bf8bca4c36314930ca55b161c95653bd9296223a9ddc583090a1652441c95511054d7631981a70c76058c2fb923b24f6193c22f846326ba070299dc63526754ee60b693718176009a473d341126921264aa88e70b75105620a884926e14aae2c392aaa65f18dc2b885f50c95212642483f7265d4ede20b93932679229645388a4a67b226c41e845302fe0fcc99e534b91fe0fdc9a553b592b6234649488d0a76701e40c15381885e4e029d8c7ff275f4d0c32153ad8aee19429d5c5e90d921f9a9d4c72920394e9e218935ea74b10cc200846ea747069c9ab463f8bc6155431f53a18b1618829cfd22f004d4e7603c8eb4a73715bc297539980f205f29cac63b27294e069c09236a72f178c2ab86408b9b17342ea9395886a491a9c9c95512a6)) (q (ReplayFast.packedGroup 6 0x2ece2f28bb2abe7011c24e55f191ce1f9aaf7c8032bdb4d0c32055eb82be056c59f4bb38bbe17b45d955e98c561662269c4e309a6175a35cc6b90d6e175a707cbb70bce383aaf3c2a5055644d2af2c7d52b2f565c32055e38d3e0b3410055e1a5d2118423184092bba403481190331fea0f1c1688cf0a7174e2c91955df82b605faaedd5db076204ec01f815502624e541d883ab072657646048b7f1a9256be99c85ed02b656baae5c7c92b95576e1c983ab076204ecaed83b1035a10d40ea81692b695776823846320a5576e5c28d4f1b22303c0af85e129a353440bf55d98f9256caaebcd8f0d9235caaeac4850b2d574e3649414a3cf1c6c24291e69bff18b43178dfea88f511c3ff55d1a6d61902ae7c7e52b9b4c1c32055cb8f6653e2ae4c5ed11da4e1c3f385b902fd571e1f683cd07d157160068296a9371214a4d55c38ad61942ae0c2bd030956fe3ea815b02fe20f494988832682072c1b582ef100956f6a618d38ab770a4433d55b9970a357c6a78d9102b650642f095aeab6f11a432755b5807e0552ad9c5df0f6618b4a7c55b182b65064ad7c959270e05faad6c15b27bd56ae2429068ab5317d432755a78c9e116c2e281d4ab4b48fcad1c8e7283156863d98d4ea71b1f549c6895890d721ac43a559f894e159c279559d814e0ebcacdc16724d9554eaa98642ab33124c0a992f2ab035604275559792a623daacad35b2ae5564e3d987e4ab231aec10f524fa962493ca85558f801a02aaac6c6c92b191d9e18587330ecd563617b8768ab170c2c08a55898e26143a968c6ff25a1561e2188c9cab0b109c3ff5405874a5012ac1c0bf052d560601e849caaff1204310557d8f665302abdc6d5121e2252abcd4712aef4c1c91e556588625592abac7d5085e4ec2ab9c6250c8155c62e08528aadf4d6c91e556d8616038408a52fb80f21b2497d556b884e4d7aab4d3a71945559e215956581c2072aab1c421034a23dc9499236aac31c240648296aabf10940e4555d834a10a49aa555b8d3e55660208200aaaf1f243f255558cc20a5aaa9d307247d554603b83a5289123c647888b10915553e03b954d074a24fc4228182a7931f249e4554d874a1b2c3f4554b81c60712a7bc1a529ed552611c9178aa8f1c4c65652ed80ee4bb2aa2c48b03ea550e459885eaa831f2427c84a10e6253b2258c4b10bad53760af94dcaa7f251c3fa553d81c652b2a4dc62b24ce526c2ca5275a4ea143aa9dc8c912b94f1e9e387e0aa6323b445e88eb0fce132c0ab83932a6154e60af93390faa23ac4ac52498d2a4924a9bc66b0f7554d69b58642aa671e8c3dd553180de066aa97c167033554b62538528aa5702440b28194aa534dac32255278146064aa92c043092d548e2ea8196aa43038c0e4551f8942505aa4ac6250bb615242429494a6574cac2cc551d8fbe40fa48ac65d1229546e0508192aa33058c9a892832651545e050819aaa2b12148fb55138d4a1272a88c5d50335543e46888fcaa1b058c0cd550b884254260d29236aa0f0594a2d55058e62148428f85b70c0a0712a81c05f04e5540624187ad0b4153fe2c385a329fb010ca6954fb91a2256c401531d890a18ac98e8596a9f34f8c2cc54f7885250a2a7ac043093153ce3d59226a9e323fc3fa54ef9172144aa64d4c912b553b628d93b50ff953ae9c388cea9d303dc93d54e781760362a72c5710c6617d432654e38942038ca6f88cea9c305bc93d54df917a132aa5dc5eb0f5a169c24184cd29761322a6ec1a528fd536e02d80aaa9ab1f24a6a54d991a2213aa6bc5b90fc9535639887fca9a748bc06c54d1907a533e9a09338a50317bc94054cd8cf6532e27e873f0a515326468851ea98f529c8fd54c58f921ff2a61c0e1086249340e554c1a672239c91f52fba9624beca0a54bf807202aaa5ec4cd26374c6c2ca545581864a6a467c84d119e5152a52c42f294a4ce2a5dc5b70fbe060aa5cc03701b2005405554b78f5a5092a0ac39d282952d624294a0a967087c13954b182b60e740c154af8f924ec2a56c4a10a3952ae36994a991de2432a53c03d092d05ae0b8816aa94b2574a51d30b0395528631287b3247a1b6e36d8594a6571b64995549fa76a146aa4ec5092937231c4715499840609d2a48d283023a032c0689490a92f14849da8800a92b165c36c88f90c81524e469892a826704cc0e95491a4f6523e0b48026a91b1024a45c7c90ffd52260e981b30875521e3898764a90b171493d54838d4212623e1d3c70b291ef63e186630f795206319864ca8ff10849ee44b78f9a17842c187b30c5a48fc49a893710921b6425b8594a8fb13e428e547b8c4a1ecca3cc6410db61662a3bc169027151d635e821ea8df1a5c24c546da8de1f82a1ac8ed286a51b424187ad0b4d51ce0048832a8e31ecc91f546f8b6a131aa36c6c90fd151ae47d8646a8974a4ca1bc8f70c8d50d645e88ed0d92131c2da87e6a82f13e428d5413808e12629ffc733085a200a9f4c7310a354e6e34b8494a6b3129c27552ed8732512a95ac039007a168a94fc171253301842eb52818c62192a0b5c16b004d49f629c87130a12146c93ac8cb11850fae23c83eaa4e318a4a1a48198bd620622b1c1e90ac5442e2fc943692ab06949f4494b834a505a4a2c5dd2825250e3ea93fe9277179c9ac4939872e442a499c63924e9) (q (ReplayFast.packedGroup 6 0x56649dc407589ea3cf40ec8493013e58e475e826b020e405202cc4b31c922bac0ad8a1f0b1e302c07095671e7a213407f9387110a23ac28a817f03060dac1b48059025e01d410384a52571226635f821e8eeb174c0b6852b09fe009a080c53b1afd015e1d5842d1a9500a61d58d4b14422874014877500ae10ac0758c0a80af1dd4080802906620ec45c083ab1a96056c6ca87cd0bda287c5108a1d0726088407590151c92302c709836b1fce221c126825904ae4c2c4748fcd20b23af40e58057005a1a140f986ad097a039c44c885e9c270b6c16c905d1e7a072c293884f2c86361a3bac3b117020eac6ca813f07261dd460584091a96110c2f68e132b7d1dd60808a21143a5242080c02906620ec45c083ab1a96365409f87750812118c0808c0b26fa03bc22d8a21143a578a9bec7cd0bda0e4c096826304de0294a4c8d7512b2574c402872f2c41393e941944082031dd422d810100520cc46ca83ab07622e045108a1d027e393c096808d2bc5393e2048d4b02b61f341c980db03962134429888512be0dac16d8e4e9e871bf42804e4f9a961f3420488028eeb00a41d58d4b144228740758c0b085604041d88b810756352c0ad8d950f9a17b41c9877502fe20f4949888303960b641b5477587260ec45c083ab1a9636542f687cd066204043ba813f1c2704ec3cbc6352c091dd60ad8d5b2a1621349c3888503060dac03782db05a204b482e8fff097702ec3a4410180520eac6a58a21143a0404204842b083e302c6ad962d272a4ee427a410186624054069c4632045026614b87050dfe1e5a014c0990052003419883b117020eac6a5815b1b2a1f342f6813f0b1e088402080d3008635fc6598775025a036c7a182ff1b2657fc6ba93a90a6a361c0798e1318163afc727842b09760402709c15b0f9a17b426084b52962384c9be53a99fa20ab414f906f2b82400a7a1ceb520323f1480b84c10d221234aa181f28eeb034c6598d7f0086010404c800d00160474b2387750aea364c38b82ff27511dd66598d750af21dd413a821f0d7a3d0c33482972c9a592475a84c3202d593674c84c31e7d592616a82df20113d0e7a1901b05be41e23bac2590f021dd4b24964d1e620ab47a2564d85be592e16c8ff0ac933cdc7ef82ef203d591e6598d7f1b2a15a42b78d751b261b2438b82ff203a406c34987270cd21ba2b1dc03f0086168aae9d63b11ce17b4ae98d92ac8b1cec250949f89f2527c402564391a2590c27c8d7eac8714cc28f851d0e6a12846c985751ae903aeb1580eaac4304b41378798a9e70fbca7983e8abc749bca2040eb81d613d6b1581d903ae05b427a55778c6a48ecb1581a70b8a05b40eb85a30176010c013547f81320234013524f8082578a09fd24f027e55dc6ca8d8d075651fc6a55589817603f2ab7c5532b1151fe3d987cd247e24d49a0956f0ffd04feabb83ab0bce04fc6a787d527620eacb108d4ea7931c544fbc317203927ce2a88d828f9724a413a413f8f96189409f95770bce1ecc91e88f711f223ec9a0932311da4f2209fc13f0f970eac6a487cd2aee0eac6a485e728fe4ec209fd5770bce0eac1c982210c4a48f447c88fb0db24c8c47687b328e21f942ca85990fd227cc4fb85b90f8e1f2c09f9643097e130ca2456438d061b54485890d0cba22ac245870f0fe9515e079812d01a2515ab20c0a5025955de92783b107560e4c5c28b8116fe2dcc5d987cd0f6655dc3f2563fa01e404c1e38ff6ac7b06cc0eb563b9b261f349ff56398b8a174c278556f885a33f291bd56f246d58de25780f10a55428e15690a2ac6b301429b8c06a933056c9c3888503060dac0379498abff0294aff56338faa4ec2995c625265558c6068943cac5f550c2455477835e51dab16c169272958ae0b4923aac53069c0e05309a612190ab13c5270afd589627c851eac470d6c1f65621885a3402a47c16d291d4fa62a584f909424fa2b0fd3cb0ada58766cb87311b15586e3949220ac3315b432856178bbe17a45d156078bea15cc27953e38f664f8aad8c7130ff5568e2fa85710ca555f62f68079296151fe2168cfaa49f0ec4ad8960728fe493cabe85df0f9a0e4c3d995a30fc9575e3d99088a7c74f8c2ca557dab4e18ccb028bff2afa2dd2927d60728fe56c431996050762493c6ac863316fe575cb0ac5ed2b465052b09d341283158460d485010c41493ead895a71812581cad88633249e11a40e0819f2701583e4aa8b7ea49f18ccad4924f1ae558369858886a49f18cc32785d928fe581cad8960507622ba46ac8b7f00f2493aa3fd5b10c6658141d896071abe569c60781a52bd61f54a3f560b81ce3402b04c1a90381581e1d58d4f2b62581cad3c633034e070423495a6ac0f56c41d883ab17fa2dcc319960512aa34fab02c1ad08020702b01c7bd21114c7e98f8598ac03040c2b680f8abb71f34ad955b98e361feaad8d5db02760ec41d583932b6256e2affc6e70aea13baad8c13b07620eac1c987c92b6657fcad885ed16fd56c61c9813b0f9256cc6a495b116fd575e9e592872bad57fe1c9813b0f9256ccaed8d58abfb1ecc6c655fb884610bc5ff5149853e0ab41559148a3030a94153918082e704c40b9544d80165132afcc0451a071a8c1004be997d210c42138c1097d32fa42148d02abef33fc6ae827f196957d6006801d02a9) (ReplayFast.packedGroup 6 0x69c25c8a290b362bbc4f9864711f64e1c9b6d36d02fd166e06892830b354db609d81c108b655da2cdc0eb08b6578a25cc13f02e612e40ad8635013e00a42f383931c2623eca5b44b9834e18d42e2859b2476116c0e04173813e00a49b8813f07560e4c0b984b91d23303cad38bfc897304fc31a809f005205cc08283b107560e4c9b684b91d2217142f8801724764e5493d840908b6118c1ab806500b65774af08ecb21065094946536d827e18d404f802902e6179c1d583931a9e56b432388f711f64d049c3946b0b8a055c9b685a2a8d7523491d4e91834e04fc31a809f005205cc08285e707620e4c0ad84b90b8a17c491d845b08c611840e09023027652fc0bf8ecb270e0434a3544b982b6179c2d185a102761eb40bf84b9270e27cca354173a6e204fc1d586351d22168c2d0815302961eb40b98add15de2a8c4b68971247e1f340d389352682587c0b69613004d587e9ca941915bd584e05d965303ad05ce09f86351d2216843d685a302a6027c01485e726e20ec41d583930662587c0dd96132c9e2ff40b9923f011a018c49f812d26d614cc60296558c4e1902b27c7ad0bce1f243f289352682593cb29c4090ffd593eb2180eb2c9b199c33c87baac87199433b87baac3f04fc31a8e910b421eb49b8809f00520eac1c9961f07e6116c91d8c0f2aa649c2b0fc3ab027e4dc4b21815b0c6a3a442d087ad0b46054c09d809f0052179c1c996130f9a48fc49a893f26824dac422818100de587cb298c032bfe301460696478c4e153c320561f8c6a168c0a99283272a49ecb23811d2c3e578ca0c89fcac3f11fc2768a0aac2728b45148c0f2506578a748d371027e17147488a2d1452303cb0f8aee9d230eac09f93710b8a590c2f88635013e00a42f383932c262a8c571923b034e4e5422d846303822b7c09d94191d222562b09c7cd027e171431a809f0052179c9b883932c42591cb27964d035a2ffcb29961311ed594e60296518c4e4dd2b27c7cd0c6a179c1c983f308d218a493887ad0b4e04ec74888fb0c8215246024e918f9a056c4769387282a060426184bd1d2223aab26c7cd02b6179c0e0813b180a189c2a4864111f223ec45c88ed270e50540c084c3097a142c30088eaac8f48ec941927b0812116c06880f32c9a578c4ec8a0f2c8e284ab26c9dd14222854b23c5492c89590e4fc89f517fa587c56e56218be217146018a091416587e91d81a72506116ca2055d381ee03d401355bf820e3d2aad6c5511a89569ea588c030c6a569aa58c5e70aae01e432393892961569e0ad85f11c26301447d92328d5b11ec35688b72aeb244436a5553981e1f345fe5547808a01242d1553b8c6a1682a5bc6290c854d169a28642a9331b9c052959ea8e700aca1481cb0c06068c0d0804d11d6051423d9472927724ec6774e1391da4e1c70954258bca18a43f99552a7731c54aa35371813e00a49b885e507564df49d4c7c9276210c4677537d8bca55d29b8c09f00520ec41d592fb970a353c95cc5e72ae946262158d009c9318a43204e3983d607a41f489fc91d3213c468884d01c6128447586010a39034e2f6817e813f04fc2f7863107620eac1c9864f100e38e40698b831b2e2894511815b0bda46246069339013e5302069c39307560ec409f85ef0c62193c4038e3908da118c39687d51c9228b451488e92312034c68051898bde18c432784632b4e4176b15923b034e054c0b6937103ad392609f872d07260ec431885ef0c9e201c1d58e391c9215942b6918920ba2dec6b785ed25f546263ea8ae3275624d49a087fd0e662b4282ec7130c5e04fc3968393076218c42f7864f08c611b440383ab1c7239242b2853320ba24dc45c93230fea1eb42d084830a2541763ea85ef0c624eac5bc923f0f5a16842d281530932197c3308cf50e8a0c2c2168733231139262f786311c9225644769387257241745be52b98bde18c47248959270e23b44698b7b20bb056c709c5ed1c2648fa469c62f11a539263ea94d50ffe10b467c409f92b21eb49c3809e9c732dcc6a78d4d0f9239246a38e390c5e3512724c5ed0bde18c439685330ada159456e8d4300f21b249d58819127a04ec94485a30906133271cc8d31a89384ea5b817e91a71c4c2f786310e5a14cc27c94d512ae22e499188d30a1123a632788071b2e2bbc3ea961f250e15b43fe8d791b06362c4ad88d127d1234ea8087f4910f13e4398850f2a761ff225cc7cd2b59034e069830b085a4052252c69b0f75034e5c18c0d02b6530a014c02919f9027ea12817e80eb1eec35085a280b3183c30883ee80af1f9447387fc80530ec45c083ab1a96056c6ca87cd0bda04fc1c9802915d6015c02c8d750be201d41858d930dce034c41e818300de027cacf8d8681a71024441934101a5027e20481011afe13e404f895d110e034e1b582db1009027e07288d30e76147a03ac05708c2034a02cc05708c210240148aeb07622e041d58d4b02b636543e685ed072601e4a58883d1086220c9a0882f06d6201416d82ef1c723ad408a884904de12e480d405780522bac1d88b810756352c0ad8d950f9a17b402b8e4900b235d403c94b11d7a20f4134825704de212480a8fe720b2128416d82d90972361c82e8f3d0a4e415a02cc05700522bac1d88b810756352c6ca87cd0bda288450e813f07260164b1580752476)))) (q (q (ReplayFast.packedGroup 6 0x49b2b71c1a5262310a498856e1865611dab6fc781024e3b348a343e387c61882b6ed661227e0ab48935661853e0a9c8b95521acc20b3a921c5f908fa11fc373924294d710a4a904a5f94d614dc2a48a5e94d729ac29e8a5cacaf17ccb2b56db88fa11fc05185f909d959be2fc966eadb33b3477d90bd044e4422b6bc261256156562ad9594adab18d42d156d384020c9496456d1949a121452954f18746034a076c0ed09fe14aaa43c62d29e21662a3dc553290d4d662b39358a89718c42d14ca18e2a1d92565c63323492b065608ca101c22b2a560c0e715813a0e2f2947a9583038c5604e6d8bca512a65cc42f085232e2733c00b002a0362731ce671cc60aac1588e829cc7398c1578e6cad9f5adc70b56cd80865b2e34e849cad9332143d98c82ad8f1cec6ef56c585260a5400696c0ad8707ac0f483f0ab8302fcae049079c7a391c1558e2e83bf077c4834e1b824a0ce270bce171c353a2e33482968c2b1854309863b2d720fb273ec4572606200a733ce8b1cfa0ab473356c18cc207f2b5ed6bd1c5d5afe05f8292ad7b38f414f8e36ad7738bc72a82ad1c795ae61ba8440ad6f1aec10c56b58f3e0d3ab59c6bb06ea0862b58c6950dd95abe0d29428ad5b1a64133803b03f95a9612d96a4ad5710742088c1cad53208442e4e6b8cd21c9a70fc7830685385e70b8e1f047239aa70bc23b1c2d146e27c851aad4f1dfc97c4e8190fa242270dce631c36090474056a58d765a8e02f821ca85b1bd41444e878c4a252a73dc1592859385e1238e169cef1af410c4e7580ca085a56acd1d01c62b52732c5172495397e01c80ac9c3b3a1c72f8e1d1cf6089411e8e749cbf3a1c1108e631cca08ac1218e5f1cf2385a70ec221044608dc11c8e771cf2387273ac2211d0e39d473c8e1aad43017c10d569f80be085a73cc05f0d76086a5e1cbc32d3e397c11d8e78ad3f08bc1118e6a9787398c74082291ce9225e026808290ef10c42168bc28643225c43b8320a9bb1f54a6e569d8c525572608c41d082e10446084c598e663162b4dc6252ab95a6621f838a90eb1af410d432390ea0c8a106c05104195a5e31c863b2d255a5608e9626ad27041407f568d80aa0bbcb46569180be009ab47c32d10115a36359820a863f02dc18f56758e9a59d2b45c7790e8d55ce2ed9572ad13176c9d851f38a0e321a8bbc6d510d723d4433431f90d60c7a743d1771d0e39ec11d8e64a34b17dc3275177a2ee3a0411f8e62a2ef08dc1228e6aa29f453c8c5913305d24692872d0d5238a08ec8bb4ed59daa08fc11e8f129dab43941248ed4a2cb0f4c1bf8358a29f45948f982d7229d459616982dd22c9430e122823f21855a1e11d82411de15a160169224ad071a7c15d872aad03137441c486b90d60a22b3fc0831166208aa25c0e30a8a512c0e4567d8e762002b3dc4a10a7a1472b3cc5f7032d37b66f68de70a7a37f26f1c54f1bc559de29c853f1bc9378e2a185551bc537b629b85491bd959d637c8722ace701740c39652ace31d0425685288937138434b803d093559be051910b032a1b842e9849d09d959b62f1853d0c8159ae2f18646a71f16a42db938f0c8159a60b7843703b1146e2a187312cce1ff42d585b50c82543c28d566792b62574468936b0a3616a432056658be6025c0a88194acc7053c31a85f30b46169435080d10196126405195070329598605f829aacbf00f434b84e10931597683f901f0eba41e2b2dc32d0e8959663678c48acaf053c2d1517f866e11ca8b4c4b30dd13b7663786c918c93b3676e823b045e091c7664edda2d209041148edca2d345a47675147acae451c86e829f22fd595eb2b82a10556429ab2bd0bd054a44baa06c41f040a445a625cc49281a312c6765653807202bab27c2a520a5588608d81290a55457e8af82a521ed587e114822f21691dae3b592f8ac272a0c3648a62a1b3584cb0f90e7055e4362b0fc2ab055a4742b09d0b7230e0ac48bd55e1845208bc85b54798bb651e2aeec83112055656a8585db2b2956b66a78c5f0d963532ad3c39b2271567e02092a6aaa704fc1dc549980520ee2a35cd5f0842303aa28c4212931449613f9124a15b42b487c82a321854dd6ae687e6a6e3026c0488026a6db0a9c7d95169846a423289cc5e50d96506c321512585f2426a863c25f254d427684e912522d20a7c863512585460a9c858509da2724494156909c9d2333bc1ce8b5e8b371a7c0fd44bd8c6217bc32741738d6e1f6a04fc09f0aa2156c5d5409f9532153c5484029876205cc5c283ab16e61f3401488f726821ffc2168b5e805305cc1d8809f005218a45c284b98bca190a0b9c09f0052179c9b8813f07560e4c0b9847d0c6a12e46a789f517fa166c0d38add2b5a191c47b88fb26824e1ca35815726d912e69b884b9181e027c01485e702e60e4c1d5813f1d222a8c9ba88fb11da505436188f91172120c6028627097a300cb1080a528a2301cb1a9266897b027c01484b926e230143138c0f0bce05cc0ad8393075604fc7488aa326ea23ec4769415270e23e445c88f72682554c24185492b3e04ec0c084bd10921804285559fa6e204fc3cb941917fd526620f8be6a6eb4dc404f8029027e3014a4c862726ea5882a4ccc050c4e19042a4854f2c6a300ca4c8c0ca84b1b9cacf44b982b604fc31a817308fa027c01485e70726) (q (ReplayFast.packedGroup 6 0x1b6c6d457c3acae18d42f9972d2df64cec02186a12a0e1eecb98867924dd5f0601b846f071e0494129805f01595eae99186d90c5e177c3d985952f564c6a8abc71b22ad1b6e2a484850db61902bdcd7b918194c263e49308a877129ca1d80ed02d55efe35187baaf735ee46c957bd8a5a14c42538580af77251c214925aaf731794317864311ee4d04bc7948aaf6f1c6c91057b587e6101431797b10ff55ece81f97b18e3632d2bd7c3a518dd5eb63d98d8e8c0f18bc2f286430b0650543d988f9264623dc31781a50c0e5eae28287f4af530564a0257a780be087abd2d3230c5e5e8e38d87f4af4354cc3dd835307d95e7e41c85a6af3b23743e493412b095e6e05185f92e625172ba6c5f901465cc4ba68194af33152458657978f5a5e562f9972caf2712acba1579184fe0f42bc7c43119fd5e363139334af1704ecb02578997060e746a6578787560cc49d25785a80e4e2499a57838862565abc0c14f2a0e5dfe95a8194aefb249c45047c38f661f0abbdc3a316f14f960ac93e4aef333ecb9e8cf4a60b0fdc982577788365dd6a13948aa9271074a45895712b6257c9918927114a1fd43b487df08ad39f618487c90e66106c73e47358aa61cd4b12949328f5589639a9624aee74f9c22a57718016003407c53258bea159499253d181c210649e881ca923723bc48d576f89f2038c0e2976da9b21472492c9250fcd4fde22b93f706d15dae1fb95b127ce1162bb4d3412ec5534620e9332a41b056ca684fbda41a3ef42c991f692a7254c49057678296054c01357658f92107422b895311355d8e20e948aaec31044a139718aeaf044c414925ba682522a92bc5ed07461f9a495c71724ae496c27b872f0a1e24acbab4e7b8bda39ea495c8c912555d7e81b903507863feabaec7e107130e243fa575b83d202fc01355b5ab6a0702898d0bf230244c28b0d16123c20a9487c4f8d8f66359a7b7c3f92b613d6e7c68f5b054a3dbabacc47f0b12175ab08c01d0b1a5842babc7170ec95d5697c86931cd5541eb2b85f329065cb2899c5c52a0d42b68569133055a0a7c8b05133a3420a9c89957538cc219a4376575182c204e2ba7c5bd0b96065aa91c5c32a455d2e333866f2be65d2a9fec5f901464ff4a93574dae2617e405180d128ba199c337849d2e971bacb1c57498efe493c13d51bd83d6079c1c645c98b92162c1ae838c9f73473c7dc859323795d1e255806cae8b10742088bfeae27028cb8996e6ae8713cc276869709395cbe31a85f32e5d5d0602d973f806e02b28d5c5f9032a065c05383b4a2b345648d583c723b52c662a9854f0a722c6298dc5830c562312044d31b098d021e043800101111f8e3f185ab0fd15cf62a586c926395cee3e487312e73200cb9bd3b52c491f0e31585df0d9212143e187e8ae6b0694303573382ce02841d7819aadeb177cb7a49a393462694013573182ca024c0ca572facae5cb4350963b09315cb60a792aaae5310441fb9728a6331f2420e9318ae5718bc2f2864111f24c8c3d9970aae531f2431587b326315c9e2fa85650c995c96389871b17c55c8e317848527c55c860ec81d70b8a1844326571f8b821932b20c5752c815a1e2b6864d0b82171429596838c3a074aaeac62b2ba904c60b68131004d569e3e695a680af1f2402b55b18c5e56c2a02c5ed280952d62f194b4aa9b17b4aa654a582be529298ec5dd263937b66f18decacef150cb3b5619847e5a1a9ffc7d527fd51e63129478aacf1bfcb415181853e4602707cbb31c1d52860af956697d357ec5f454158bb6528245bc5ed282911ee23d88b68ed718ccb0c46b58d6a1daa863c03b218d585e2f6961683e3030c14941dd83ba07c2970c1e925c15c760b19394ae3718cc943544b8bde512ab8cc41129155b8e1d681672cf14ef620e935491230f3c44893bd2616255cb71571790a2072296bc58725ad5c569499321034a16cc30349498f92252293ec4f90c5e49f2ac5c0792b155c360b1819b26a24f12b7cc47d0cee199431a96f8adc313e4b3d536f87ee56c28ecd36f088e1124808511f88fa11fc33686650be2447a8abd15723260a848ec50c3880a5b823e0c0d50cca004c336801b04021f04050951b066209c4b8693a5043d1f06332867308fa595c33b866d2e26490433286770f82439486183370ce6199439589b7144a27343659216a1cb1ecc50c50c3936e199400982010ce61cac87290c31392284438d9216ae2719b433286ed2db21baab86d70d027611f4b2b86730cee19b433289ff14320fe431692412e231ecc2ef931eaba357444a8570f8f0a1c8ab86c0d513915c2e31787f4939b2734389871b13a92736538871513995c264ab9707a6461fd2b82c713110f14e444356578c6a595ab81c95726461fe2b80c42929155bfe2f786310b415bbe240867308fe19b42b696eeadfb11f423f866d0cca17d42b9911f89d613b405286eaa12f1ecc90e4ed9a23e3b6411a8241212d5bee23e86770cca17ccb7cc7bb0b415bde3f78620adeb1ecca435207a40a46443a99206ade7199433b86730cda4902b78c7c92b2d5bbe3a28528a81b1b2ca0656ed8e8a14c27ccc73101c63e62b75c7310e7627b288fcf25223e089c87a42ff85fe4adab09d61315015ba63129596adb315d4b6d49139d9a5b64489909504723b82b73c47d08fe17e427856e5ac72) (ReplayFast.packedGroup 6 0xd441b792a70c5e28846598c6d004e1f2438d808f1d9a5d72bd0cff31fb240841118c6caf071284bb756518c6a01d603a92aaaba325546ad5575884a33f2979c7c902b22bac244d4c319f9121ea618d0c864328ec19092f3165a121c24485e518065744b284489890e300ca588aa2890f55d406a8487255a1e5c3d68488aba3035431388f911f64c8c476943b28e21e5c604557582b60e7455192332af223ec60486352f994bce9798320aaab533c49a52f38bca189c9a2447b88f655d2244c627247e24d449b934126465064bd143c5888611ba190c489165a122451d83c50bca189c19092f31806152432088f9264652d606a943b97fe36a45ea52f395462ffc91988f726821f2449dd58517cd0c861df83210f2e121a190cc030bca189c2a48641120620c447d9387117a23dc9a088f9154601e43e493b1108252d43fe8c090c6a0c84178810e891328ec1e284891275447e88f827a9c9f017c0554d9b96ea36a406a8b50927717943138b790a921f24bc18b5e891328ec1e2848912760cdc72787972f1a23e499188f7252617943138d9b10821f24a7b93b118c210241d5846f07e610143fd871b194d393ebc688f72526189ca7b8e4f1ae63564420978718d52c7e21296ae927728ec1e2893b174a2c7cbc688f72526179431387c929ee5e0c6784d9b82b251a46a94ba58a9215445714b1f8c6a0efcbc68903106223ec9c388bd11f217943138b1f10821f249d8843115a20c8699180792976045c3fc97a506420ff258fc5e50c4e1f24bc18cf4927717943e48e4f276210c467d4489878a122431a96050c4e350c69f85491275181e6cd807915e1122630394b51a910f162448b2d09122ff41e285870c6a56642f892ad25e611f42488ba52c0a15d431387bb287617945ff9635163d2e961e292ad25e61244bd08b898bca189c5518bff0aa22c7e3e49597084e2f9a1e2c3c5090f0cdc60487b3090e0fcc9df44878f922c7c06a8bd4878b12cc2438c090f664efc1fc83c4890f302455187b3246650542438ba489132e24ae8955509121e5c31397c8a8771f5c33c943aaf9f2dd45bf97b9834a10a4ae6d7ab12ae522a244c48916fd555625995552b9a4ab2aaad78d11f64e1c47688f72526056425985e52aaa5ee2be3c7b31ab155562ba83370802581421993a500b20e4c06880cb01aa060c0379555093a13bc36187c90fcd57462598607255a2dccae6c7ad2b992e263138b892ba24ab497984912f425f1cbe4c5e50c8623dc9a0955d291610c45b157c78f5a12ccae657a1880206b421997a0aba35744be345038a06229c2ca57c79c9e2dfaae8d78d11ee4a4c25995d12f7357343d98d592d5e109467d55cdaf1a23e499188f72526189ca7b95ccaba3179431397b9077e5e3447c932309665742ae6d5cd17495ee63d98ae90aa21f24bc18cfa974b23e499185e50c4e1fd438d8ba4971312cc3038b73255a4bcc24886270bca190c47b934125261eeca9987a529ee34fc20081ad291a0fb2303c60709122e22303c6270bca190cbdc86071a915ee6bdc97c58f663522bdcc8f9264657462f286270fea1c6cae857a3af462f62ae8c7191749573638c87f4aaf71524ae88da8aa0707a4167543f8e3e19ea88fd5030155393e31385e50c8623e49918a77091252d41e24db7a9164c5c6d4c3f92b710f1631385e50c8623e499188f726821ecca0a948b0ff2121cbd583c51749335e3d997a4974b23ec47688f9264623dc9a087c90ff21f943f087fd07fa0e94355957a963f179431387b314ee251c4a6934111da522c3f28409072611ba53bc7b32f4512263d9848894cb1c6cb954a3d8e36143a51dd7b914ca35ac51d8a3d1b261f34a2f840902c649ec3138b1f0aa214dc5768a2501e629dca8c4b1f8bca565a51ecd93101228ec3e685e5147a5cbc3de97ad19ae1604bd697c7242528f6a2f84090bf24c3c1c9845b2f8628f257ac5512b2d28f62f297ad288d28ee9d1945f081236dc51d8a3d0c4e17943e495970a9215446d48af5161b54649b34a65af7235ac58f8d932faa2e942f293a314ca5ed4be4895094cb069c53297ad1aee2e0c5128a232962393c5764a658f9a17940d3911f2f121f9449f936b2caa15242a88a6514ce393c586511f8bca189c5da8df3247e1524ae64ba58bca189c5d287b30db52e969d1911f2af22e9288fc58f0bca189c3d997c4963f364c58f911f287e5f529c5c15b271550fe9d1978902761794bd6959917062894511815b27162bb4941943ea23f2c7c3d692ad2f5904c60d3813124752c7e2f293a32f9e2c7cbc497d32faa1f343f28937127e4c8c9b596550a66154488f516181e649ea88fd3a32f1218ecbda803f15da4a0c06a80cb0e525f5c2c3814b223e158c013866703ca19e44e987bb0e364582bebc7292aa61ef4674871b239504c60eb80bb02615f569d18d4cafa74e8cbc481a703820fcca214b1f8bca183431a8bb51b6a48fc49f936b2caa48cc29b8b1f26e6381abe8ca3b147a009abe7c58f27465e243de9553208520d6ace93fc891317943138643282a181c9df88f909121b6499197ab27ae1fd40d0871b07fa20d40a057cd8be2384a66bc62f01aa1ca4910871b139a33a44e9979b19ad5f0e0a797c2af97595c31a85f32e5a5bec35087bb0cf2598abe4d36b2caa5f1e2a48d7699af1b6c66b57c59b6a))) (q (ReplayFast.packedGroup 6 0xa5c23283e89b6b4e943e495b3176a53046da55cd8c5e606438d8ccb034a5732c0cd6f51b9610a4b844cc19b6a605c6604b5b976a2d6cc0bc71b2de93e1e0e180ff239a3e1cc0ac71b15815ec622281c3064204ec25e88072f622e0c1c987ad27bd604e1d583cd29e560463198637036a48bc31080d90ada1402c06c6610ce21eeabd8c44503860c8425e88070f5a04ecbd898032f5e2e0ac02c0e30a395ebe9ef97892f5e0c949d253df82b24f7abe7d5af09495ec622281c3064212f4403862f2f625f3a9efc7c927bd5f3e3d697ceafeb5ebc5c157cf99fe4f862189708a0634f842874f6f8f461fbc330953296972d2c81897f51ede6012578c429085e2bc27b7cf6f072618ccb02980f0e2618bcbe785ed0f92501a86cc42921b150ee3658edc9edf3dbc38986332c0a50ecc06980f8f665f3c4aa8d58b01b18bc840980bafe2602623797bb88125c227b7c6332c0a50ec2028729300e1ecc6588d592f763dbac03c71321016016c029030ab9b10a4ae658058c665814c0255cdab9a33a2c02d43b30072e0cc00c9551ab95ffebe9903eaffb0b3439457fb8d9641da7adc0e10e363d6abfcc5df0bda2ed262cc951129e2324493850f0eca13e462c57f3a1e608f479157db874a4112784d1c121a2090478457d39f6605e476257a7846e4662b0dc2790422110aa5ad7db170152a68b991c10eae47228f0c2732f4e09ea818c445038606043898b4b287652a43de95fd211257f43de908108d2118c23695fd0f7a04fc39482bd059a40c487cc0592c0940c61dc905120be5e84be9836f20611cdeafe92a723c2468439b90f8a95311140e181810e262d2ca1d94a9296a5fcc20295fd2c3552d638994b521055fde18b91a0afeb2d2c3de5735806e53fe15b93a8a96b56bcbee4b4b8c6a52d4b9a86370bde1cb49c1944b0d422d2cadb81c12c7653d426794feaebf0564aa554ffadf2161c3dd86790f4249bc2eb817129312d2e2f7938328961a843968533097a5be43cb86370c6a161ca7f81c12c7653d426e84cf09b62d2a63dc62f18f52d2e0d580d90d42120c3d6943b0c5e1eec33c87a124de175c0b8806916961c4c63dc513118e253c3fa4b4baf122d2c23282b72ebe35725a5c2792582244c5a5895518f553fe20286370bde18d49c1944b0d4254cca7f57d38782356ab9ac6352c0a5f4aa9fd7352a7d5fce23b97f121055c26b84948aafe30b2439457838b7e1882b1ac69b0d3a169aad7c6630ce21c8aa5ad4b50bde4e0ca25971b0d42034424c54b5a8760354394844503860604389908329532024a1dc44503861d3419094e5100e12f431986510a665814ae193cb0f7a37c684487b31b0a2dfc6ac8ae91ae605640d297829713177c2f48df08e6f0aac659432194760c840c087371815224e27c85370e76599c40147378e6e2cb45c4813b0bca0e749c587cd2b660d8455181ad080217943138337133a2684a4c8c0928825f2444984092b2d2e2659685e502760e749c58aa30f9a04ec1ce95b30bca0cdc3138bff133a2684a1d8c090846054caf188932b2d1cde5968b89296a1f242f2862702762a8c2a892331d06565c47b88fb120630249a088310ffa1cdc1d28bc117ce0b74178873b022a301c0378079180617c4a124737a70e23b44cf899b0f9257243f2817b0d021aac3d7807700f22f9c36a8737295152d609d8bfd066e1f240d684010bca189c2199787274a0e4cad98bc1133a2684604944102e203545ea871b1126190447b88f911f64d0445c88ed0ffa143c3f3872f09f21b3c60395af1805224e29985492c6a224c6014b8997121f245ff8627127652d2a1dcbff0c4e1014a1d893b928e4d0449d55af8c7212bc96b85672a5a0dcc30d83ec830306049be95aeafdf14dcb2a538982be5e341ce938901a556be0c095af06415fb634f8200ab5f2e0409d890f873a56ba387c39d02be4f7a0c0ca3b06420604387890ea80f0e243f253a9817e0362487c7c90bca4ec42188b5e912703c4047812c8e1f1c3c44985e52751224e2f2813b2f1a23ec9c39407074a1f249d8843111260ccc62648938bca04ecbc688fb270e501c1c993a48e1f5e340ac88f726821f243ff9469086233c20c0cb811476060419046b18f9218bc0ac85ed0b061ecc9eb95b32dea237436c88e1074a1c6438d870f2682212449b894d29161ff435887e10ff210c41fe88951126243c47986d509421cf20c0d5d125e60cdc6a581590bda04ec9d2978708660e4c3e495b319fa10c4a4589591b1a31b4476938702a61f9c0c080d5048e090495390b6afd7197c96457e98d464b22bf3c1a52b995f969a493d6afc710146db57db874a31b2abad5751ab51826422940686430c84605860906425f6cbe957e18ade14b2befc6352f3f4ab4bcf57dd8d361ee2bedd7db17012db6a618b6cafb753043cb95fcafb3452c89a82ab215d5f5e426938728095f4eae88b808c130c843048c0aaf9b18d43104609864218245c057c9866e11ba304c3211476352c97980d50c125e8e2008db68c13035419b97a31b6e0cdc06580d101aa10ccb029787274a1e5c23986090c164f6495385fb03d60d441b7837306e25d642eb802700ce4a7c096878b122631b2bd1c0d52f4636dabd2c639094e4b5a6dbc62f1ab632cc2148db6af47032c06880d50bda10ccb029787274a1e5c9ec95fd03d6) (q (ReplayFast.packedGroup 6 0x6b401f87b301a61c4c5a4944d16fe31ac57480a900ee3b125a4c13f007e1d3439495af057a4b943f687230d2651345bf8c6b15d202a436580771d851fde5a487f7301d2d2617f8633301e10040d6803f0f66034c38995f516fe56d406c8135207e2d6c1ce97c48fef034c3a697f1274a1fda487c30b256d1fde3d9813b16fe243cbe242ffb01e1ecc06987130e9a5c6c06a872916921d3431980d50e521004065971b0c6e1ecc389813f06625e1c23784090f921fdc3ef8cd3073a2d645b582ff1745334e65f8da705fe342a3fbce89236645cc2b1913f05421fdc6694d159ae632c467d86c905ff152c17f4b498e9a1bbca268b7f18d635cc979965300fa3c8a491c429085e367244ac7c92916256447693ab0fce1b2c64447f7a916239c9d543fd901211da0f7c1b70f5a2d2c06987130e9a18bc22285870c6a054c30486370e5a5bfc299848327ae1fdc1df8401035a144c45c892316924b04a1787691a2a43cc8ee82ab07fa225495081ef044608e488e8f23024e13747274d159a2a1a7431087ed0e452d2638987ad2dfe1cb49eb874d005240c486c8b490052530286cd3d70e525fc416693df04f51fde0a9872d0f5a5bfc9eb863501a61c4c86c87f720ee50be36592f32e4e50ba3fbc6370c6a161c3a687f6a85f234c63452f38e9a50ea86cc1530e5a1eb4b7f93d70bde5be40a580d30e261d340e1802921b22d2497953dfa7ae5a0426e911ea7af136ca3752f38386034c3a6815302961cb42f796f90052530486cc729080a56da818c7ad2dfe1cb43a6971b1f0e0cc42b684990cbe198434b874329522d263ef90768c132e042f68b4b01a61d3409d88090f9257445a48c6d296a1b2c3f38609127d2d26200802908ee0cc497941b79696034c389862f036e40c486c839302765bd43fa894d0f9223b4a0387e30bda1b2c5a452e587de0fc42199226a1b31ef40698713210218bc069874d0e2606ecc05503181a61c4c3de90810c5e034c3a68713027e06ec3948325301131ee2ef93d698b30c5c8984bb58d260674b5341b79696034c5da81b707261cb429986350e2618bc3fa8951129a2324476850f0fc613e436487c92e1210c4a0385ed2b7d24ae29286208fef1a7468a87230df606d431041b781a61c4c31797bb0b0e18d431b872d0a6624ac0db80d30e2618bc23782f70fea253c49387650ed21b243658c592e4e1ccc62a41b781a61c4c3a683f3080210140db87f70e5225444648c7b1ede420263dc7130c5e40c2495c72d0a66034c389892b2dfe120c63d4d158d3a1bf4391492b9a2a18d4a1781ad21b212f439686370296054c2c380d30e9a5f3cc06892b08ca10cc97294b3019e572c16783e50c421404b9393deab971a8c15c953307e152cec0695f901b2604400a95330cbe1a54a59492b81a614cc389862f08de0bdc19280d901761fd44a8894f1192249c287876909f21b24b848431193a33e44958cf4ab7f2d94b938b68a85f34542f796f90e5a052c0a9858701a61c4c3a681c3285e5bfc84095b78e521a7419280cf0e461264237867509b61374b0d8026a85f034c389862f2f7650baa60c713207d50be7b7980d08de0c94c084d15a1b212f406987130e9a1004202846b0e524204389874d02a618d431795f927be5c9cb8488d3085210c468a53dfa492447a86cc72d01a61c4c31781bb025260227c3c0d50e512ed65a580d30e262ed43a68f8721113e8639490829f0f5f3c8414bb59696034c190c74d10110676334872281a7034c19097ad033a034c19097f9072604ec31793df2b962ed26dacecb107f56fc8114321888a070c190880729ca034c0ce813f1b6a42243d98b7f1ae631ac3e48159285d0676069844503860c840ce84050e1e36d441f97ad208520fe41f80d3088a070c190819d080a1c3c3198405035a56d4bc4813516b520fe22281c306420674202870f01a63574bdc8d8e8e1f201c1968476833b034c41f97ad01a600fc0aa844503860c8409d80d3107e3e1c3198df1035a00fc31b8023004a163409a870f0cc219a43f6819d24f13e1e2008df1af5a573241fc0d31b6a11140e183210c66201ca7293cb2b861944299883f080237c241fc4770f121e3c7c3883f0fbe477c7adc7f3243120fe0e180ff244260547d040d3888a070c19084bd100e034c06a8b8302b22bb43e494c319fd034e22281c3064212f44038b83088a070c190872d1b6a5bfc31985ef01a656dc25e880708da118c41f81ad1252054c2c386371eb64ea406c83e929e600541b7837106e60eac2eb80a9099e1bbc4898c6e9eb717b422281c306421cb46da96ff0c6617bc06995b7097a201c2368463107e06b4241853302a6161c317971b0ada032c24c86613022604c6378d771b1201f445d483f8e5200a465a8d5d254a4362069c44503860c846da96ff09061cb429984bd100e04ec7ad980301a65e249d283252fe9034e5c18405300618bc0ac97af206a034c3f994ef107d3d6e22281c3064212f44038db52dfe1cb40a997b12f125304c0193a5125204a49d480d901761ca465a8aed1eb633faa60c4012f6a251c9a094c0af6311140e18321097a201c39497b2a9835c046ae4db5af621ef25adc433274a0adc1f4470fab9a36d49d483e908661f245ad870f198136d622281c3064218ccae680cb29824e946da8b5b073a3302a60c1290ca2) (ReplayFast.packedGroup 6 0x367e21491e6813717242fb8acb100e18dc04d8d9f2522061c05380912cb65eec067832519a64ca2bddc0a700de04ecbdd87bd0e5237c46db846504da4ee47dd977927b247b490b842b2b41596e33686770fb65d62948cd9f0b92026c09d97bb0c6617dc32685331596201c0e19291250e5c9cb2d97e2adef19dc33984812ded5f8e6f897c1924657ce9dc96f4a8eb57cc06794b329a54a462fb819b02ca053456588070c66193431b94752f425f04b6993290afa033c94857c18cce19bc37452918ba6172ca6980d9296602ec9489264af43199433686e8ada7066c0b287c128b951d6a3a965b864a0f12a3ac5f70336172c0a686330c9a51d413d8201245652ccc085475a4c217dc0cd81650ba6053456588070c66193431b83310afa5e84bd9965b01b25b4c05d827728ea14c2bd9c48109fe4ca2bd1c6b90dd1367e0dd809a9247361457489231b3d596e0b285cb0cca52cc99484ff0c41026ebdd87bd0b922b2c40386330bee193431b819703265d3ca8d952b02ae174c04d80a70afa596c9a7819f0c3e534c192846f19a6102493786650cda4394374904320f61f749ee565b900e18cc31b840508d6117c286929f092e06e4a6980d9296602ec49987ef0cd61ba4b2d93b91f763efab2dc7bd277240fc9ec862b2dda1f7cb2d9708addb41ec2c991fcacb71b24a5ac4291aa54f6649194b51ae54a7e31986372752534ca5982010e031ef465a97ad2159172656588070c6617dc3268637075a059c9ed96e303361ef40a685c9080206b421993a502565fc4a7f83e907de07ac30b861b0fda4a7c9ec97270126135427385d70fb21c0419e965b019e4ca48729081210a1d3c83d565b9596201c0e1833d01fe033c99489ed2f6625f29ecc12b2e82397c2be97c1002a01843ec80d92cb614c294fc43308020eb49d294ff07d207ac0d683ef27b6059cace832504be09b4a9297c101b21a9c3ec802124ed1726b71814d029204ec1d693db02ce17dc0cd86330c9a2b2c40393d90b92119409597f900be02b4273929f0e524ade6f8911927725fea94fc1e7019e4ca4336821a8b934f6456588072dc60eb42e4512f8d965de47ccc305256d3d866c7862f2fc917260a4813b27b6059c2fb819b0c66193431b81c3036a049c2e497270126139c3a380ff1ec2446436588df1f312b060e180ff0e524ea495393b9228e2b047cb4f999b0a3e645744f61827628945118df1019e4ca22e4c12700de04ec3778e5f2e8215f400a806100be172494f89330fb20a6c3a294f921d64464bbc83051ec23dec171912ea9f32bb4747cd8f18de3a3c6bb53d98bee2b2c319864d100e5b8c0a681490276059c1d6819b27b618dc0e1959d2e6602442be96ed19a653e49ec806f0e5203649d480bb2f46096c9dc8fbb2ef2456c8cc82d51f2d5e8e2e497a3245e1ae4a5986e8af471724139922f29660802bd0c1ab24de580498e56ed88ca094cbfc54f99596201cace86330bee1934b99857d075a4f6cb7181670336024409d81c319a637c49ecc0cf2c024ca498ec66d08fe19cc24096eca233237c63550eb8d921b2c46f8c889f771b2446f8d729e2f1b3c6ba4e8f80f61534367931c9d1b199c33786ea9b6f11bc0e1844299a7199c33781e703ca1ba41394c958736352a42cc5df29f11cde00580d883df5f8c3de81ef3005182605d97e683df2024bf180d31b6e57f43de846308da0eb41d883930f9207bc09d818f031a56cc6d98c95085e3a34747918b1e2e08b486c911883df07bc1df97e301a636dcafe87bd08c60eb4bd1844521f21cdc14e82bd0572334c30491d31f7643ac42c890099a718248f847379b6e118c06997a303de43e4b0293d9075a1f24bf195fd0f7a11b41d883930e6e4ea4005800f00820d6c335821d2f411cde31780d10e6e1c6c6594737abfa1cdca0387852cde2e220f7d7e301a636dcafe87bd075a07bc669580f91ce50cac05c1a52f5536de6db8808ae6b10848f84db7afc657f431797a301a636dcb9a8409086636346a5948b0bbe255c4ac86d911da31ec2ca9433027612146368193014e35d2bf3c05b01f15cd6be4846f065a5cd409d8d8d302e32cab9ac46f03265cd487c4db7afc636dc2048d8d2fce356abf2d48b0bbe5f926dbd7a308de0cb46db58098f7a600eafe9088aff30e3c1c387d706b95e8e20297a2afeb11a4be157e381a6053c3cb97e32f855eee0a796570762064c053803d2a0d5ee609f832508ed5ed636495ccaf6703842188f3caf63137426d827b2f5f0124a89573b8d965732b0dc497092a20e401e869704f557c603b8ecaaba301e476555cd8f9210a4a0e55cb8cc219a437555bf8d96249273dc0771cf556de27386eea98302ec07c54b58d9247b2a59c6610cc61fbaa54c13506b951be31a943b8b4e4ab4b1a94f4a85f1f24a4586cb2be14f7e25785d6921f1b2448753d7abf24b9641c96fea5830564a6152a1adfe45ce3d087bb0cbe1f6a86cc217043201a435f503182e6134a744d3d71072447a727c5ef2706520ca254d9f81c65cea6cec4dd256a1262686c46120c1334e231905e96b7032414d44ab89564b5a5a5c2ab21f52d2637f82988fef023410882708c1310c42178d0c8a2707ac1a882148a1b101439442ff8a1a17f428941ef885210bc6cf41b78b8617141c640d3969606dc0f786090fee04fc17f980f0802))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c2f68e8d8f921074a234cc1819e05aa4fdce8d07464c144fd87c28b5f13e4071853b2ede07142d788c510952526317894891cb33046a848c18bda01e436488c10f5a1684955848302761334472817c91831fd4bae89510b6a23042654ea589061eb4b7f4e93ac3656aa660ccc12d5d3a3e14f90e09d1b0564a348d509be304ecb7a4db7897a1cb468ac577101533066a8842519e531667528562976b1f341cb87e4916f18bc6d4487b874623b49c38885116e48fca7892fd06d20dac3cf812f069e21ec0ef4ac18f661fe24e0d37f1139225644a8b809247107492d933c912b026c6b48a1b0f870e8c0ac85ed0f9210743ff925b12b2257449a883d26161f9497e817f0f6651ca380c30727a11b96458848c8b9314e40739624895714e407381cd29b2589216bc8d111c5034e04d80d283df01f40c141ab8cbe54da0c3c16b0955034e6b48b811ab60e8c982409b81a607bc56588070c6617dc31b81c30b92026c1c983b108d2118cbfa8187035a5814a79813b029205340c4818d03d202fcb2d945b03564a1cb9380ff2e8e43642c586172c4506ae3de86ef05ae43ac0d586df8f6641ea0d5cd731a9217a42178894830f2b2c04d97f507620e4c2e486330bee19342998807030e04ec0d592872e4e0b5c46f892285af1f24ad98d8e83570b5c87588df0dbd061e565809b2fea1ef4234846d0762172431985f70c9a14cc403934f030e1b94b9897270f8606ac7468bb529f249bc06b93b912461ecc84041ab8bee5cc49a781ab0352187c30c8acb100e270401b80430e01270631986372522534c013975b0cce079418f47c38bee1b94b9881c31596026c234934f030e06ac319972701f65fd43de8463100e2bb46ae8d890852038cbd68f8e8e0358e40ca46e59596026cbfa87bd08c60ec41c988070dde0b5c97986df0f661f0ca5a91ee8dbf35cc6ac85e92b990c7e33a8723059d0b5e3e48d770bd25c8c6c741879596026c234934f03565fd423683b1100e18cc2fb864d2e36035409380d10dde4a9c0ca92912266079c8f389131db9026e2e486330bee1934565809b080206b4b02814d030e119409486de830f0b5c319809b2c0a05340a4813b080206b4be185c91596201c2fb864d0c6e11bc18f86e5030e596c38080cf1582316404984d5265227040f2950298b301bc2048533225e4462560c13b15da3a3c0498a2326512706ad795c127b20d6c2eb861707e11c0609d92a72752036400a8e5f0e025c9c27391190d962b02372c09b08025f0c16b831f0c6658140a6813b0b9217dc3268acb100e18dc0e1819b0b96059486c86e5019e5bb4b008c590dde47b44e04c59829a5d2c89994f92dcd2706377857d12264c744e093288dcb1ca495393a90e0244649dc95f3281a352218fc6332c0a053409d84011596201c2fb864d2e36035409396d30dde4a9c0f391e7122643ac4e042d781361004be186332c0a053409d81ad0b9217dc3268acb100e18dc372846f063e10240378187014e0284048965b19a615f499497b3019e02ec05f87291b6e0b5c13387010e263454b9e8cab18b22b8a380c7290e010b5e394813b04e60804915865f0e8a14c424f8cc10e263eecbbc9199242a0b5c8ad4cc19982363c2c185df2a7136de10f84ad0d7a14c2372c46506621b7ea7f94f2863f17dc0cd816504421004be187bd0c6658140a6864d1596201c31b8445038636dc94397272f6256243a396390dca1b7c10f827103ca0804bfe82b9053a033c89990e51d923d24842900b2102408408396490de60c7a6dbc19b02ca174c2e59605035a334cb69857d2f6618843f68db7298214c26dbc74525a61af413c409b8b9218cc2fb864d1596201c31b809b1f7e04ec0a4814f029a46b47b081870126139cb2d92b71b6e1194bf88df11d26033c94f80269d274a9c88c93b90d96447474994758d7e087295bc13b080a143495b4f618c6646b49438fbf029a053c04d8acb100e17dc31b819b2e9605947b094f928b6033ca3a54f98cca19b437554759596201c31985f71f7e46b4943819b029e17240b28df12e4e04ec32685332f813d860b285cb029a053cb73963928ea516a6f8c14f027637c40678f60a81b0e6c81f51ed922644628d6cfbf029e1724980814d0276026c56588070c6617dc32686ef281a46b406791ed29f204ac056805f2fe20b0487591190e264472a7ccfbf0b9206ec6db511da1e64704112911ca7b356bc3ed819d8cbe06728f6c14f02763d8404594f8a35b1bbc3de8729254e37c4875973508ca4ee481f93d923da485c8d683632b415cd68759119277243ccbd391c0a81b2b2c403809b1f7e053c0a681bb0dde172409d86330bee19340e1819b02ca50340678f611b6e119419596010afa4c7494f9328addb0794964866528b53d860a6814f029204ecbe8842f1ec150363778729254e37c4875911927725fcc78451e783ce07a4489914718913efe04d85c90c6617dc32685331596201c31b819703265d3c0b0816523ce4a1cb9384dd09ce0274b2b8fbf269e187ca6992912eb649bc33381e50cea1c8c167846514464a7e0f389b513b227f4a0689f4a5231ef4872907b144a1b2c4db4fbf900e1014235845f0a1a4a446f8911927721b2c7df52918f7a4a7c9dc89232dda40fc36595ad0fbe5cd463051e78bee065c0b28193013618cc32681272e7d) (q (ReplayFast.packedGroup 6 0x22541c9839727b6352a44ad76312ba4dac5068a1b0f862e044af88a51f7e22541f98a49035a4cea506c5e5296d146628c8a0d0bee5d8c4ab86d926320e4c1d0839718ce3514ace8167032e04ec01e8c7b1af94c66bb1895f114a255c36c8fbf112a0fcc6aa8633035a4cec0e08d7d027631ee3168c7a941b146450687c316f54b4ea2694bea56f18b49b0522da45a379c3678c90a45b1b2c3648c86a4030c740719716a2670c241838aec9f2715cc3964187ab32061cbb34daf8c5236962f295ce9b474fcc4a04cd78b5a535a524cd5b0bca1f2420e93b08a3318bc524851898ef18bc3fd4b4f924e253a528d0231d9608e47ed44c78d9217a447684c70b6a4eaa527c54b169d29262f286432ed223da4a2c39707462dca44ac40f27a9132629b947c834718f43d9880d2111026e44a81a30136053c319911d0bee053cb2b86330c9a4e0c3508d9d08fa161cacc85f7032a059431986371289026e28c84c90136359a4a2d5330f7619e4937922d226500f6b2b9507029e00f40c94519813622540d18acb101622540d185f70c6619342b585710aee1324b978ae927b23612264c89503462b2c04d880b013636bc2648895034617dc319864d0aee15c42b58ae10a32255c99c8da52926368a28cc09b034618cc6d7858f1f1a335cc058d50899336bc44a81a30bee18cc326809b02ce31dc1c98197033604ec03784c90ae615dc6b0973d1ad51326264889503462b2c04d880a899322540d181670bee31dc1c9819b00de065c0a6813b1b5e18ac2ef858f0c6619342998acb013615c42b587790f7a3e342cc88dd11c623844659289129a14640488a49090a13242508a4f14a22512524c62b0bbe04ec2cc88e1129a2924525894594ee4ca40678ca88a33163c24b806f0bbe02b402d8d61090a3e4c90084c9128a14645824945a56e25146404c778f9222546d781a30bee18cc3268acb0136202c2ef858f0ae23e343f289370db231dc2428d60a4e70b5c63b4daf9b5e22540d185f70c661934565809b101618ac2c787910f7a1ecc98c9269889a40826d7c7b31b5d3a362428c769b5f177c7464b4f8c5612143648b4e9a6b13e49694cd7835a177c36c8cd72bd232a409d929e98ef177c315859498b70c1c67e4a1f875e31b20d1d4ff034654f469a41a3a9fe316c69a83a129fe534444a817518da35d450d8a1f2a0617a40d18d8c98b722542fc8c5b0f5a5cb4afe4c5ba9fe316c20e88950bf2534469a83a1072e31dc317970927b2029c93494251b5d34d6a7f94d128b633f262dc8950bf2316c3d6972d1a69316ea7f8c5b0742225469a814f24e631b269ad4ff29a222540ba95811b1a286c50f81a298b75344a7f8895083a516cad08d35029e49cc62d55a18f92177ca2344a98fb212a2955c0e309f24aaaac0c5df1b1a053c9398c6d06320e84bb24c5b98b65d92a9ec3971a9554de15c93a898b70c6462d55038c6a17cc0a79507256a066224ac69d09292d3e2f48b4e8333059c1d78198a7fb595c23e96628ad3129c2b49742a4e7059c05383af24e5442e9fe86e7221554061d7951aa9ff026c6b454d1a9a2026c4069808a9a32254be58aeaa96b18bc1fd95b8952b18bc9b0489581362a5444a54938c5614ec27c8485256e233445c850aa8e717d42b2864aa8db2364a4550eb907243ac24c545b883a0c1cbba540da4b6226a955c1cb29b24b4a5a7c59511c61b64944893728d922fe45f87e4952b4aac5a786b1152a2df49ecc0e309f21074bb1895b12ba234498592d30b6e072a99ec7090a012d6618e8458952b2a543199726969f2a54358971b15192a5695586b1152a2d645bc41a38f6618bc3e4841d169e4c64bb1895712b21b64bd588ed18f616540d081a30fca00cc0a08507089a20ccbab80df81be00225accb590f662dfa5acd6170c5e2dfc2428b58952b2a5495586b1267a4f645bc45af81c613e431781a5081e07242d7884b0b6623129ecc6b116fa4adc20e93d1a76a522a99ec6b116f24aac54a862f0a9a4cf418e871329254cf63588b830ad61cb26dbc3072eed2d3e20e9708952b18bc95586b11b6e585c5a78a95151e12143d98b59883a4f425a7d6170c5e1ac406a933d0e362d545a78b59083212143d993d1a9164d242ca533d8c5e1074a45970912ae1ecc9918b5907f61fea982c7b32e1136de3588db715194b4e29d851ca56f153427c953ca5571ac45bb529f88060702948c7b315d148ae9dc903ea3df0dc42eb51ed8f6633ea4fdc5ef2705248e2da94168d6327ec49186b0a3cf17d4253856509d9248e1d181ad02b217b43198922957b1ecc55e51ad8a9a045a875c69d059d3a4e1ce8d409293120c17f46b1a1d61ac2460c43119e51ac60ac85ed0c661ac46b0862f0e261b242a587c92eba3e342f78db711822b82358c94913f606b41df81590f923a4c3198db70382359c09d86b09d273a4c570511d8bde58ec7274949a23a5c6c4fd840312921d343948ca90e2e2b8418b912f867e407288ec9fb080632a44a487170e9a17b44058d610c5e1b243e4975d097a3e324a4c94921d75c6c0ac90ea92930fcc0ac894921d72b843e48e93a98633ca4a4cdb70f7a3e344a48393074a318c6b38d6b1ac20cd474949499f1a17b44a44fbf8f9253427ddc565094e17d4ac093248fd309ac1de44c791da22f43f49501098d3e3e44f84569ec3) (ReplayFast.packedGroup 6 0x598e1538ffcac833f6c1118ff4ac3753fc822558d9cba1882036c21100d955ee04d8b56aaab5034229553f862a11529b1d36308a954e62aa8646aa6b57043ca54ffa046113482954bf920a219a477c5a329061692191c8ef0645323e04d8c8ea91b54d4451541d8f925072a21c045254d51061d083a3168550f67658fdb044e3fd2a03c09b1afd4fb618084569f7b026c5d04d9b8eb240ea225c4470896404a532d2932641172619a96408ad34764823450383d607a41f444b5808a5fa201ec5191ac600f431e809a8623057c21593ec81e31a7434d85a081a72034822403d8a3203c46cd85e501a612d409d814f029a00f418885f9014615a4281944101a6366c25a814f029a00f418880a30bf215a428184010c5217946be8d850a6e190453288f711f64f349a088ed02ce52fc6a483fd28660cc463545038c5217943d98d7d1b0a14dc32088f711964d04a5f97ad0b9247b2188cd9b007a100406984b5027618a428c8311287a3a0c63d88dd0db24d0449b8fbd0a06501c6b745038802153c2818a3aa87b0c446cd803d0802034c25a814f0c5217946b98d7d0a92190453288f711fa4d0449394bf287a363a188cd9b007a100406984b5029e0c42a1ec3fd0e26563201ec0d3096a05340a7813b1b36179401e85f9014615a4a1e87b328833a0c63d85330db25d0c49b85d3279a0e4c1d687e50f9a351429b8d46a87b18a46ac8d7d1b0a14dc32088f9264622dc06a8cb0a80f140c2aa8d809f7b17941c983ad0fca1f346a286db1a8529961c987c91b49140ea4697c8896b366c06994410f2e12d4a93850307625d3225acd9b28821e5c06984010f7a035431485e50a325494a7f943d288612d43948a651ade360438a85550d923ef490b81290dde00a41fe44b58bca18a406a84010f2e50f4a218337280e35bc25a951b274a319c6a29555286512d63e485830c5217941c983ad1b4a4f8c6a284b52a71501e31485e50e361f24b84940708120e4cbe4543d8c5235cc6588d7d0e361524a1e54ff81a6366ca2084010f2e0c4606a86290bca1ecc6b98cb11afa1c6c2a4864111ee23f49a08927297e5eb4364876905ee0c441fe83b118d552fe200948b267210246a483ad2f9151066cd80d3007a549c1d897cb2e9a140e2ba80d12cdd00f606994410a0600f2532ca650a9e28ea281c0d50c521794281864111f24c8ca218a652c363552281c0d50c521794a2185031ade35541fc87f912a2253445388ed0b2a12fc3e487e08a07160c31486db0e36140c6a95443995a1b6c655510b92b223b43f0403d807a03542f2910a807b5f0c01e83f30726510aa20c0d50bca1eb43d99795221718a46ac8cb11afa55ec6b94d9b8c52179406985191b36358c3de8f8d1ace1b6c6b085f90146442c09d814d1d0615a429b8d64a21703548858ca910221ca4bdb4d9b8c6a5bec501966283471f346d240d38a32034c078d4ff1afd034e0698519034603c46cd41818c5217940e181810e26153ca1ec6412e0e23e29c4d48b1b534d2463d40f1835a100431485e5038626144c18b7b03021c4c2a786412e5623dc47c8b7f268222e4a20850f09ee13e45be80f1095e14c439794c49b37068c28c8b768fef25449b58a0c8347034c0d184010c524cd447b93410bca14646cd93890fee04ecae78393074a0ff419893a718991fde3fb8da8a713070c0c08d808fef049406a87290fee4ee423697fe9b5310043cb83fd2aa610cc40484729b3718a499a88fb11da23dc9a085e503861d3419b81810f924ce46a293a50726573c3f2813b0f661e5c6be41a38c524cd447b934101a614640d18d6b274e33ca3fbc0d50e524ee484141a38a32358c28c8a07140618a499a88fb270e23e40ac85e5035a068c31a80d101aa32a438d8d9b0276052c9c495cf02fa35041c983a500de318c19a943d0fee084410086e304f1068e3de81a31acd366e991862903820fcc3fd40d39b36034c5bd4d9b9b36034c6bf41c582b249440e24d9b81a618a499a88f725263554b57842519ed23961fc87fa81a7239406985e50c5e14640e181810a9e190447c93231b361794317854f0c8223e499187132e5636a406a8d59116e32c26d4c5e50c5e153c32088f926461c4c3a694bf07260e94a9f8da92d815b4e20483f308dd36a6317832b066231246d48c60ad8306ec1fe553f872618d406a970b0e521eb43ef97ff0b4e597c83b54bf8c6a1794317854f0c8223e499188fb0e26573c09d80d5297e5c2c3d692ad1aa622dc65548e58a322ddc06985192f1a23dc94988e4a5cf019c97345039b5254fc2818950a72318a49c856018f925802b24d7c92c472024238561b87f21fe2b00d3e31b4a141ca0355f38f0e1ca2ae7c6292f09564e2ef9592ab931ecc52755b98bd25c8aad0c441206d560601681f2925b1974496553d808202fc15c96c1052d4a5694a8114aa3f18b43d99360aa070c1c08a54d78cca009a08bc557022d53463d99042a97f1554a1a549382765722a3ed3232e15516e18e8454a84b20cc0a04a6b834a29aa9f9c3fb062611529ecc0ff1e954e0e34881f4a6f34fd422c5319a45e1402939c06501f13a962429273149121462848ea50fe9071e42881c6949314d4a8f48958bca10743e481592ed21f0e47b937927b91466222976312ba4dac28c880d141a6024bb1895d26d6283450d87c31702))) (q (ReplayFast.packedGroup 6 0x3ad403496df0bae4bdc37685f70be6405c34a8693204240742c98d8d1b2235246b987f10f9a13049ba4917ac961adc48b837d0431621e23490228dcb21742c986e4922f592c7d28fdf122e5224758802b0d6e5ac47f785d10b861bbc37584b30cfa1a6434b86951f823fa42768ff30b261234458885d12020a741588fe50252119c1a14917ac963f7c0928916a9131e347fa49179f4a245c7f8877730ee0d0248bc6b729123fa4b588fef0d1200cc48b987788da3fd2b58c78325f14a8e95181f4922f0d0419c874d0f061e3c14e8fef1fd61bcc283871d122e22b4245922909665ac47f9564b84d609647ef548989c261da16fd48908810b6e16d901f2c963d1a16dc2db05be0bbc7ef42db9e6e0b6c7995885854e240270fc2c71c3d620e00a800d0159620600a800d0151050e097814289c7138c377587f8f3e0d32437c68f006207ca412c0e9104a21bac3ec68503e5617e1b2985e8007082c0018288b0f7414c830845d204561e61ca93d4abbf0e54aef58778d2e1bb29d9c5eb276561d640395c285af575416b851ca76b4ed4b3e5873900e194ac38c05b2b11616e45c985ab0df058c0cd970d024206be0d781d2b0db163c24295251d7d5db64af981a8c2315b4308538f81ce10640e4938f2ed93676bca96570d42053c31a85f303263674396584b82ce053c2f98635034e4c3ca2f81d306da06540a8805b309561ae0a78796b0d304bc0a05867844e08e4886405380a60212c32c02100260362c31c01f00220362c30c6a129e9527e00b801d01f944663ab875d243d324e29c949e992331c488c8c6e991b324464988df19194dd62f293748a3718bc28d56cfad9e4362c17c55130425776aee8112b05760acc17585f90c2211c106865706996176010801f002a52f2a6bc5df0bca3632077c0ef13ba276401352f383ca535c9644edda5e63b743678d76add35ba467d577faefe46743aa9196aeff1d643ab920882a317cc0a8977eb0b712142855859a76a14820e6c1a502be10840e658578cfe1abc262875b0da9615634181df091622ac43158538d22215c0f958519f960a7c7fe584f81860a6a265c5ad0b6e132a0bbc5eb0b6e05dc265584d8c6658a2c25c119017602a401397e7035e5d42c24c7070531611e31d81a72afd3a16bd58e84b08b191cc21d3432e31191e2f28646b083232c9a0981ab07f1ecc7b053db875a4f6ac1ec63320b960eea2f962908b64c3ac1cc1a729ce074a17ac20505e9248e9a088cb0e76248c3fe58378a5214b425780f883ff00ec0ff583580aa0b64105583380be093c0575831a166433c117908eb05f3f147e482451fa560b60d381d6b05760ac11d8237207960ae80d823f202160a62c98d7cb04f3f647d185931f9d12c635f84b0b04b11144a29238b0471f541b542958e0e0a52c10c6270aa21912c0ac16329126052b85c5572e15607e222803cb03b52641db505d834e10d4b1684012c0a4174ada581b8a425a1e2da87fc8c2303ccb43860d0c2214acc0cc5d303a5605e1d693cca9f7072c0e485b70b721814291d4fb0a4560560b181d8b027130c245474987be1d22c08c66b043d6026822901108d640d2a94d52927fd4f3e20b93cf267d4f5620593d4b00b18cc9e5553180be094c10d4601a9da1804a985803834a103c0e457fd883a5f8e9a092932fc5536620e85452ed223dca6c57418032007c07c48e58c522392aa9d553076d589629c96248b2b176c2ca4b898bca2e22aeac5dd2ba95cc608c9740adbf17e4b984b5b8e122d6aa98c5e92a61591609496dea9df18aca774e13873a384aaa7c5ed2a9d12de0ad84b6a77b18a49de48e98a8223a2af1c5352c8952f606895e28eeb05a43ba536f8bba52f245dc53511750fae01783ea81bf18bc9b740dd81ba037a988c1a526824a4c98857fb8e762b6abfac39308ad5f0e07180e11a65536607185452f86191c2ff85fd0b520724a6c9804afe7030c93954cfa99e5ecabf2c3f308a95f8e92e81caafa3155cb3557c38a8a1914bb488f6af830384a5257bba68220029bdc41d11364dec9a0925caf6f4d04949843124ba5592bd9c8f70c89144e34c887886a70d4c28957b1957e01e464557ab8b1a162c1ad553f87f654fab05d60b1b15528eb3e895d01ce528abc2c39912855dde03b9776a8534dac98593350bfe50a2bbcc5e72b9d54a6a94895caeef0e640c1576f8036008423f80f90a555da6465929301c6514e0e581c90b6e514abaec15903955d6e2f394b6aabf557c677575782764ab2491c53712453a4e7498b76ae9b0e8c5bd47c382b217943e4925b0f851b86ba987948dbb1b8436e5537808254daba5c5c5072136662128d98a7db0e849f657478862522a36ec6dd0cf555fe2c4957eae87156c323573f8cca19dc3df54f182b253c2b9ec629296e5cd693587faae5b20dc45745958c4a1652472c71511c954e61898319189113ae37384eaa9275be42f88a0aa86b179436495390aaa23eca499434a3b7476c3f9920eae5722ac4865139874a44e2ac5c0e12b155c8e38a83170ed15c5e3d987e0aabf0694aaf570b80f20452b7ac6392ce24e8633d92772741557e070955e9e3f3c7c877822722354f1e9e38598a73f172c0b2939e895b12b42eb549f8e62527a449c62711255bb60a78192aa1f543c32055118b865442b60c1ad2d8559be5bb83a518c5) (q (ReplayFast.packedGroup 6 0x404c1528fc4b12b1a4c39153c18c5a1ecc9e0589387f64ddac48d7ab244e1eac310588f814e49b217ac30305e953a60b294e8a8435084321588d87ee2ffac45cc03090a3022c44c58b06b962160b1927ab0f31bbc135826d0325397e0b3838f0336065c02f8e5eb0ef058c0e9586995c20c2c6795859807a340294fc1ad253d2c0e553809b16055e468728a2cae1b18bc51e5705ada2292ab58c6750a010206459882301015a1e0b29298acd3026c916564b8d9a35e298cd3190c4139ae32f8e6aab034a4457755459f1a35b2a87c68f2b0153261fb8d5ea95f1ecc604548daf5a365aa44cd1117da1084682539f82c24e7aa30c791067d4dee399873b19c924ae0e7892a9cf71b2c1d28e7aa6ef503422a51818c4e543a86fd0df2292460489450dfa16a437c15190a0826703ccb34411f82c6066cb86811f0265494603b85e124a25aba9b7c7c922165c027adcf5b24394bde01a9544a5df04d4913843306b936a66d49314a5d712149b752298e7e54b28f1c02b0d02130c2c9848d2e561b5a62cc1ad07ba31628ecc2bf218d452e39d80e529921ff281ac73130b25352817c7310a8e51ec490902b91964d04b43941699d31c6c3898ce8a05318cc804c1c11fc300fc0984fb58bce4ec27d7c62f2e093eae21a84709e7b153c3224f2f900e568a72dc39d2755223e2138e5b111e561272ec5e30a9222dc93596549123069421488909cb70fe4bc84e598e7613e4b33967c9c9b1794a574e33a91a1152496c92d0f6d38c6035821a9c5318a42f3948d30f124be184840d08a9245e2fb94809203610447b48f18bca4ebcb8c487f91364dec9a088358b561ffa40ac16f2475024e0b2809324d905fe0ad839d02fd1e961ca93768f3b1f241d193328cb7478c87082a7229515a620e84d1af76508a225d2b511dd0b1e213941c850f11e447841f58ad24764225903483c71aec96241378a0e1304245404bac96245c0fa89310096078c14381370d76086416392af0d760dbc1bd8e411f8e3ce440a92f700621a2c81590290a0e086c00a805f1d6e1304084848b116222b442e88db1202621405a829d1ff24a6c8174137850e078c7f09489026d0dc62fb8652826f24c47e08e311c661bbc259879d1fe61e9432d8fe90d2e13443758371026e48a23d2c29d05623f9423383b5077a20d41a1479d8dde1a54a3087a50dd61ae42f887be8cb71a2c01886e512010a1e1438fef0f060b24baa455f8d260a74392434d8b264b7449787b6858f1aec1428e3e850f1aec975902d050b0dbc10c41e39f563e941b796b68097592c48b81f51262012c7d18fa503c64bac7d941e3a55e3cbc7138e290d760a24345821b00be3ab4016881525ee3ebc7d684c10212141c24588ad11b602d47da87770dd6050e3308744816b1d442af404bac96245c0fa8931058e1aec0a180b504321aec34a86eb0f1a1ddc957836106ea1e7410d804b00be21fc0158287186a078c79a8fff05e240220f1c12f03c6621442a884706920d34142865b001130d67988fcd05ce3f0a143d00d050e3f6a43fceaf1d6630d4143479d8d761a5437587770f1a4abc3c7821b00be3b2c35d821b002a0dec1b086950dd61bb4259874d20ea396c01586890a0e122c45688db0f3a3cc47eb81090abf145c2af479d916221744548847025e24041a4829d077e0a4a05ac143255e1aec09781e30f3a395c7ec8f491cb20a2497b80310d1641a423c881520e6141c73c8ec9009a130424588a91162211c004885d016a02dc480900b053a0a4c10c83bf06c2242240ac78f09a61bba3cec143255e1aec09786870432086cb59836106f6005402f987f10fe211c458881510aa1e74726803112020a7414b86612ea61bac259878d25ba396e72e8e5b25ee41aa726ce2f1c5a3abc97b802b304e05123cec79f025e3934c428f311f9a0b9c3ce4e4d9f8662244808ffd053a119c725d2ef20190a262e2837b0fe10a1ec4286f5054e21544348287051202dc79e479d9e623f347e186f50f390e467268e4b0bad050e0a186bb25d60e42aa1d6a7208e0f041e58ffc82871aec33e86970d2a1a4c833908102863f523cec0b707960a3443e834e8287164c019812f0432086c1b0805f30fe3b1443f88471162205442a848d028601f443743918dd61e3484142c7ac9607d4aa18fe507223fbc16386930f0639acb58439183ea592c48b95431fca119c4988fc1068a61a47f98695076a0ef41b0817502ce0e443ce98851fba0f54970479d806204bc42a885b108e20dc1a681430f3a163c3df5869ac9607d44988fc10062550c7f28467025e61dc42a885b108e20dcc3f8361077605d4c34587792623f04aa18fe508ce240414e92ef1fe9550e4988fc10062522437784b330ee19f434b86950d263fa47f98fef0b266224aa1848cb1130ac448058779c6238ccc3b8ff508da1e341de86ef0dd6059c2fc84a8b0ef61dc1da56a787820f1c7ff52298cd60d6a0fad64b03ea24c634c804125911fc6498821d00d2175a0facfa91f8a00c47ef86bb1c7a38ec48b964b0fe20d841bd836f25ee403c80b812f0d2207d481086950dda12cc269901924524074283848b1152211c1a6879d0f7548a6b53902283eb1a4409780310b2661fc43f884711622154914848d03ea12cc38d86ed0d2640723f8cfa90d7638f471d83930d8624c4b52821d0772) (ReplayFast.packedGroup 6 0x517c46a85db02e6079c00f81e512da280c50493cd014603bcb8e8393005211844fe8a29136a3b3416341738a3a05440b98a0b2a322b8a0b9c1151a8617e40a881630c76028ca8c96e70cee281cbac93a302e5350e08a8ea511aa18942ed8a1328be102457093a315ba1f5444995970a66350a752c151029205340b1927b1d4a54645684ea5804203bc4b841159426147408a85330a6e15148d58a0f1a87350cb6d89709a870544a8c8ae4822b284c28e816324f6036c08a88d52ae623dcc20873b15a227644ee8b0d19e923560a8814f1432285ca8c8ae8822b284c28e8151029e058c93d80db28be10246a18d7319f61cec183811511aa5db26a1ca130a3a058c93d80db28be10242ed86252ae623dc48198410e7633d46a183190229350e626959d2bca33ba08ac831114a115c9b38114942714740a8814f013a058c93d80db28be102450a8a131ae23614a8c8cf915ce4c3c6a18d65060e3a929b3c39300de49b26a1d30f013a05440a78d850c4a176ca2f84091a854c3e04e8151142a284ca8c8ae70aa235ea752d57312062294418950300de5fd4936451d813a14740a8814f1b0a04eca4a8d7a9a874e8caf28d468a3b18a4b36816324f6036c47b88cb094214f4290851d0e7634024f9c30708a914760b1927b01b6517c204930e82a302749b388bb0a3a287475281508a3b058c28e945f2746027493d80db081218a46a185e32866362c3e489f32b2d50ce204930f1a02353c3ea98b69a871474314809d26ce5c749d18cf51a86354c6bc87d51ae2517c204873b2356628c8c09666a35714dc6b7451d813a22ec0b1927b01b6517c204851d1aca35a46b6930f23563582987c53d23024f44b3d51818bca1f242fe95968a3b027445d816324f6036ca2f8409286614746c38d9519fa35d46bf87c90e76128427c85228a3b517c20488bb013a5cbc987816324f6036c2ed851d1b16360c8c08d788a3b18942ed972f013a058c93d80db0f92535c6bd8d710a921472a6bd4d719ee33d48c0c53723025b82a6bd8b7315635ba987cd7d1b2236346c28cfb0f92224a0a8c8bb144236342f98151261e0ebcc254ea58b1e361c6ca8cfd1afe57f46ba873b1d4950ce04e936782c649ec8d5d3672dbe56224f9c53d0a9235ea28ec51d0db5027645d945f0812069c04e89f31a961f543ff895712b24c8c47691ab087635a46bf94b51966100c99d8d9529ae57f45da51ab82c622ec4f9927b01ea53a45108a1d2652517c04e84091a961f543ff895911da255c36c8f171b1a18b46ca94d72bfa564ca19839318da064c05398bb1afd27ce04e89f302a3058c31a814f2f2a595c0a88f172356520a4f9c09d02c649ec079945f08125dd45778d4f1b221f542ed862513e6565abbad45f0812522c4ae936b2eea48f40b1927b01e62ba42a88d7caeeb517c2049241a91625749b586469e2f18d40a785f330752e962048e4c943f0c1c1cb9774813b058c93d80f31176517c20481a7266e62b404e86670cde19d433c8a1d12da27644fe9241060e4ddc47883f30c4a4cec50b409d974a058c93d80f529d222eca2f8409034e5e045109329261e06546ca8393075e0db450f984b2ea2535c013941d013a3c5abc0cba5315a4cdca2f816324f603d4a7481a70c765e04987819506da0de4ba89759006e009abc0c14f265227fc50c98b914592e962fc85f3315a058c93d80f31176036c5d28d951a022bbc6bc8d910aae1894bc04ba58bf217ccc56933711762e946b98d751aa662e631288f0974b17e42f9816324f603cc45d945f0812522c4ae936b31722bac5749573174a2b92c5cc95d26d617ccc5688bb2fa236346bf88bb266e5ca46ad58ada8be10dc0b1927b01e622ec2048d6915c235b4a45895d26d662b42f985f91ace35842ab9572b15b517c21b88bb1ad2058c93d80f529d2281c50193291ada179420481a7261e06541c983af06da507463197510d9e009c04e8d60a7ab0e5c9ea5781860e62b2a76d27b0036008407e4da9a66e353a45dc9170a6618cc2fb816324f6036ca2f84091b5215ac2b8978129da22ec1c9930f02764e24c5c8d82a9db3644a768d7c9177245c6d4857128be102445d8d793183177cc5f48bb8c5a17dc0b186331b52245c2b897810ad614cc93d80db28be10242ee98bf1b06362cc5c84850276065403788bab17f1ecc3e49446b17b256c41781109b5318cc2fb945f0812058c31d98a7274660ecb2d813b029e4d745148a171b5227d2c5dc5991d1a1f9409d8d75072617dc98754ed9b0a35cc25084f90f9253b439d8cfa8a3b1ecc6c28d7309f2128428c94af28be058c93d840901b64f4428e58b99b22362c6bc84a105af13e416b58b7acda1cec47b93410ff94cae3d9932ab16b23744658a48b1674fd40bd54bb8c625c9a0bec2f708dd05dea5d813b02f605f43ef8176b16312cc242854d2a4a418aa4dc5e90f66526ac57c0e108620722c56d5dd0c8962ae20d8892822f01e408b576587465d92c54c8ed2b253e3e9c38f8eb14f202c56558a5834a4e4272cc6270a6e3962814c1a7080210d481458a3884e1cec402516fa196443c111916eb143149c3a344d78bae135c0cd589f83d6079c1c358138d06604a001c6b30dee0b940014f1fb13e424c11a8f1eb13f07b41208f1eb13b082c43586d2b13710740ac92aab1331f2440158979fee)))) (q (q (ReplayFast.packedGroup 6 0x3f74357805128ce219c47a86d5096653d2a6bc6a1008638dc3ad9003025254cca695497855a0a9c7fb870d0f0638d4a1d885b03763ecc0bc8ffb08ce06fc71b94971ff2010c14e871b0e2a101c1ec922f01b2319c19a8d80a92f1c343c182ad054e50ec0dd8fb310de2154423812f30fe0d8414e870d0f060ab4153943b03763ecc437885f11ea3fdc42d81791ff6119c0ba83bb04d6094441d8fdd30ae4034801812928c151e609796b4a87706eca1d485b854e1c343c18e1f0d16216aa29c3d9080d216e021802d10b607caa1dc241047a089c802804b1ff5216e42d885d106e208400284b3028e163c24b543383da4c3c09d806f27eb064c0bc93dd8e362dea0a0c71517050016042800502814d9e9b68fcea61f3f241538ffa9c870a74351c6a32ab1389e45988230109385645588f509161c5c36a46fd9f863f541548fca8c8b402c1539080869f0a0c14e930f0d1e1bf436186451c2a40341a78e27054e119c0df81bb210650ec7db96cd20d6390c3db85930f123b2c27784c31ae53856322930f0dfa0a0c70a878307e606fc0dd846b1f664d9c9b693dd101538d671a82a71ca54f76235879127ba5494396880ca7bb5394406536da0ce0a9c80053678fbe0bdc24185a70b2660a46b38459113a4bd699194b49c8700d434783431c860884458885d30f93ece9b68fa69c87164c96e86c91b1d385614e95f30505191614e930f0506191470a95f31c4f593c8064e15837e57cc0dd8fb728765b346c889198b2641aa322cd8315de4c3c141878307e624646ca86270aa2191447c93230ff60a9c38b9003201a1e446cb491983760fcc6c182f713f6364448c8d970e2e154c7d9906f2106164c235906729de35b4a92889d08b213741c997d303262e1248ccd911b065394a928d79090a62c43c8906a902f4a342428ebe8dfb1bf43c1883b037e205a41dd005054e41da40bc29d0f0606ec98782831076169c40b82a71f4e4004c1485930e2e141c6c7878f200520ee34b849c902f3ecc34782f70b4e419c3db85931d8a205c135804b044e31aa40bd7ff03262dfa24ec04309324ab424e47838f060ac4b314783a00e0a9482746fd853a4c3c14186fd0f060a9440b90048f07205c82646fd837e06ec0dc95f328765b3483e87830d2620ec97a975512321bf4136958d1c4e3944ba78e431c2a164c0bc8b7ea61f0a0c14e900b054e4c3a97ac78325e94c3e84095f321114976c29890ca05b1abcc4e4e5584d206341de4e1f83763e9a41dc46704d6387a419c4670671205e3c187288dcb4204a8e90768d1b42241a7d07d0fbe4112141c145053a0a0cb5e834f0dca205c0df81b90d1a4af43954817b12e0a84c28468d837e1a32372ce3b053e38b2346c1bb0dca1a743468fcf053e405a372cfa9053e3e8a346c69b0d2619f414e80330d1a40847e2901b0f6e3ad4120950f09861b923dbc593006600dc06c80150f6e21bc1109883310212cc0ba92dd2e5a051a3dbc5930066216c42e88371162051c96e81750f3f12cc055468d853a1ca40dd96350d3a1a6c14f982715d21a3475780370f3d1a36086868c8f3f0a740dd96350d3a1a6c14f982715d21ca406c80bb1e62042c346cfd10f0a3f6a1a7c2832d7a0a740a28e351fee3f0c1558ffd037606fc0dc8fa700624af4395867d0d261a6c34e90052016400411d859303e6216c42e88371162051c96e81750966130ca5c8eb28507493c0a2c29d23024c3c72a8e53200e0784150829f209e3f540dd81bf00823ecca6980d91a06007405d90812fbe49747a29513205a419c097879f08f21a342c9803315d20514083883310763b1442388b3102e5ab41a792dd0f6e41dc14186c50cb94c3e14e82af055a0a8c7e18ffd008206ec7d38d032fbe402c38d95591afa1a942c99000a4bb0f648d5c7ab06b946067fb901d054e0aa47e2901303760a7438d8fa90082556468186a520425f7cc14901690f71f3443d4ecd80f2540a265c4cb27653a9694196309c2717d4a72880b264d350e0ad8e12947b4fd422745b3aa0e125a2d8c5b30b624f7250dc85312be213c46880e30e62606a46cd8af11b24e9a509c957109649749904901919a212ca2948d580ca03f2402c037015516a6c5a95d48b33405423590468a4301e42a0810e8947523c2eb42f5883a624a0a8c41d26220fdca114101af6e20a4ab640ef8e360bfa04ed45f02c649ec20480db117602740a880ef144228746c3951919fa2bac0808d692746352c3ea873b100a256c468887305ea31b4014988f1aea044625085410a41040607788bb02a2288450e951915d602746c38101117602740778d8711aa128c2da85a9120205445108a1d2a322bac0b1927b19fa0c1c0a78d8d143604ec06d862d0e7661048a5882911ba13e427d85970b321a343d88287005e044246ac0ef117605440b1927b029e363404e8d870276036c5098521119a1b6446a4a13917603bc04e8d870e7633f2480c0ef117605445108a1d2a322bac0b1927b19fa02746c380db28be102425085410a39235663d8d948a3b1ceca4b4173a8f247b4680411589f228f2077ca1302a2053c0b1927b01b60454077854502e6359c679873b120255ca0b9d45f2746284c077854502a2053c20481731b22353c2ed86252bc905ce2a285e50f924604b748545229503be08a851d02a205240a6816324f6) (q (ReplayFast.packedGroup 6 0xa8c018829d009e1abc0418fc51fbe0104126824f1a0640440298eb48107013c3578031053a094c0438031000a0a8c41b804f01061abc129804d04421a247e08251261e19144598823010a05e42dd40838d561abc344808304a604f47988fc11fae046c03295890a2a149c7e8875b0a0e04dc45688db0aba18f47ed846b0ef6204209ec6af053a021e12e824b1fc60104681834f1fe5020e357829d1f8a0a1c7ef8041068e0934681901100a70d3c810404f844220dc00282a300620a74041834d009e3f141438fdf00820d1c1268d03202240843ef91e303763ea2027c083069a0a74027824b1e660104457404f8062020c1a68253044220dc34480050dea0a8c0f0829d1e623f0408d8251261e013c24588b112221b543a68fdb08d60cfa027ce2b0d1211e4283871703761b547d1890b121a24440bc865d115620840438053091a021408987cf0b22013c42488288107088423d88370d1211e400282a303c200c405b92970106242c486891111562084246850504a601340428009027a161412585bb83763e8a2c2c1bb1f4914161108005054600c47e28fdf0506093c08288971d69020e1108689053a1b5c36a87170eb6122c459882301063f147ef8041049a340c80887df2041020e1108253009a020c08285051fb63f4428fc46b28c1141612e824b1fc61f7c0208d031fe5094e1298eb104963aba129c25304be3f0223dc68910c63854433434d844211ec4378837000a0a8c018829d068e0d34143c29d1f8a00ec1318d03202206ec81082871f5111ee11088370d12001437a82a303c200c414e828105c60b94170820d068e11ec36a890d1156122c283834d0506049c80c447b8e9a1d6c23d825f1f9a3f447ed812508ba518223dcf37203e628480c434d84be3cc401b812529cd0d1e14e8eaf1d6a09740208eb91a0606ec7648ead050f1f7c1a6420d8d1211e402882871216243448888610cba22ac410820d0b0a04dcc09848d010a020c0ad87d10e2e14142f08113105220bc465851f08f616ea143c0510d1211e436b86d530ae1c5cc098287115222cc3e388610012208c10680850106056c1a3839d02260da4442882c906f001415182a900621c3414e86fd2026010441b822104be09841258ebb209a3f9443782e31e7622be05d811b01b121be35784c3005e1a24c2a81df0e2e45da41dc8f50da920de38680310f6e1bf232bc29d254d0d360198689106e0d3445887150cae2444368434f8fbe1a240178249069e191638d848a869f22c448887150ca90016018829d1f860d3c7fd80051ffa010415792a91fed00161a78ffb0c8a40040188fc303f2098c12e8eb3000a387a1a7c645069e00c47e1829d072620ec95381fb008a00ec34c8fa71d665b94802824902f22d0a41dc0311f86390c437883b1ff921be1108645200200c47e1829d10de390cb6b91d90496402c8028eb31fba1f7c35791e31c3d21be0188fc30c8a4004344834f0966088414e8ff70082340c80595590d3240143ae87df0caa24344558e1f106f00cc96e464580623f0c2d9c29d12510d3e0188fc3053a0d3c4949000869f00c47e1834f0b6620dc12e8261200a19147fe8e4310771fcc80546459d66130c0dd8644906f00c47e187b7853a567a322cfa71d663fec0c9817916f116ce0188fc3053a01049538ff7055e3ff40dd80311f860d3c7598fa7000a20e480040058056088414e80311f8601047fb8d0320161a1c2d988af116222cc41b8911104619147fd8179000a130c80286a98d325562322c221049a09947ee90050d5e130c3ae86d48b6700ac14e80311f860104681900b0d0e4b7426192d520090d3e0188fc30e1a0a7401d96ad200a19fc1a78ff70eba340c80585b30442093c1318fdd1ff61abc3ef86d312162184c1a8f35023205122d9c29d093700ec953434f80623f0c14e90c680631c3414e8783055a0a9c7fb834f1d660494018848f88ce07ce1348338828f01740c580a8806307b498782ad054e3fdc1a78eb30d161c3471a8783053a49747d98031024a00dc4844031854e1c3434582ad1fee0d3c75981ed261e49742d990031f6600c40928645028e126c41d823f0fbe1d6c0f9885f11ea1b4c35486af2a623f720a3c2a70e1a1e0c32281bf0d160ab47fb834f1d6649742d990031f6600c40f693670b4e164c283848f115e22c4806883710ba11ac0a3886f073e359a24dc49b04da1384bca80b08b673ecc0928e370c8a00dc14e80d90f6e00549b684dd0b6602aa71bcfb3024a00dc71a8783053a242606c81bf1c6e48bc3d1890928ca4012484c031047e07cc42a88471c96514c2038ff9077e0f5c48483631ffd497638681bb0f05392e235900c869f0a9c3868783069e50cc70f485b86ca0e9c222833e869f0ab41538ff70e1a1e0c233829d069e09ac725434f8e1a07b442d9367005a0a9c1568ff70d1620ec12084c324ba0d3c082811b02523cd4801804d2cfe04da92ec70d055a0a9c7fb878308ce216c92e874d201a1ef4408943b8376512a92ec70d107607b442d93670986090403782a7055a3fdc345925d0252400c27785071bce0cd4643525d83da4d9c2618241005a1e0c14e883304a23f74357925d0da9216e15382ad1fee1a2c3868e350f060a74a1d885b02ea06fc0dd8fb302f23fec233949720161a843f4883b29ae0edc1de836104a2) (ReplayFast.packedGroup 6 0x17d431994e52e365c9c326853308f6339467687c9159a13e48a58c9c88f718bc9d1871308f6330c67387d5110d11ee65784798f923eba1ecc3d917ba18cca72862f2e4e2f945f1972517be234ca6a8be112ae1eccb8343d98bea0f64319971b29ca5c9c3268ce11592337c66d853308f50f6623c83d888f7038ca6a8a1b12b62344a8244798bea18f4319971b29ca026cb93864d159e33b4673853301c6286c81794a529ee0bdc18d8cc3199a31241d593a487b318f45ab809b16b90f2e2b59872871714549bd435d80ee3bc21a7c8e911d6180caa5434d8bd64e621a3c4a131350d0e071854109420564a7593b2862317ac03c94e285cb2f8c5f286c917b50a3696384b08113177424285350942022212dc25b1cf10a067f6823f1f8109560ad978484a719ac3ec835d0715083619b847483e710cc23841e1947a4eca0efd1110476440a0e2cfc104763fb20bcc2391f8105162c685870c3256d209ec047092d04be73a812c816f056cbbb408786225834a50407f843239d410b866d001613d2029c5672a59013e33586ec809b069cc1c803f0381012e2a892ec806301dc0d281c4805700ac29e8cdc8057335429b8cce80131a0c25f875509165cac3684005853a1c34018800505460024025804f1c5a38bc37e8fc5261e3f3c0df81bb1f4604bc203802b07ae53f409293f51d5d00ae3868031009e1bf414e812f080e0efc002804b05463f1498780091f9e06ec7d181bf1c5e38b437a805307b253f40828125023604a47578f31186a3f440268179005602dc074828d1fae21b4043881f00fd014e018804f0e1a1bf414e800500960a8c7e2930f00123f3c0dd8fa300861bd47e388af00a504be018804f0e1a1bf400282a3027a3f12029cfcd0796014a074c0b705d6145c412828c810f0884124833b0eee3f4a029cf31016e3f3461a83631d020a32027c04b00120014151804f0b66405c81c829d0082340c83481bb1f5a5b5c83287df23b23afc0c981791709013e004800505520a7449490488097002400282a3055200c4386829d00961bf4824901304ba4a92025c04b2ab207e435292628097012c33f8fc51f9e119c02180e9009e3f4406c81bf0376030405d8f3100a60a0411082511f821abc17181df10ce23d404384b30daa1d344058fda810f125ca4189fb11de16042bd85c10efa14c2027c0e9009e123c75740838bae0df4a3a404f8eb603a4233867f098a013c798812f010e3f040a28fd701060cfa0a2c6ab0daa242c43082e503bd021e1288086825f088411a80871f81013e03780db016e0134084804e81d319fc0828125023604a47578f311fa202dc026875b009f013c7eb82eb0a2e492c09780e8809f3abc79884c5009e3f0412884670676020e3bd8fda809f1abc11a86d510d64a5a025c083009e3f4c0258fce825f2414413404b9f8a119c13586f5009605141a1404b9f8a119c135812f1fa201bc082811b1e6202dc02681e10e9a1ddc7eb82eb0a2e03a441389050e7a1acc0dd804a83c307841358467037661e426f940083c3119c3f4404f83e624a480b4009800a0a8c018829d106e013c00481e103e61aa480d41f384ba07e20f0cfc51fa6119c1358145067504be3c78129068500260f9806f009e20dc00282a300620a741a38fc5261e3f4c0f08fa3032605e40048fc104aa4abc79880811fa21e3c0948252810301340178689098204dc084808080133e8c0bc82a31f8a00bc344848308f2014411880091fa21304713813680133e8c0bc878f025200247e3812f304e0832097c695257500261188179025e0024444829d10b500260048f31255e3f04118985e83c306ec41b400983c202dc0268008868f07cc0278837050e06ec14e80411a0641ec81e806f09063ec40c981790b2608361068b7e850f0a7435441f3809e20dc00282a3053a07cc1438eb52dae3b0a143c29d2d5a476480d41f380623abc018804f1fa60a74002883705463f14136812503e6094e09e834283e7013c0188fd3000a0a8c7e281458f1a3f6a041c1451f8a3abc23382691c35013e41b8005054600c414e804f098612fc0dd808300a7014c0a2c1f904ba098c75a40539f8a3abc233805303e5020e02784c3106e0014151803101063e8c75691d91f51020e01880050106013c41b84bf09863f4414e82a31f8a014c28f8fda8107013c25f84c3106e120c00282a30e1a390c041859304a63ad480c81270289094e04191d91d721f7c6c8820d837e169a041d02123b23b22029c12502523b02027c837000a0a8c018804f00a607e47e24053809e20dc0fc804f0d8620dc241800500620a740418fc1010e3cc402982eb186a3f5c22e8e7706720dd40928129261e3abc7e884ef049247ca029c6c3041a086c35e8052841b120c005801500be03640948fd109de141c691405380a6021c7988fd7041a141c7e8812904a60cf2140c4670686094e3c88fda841b1a24245874f115223cc9258fdb0a2e11ac40587911fa104f62358fda810f02ec08d927306724e8c73a4083800a1bd415181e100621abc04180871d5e08d423d886f252e0a0417282e10419021e0418031000a013c41b829d024a021c4198fc8810f00dc357829d046611ec94b94e71e61020e018883700a700cc2dd404f906e0014018804f005e00cc2dd80530546097c1a3405385460a1c75a404f800a))) (q (ReplayFast.packedGroup 6 0x39439d874b01fa087c488493f834a5d7a49ec0fd305924be58f896892233e047c283651ec924260b194ec8b6318ac2d848eb882223aa462c16f29d916c62088a130b622312482c7c527c923ae398880091d3069491b48e792fa037c4bc48bb925e27a245ac4851e3922ce1d187c92b2522be0d6843c91574c8c95b48a9882e58ca44bc63b036655fa444c7b30c521794b0047838bca4caa0ffc26703fd1bf63c186fc90f710b4b19486f8a665b6c52f46138c2e184c2eb486dabba1902435c40107d10afe15f92c28623056418848358e4250fa419c4a1090a49f23f0c2632fd1116e21b840908b61f82329c6712b5e548222dc09d1069011e0238cfd08b618a42f2865308121f24acb855b15a11f8667e8047808e340421b84090fc212f4231845b10da1cb42b2886b1066341c4698d0890db1cb42fa863b02c6543426a84dd25424b5a435cb6711a62da2419d48b12b218c42fa8d4288b7116c67f47e19a02116c21b84090fc235344f589ed1a6e177cc5f839d10d51f8668080470812522c4ab86d926461f8463d862d0f6604ec3fc83f330991f86695863308f25c9c698404799ea011c22d843708121f846a68d0f29161f2447384cc8fc3116c3f089ed13d620cca0c895911da011c69e87b3247e21ae9ae8b6e8fc320cca0c895911da1f543f08e5b1a011f86419941912b223b43ea8047099a22ec5b844cd8bba1b24b8b4047808e20cc22d84371a6e342c4f489e7099a4d745b544cd8faa50644ac88ed1cb634e2023c4bd08ca118c22d8653086e1024680948b008e25646a68ad9270e3c5cabe8b6e808f1cb429985ef0966522c2f487c90d922564a0e88ed117a1f843d696ff13f6120c02384cd00de54344358b6100f22b4a435c39b073a3a245a0445b906e116c433c63330e9116e0d38837100e116c0e988638b8a4c9a39bc6330ca1116e39b8653293e20dc403838b08b612f431995b48e6f20dc40386530c664c9cc3a85c524f61c3c05d87372b111c3e202870e90b70e74c5f4837813a20da422d48b268612e241bccfd16be10dc412483599de1f547da8b5e906710d467848258812209c67747e9906a52da329c7e919fa209421b8611106e2114687815b1a7a201c2bb95a31a6612f43298d291a5e1f5469c85d91065211641285ed106e10dc2048845073a216c22f880713d627b4c5f9283297a34da42dc4bd275a62fc69b4845b00a353241bc611086e20dc6848d0f08f2341a41bd71b1a02209420485ed073a50743648cf4906714d425085830c56121445a88b924cd20b63989086904b02745af47e9813a2d7c2f38825081218a43ea93152b2e2574299936b13b227743f4945719f25fbc67b47e986620cac3f448278bce58ca412c43719dd208e0b191609043278c29e89e48fd310d4204811f19e21f543ff8957264622dc67b43998bb6565a08fc11f19390d6eae382970ce20d6a08fcc49023e1fa41b089c700fe0e641028fe3023e0d841dc47e99892047c204843510421fa41ccc39916a120865a9815b2f0a207e442895926291fa62048c49040a047c3ea941912b222141b5815b16a10b1e11b910c823f047c16396d910450b1e624971d193a1fa465b8ca7103e32ac2f482c6903f1b3c655411f93923124b8e8163193a08149a88293023e207c4108823938e2c32410c6ef18964404890846308da445c1699108903f0d8473a9884823f31243f48163279a1bbc625811f0bee20248e347e9873632da08fc163279a1bbc624819b012e4a9c4e38163032e047cc1547df84e2564413d47d1843e3bba3e3c73120551e3e18484d08e0310b444946f592b6234452446d1a70e0d3233fc15b0cfd1aa6bbe87648d0721ec44f467f80f217ac1ca8f8f030519760ac8700899701e43648559275624f449f9289108a132a322c22522e116ce676809b19bd16460ac9469194d16161d18e7c8af704eca7844df8aee1cb2254c3ad2a5d0f66a1e8c48871717dc403932682a34c44a1140c187b2137c1c58ca9018218ccb93971b29ca15ec48b853302a2337c564864519b5054648b853302a2332c56685af19c905460a88ac72622251c06f4151863a19140a88cc88717030448b85330c665c9cb8d8acb0c7a16441c584a917aa161450d8a6b198e026c66645858b0a336a254c16328be117c026438b8c7a259c4b285b326ba2a7a0a6c5b3153d0306b8d8ac329ca32d40d686332e4e5c6ca728917159617dc31b838b19525814200986b0e521ef40a6986530c603649d480c1095253cc2328c9d2d160c2c9bd901e89530eb40b3959d086649b495383ef09ba139c30b87ed0d4e12a49d0438b922e18ccb93971b29ca2b2c18e8445071632ba322c41d091d180e29c87130ff61cc42ddd02b128d16ce564809b159d164631e94e519da337c4e989d501364d745f145858c7a27444e78ce726ba026c5ef457b91762f522aec0932b11147ea7298a689bf0f6426f88bb17b5137e66c863d0136333a247c7311436038ca7d43d98c660f64654848f16aa33642f683a30c7a333c04d8bdb034e137c65d9337198a14161fb93d289bf056c9db44b18b8a48ea247c48f07b212c21c5cc9d2d160cfc1c5901e89635c6c3a6872909622b2465484df0612327226fc7130e9a44ba258c74d0e525c6c654831d195a1c4c897448fa9ca32d223dc5b524990f666558cad07b2) (q (ReplayFast.packedGroup 6 0x123e2a3848e91cf6104bd946df848a08fc76745ab8c4e13e4b33902b0ffa23dc2d586408af3104c9b2453dadd6421a20ac03113fd0dc6403857706e100c601896f285331ecc53d41a3803619b410f80130cca0ec40c886ed2592244c4dc89b30f9262da023d357132d00c620a83bf142a19dc2c4866d0cca011c0d182990a7a18dc31984eb13ca201c9d686510f7214ccb7b81b930ca0cb438797b908e60e4c3768579081200c436f898b12ee1c9e0ac92508dbf1b3c36f403195d2263c07180308af326e44de949b137514f629e853f008d14f6023931111ee283214cc1a3008e069429e82991502264c9c8842513d90a6647588e70a7a28542a1841508fa19cc33287270af21c8c14c8405139a590c84089ad2f210a661df86730042035414c8a1a8e4f19cc33280d50e4e273483748eb942a239c2a180470a7a068c0e18021003603ec2bf8f4101c625842a1864711ee4a4c49f892e91cf288429ec04713ca068c33b86650f7214f43e493e50f66263a41bc7b314f914f60d18047142a19cc3368743210a1f2439893e51325068e023841508fa19b433296570a7a20dc3e083b10dd65c4cb9f81a30c7a5e44b34907a834711f4b2b8415106e1f041d683930a7a285451097911432189451289f90a86068a41bc04703862854010801b01f620da444c0e312e120de23e96572e7e188ebc889710bf7038c7a4453d882a0e2c23e9657008e069450a84290bf614f47368429071611f4b2b81a514f629bc07184f90a764c6c48045fb882a0e2c23e9657008e5b645c48a2110de5c049a18ac88a7b25ec7438ae886bf201c8d2404793420d7c20a8a150042006c9d18ac70bf614f419b80fd24f660b42e280472df2239a29ed3a3034e18ec1df85890c465bdc31a853c8c474e8c0d3863b077e1624b7b86230c6a2ecc473883708de0e4c4448a3914f6108cc5f488991d6108c51b8889146523ae3e498bf2b2e14dc53648e78f92628c213895912ba23b49b588e71472396451948e797662844bf7899128e229ea462d145225a0aac852482d8042006c08e80fc8bf7069c31d83bf0b1218ccb7b435f877e16241af86370c6623ac416835f93422b1c1af453d87e65e444fc8a21130a1f341ce927086bf10549d1835f077219b41af86650dd614f433b88092df21ee4346435f8a7a5be420a93a30c760efc012867706be069c2c4813f10125bdc2fd8331037e11da2fdc13f274628542bf893d0bf629ac83a45fb947224444bd453d882a4e8c1df80130ce6008433686650036171493d8743043e03f429e8331118a17ec09f80a504e220248618200918b069c31d8589118914f60d3863b0b1214f4462c6352ded14f6b9f86650cda1bac9d1867301aa202439189cd2aa65e448e58f152f111056b798a07142a14f420a80e33006214c4af9718882b14f40828415118a2682416c9a9135e19cc33b866513ca1ee439189ab0f66601a29ec41514ce28f4b79853d142a19cc3368ad911ce258c3a1880f1059258eb7e88c512c5239e04d8a6f2dfa25e220aca67147a5bcc29e8a07142a239c4d1809b14de5bf44b983970829268e51281a5081e0fdc90048e794ce28f4b79853d140e004c01280210036239c6a689a314725bf44848973130e0c7451983a32ed5239e51e8a25140e14f4b798a3d14ce239c20583970f9a2b3444f88ed1c2626c4ac985d92df229ea473cad927aa227499188e72dfa037c5374ad992fa5bf45404acd863a115a564d6552ae629b2563c09d134129ae2a2854312f928f651e8a67940e5bcc50a98450a6e284251ec53d147a5bcc29e8a0729ca490cb6c89bf12f60e8418c9760947b13ac51049b18f9a11f49ea889f11da2ed4ac987ad135a29ea275d71b09d526b62f8953a89db1ecc4f144eb88fa004c23f801b0bea13ac2b884ec91d3058c9e648bb881623a2455c4110e6213422d8c9ad0a7f026c537453d945a19dc332853f140e16c440889b10f725e8429e9613212e29ea29eca15140e16c429f89b10a7a150c5c483f70c52190447c8903264622949b087b3117514f65338a85150229f429e95730f6622ac47c49b1944a28544d88a8314d2150cb3588f92646037c53a49b18c6a26c4b7d8984936318d41d18a21286a282a4cbc1632cb514fe31b83bf0b1218cc29f88eb834e5bda29fc63d0b6214fc4d78a85013629c229fca07142a14fc53488eb12b623449f48a748a7f28544cb89a70a7e55044d449978ce616c433687432f42265c50a86c90e6241e24cbc63d013629722d8ca07142a265c2d88633142a0efc339867713ca1fbcc238a3d14ea26042d789b0947b18cc33b83bf0ce61fbcc23851914d626a22d8c5770c6e0efc2c48a3d09f218ccb7b872d033e069c5638a7f0b6226c2563c03d14d75ca44d54a3d877e18dc2c486332dee29d401e81a7135127c698b87fa932f282c5108a11142a178cbf788f711965b8406d92930c4e13e429e8a07147a27c4520840b132e54244d84997b10a38a44cb49f193e253844d849f1834a4e3c4f84a3d8bc6610cbf74a1b8cca004c10086fd139113b605484ec806317b41d28030942717c4b7c49eb8f66294a4f3d44b2bf25bfa4f2c5ef2df1278e3fc93232855274ec5b89e089d711f423f85f50ae213aa49ec01b004224f236dc5db0db5274682396a7204d24460828a150ce60084336801b08b6) (ReplayFast.packedGroup 6 0x161c34a87be946f32dc3d98cb09467172c2de8125033528c657783071a011be60ce86f90e89286e1b289f4942b16f4bc14a138376009c0dc8138816b042428380b48d671accb4694bf0e7912d641c84b50b4127b6399947a93d31b3c5e249e1873e31c20a1c65f0285277e2ab855b1bcd274e2c397cc939b006c01080f8937f17749dd49b9986e01e459f49b386ee0de430949b19362154c2a78b0a93632c242ad8de491b70b2416086a6915b23b49c3941087cb115c981880087c757f46ca4017802e007407c4085ad52021209bc3e507c502d609b84c1115a236c05a497d8fae4b7a4bac6290bca57b4a6249698f663a32184c30914ae2784185897486130c244f6830712f90c26184831d12d1235605d811d0a4e235243fc77d2c4d175620e887e8513175414449af9822522239ac30b0e69261e316898690b300d442c417f8bda05fa08ac62f0229012e313804a935b10047d541378d1204da36dc6270db50aee15d92d08c13046430449ab89fa48a24d1c03b3065096612c96b2932f1e84a324973890225ca4c9d31d00612646b7780308fc300ec3f0459b859a166a064c0c926790856c4f8214931f177c9e3498d8c5e29da4c5c5e727151cd6072873493131e1cba449878bbe4f8a2c4c5892ded25cebb78030925f5104b3749098c624472444c3ad08dd21be0d2862907ee4d8a42dc1632cca03aa42cc6912c5e077241bcb83170a2de45be84a1206920b64168837217608bc87748378452088c8c8482da236441c11d90928c8b19144169253048a090c770482d8c8a3b7c881824722211916322882d045a08bc783482d8c8a3bc411a91708c8b08ac11982311df5077e0ef8645306208ac11990bc83bf20b40ef8237047e4422416d08f211a091484a4645844608a432248219e1e089c86b47c18c7618842e581d48c4714dc58d409f813e2a5c5dc8553175100360f4800d0042030c27a41b183e206c208ac53b022917eeb2e85fb0ea61d5c83b45fba03a1d3c80d41b183ae06c4149453f82de5fe2098c1a7008a0794b15863b03aa507c2e28155026218d4332847d2afe54cc2d0453da10e41d43a8908289d730ac3d98c2c896f10d4079963c882b106c9af4181ac560d5c81340898862528a018c4eb011210540188a2d142a14fc0c087972df204ec2f88a5f0bca18a432088f711f64d049c389850bca573c0bf8393074a27e49d289b7066612da0c0ca2d006214fc044853d082a17ec87284450c4606044974623880206b43398025004210ccada805901aa0a5a2fdc6770cca1ee401881c3142a008400d80fb0c4514fe29e80310a7e28b2044c53d082a28b450a986b0bf61f0409f971321ca208453d8a6f137e298c31786cf0111208620a986b145a14f42fd87c1027e5c4c5c490e5072621bc56488fb11da555a2fdc4150a7a00c40e18a2d142a008400d80fb0bf625ec4bc85e52fde23dc9a0974712d117ee33b866530d61ee487285fa8a7b00c45168a150ce619dc33686650c7a27943dc853d071643943a1809b210a1cc4538453d93ca10543198401035a0094ada44eb806228b4275853d0136293229ec0310a3228b2275ca2d0c7a00c40e18a150042006c01e80fb111220347a544b7a9aa28920d1c5f5264d00c601889ff096e068c51044b793424cdc4108a2d142a20b42e284b70c664c9cb7c880b2c0a04ec27588370a7a237c4c7483791be28da29ec7cd073a56cc23c8a6c89d71f246a6883714fa264c1ce862d10b1015e3d98056896f14f45168821105a171423e86770cca006c319932709d65be4326880714961ee45298577131228c4b6888050f6612dc78d453d904220b42e28013004a14f431996f90c9a15dc0aa801300424a7c06c453d888a2854339866d0e86202c29e482d9342208431d8a2d2cb617642f7882d272a491c4c48a3114a6102442d482d945a268431d965b0bde17d42ec8821142a491c204882d146e261c1d198be905b10241cb87cd317e29844f495e314d920864d0863b02c6208441685f7266e596a416c9a110425c740b181a30c7628b452a933725fe28e4b2d8409072e17642f998bf14f520864d081a30062291c319866d02c618ec2fb97590cee1f6c32681a702c618ec2fb97590042006c0ea81d306f203f4090950c841b2564a6a41a3934218ec0188821041a5c740d18a430bf2069c02341a380620834b8e84b30c7628b450a847d105a069c9d1965728be1f040238a4508c218940d1482d921208365168031142a20b41068a43274628bc3e689df0c5262da106c4350042006cb1e80fd086a4cdc31e8a2d0ce6008433689732e7e554c872820d10120cdc237874b07fe0a5c8a789dc841b10d450a86730cda08343a596eb244525ce9ca893f8b8a5be2416ca2d105a284c872482d9426105421a8677145a19943dc963d274628544978537105a41ca410c9a1145a285449f88210f9218a4b7c85f113a6292a410c93f2df217c42e28a2d0bca28543e4862912e62084a2c959692e762dcc558a5c927f25cc51687c9142a262c49f4973945a19dc33287b90c7a203452987b312e627824c5ca2d0f6618a43e485e50c8639349df88fb088e62a24b9ca150ce619b439d874b2445200e39d841b1005258e9c988f6927f29b4c5589e8927b1ecc530492f94662634abc8a6c92230ec4a8b490188364f02475cb4f0ff5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4317871309f240ac461894710a112d6aa384b52fd25e7a2f1c6672c9a2d3a2e4c85b08c661ba25bc5ef2f9e03c45a743d9a0ba100421a85028267077c322803b2595047e360852c80eb04cc079856f0eea1d0403a800b00221ddc2f1832f0ee21dec94d821b008200dc37e83d880eb1dd439f8823026603cc6a1856f0c2212dc33381e503d219e48b085c50ba605bc66a860d0c3618740eb96c3081210ec19b87bb00ea055406a85a10e5653d46f285c9023e272a03ac67900ea2874b1989f4826703cc2b78d430266034425b4777806e04b22f1cd43066a51fc09641638bce5082099c6790022199c09980f30ade1dd42f1812d066a1dec93d85c50ba605bc0b1877719aa0ecc30681bb29ea386c47787b91f72285a2f1c775026603cc30891610b8a174c0b7816319aa183427b861d03ae287409281e503ce178c2e483b31412077c4da4a0983ca1dcc70f89b48bc71cbc204866729ea06ec2d18a0f1412178c31385492caa57bc47c87d530b628d2099c0f31a8615bc19b812d006e12dc099877581e615bc296891f0c3a606225bc0f3004e1dd4b419636826703ccc4286670e7e04cc25b856f01e60cdc202982d0e56117c3cd86c31452260c4fa961513f9386e497923893c324bc5c289e11ad9112e2f9818d089538566368c650a92319a462c8c51c360a9470a4e1b9c36436a3edc7a10fb5013e1ac8663009d38b61d8951a9c57034405185f928ba4ff4bc94e299de60a947734d438902350a70fce291c3e5a9416391790446444a163c225058d38a686b90c5048608ac76d96a52131389e70f90d7218a090c76d4e1f9c3e3c3c11b8efe9c3f08f4aa44e1b918a0a8485d4e15a28a0a7c8be4e139c26385415282ab1fed38567e282a11f85384e7e58ffd053e404a707d7d91c1e3a3c8c24e0fabce0a848624de788fe120429480309bcb437c6f28de705420abc8544de7a17e0aa484d4de5a1be4524158913099c711fc24080310ade336e29494552ac214aa4dfc62b137d334666890c922760a7c8b64cd199a2449c155909e99a30a9415090b2805700ac6718cdb0a9233426ccd08b211a0a8484846f78dee43fc14f91048def0aac15290fc81d3015437b80e89a8711fc66a80309a1b3434aba842717ed34aeb20902299bb42bc66e90c499ab15bc2954cc999aa3322691c005207d3436aba8c1e999333248594ccdaff20e3c09a95229997332c6664c7ba54e510c63d42ff8a96121417f4d03800a341c681901c9a131e4c2ba97529a0f00148034d03853e3f52063c29303e2031c0e94ce58bca190266fcca729ba2f5266ec29f054643ea66cccd919e2108c6774cd9884e10b469f4ccd999a42da66ad6dd213e0a8c8684ccfb0921882666d187054e44aa665cccb21ce0a7c8a64ccb8546428a664d661224d3316014827a98e7420c235901c98a301fc2374ac9835a0fba212c6bb2d422b220e4c42503910a0662882811fc53146628903d044a3f4a628c22904663f22627c079178d2b260b3926d0ddd2b1e15b805893a3156c3b448d98d7e5a8221bc4f922950cae5e888df179901fe4e8807f086e10cc195832d064a31bc55a8c4d18be31b446c86292a51274603f843708ca0cb419284bd0c664a7c09d8c908c8f1ccc6624437886e0cac196832518de2ad4626864718c1248625e8acb02a923662a98c66902703d4932443780fe116c21b843508ca313c196832518de1ccc62f9045210e39dc7fa836520660d64335881280ff313c192807f189a23645e092ff266e2d0c62f8c71073a10b481b48d9864a31341958ab5065a31bc17b8c670e26154c20fd7b70e6624843b2425387d24b8c1f7407f989e0cac196832500fd073602294a90cc64b220c0c9d12a862b1c1e18ff880ff31bc55a8c4d136a318420f825318be07345e0807f206e2b240c041cd81c20734429895f27fd094e6308c4d18de094c323cbc10a7f069446c441f98c2313420f842518be094c5e041c981c206940e4935b0c8d094eb15816f03b214fc12992c4989f297c1928cc9075a313cb8e8876989f31cc627842318a133261928a5f1992332c2188bc099970c946264c73884e10b46394cc9864a4e8c1dc4cc5a7f651ea52fc46d1a1921de43b8a5f189d31ee04b81929897312c11e82432179312e8b88239219d30d6072851c9827202c32849158d0e2452075c0d101d5304627b852897bf0ec49b8819297b723dcc1047638ffa4fec3b14bb98c5a0e8c5dac7c90f662ecea189592914711543f4c89b11464d049b587e896c30c1c20993f696ab0c1c5a9c41b26ed26be3a88759203910ae60889af16a6107c2158c1a96a736646094b4fadfe504c4fd4b1fa6f2060a3bec0c301f9042e3be810b021a3a623beceb502123cda3bbc7770efa13ca58dc41b083a2fba586c5270af92c2e342824124490dde1bb85d695b3186c30795710c9901d62ec8075159b383c5d985db0bc22eea564c3651fcd2b1eaa1902494fb10946804a77af7e4b92538d1f5237611a48e946978d2e1a542d04a6d82ce605a535d13315a20c7467f4a678bde01d244cc065113129862c698888e3b1a2c951871c94bf10bc5df488b89ba529a378c6692589139e27386f090cb222c4324a47849e5a82521c5cb0b7a066a36ac68504521abc36a4a3d8c1616f43264a398c1616f4094864c8f7f0dd4b4f458b8b16) (ReplayFast.packedGroup 6 0x2fb264ccb9301362e3a647cc8f193115d62ba8e2a9f6b2c8c7d9c09b1625286e61d8a1b18853ec65cb809b173d3eb654d809b15213eae5b3809b16e13e9e3898c269f473e8c60e8411184d3e9658b8485161d3e8e20e84291b752eee5ad92cc97532ea459d809b1775166618b84290b3113b63e484ec9f33001483f4dc19b7e2ed46e04f93800a413a19fc29d067d3e3e38a871b1c013e1611690989f03126c953804503253d96b5f8e0e9e6b10b498a48ff91fe25a2799d68f08e1216e218885a9e3f0ffc219846e9e371c4c6be4f179e2e2adc03e8b009e2f01e403b8c7e9e2b1ccc3988d1c927349dc49c494392b222144a14ef388da414a778cef119fe1cc467c4ef18e661cec6c446458a7219122e8c5670ba25e92777c73b0a760394b9c49e38f661b3c4f14ee7a76a589271ac41d1c693b8e3619256941307dc5044ee1806203cc6a1899287d7141c1f54da3853a0a7caad8fca89a7134c37448bf8f9a0e5c45f47e58f9a0e5c6d187e4927356ec1f74683882e24e40ad80b70d0521be207886e8b5714dc2d540478c76011a301c62f0c053ab6a578c0e87b35c741ec4e6593ca3ab243fc44513c102d62339886805f00bc05a4123824621fa305c7551cc905163058144961700b458549ab8ace26aa0bbc5e902ed3b7e315985a9d9f163cc5844d78bf2135a759c4b330d9287e20d8a1e98b3100c62c45cf8b9e4e7a495c63912553ab678b983c9d1f1564ac54e6585d63992746c06f1e3d3a2629a949a862315041884e878a322a8a740c519150d39f61d18b2c9cdb081c5f545d18ba21f5ca6646b38a2e0bbc3594e5b8dda077a727c6972f45279e49489e69c635f0c401cbfb01ca30f237ac73b0dea200a290c2f32816148239fc7c52d31134639d841b060e13420cdc4530726066a27ec73f052213f2256c6390fb212b2179c4f91c61080e10182f2842305c4108838c9c9701dc75c4e438aa2533a71bc0310ade379a71ac41b17cd38c629a94ac98d3106c5fa420d882e0832076c41b18d101d607680749c5f1cec37a967c81e3161c07892be9c3f14ac018467f8e2619fa703c39f00ee62cc9f84d3797ca30f40958c3a99ab2d740958bac835f06bc03a4cc5883610745fd4caf88221074611441988320bec7194151883a054227dc5492811131e17d918085af128429a82d68223150425094ad022234d427d84c693e7106c4f94c75883659f2634c30711452d860b2808b03352d3ec458c0494ef175c35fc6bf1c6129969a495d48f1f1ccc20d878e946b1cec20d83e4895712ac58e4a1b890a30da504c65f0dc647824e5c9cb060e0c6462e49cb95b60c0455f436b86520daa496cfdf203608d475a490f92620b3a004c6ab001120ee50d8f708e4316b4532467f8a9e1d921b5c7210dc61e6a103c7c908364cca05bc3070bda0e8c209815b0f9a19fc22b8b61117e226c44f888311da4e1c1b592572bbe02dc1038681107651e2440c73b0a76243a41dc83b1101243eb9b94c4821f3b8c087470b80de4bf227ec4fd0e1523be2da94de91a71ccc3b2485b8d963e62428c2c9210520e63bb8747243d208e0b2819a8fe3254ca3d441f8616107a3ddc7330ec51d0e2a587428eef1ddc70387331a611dde39d87311a6d1d0e36487628e031f5438047418b72554216ece4d05ba531239cd05308ca404a34dc559121d1806ab19742881b10344f9428988220fdc14445c9ad42064a28ec7c9227114062f287c908624ec2263c739122912deae08e0e896b50142dc9138889704ec1a6438388621cccbdd42898f3a18a42f3932d296e4ec447b88f90f9e1f4c9a0932310021fec34386f31259083699f8395284d04ae08a9439296902be7c985ef0c62083425a872d025218c42f7963b1f26393c225820d02560a241c19673015e01848b9927e87070a247c9844b0c624f2c106812b0e5a15b41c14385819204da1c1c6ef0bde161c31b980d035660748b987430fe2244c6378c71096e31a2144cf931c9e112c396856d0c6e0a24c06953307050a26396812708961a6c32f8f931c9e18c49e5820d0dde1cb42b685ef0b0e18dc1c293a5086610041c9828918de131c63844b78e62234c9168b4718ea0e748e1444b8e5a15b431893cb1f262d3c2f780f113f614cc2c3863701aa112c1c2840130ba1dda1c2c66129660e0e0658501036a274a146c383070a0a32225ccad196a1914657420d8e5a049c7c9863100520cc49e5874104f620e406a89e6825718c49e585ef1f261d04095833100525ccc48880a1198a05943dd412b8bde12f43968631279626447c985e30b9215b4095839308da0eb422587410c6212dc3968533041a131c4288d82898f17bc31884b50e5a14cc28e88d329aa35bc26389588a3b31a46bd8713104508366378d97181a35dc6a686cf0bd210bca0e412b9f2617bc31884bd0e5a4f2c4c885e30b9215b4299812b1b1230346bb84a10a3a33fa095cf930c624f2c396856d0bde14cc0958d83245a35bc6bd87c9041a1cc4250860082571cb42b68533025621463228d8a82573e4c31893cb0e5a15b425b87410bde12d476e88d318d21c4c8e0839b1a8e1c4c25490f302565e9a144c46f12260a24146837d0fb5208e36591991e4608e487947bb84f2604453b47778ac637923bac37d06f60a323a0c6310bde492434b8b4e8a3b10c4073851c8c8b)) (q (ReplayFast.packedGroup 6 0x2bbc262c3f3198a115444d97b71a01130659584d116710bbe5a98aa0856b17b41d18159163d00be20e937680131e44403802f0012245c15a42eb963a2acc2b485171d310ad61de887f1d710ace7408bb915d1039e175852e8013201c6318791100e1dec3c3878d005e00241f994e50c66245c396864d0b821714297927b01ce3aac75482b305690afe5838dd70a9a3772159c6cf176a0e945ca400983f20cbc31b86332e36520417785bd0b8a032c93d856305660afc0048c4907d7001476243dd807a2efc4808bcc857f3c8c76b8f251d520afc7764009a9025c6c39680d1092e171493d891707e60f6c1de887f1da23c247818f0b1e0a00d400443db807a1b3c59a8bb918610ace1ed803d184a0acc4f48f2487b734846eb8c2d1bbe37742188e2e85df247c175c52d0b820ba6306864c856b5b1c69042b398521cec5f6402f83f200ba03ec07d00ee01ec5d3407d961e01f454d402f858a201c017833883f73eb4543402f856607ec16287910f1a1e1c31b83f3005e31243968a390c665c6c06880cb056a125c2b182a7098241b2153d1fd21da0a9c8a9402f85661e443c6877b100e00bc87a823d2386245c1de402fae360acc16287910f1a1e1c3bd8637122e18cca40872d0b7a17042e280d1019614bc93d84970ac600bc7ca920505d243ba017c6370c66032c2b1863d005e0f6c7c884c1018100be28b802f05d634945f9807d1f550ba68aa82bf854e0bac64e42b383f60b143c88787100e0fcc15982bf06710b9ebd88b4c857f312431b8a390c66032c2b192870e5a034415a84c509863f4424b9151054e47da15acc551916106c39693c119110ace16288070672090412481fb0f221e343bd880705663b648698e6f21e20afc26282e7056a43a2173c3752d7260541dd42b3848209240fd82c50f221e341f982b31d1a39a47ab90cd057e0ba439682e685d30bac17890a521c60dd474542e785ce1b3c03e891716e10b9e6938d29122e2ee45b242bf8c6e17d4b0385d30d7d0ace1208249046a07ec1628791098a0acc403863705ce3d347a985f50bee0eec1ba82b51ea90ace082879105ee1d3431e83f30a2e158446b88f30c165c6c06082b310e222742288409056b5c8458d41fb858a1e443c68787100e0fcc0fd82e9057e510c95289fb09de0ad44f182ef07ba32146418c7f0bd218b427643dd80f637546408dd685df0bbcb648c7f098a130c8fc42ef80f609245da42b5a54a13bca2182bf13f61d3431e83f3020a0f745e28df707d63e5417582ef22aa0ad488d43eba54a0afc7128f971f363e4434383ea9c4b4a9417582ef05e200bc15a96c507aa445a017d15b005e454a5e2c249176a1b3c03e8b9f0bee50025dacdd51bae2c063168bb485d307ec162880719521e443c6878707e640d451c872d07ba0ba46fb83db05d60bc4580915523d20f54b5f43db9eb23e5c15383db1ed92c061f98df705d62c045e24df79a42347c640c62d18a7177c2764bc5a2b600bcb8d952522a52c0651c83da87bb3214629803d0e762f143088c8085d309041748f5707b65c6c85282eb1a421b3c68c42e98492090439684c507ba0f6cb8d8f4f1a3237546eb82e931810f76262810519521d3431e85170ac2235c479860b07b6341a173ce251e9a3d4c86c837d06f629da0fdc2c5100e32a43c3877b05ce07ec33084e51f310b9e81a82c50f221e343c3877b100e0fcc51c872d16020b9c6fb83db8c6e5afcab083dd07b618cc31042e799520b9c90a82a721e92c066428c832d925314316970285cf1cb412082491eba43c4262971b1a3237546eb82e73181278e55b8b0715d22c043e485dd0c5a278a81ac2c5100e0ce26fbd15d048242aa1d3c865074d37b61d680a89bc7197c6f144d586f61352590c6231641378e334872a89eb0464c3842df9bda37dc70085351c150a3e0f484f505be0a3c21d4c4f9bc6313a457c1a7115d387e23f84811c3d40ae00a958e8a63018429850278022008c0aa4fff80723ffa0c8c05f03160eb40c894748f431e84bdf5025853a0a5a805c0791d753fe67fc9012a00f12cc2c0500580ba4a627c4c1fb254e1984ae24f6b956a01e45a14c87a27646cc15390c8936315644d8433b867603541a042ed9572321c03c8b4685c70b8c1768f6305c23daa176c2ed05ce43fa171cf89222a0b8c8a14ed3a1ba3b4c12490c89d17085c10c80151d150a3e147948e894718ec2515003a91e49ea7fccff91e7500262838008a00305ac1c64fffa89a02a27fdcacb034602c207dc06301f5000e43480029ff3041c75d408380be00dc09380829fcf12cc2be4fc99f960ab482749df897e216224cc4b309311df608280f88dab1c14272c2b72b050b4602d8fc8841701943be400184760b4434286af0daa242c486886110ae082c000922489ab0df42eb4083828e02b426a84e50105216628388588aab15542a889de8c47188c58a4fdd84424b2a7e7c29d2fd93f2609080ac8aab15542a797988aab2c542aa8b089f8f1a74a7a4fbf8442078a744c36728cd2aee7448aba9f7b39f46074fb9aef635e256acad516691f2e5c083951a95029605295ff0dce1f2a696cd2d013634ea6f5c29d01b11c1e383984e989f59dc6f5854b1bf52c161d18fbe95ab3ef45d34aa7954e2cd403d8b26954f01dc62740e7954e2b5407080e716092a9e5538c2901ca) (q (ReplayFast.packedGroup 6 0x69c3198b8315da1e946a6816f03a633fc06d84d113e636244509727105e3b346bb4151981e05446af43db853a101a1bbc37906ed0f5e59e809b17550c6624f85b51dc613ca088c009101501ce24885d0801300244038d6d0012201c039809d07b501ce3198009100e0fcc039857729025c6c39680d501a2032c0dc80fb250618441eb825081f700f46128c2b0d7e309a039c7c90012201c3a683f300e653945bb80fb053a100c570828d0e5a14cc2b583191ac20f74088948b2b0a506420488151a090446317895712b64c8c4688c770ff233cc5008a051aca1ebc072811087bb36f421b8d10863336ec6e98dd91a3612842138c34851b1a1caa28409102a35041ce95a51b8236ec3158dbe81f7201c004807316ee539457086c707e6101caa287bd266e0edc6a0839d0d662ed2039c00907b900bea5a82fb2ee500260178009100e1d34a7280fb122e15dc2b587850f160274039419b9c5e34e2039c9170a6617dc31b83f30d12100cb978aef0d5632bc6c1819b2a4a1424183831900e5066e2428e090942066c50d4073a0aa419c7288ebf20ca10f438c828d00e640b47f446ab986e370c6f485af1bdd1a2648b85330646212cb9787bd2a4a1424189851199d6338451b95aa8a133ad480b84c320350c8e5878b1d162e2b3c27c862f296a1c6c4a888c90a12120c242965715d103ee3198009100e0c8c0d3870301f50f5e20382cb8b8a00c41eb40fba9ca00bc0048b850a2214cc2b587790f0a1e2c40186c72a4a03ec14e8d7900f23ad475f8ec71d8a3b0c18c86890d564b3c486885703ba0b2c75740fb909601e407d8ebf19d61214670484b818237a40958dee90072c5c5878b1d10061b1c574480389f23b7c46697fb14911446a72802f0a2235e403c8ec10a9a360a288c02f15dd0c8ea72802f00121b1c288832287ab0c4c14183d520291446a728577290204b42e080d501b61444607841d2eba1bd64258607a646360ca5a8cb68a2337fc59f8bb7175a2e9c5ae841d090a52d438d894712a2232c9a088c905e620042888bb10e5e304228bd4b527ce4fca191caef181e0fcc159c2b31a01066e20e97692556226c0ab819a805f00bc04e802f0012201c1f983230aee184426f9283290204b412880310b8a02ec06a80d10812101c9e083d3142e284a191c02f29ca0024403874d07e6200c2b587850f160c8c30383bf08064cdcc1283b70dea1b145dc86830a2e32fa37ac9e704f654e480846c783762422362c7c916f62dfcadc8b788c0f1f2436283a327a61a0c9998409102a0edc3038eb88d8b2dec3e48b7516fa10447778b5e88a32dec5bf972916e90c8e1f9832308064cdcc1283b7151a2ee457489e704f62b945618ab50e363c22191c7c907e6101c14e8a8d0bda0e8c56f84112e3250744ab895b12be2b944b5896f15c62b9c36286cf0d8e4c8c46888a50dea2a5463b8a4908a21ebc379832290071cb4128840927821e745bf47038aee18449419481025a094401885c501760354068840707af0f4c1eb8a132d62285235fc8ff0ac103ee189939c805f5394004802f122e17dc2bb856b01f5182e5ea8c050256301a07dc5191d0e5cbc3de94af1d9240840838f49017606ec07d8194840f18bc6be402f8a32539401785770e5a1ef4a57952503df2d3c834402f87e6146473e93d3005e100c5ff402f87e6146473e82071d0e07bc01745178f7a404482183132b010b162ef87b30c5a4c7a0f7c313193900260f788071ada07bc00487910f0e201c28b811b07e6245c3968251081215a4a7282c50652182a359c0791e191a1ea458957264615846b3460b8c6619342de872d0c6e32a420395450f7a316400290808ad34f045cd451783de0f7640383db8c7a0ce660082eb8136358a162cf17077a24bcaa287bd1e1907be00487910f1a201c175811b03de5394162825107b6245c19c83f308120bdc228889b113e4d049c3933f0ffe16e41ee93b3080e10e46d543dd913a4c8c56794b5162d0f6e48b8b848673101c21c982483df245c19c8335065e5c6ca4085d901b60bdc1f98cc507b6115444d889f25264d049c3975d0ffe2f4c61b85b9073e07ba1edccc507e62d741ed887f08a10f6e44e9323296a2eb219cc0db01fe4c9417b83f3198a0f6c19c832915de131422a8be5113a4c8ca5a8c3a86730ce420183bd10fe10fc780807d2f610f6e59f841d08aa5f8c44d42eb8f220bac128840905ee0fcc9bb43a1ab02555a175c2f707420cd4175802f87e600bc5aa8be687431e44403891705ee0fcc3e485172e365204c0f872d0bb20f741d083db0fce2504452845108362cac5dc8bf48a2f245c17b83f30672100c43f82eb005e4f4c5aa8bea84a318cc91d85c50c9900263c8880700120cd412885168ac318b45604517922e0bbc28b8d21160e30b45cf815901c202246ef925f1bae0afc03c8ea68a2f2b8417789170c7a130460087c9258233ca260cfb116650bbe31994850c990acebdb889b13e5094600483350f221dec17b83f3122e18cc128872d29ca039c32685c524f60acc57784c513710ace1598519098201e41d18db717dd0bae1f9802f05dd09463198791122e002419a87870ef60bdc3a683f30e5a039c32685c524f609441f98ec11d32158440182ea84a30acc1108ec71d823b1474c85170de61acc75882511d720e8c3818b688ac3) (ReplayFast.packedGroup 6 0x2402e880b0aee05020a8c05d10160f740a88917036215ac1918436898b059c1d78196886f357c5778c0f1b060f562d78d8a864700240d883dd02a2539448b856b03de222c3c8853308060c8c3de884b1a6e10741ea851087bb02740a8c3dd086e06c41f98a3102a10f76004863300b617d4326853329ca5c9c1f983dd0f1e33dc3018cf8838f10749f9889b26821ffc2dc81c70ba110de21b81b108062bbc65b8313098a303a21bc00907e6016c2fa94e50c6619342998436836313b40d881ef922e17dc31980092f2a595c95a84dd290506c627681b100ba002428f87bd294e146475681ee89db0174276803d03620fcc4058e7d0aee520439685d91d5a555c49a9341160231a4a4544ed89da06c41f985191cfa4f4c736470392d60c4c0fd45999b6e3272276c00900ba202ca728403297106c604e805d10165394004805b0aee18440a0c4f505dd016e02d801b1009016e402902b0016006402d90028223038479b405d80ba1004403845f00120fcc08881211b2e02bc6c7863d0ac2251c9a088132e023032088c14100ba201c200840508d211ac00483f30362044443893a32f121c0a0d8c8071b2d05062348d9d0f7a201c02e948d08be517c20083f3028206c46e58c410852417a0d8c2c50ac204ec4a396e326823534afd948a828311a46ce87bd100e0174a46845f28be10043d7905e80bb002422f805d024202bc3de8405100e11ac31e83f3028214340d8892e8283002422f805d024202bcb8d84050802201c1f98cb70e2a1434a538dff0ff6251c4658140824360b4090825082831c540a08d7d1bea3734621854b27d210a4704856d23d505066c18c0f1abe367c6bc405d880a1004319880708d211ac22f800907e605042cc890d00ba5c9c0888d7d08f2361202ec6330c6e01742768d592c1e3022486c58f0f7a1ca40d8459988be11ac234880702821014200800907e61662088c6330c6e17bc39689e7022213740dd96d48b3318cc2cc805d2e4e32dc57783171b0640bc6c544ed8bde279c088405da47601744024141880a18f41f9945f028214346ce87bd036235f46748ae901363ab4bfb8be08363177c31687b30ac213b44a386c926820304a6287150eae46820a0c4050a1a367465b945f08021c540a081b1085e10a46d081bb2dc506c63de8ab31d5a5fda0a0c7bd230e47c418b958082234ad42c380b10156447c02e8e4e818b0bac6b6400982220314004863d07e6117c200846b080a0504057850d121a06c44e08815137106c61c9863d036220544b7883727722504be94837965a026c5bd41b18f7a5c6c31e89e313d21844128982d1d221d1c0d8853301b6453cbe2839d106d27a64f4839d13ef351404d8bfc93d3585c5bf862d0ac213b44a3928526825c0464c49e3872618f4a2f8193128304ec162892f9afa026c604490d9b2e0e4c4a08b85196e1c544974141880a11ac200845f018a0e4c004863d0a1a24340a089c1102a25bc43849c1af12517c4dccd81013630320a0c141277224be0dd97d28d8f329c2148bd482db2b9404d8aa28283050425980c102da4f24546416d872624bc3634141872605b431e881512de07ec0a0896baaf62ca20b6c39302da2a34363d6ed03262ba409d88de82db0fcc49786c702d924be1c983f32dda064c09d82c51afa26e4658490d880a1004004890d19da374470288b7128e4d04a0c97d52622311a486c0090a1a1014235890d0966030438a89f715dd2436062839308be1004235840512d605d41f9892f121926e638989f692df17dca97496b970a25060dd8192925f20542cccaef1abe32dc2cc8c0e921b2bbc6af8cb71a9e4a3421183171de905b65c2978916fe05b45bc8559151905b65bc8a8d16a21b240b64901aad62fb2479ce93247123ae2fb950c828305044fb4339867235b246bd48f2475215e33094b32c211f0675a901b04823f12254cddd007a309a1aecb03160d05b638a862d11d65c8a062c1110c66002431b845f080211ac234835d0952069c91d858902da1f0406281bb13f512a6004845f08d611a41ae84a90802215c438cb833002303242bc00908be11ac234835d08021ebc81b47c18f7a523482147af9ba210a462347039b2e2c046c740c5b05a069cb268f6f2aee5d9c06287c086bb235c2f789e5015e12a420284010e060d740dd96510cf255da1aec3f306ba21c2381c40513ce1cb43d7943a86bb0fcc42b85ed06ba1c0c56f973b15690d765518bd517820c5c1ae485796ea215c59648d78952100446b971b11e623fe128811d305923ce3de88f32c2e53446048d592f6a35ca479cd5f10ae303a46bc40507e61ef443894d115d21c0c5bf487195de1c0c5c244a987e617dca2f84a90326053c3de88711a9a5234538842f181921c6202850d24551c0ec0487031d71215e214903690331564364807910324eaa3d7c27b04e2136c35d928e8e070c5c3814315986e01e455941c78e2a0c54a9f87af038d206e1cf8e4a8d671c4c35948139ba2371c04d8c2090070c7420e8159038e516c3d7c5ff13811c0e03c80c08d7f1e3c5b346b3a64631da21dc16f08751aae40d91c487af0f5c5de45b38b662f8a344cb2501362ac221bc3dd013a4cdc3c7843719dd17465768c0d196a10741898455113a4c8ca5a8d808a13204c25144f38cd219ac3f744378f4a4f3c18e8a8c87bb)))) (q (q (ReplayFast.packedGroup 6 0x10bc9c6933884ab0954216881e9073057c4a19338903b0954216888512b2522a40bd69f2d9d204e1178eb090071f0411d82391d851fee03b86f68fef18d49ca893f07b11f7643d8bfa8f8f2bdcbdb8d0e8f5f2e345d68e4315351e764e689928f1f3b74638964b1b2d1c8675d8ec90fe63b12381d06d1fd608bc80c46f78bce056440e93348deb036c9f545d3a682174c5ff46c5af6e345a2e9d56b17cd13f641a84fd0ba50be607282f88c171c4c3b140b5816a182a35fccd910891ace5778add28321794c074365a08a40cc1b28ff48d531d3c8ca4689908a109c67944b59abe357425a8c608ba707dc33d42f98a8a1cec47341af85f2405203ac56f035e174c0b48074835f03cc9a881ae86b70d6c12946879cee5adc3c944c18aa21302341c73b0b55182e779901289ef0c2c27b434f8b7e0d3a203c629080d181e29c87c68c0718ac975419187620642041c2570105029619a80a480030a7c00045d1b04a23ca16fcc4f05bd05c608289b080db05c403644fd8fda13f22ddc009269d046609381191c3e034406590028b5f31241998ca88263118c0984569adb638aa212c4252d6d150600490468a630394440451f8dee3662099c221026514563188a668a230c2c4e844f786362d02276c00520b513ae9d79418887749ec21d982c8997164c80b417780f205da260c62710d912c6c10926b296912a61898e32892b1eb4bab4451848a08ac7f6443784fe0be48929127044a43f2203d73514190f76002908286bb1fdc472434f8b7a158c14a8eea862b35f43d98d8286232b94551809b15dd03166c18d6f180a2b945bd80c51af50bd6070830b1ef90bae242853520c50ad63548458838f1c4c6a640e3a73612543cd405d84523b92004c00907e6038c02e876b275a360c6cb86031b15017602e8aef01c7038c00484bd080a017415993ad0ed614340e38d7d19d220e20e3c4bd038d0ace3de95812111038e00484bd0f7a038c004805d0c7a05b4b8d803d295e54945a7920281c7069c0048737264e17140e9811d00124c9c2e281a703aa10242f7805d07e64f04574405d801212f40048acb01c601746c18d91001210140d181052972549440b8d78851b3edc48c908881c7038c02e80090c7a0fcc1469327080a026c2e282b3128e4d04a45840924763022159c62f0ff61fe438d8a36851b00240e3c7bd2bad038e00487bd2bae35f202ec0091596038c6b680e316ee002425e805d01c6358c35883f3051a3002071c0e3038e2e120f7c0792359071e071800907e6068c0e382b3181d071e082805b25163b2a071c05d01c6002499385ef08a1038e02e800907e612f41d193d31772356202ec05d1ada017400484bd1f1a580a02ec05d170a0024071840300ba0fcc0f7831d0e9a18cc082878f279e0bac0e38d8b0e2651cc40183150569071e0828ce1038e30ea0f7c05d01c6362c6cb80090255017620180e300120fcc17a874d0e520174a2786be80bb0e8c5ac889d2646017431981ef2b6251cc6b742f585ea2e0c0958b7c85eb0efc082868303de1cdc2b585d1266e3532095c56b0e6d038e20183f30256335426885150f4a0bac69b815901c6107437a81ca85d74cdc687412b880600241f985150c7a07bc0959327266e17bc2fa98250d8904ae082896b0e060bd40958b3683df2c143ce84090c1612c499341e1a91a4222090c7b30c5a2eca02ec0790bd60e8c02e40fb82b20d32062c4a10a8217b40ac80e306860c4446787dd069d02361ca815b0816078202ec55916b2132c36488ef113d002607d83f30012017404680c50242345448b4121ae362e545cb863d09822e7c090861108122e64250861117321f246498b9d09be15a207dc0fb03de0bac07d8917011a0174004863d07e6629c28f856b2a8a101c10387f9128e25449a088a707ba0d7404d8fa329150d766ee8dd7137e3782175c08d00ba100c654800901f6245c31e83f3314e147caa2856b080e0d7410387f912a2232445383dd05d6377408a8dde87bb0f74613440789ea621207dc0c5011a01745bb40c580ba202c062971b011a017431e83f30aee1cb421b84a9080e03ea21bc0c50aee1cb4046805d00120fcc09084090d0e35b207dc0fb1859050601e8d6c818b023402e863d018a0502203c09b1ad90506046805d15c2101c046805d07e6050421b8c271f4e31dc4a3934109d6240460d44eb87e6023402e8407028210dc6138fa718ee253c49389511192191461485530c6617bc00492b502ea100c65483172e1a3284b9384f70e5e02aca6d8530886f0174319800902ea023402d97271ac619146b2414180ba05040468d6a880f081c0a08175011a18cc02e800907e630046b1805b18265c9c2998d6b0e2635943fd8f150b75081e3168206828305d4046805d001218f40a0833887bb13ac61589bf18490f4e2b691f6871b46f4b489000856b303c18e83a3056a2d6444e86b318090b2e3448b14836314646cb41518e42251a0a0d4e500b50236046805d101502360a8805d011a039e06a8406811b06c40a081510aee245c02e8c0f083a0024092808d24720edcad0408d82a201740d881410aee245c2018cb7181e1074a4086330012023408c80e70e5e20043038956811b06b420e80cb011a405417d8d00811b00dc2e285c305960f4c02f808d077a0e32191c26313460e320a0c1510c22) (q (ReplayFast.packedGroup 6 0x6241d683ab16ea13dc5a141e191f64e1c25a8ade831300a41dc840503125e54b2b933b029e5934b2186a101ae53d40d9d6df24dd062606a83b100fa0e4c0c48d3f2b5a2ff46a786171a9106260d987bd0762101403e839303c22bbc6af8c711b2a303c6cb946b063618cc48b8acb02be1784299846308da0624a0c881f22f625644ad83c70fe62214493912b230e608c3b482bb2bc107860d987bd080a01f41c981e105ea11842368acb28a257f48fa42f58f7a0ec41c982f50c662b2c2f0846308422a8ca578bc1181a0c6c0c444218842026c30098c11b1d18063de86008c2f177cae64601860a1804c608c6a8c030c6c18a8188860b630457442f5876231b46c98c0b15d657f418d8421113907866ac8bff085e63020d9c3b100fa0354314839303662b746a687e318bd06ce314861703662bbc6c88c0f2b2a365a0d9c6290c2e0e4c3e681e10842297c0d941e18c522a8ca5782f5181906ce3e685e50c520e4c21081b31b4a560430097ac83671ef433681e10ab62ba455a8305036519b63de84630cda523482f466d8f7a156c55a958123160c161828ad08c2f357c6308d3f2b4e35722f0d3012c120d5a2e6cc1f1b9e026c6e245cb8846209a2d6cb43075a317a280c3ad18f113de5c18b2d0d9610a4a0e85ad28d10f2e2f286cb28365d0a17ac55b1b49071ea7b81592fad06ce11087b30d9646a4a22919c831f1f2473d4189a316460c1e0916a828f1f044018eaf048e3f4a098c7a90a02619c7c240578bbe015a03ec07d00520ffc1c98189266e5c740d984350a0617349ca85c50b9640a473280d50c66063c0e093270cca19b400989dd0262201c3758147138626ec4de862f3182212c21681c6831301f401483ff01aa063c0c48633035a070409d839305ea13dc5e98a9d177e2f243e495d90a622f345e585ef29760f2c5e3881917a113de31e815906562afc62e9565109a214c9c3895f02f64e9cbd894e519350cae3e4809b15724b0462b42f585ea2c9c92a986b07160caa17ac63d05ea2d3404d8b4685eb18f41d6986b0716323404d8c79157e5f0462e418f87fe18cc0d680d70382118423682b710d604d4490418980fa0ffc31981ad01aa18dc014818f09ee05d40c4843308e6201c30b82f515662fec6238c3b188601dc18187130e6a17bc0788efd187a52ec05842f58c6e0bd456d8d2f1a7a34e418d87130bde03c480e42f582ea10c417a8637164a2c5c57483050e26178230bc63d072617b43e4861702da21dc5fc8bf10636229a43bc7c90bda0e4c1818c090e5a14cc6028c0d0e2656fa30bc7c902da39ec9608cfe89ef063c03e863301aa06b431b863d00520ffc0c48433075a11cc40381fb07ae13dc41b8b3f175a2dc45db8713086217862f780f1230d063e1ff807d0c6606b40e0813b01aa00a41c9858f031e05d42f08617086611cc3de8fff2b6a201c1a883e9057a576443680770e4121b62c79581164a2c5c38994868c2f063c2f083ff00fa18cc0d681c10276035401483932bb221dc0ba861700ee48344368d0e8c2f220457b42f580ee21b20c7c58f07fe01f431981ad038204ec06a863d031e10cc1d68473289a56d440394c106a207ec1eb83e9057a237c59f8bad16e21c4c17a418f80fa062631983ff019e06b40e080d50c6e00a41dc891707162b2c2fb8149031206343ce846304a6140c15c9329031e0fb430b87eb21b2244c81886ee90ef21dc60c486d8606038475a89011e6d1ea62808edb04463b92280ceff30ce431227bc4f706062dba03ec50101aa21b421984090f5218d403e802907262324479cc45318230fa464cd2d0dea20e641c8db9318236ca453c6cb0e26154c49247a980fa00a4436843308c2581437a88c90f522cec5fb8aaf182e61ac45347a982760e4c1dc986b1a5a20e43d48db890db01f40148c6d00fa302c03e886d11e52406c4097e691e734b4218906090db01f42368d2d086240541818fb4902f086410b866b25b5051e40b89131786051c94c80a88f531f2404d95b31af91bd66478bce831f063c0c497ab244e62443d493df019101f603e8501a7465c74a4c407d8a0201f406a80291782303c1c986290bce2a8c03b94b71082058c47d813b11da4e1ca0283a199ae1eb4a5792ad180501f6280886d075a00a41c980d502b218a499a88f725264d0403e83a10dea559462e46f5ae8e31321d0c3a1157d01f6314933511ee4a4c37b815900ee0e8403e8adb086202241c197bb2eba2c7437a8b24874318a499a88fb11da5de409d85e70f2e0e82280c86d075a2cb443683ad0a020354546450196be239c28048efaf6e23da280c50117591bd639786f491cf5edc5ed48c982ea0ee243bc25517f521b64368461035a0ffc43b8291a9e60a44272487787fe2b1cb02486d81aa00a41c983b930d6232443b886d11ce31e2436d31512b22574476930b10da31745e994a1157d23261c988c91a9e239e31485e52f8a4c22467cad308622a92464c39310f622044538bfb268e34e2453c7bd072620e421683031d5a22768c584632351220656d8839156521ee3ea86290bca21ec44091ed2aae369449a855126824ce45f84881907210b4c608c0890f71f543148ae92b0263044c3884b1b4a10bc216850717e121b63e6959318d51f8e2ad8d4f0bca5f143658641260e1f8a425c7c90f660e24ac9481f82be) (ReplayFast.packedGroup 6 0x33c3879727012600c41c593290f7a199c0f381e503d219d439182cf2bf601fc232860a871701f46ce85f701ae16ecba7926f2c9a0e2a355cacb00fa36742fb84050c66033c387863d2c0a1e7409d87bd078a4ca404980910a060e6c64845038dde57646be809b295e1aaa1e2c66703ca07a433a85030e461194167438b8c6e01f41e2844317d20c9403f90d90c150b2e03e815f0e1e18f41c586b303f60b2c577839d0bda01f41e28be9285e01fa359c15f122e14cc03e8d9d15d20e2c38783c517d20bdc03f93150772256c58b8b2515b6249c38988d2871701f40af870f0c6618f4b02813b07160b2c98a895726461b6445c87d50c661acc3178713110e1fd43d685a115d21eccaea8b1d2e4e2c3a2d0c5ef0e5a168429989488d6718f40b68b168cff4e24577466d86161ccc33f417d881205f2323c30b0c8d18063ea8b9116c62e3c2efc42d09ed06ce0d9933a89ef0c2c4a989ec891301f4628448780fa01fc23b4399a2263b9411e909882bf10142ef83990c6a057c243863b034e033c0e087f701ae052c21085890812116c6ca8b85104e28fc6d690032ba639646d8448782be177c27b85df02be18a424385e70912179ca5b88f725721f1a27bcb231b7257ac3ea8600891313dc60c44878f5e2cfa0afc3990c6a10140af81a7019e07043fb80d70842102422d8e4d0f92069c31d86350b122bac6bf8a1d1dde5d9c80180f71b0d057e32087c90bbe121c3208c0b02be1904575815b0f9212220afc6410f92177c54b8b3b02be2db2210c07d08411906202807d1c9a10242104601988a530c69d448795e6305c5c58159090d13de95c87dc89d7303c99c8d4e8733177c202807d09d60cb403f880908e20e6422d84f7170a09546a744f78c024112275c5df080a01f4237840909ee10d427586179b2a57f46ad8d4b2b4a2e02275cacd0c5239346a784eb1abd13de202807d09ed18061d2839b16e50c166ca809d060917862f28ae915ca2a8c56f9647301623e22efc5df080a01f4300832d10121784238460b873646ec887820523d91806202807d08de177c2f0c09d0885177e202807d30d65c742ef832509ef11bc1ccc409038e13dc31485e10c02306461d8c430faa15441cc46018bca1f24acb85511809178672685e11b5a239c68745e18faa057c9a395bc89ef2ba4ac086290bb613dc4ab895d0db24c8c9b585950fea19042838ae48bbf01f4b8e986b080a1784196807f101211c4204860b0bbe1802305c7bd1d5a473c5fe839b181d178603e840508de1024b8e986b0bc2180637a860111e620e46964601992a36522f0c07d080a11bc2ef8bfd1782303c1cd887a8bbf10247268d4f268e364227bd31529162bda26bc009086a11ba25acbbb053512ae6028479180d0246048882287170e2c550842d119d0d36989834c88c3089476d43ffa1ee471c11e8f2683e701f41ff81f2885f1ccc3b393fb0ff91086799846e8797135c37743c580120f121dcc5df07960ee46a643cb873663021dcc6cb05e90e8639985530c150e2e21788ce865708cc7ef4303962e2c942558ada85eb1f243d9910b29150786ae9900283932bfc04d8afa838f302ca038d9483133ecc55740879abe4df469f407d8052078406a808703120eac5e0808703120eac1d6807d03922d0c1958c70831300a4043818900fa0ee41c581c717810726314955d18c1071e6368ab518c2319c6388c4d0aa20722043c0d5010d031640384bc810f021c0c4832d00fa0bd41d083ad062203141108d95170a201c7fd95f0818b0c440628c0b100e12f418140c58136071c31998751e5e03120e3c1c717510e8617a822107720e2c6ca838b060b501c60542f58c5218f41c98305075a0f2c2f3842100ee058c37b94b7027623ec9c3818305ea179ca5b88fb11da18a442083a088435a7455143cbad3a2cb2182c22107260ee4182969d181d0c1631485e5060a2a8c3e48bfd180a57ec57a41b3829e56640d943038f7a52bc8d4830317cd0c161828a0d11ee4a4ca85955e860b2bc435997970609021e0438189065a101403e822102ea0ee41e585cd1e5e201c05884bd08e61ef46af97c706ea46a4796822d22450f2e2f394b711f64e1c6af8adf2f522ffa043c07d010e0eb45ba408780fa34fc1c98d5f15be2ffc3e6808719e106260c4809d274660720f0d3a3013a0ee20c4c1e103120eac63883cb03c2062403e80d51b2e0eb45c28421097a118c2368461181e2bbc18d842920291186396853315fe308c03b81011a2d10861c98d5f181e2bbc6c88a7d0e4d0f2e0f08189075631c40f08189075a03541c98b851b2a18a417acd95181e1fec57741e181aa078215dca3b1b01078615d81e103120eac03e839305ea1cb41e584210a6617b425a8955181a1b2c18d87c908c2249225acaa30bda18f404d95cd0d962c521e5cadf18c214cc2f683cb18421b2c18d87c9124a1c4c60e43cb8c7a026c6aa42f5857606241d5807d05ea0f2c210c95517810f2e03e8189057607841d683cb10e21084a57954d126e4c8c604862d0fea11863898c04884318f40ac809b062a553a1e5c63d02d90bd65ff8d5d18c20564be3954f15bd0aee0f081890c7a0eb441b41e183120aec1c9807d07560784605839300fa0eaca0381e18c5207845518bc1181a0f2c2ad874083c318a4aae862903c24cd215dc39300fa))) (q (ReplayFast.packedGroup 6 0xb465b897c317622eb42188ee685970c94202809f019e011c03e870f27465b8c0b385f71596245c9ed896f029211943ce87bd111656dcc4f93290126017c72f97f90fb21f5c0d688db127105c6030804700fa027c387863d27463c7c16582d100fa027c387804727461e7406796e302e2334c0484171808e4f6c04f96e3029204ec03e896f02ce035c3878405274611bc3ce8f1f0c7a05c43e2831f1abe340429f8d96863f081c04d922d062a263c6be42cb80fa011c9d1809f0e1e018478f879d0c7a0b2c168c3d7106e2dc45c9819f17590b2e20280cf00fa1c3c06b96e32b3a024c0a4932925e6199c0f4831e80c3027c31980cf008e01f438786370c7a4e8c165832503f63674b7181670bee2b2c48b896f2b021ef40a484650f3a5f9cadb888b1cae627c46c9329071e5fe404980610fb21f5c0d6857d1266236c33d42cb880a027c023807d08de102454696e327b604ec148c67f15d102462fb80912651073631e93a303f65b8c6ce809302762ba4994938912fd05c6023840500fa620c1c692ef039a194a04fc09f008e4e8c0b88c0e83c3035c660419f8c8e55aa0b8c171013e36520b8c171013e0626680817791ce360a0b8c09f15dd03c695681771805027e04f804700fa4e8c222864103120cb49d285cd02e2011c9d1864100fa111404f8189065a4e94686948b12ae1b6407893db033e30cc61c8969187d067e3209406831328ec700417d8aa2155c61740f1808e101403e93a30842102421986410b9a03c40b8cba912aa302a078c16727b617e40cb813b2712363204fc74d008e4e8c202807d013e16044048477090e0c9436586ef241205c42aa8188813f1d34023840500fa4e8c404842108ee121c0f9840905ee03c4bed8ba9013e49020afce4924b623da078d3a302ce17e49ed8197040e04ec07895fd11be3c6cb8440f18d9617942f0855b1c923a0c47e8d7d124e1c4c4e84047880a01f40af86330e1e011c6a680f1034e07040be8a4115ee28fc6878dad1fc20c2c39985530e2610243b293fb100105f603e815f0e1e101431980cf008e03c40d381c101ae05f409d8d4d03c21f2446f8da71afa342c57486c90ab21c4c3dd417d80fa057c3878633008e3534b938d4508f2351a078c0f100fa057c38780471a9a18cc202819f15ee30640be8dab00f215640808d0e82fb5c9c6d68db1205e05f4247419f82be011c31e89f681e3011c6a7815f008e01f43878d4d0c6618f40cf80d71b3a0a4446f813b2cf258140788157145e51a44d242919afa026c60a40f1acf20594078419f965e026c5c340f18b7627d49374047880a057c319819f034e070409d80d7019e01f43878637008e03c416581e105a20e2c1488589073610b422593151bf22994708439b88b627bc7f0438b9bd229cc7028a751a5e01e42ac900306164ffc06d98bc85a3057c03e870f080a18cc067819f034e070406b804705960784078813b161e2ba42f5886c859703c4319807d0e1e5c9c1c582d10faa360c1cd8d3d059638321cdc62f0faa1c4c4438dc91a66108c27b42d1962e2c9458e87d51f5d03c62028633034e070409d80d7019e01f438787cd073a56cc07881e115d2363c09d95b3103235ca0f0c9e50e5a178c0a581e10af903c62028633034e070409d87cd073a56cc03e870f034617d4b93864d2d160b441cd80f11b1214c467f40f18c66069c03e870f0c6e11e438984ab01e23bc48e444ab8eee34c48e4830b059245d21cdc0311b02283c67b8ef11fc20c2c232917485a32b94573847915d9011e0af819f01ae01f438782d10736011c54d8bbd16e22eb4225c42d06161ccc3ea87f0873718ccb93839b17622a6c5de8b710e6a2eb2168c40502be18cc0cf81a7038204ec06b807d0e1e1f3422584ab008e0a445c182d10c5e237c389860108465064b8489570f5a22e42d08ba30d362daa168cbab16ce2e84216869a8523101431981a7038201f426b84350521011e0d385f71596011c16844ab8f9a112c319807d0e1e5c9c1cd8b7b16fa11e42988b6e889718cc20280d7034e070403e870f0c6e112c255858909d60b4456544eb95322a2c5488a8f0e661c4c3a142d1834e507cc42891711d64d742328cd305a112ae202807d2e3a10d44d683c512c23f82225c6332e4e0e6c54c8a9108f22a4a1cdc55d31090e2e31997270062068c03e870f080a0f1481442cb885a3bba0cfc15f05960e2c3198405073612ac2758c0f02b64ce49c0895929ba067c9c38dc308960702275c7d500fa1c3c3199605027613ac61d8c470bbe2fea275c7d502b64ce496089590da234a2255c39b02be0b2c1c5817500fa1c3c3198405095658140e0819f12124e046018871180a572460444ab8bda0e743e6807d0e1e04ec9068c03103230321cdc15f059601f438786332e4e0e6c71894a51876311c61e873517f50e6e0af838b0c665c9c1cd4489895621c21cdc39d00fa1c3c3a38ef120810e2e1c58b8502be18f441b838b82be033c03e80d71b3a0e2c244839b0276360c2758d9114ca35e21cdd67902ca28b41cd44898c665c9c0498031073628a4994439b8b7628a4937438b82be01f46ce84050e1e18f4355860b071604ec3de839b091210249c4892e873708841cd8502871701f40af870f0d56182c6ce967902ca0e2c5058a1114325724512460b959601f46ce84050c66) (q (ReplayFast.packedGroup 6 0x1794b78428189122d42062c2e516a20a04062933705950b9604e80c597aa03146548519196d0b2e05e80c51952329420b8826850302f42ed86250c8623dc9a080c51952329cb8c8cb6818b031465582e5050229b49d180bd0bb6189432182cb11ed0a0614080bd196e2d44ac387c285030a04172cca505ca23dc9a08f3519390b9691e80bc85034e8c5ea40c5850202f431280c50c7e23dc9a082e5017a031414086250c7e23dc9a093a32ad22f92172ccc327fe328a140c0bd0c4a031431f88fb11da1f2426640c5817a189465a8cb7018a0cdc0a684b881831f2446e86d911c24d0449b894d018105363e488f711f223ec9a0932311da030606083932b2503160628ac3196e32d422280bd0c4a163c2ab923111ee23e44209341264631242d7813f018103165a88489018a053405e85db193a1e0c218813b05ea38b4b2c414d8b1e02f46708a370db5031624480bd0c4a2b0c9cb828111ed0306a4596d30ac102f66598009091e32a40608cb707ae1ecc31680bd02761f249c488df2bb2263c20483930d9e11bc2d78c9d086210b4bea8be2817b32cc2478ca9001218cc0e081a72c0a32dc1eb83a1018212cc05e8bd9018a0d7cb7182e517ae108c17a40c59966123c65480090c6607040d380bd2c0a32dc1eb83a1018212cc06282e50d8e0bd2062c3a1029a32cc2478ca90182002431981c1034e2ca403c8cb7018a0f5c08284b3100e5494a5c88b517b902f6659848f195218ccb028cb7013602f45ab8591196d02f66598009074232dc2478ca9138e18cc0e080bd035258141eb80c106be5b8c65c83b905ea312436489d517bd0e8665980c10bba17a42f58cb107422d720a6ccb3091e32a4060863308f210240a680af279632c447f83d309ae16cc3d9809b0d924dbc46f978b198d05366598633001225944b3814d034e402223cc4ab1966123c65486330012135c0d381c1027613ac9e5847889d732cc567938907ad11e6659848f1952002431981a7038204ec06080af0c2232c49c48ce119da11e467344d79966123c65480c10c662f9454f8bdd07ae4f2cae48be2895732cc2478ca9038612acc02814c8957070c1e98cb307ae03042d986c905e90f4e659848f195203042598633159e02bc9e585b319c21ca4a928cb10a961c4c23c848507a6339a247ccb7091e0e8c65983d727f26302247cb510a32122604e8bd4890f1eccad240a7876217cc053827b125258e492284ef12225e942bf44798c8a1cc44198cb0889718a4acb44218a8a179cc20943685f3151420d82f90bfa30d42da914a87af32c41eb84210c2200c406084b30012178c217d283297910860628ac287af0f5c6584405aec63d844ac87ad270e15ec4fd43d7818a18f40a680af007a2f521d0c14f018212cc48440c58c6200241d080c52df60f5c4cc814f036624221ebc0c50c6200241c740c581820f5c5a88cb5018a32a41d1859887af156436487c9085e32721e2c14f12110e8631e809b19590c7e17b831f06490e6e32d839b21f60aa4857439b854a0ac48b1438f829e58a21c6c37906e60fa2035c06b09a90e2e793822722410e1e7398e970482388a1a9d77f234e486c3b09210865b0cb48c891990ea2466a196c32d0eb61d548cf432d8d52464a192d2070eb21d7c90a431f8eae1d8490543118baa303a181d1810542341a14fcfdb30f60a7c80640b588da02d4168c2d105560ac480e42d19f8a0abc7ea42cb95862f54140d7b7193907ce0619561079a188205acfc901690736b5f8de483935afc8a3419f9a9236143808d7c82e32e149c48b7e82db059c666838682874bec60740b1933a2684013409f8bce392203fcd8300fb35e4a4a8d90808f03540234061a52a5d72023c0472746018460780472746027c03e870f00c202c40b6807f02ea1e742f683a5028621c43e486cb0fce174c49a414380fe0e940ba807d080a18cc067870f274610cc0d680d7056e0b241f7886b0fda0d441a995b5028617bc34b8c0d0d96470c8e087330e262fc20b6c0b100c201f4023809f080a1c3c31993a31e3e11bc2048aa3033e05d40b69727091105b66068be70d36300a058c06100fa011c04f870f274602c403f82cb167e2cf45438b3716561b2c3e483a08163018403e809f0e1e011c20293a31e3e11bc20480b102e205b40cfcbfb184630ec0cf8c4682e32cf459b8b31033e2caa0b6d3a32dc64f6c09d8ead040e4e24b848d7d0e263102058c07d013e1c3c02393a30f3a033c5598a87156207345548aab27b656045278ae880c301f404f870f008e4e8c3ce863d00c202c40ba8171039205b46c18d5f1a02067c6cb41c9880a051403f83250c66033c03e870f0c6e10cc0d681f3078a035c15b82c103c20fbc43587ed06a20d4cada85ef0d2e0a041c08a7682e3027c02393a30c7a0c42058c061008e101403e809f0e1e18cc31e93a31e3e11bc20480b12e4e0c440b881c92d5e213c4178d791a023a3c6cb41c99ba2370c3628d1710523a3a0b8c175013635bc438869b19ed02c603e8405008e4e8c04f870f00c23c7c23784090c7a03fc3a380b102da5f0cb0e8f4682db026c4aa8d54816305640e481a502da0c0a030c04700fa027c387863d274601840b8832500fe0b2c1eb82d10dde2b5405886cd00f63c9c2328f1308623eaa168c6330c7a17d4b93864d0a660b4404d885b16cd) (ReplayFast.packedGroup 6 0x7f60098a230362364c0048279181a0aec5c182d304e23f840558047005640a4bea84632d7e57dc6cb8d5d073a0fe489d40cf819e00aa055c01305762e0c6b58a2304f230340d88d93001202ac2178aed03fa33fc53589f30af2353499b83f71ab902ae0d88d9304f23034138813b1b1e02acb8d86111aee36046c48ef10b5102ae00981b11b2609e46068271007e288c15d95f52006002431981a72b6a527cb938d7704f230340d88d9304e200fc15d8aed289a363c5c184b300f202ac7598d8085a7004c15d8b8304f230340d88d93144609c439b81a3097a00fca4895f51aee400ca6d95d115d90aee13c809d181909e60d88d97013636020fec279002607f42048a231fc25e3c6064279913606c46c98271181a16ec0d693111ab909c631980092c5107f6a068d96836309c46b58cff036229ac13c8b8308360aec67f82711ad6106c3f441b185ea363c51181b127fa2e0a0d8c1fd002606c46c482711ad60bd46c78a2325064584a5e816f07e61e946a641b184e235ac67f81b105a629aa0d8c01305ea363c1388d6b14460be40d88c0d061203ac941889b08125f94a5e42f999fe09c46b582f915d90c269a08cff04e231d46b542f583fa48f417a8903114a33fc1388d6b013a2e0c6cb83a327dd0bd61388d6b14d633fc169c2fb00610aee22b83a31b2d09e604e81fd981a06c60d881fc84e311140fec63d0576365a07dc0a30142126c3c786ef228d0086009808b012e49bc01040d5880600aa060c577122d02c680b830d00630354015402584f2144c1384021aea258c2009c03113ca28840098a2d07722772009c013140d006e1d18db68027004c01889e503f9004e018847d2cae261406080310c6a11f400980250042006c16988fb270e0bd418496430b4e04ec4b880fb01610c26a49803085eb00c4b7c85f1141628b416988fb008e00ac01888ad270e18d423e96430b4e04ec0bf8a11136e27e472e978713fd0b4e5068a2c85330fe498640c1806218d433986770fee1fbcc234031af2200c433286770f724222018c299088a202c06082d30cee19943dc803108fa15ac6f387731f760c2417a83cd07a656ac06a897887a703544bb43cd81aa2ba2184c031018215ac0828973001200943198917034e56d217ac0d525222602169c2990182199401884810ce611fc015872b05a615ac66d8de70ef6131c4ee42d385321114405429985320bd414c80c1100e0b4a14cc29913d6296a169c0c1025600c214cc29905a6030400486770cca1ee43398021149a011c0158807052e1cac8f2916705524882169c29905ea293214cc6650ce60a6439180c10cee1ee4018847d05ea295c16987132dfa479c7dd830929f209b48d042f58182004c010804713220362169ca5b14a6292cae48a5685330304018856b1bce1cbc14c82d3100e296c5298a4b298a4d244b442d3853200c4060856b0cee19943dc847d0ce6480c909850724421cac023970485335394060c0310902030414c82f514b6294c52687b30db6292c1e6805313ba203439782d2879b030417a8a5b14a61ecc52686770cca1ee4339872310224e1452b42f593ba0bd414c83b98bca52dc172c8f72682106ca4542d3853225d423e86770cca1ee490182990c52141c91095c105ca459c169970885eb0a6453f8a750bb60bd4542964711ee4d0420a42f5853229fc2ed8a7500621204a5b88f726820bd40298a692f221b6a17ac72f0836200214cc0c114f60bd44bd8a830532295433b86650f7229bc1dc89dd060e0b941e6880d006211f49018507090a484c2b38a6285cb030433b86650f72203417291a8879b030433b86650f72203491043b994de2a0c14c80c10cee19943dc867315021c8c408938485eb2a0c0188481077229bc07993731a86298cae48a80818303040fec1fd1dc20ee2060c673008e00840fe80c10cca1c9414b802b0cee1ee40188013090211fcb109791040242b2060c0c103fb011cc3240c180623b844ee8e370e5e011c67183370ade00ac33986650e5607f41e68a751afa26a452e85e50f6603044ba84310b2a12fc17a43cd8c52011c015847d0e360f342a48e5d07a6455c2008a4483fb338c33b86650f7211f400995ff03fa5e4485643d38a9254521e6ca69134e24f49f043b98b622a0a1d0c3f708190d7e15890c4860710d402c42e58f121dc46f3428186063e4a0ebc3fb279d0316002904f1ffa368c80940bda69652da015c35f018a32c405e802b27b62d42015c0bd06be00ac0628cb116a23294c358cde83a30ccc9d241c38baa114a05ec1d1038602f43e18cb683a300ac5ea41c38056561c5ea402b818a32c405e83a125060a042f394b711ee4d0401581c322c24d4491d80312ece10244e2967d139d070e05e83a10502179c0d3816f0386075c20496331949070e0e181d105c900ae05e82810bce0e840d380c5196218d431e81c107e64c343d685a5255a17148b0927b247600ac08e907508be20321d0c3a10503070c14043a1834e0314658863506be4e8c1d084010f2e10d41ec94f300420f3444b43a1994e0d7c9d189c9138e02f42f383a1158a327c21383b919765f4447b93412916330a1dcc0c51962161c2f89599077223dc9a0967d0ffe200465e87c50e5e129c28443b9a96e02f21d0c5cb01790d7e6548cb7017a4fe472642e597aa27244e380ea8597))))) (q (q (q (ReplayFast.packedGroup 6 0xcc405383fc80a7004c2fb948116c2049ca2e404f809e43cc152915a809f0ac415490a68043014c02780fb1de603ec0748053009e008411080471f020264232812f1da6047c8d8823d1e21047e02382211f02008409840fb809e04a400f8569023e03ec01082210f1d04c63c780e9004208840238a6d11d207f4ad6872927721b2c7848c0f23123b52097c02104421bbcb8d8808823f008411086ef009e007c094856881f7013c1108047005603ec08f959f21ed047e0f682b122be486437f84e481f703a40278221008e00ac2368f8101f60a94158811f047a3c24ae0913c823f3c8cae08eec81f7013c236804704423e047e940e9824a013a04cc2210462109404bc3ff012e08fc1208f0e812f500c86b404f809e014e01080a6809f011c04c8221009e02fc01095cb052d013e04c8221008e3e240098099009e007c0108221008e00ac05f80531cc6051c04580a3012e06340939731278a16340c8882d122e49bc16f81c10c1a047a04cc04f075a008411080472b3e03e404c8e6b0431026602382212b3e008407c97550442011cacf802b004203ec489404f8442011c7c0804f08de0084110804700a603e405f82970cc219a437581df043210cc0e640538042011c394404f8442011c63d81b900430884023833700420eb49d28f8100a604bc0b6804f0d7606ec2e4404f808e00841d68221066e3e04c154021809e0cdc1108047005604c404c8021037e383a010c0990262013c01083bf066e011c0158e0f01f25914462851f044204143bf876d228e244c117822901465cc484d8f5101d24302098c221016b011cacf404f8442011cacf8221008e3a2c04c833700a6013c2398047005604c40f8877f016907c6360953482631e2c0938912809f0cdc110804708c6570405f86c1009e0a5a029c3370442011c7c0805281331004010404f9a120262010c1f9009e07c42348047066e08840dd8021058e04c2010c013003e5e6c093802106b2198c33586710dda1cac3cd42c78432378c34341f983e208840fc41f18442011cacf81f1066e011c7b2802a83e3013c23183370442011c0158105037e07c405181cd0efe1e1448e876d105a072428f822f2e625784114961f21363d4486083c301d1073602381cd005507c619b804712265afc3bf80f8837f39d4b4f8e8b025a1e1407c404f866e08840238f81009e014e9e1805308dd013e02382211f020cdc009801f044206ec2ba81932d3e008402781de825f014c713801300a611dc00f808b008e10cc04b8a6d1c3a059c01596bf2c6206fc0dd80cb14265cc41aa819722ca17040ef97530fde584448f936919920b1c66e4053808e00ac22f8053086629b4b5f80f919a21dfc3c28fc7228e077c462823f048a0dfc85c909b216a42c425f83c71aa5014e02980a30612199c33781e71cb5014e22f8047025e0be405f82970cd2014c3c582ce80a7011c14b87090e0a04b43ca81f12ea65c740298093020504be3bf8785025e077a184c0a30116117c02381270612007418682f9052e1c14370430d8efe085c0ef43098026022c9e280bf01f21dfc6f1821d03bd0be602386fd00550bd620080091ab610a42118c0b2746352a169c00907c50b3e10c81de85771a4401a823f097e58bcc3e429f8026235a118c399104208c42304279808e00ac14f81eb9fb60a9480640a7808e07f49dc850d03d6011c13c8629037207e4351955900521a640fe93b90a1a029c3728d82814f07f400483f3008e153c9bf88f90c7e591c04f95730bca2e146c880a71af109e6004850d008e07f49dc81b903f21a8caac869900521b946ca41b98a1a011c01581fd277209e4681804700565aec72981b884f3011c0fe93b90a1a07ae17b8c728373011c20081b881b3298406c94d3003a46aa0dcd29d017e06e40df8cce804707ac01182790a7615147004279964207ae58c81eb0a86151c58941eb96322c442ad8dfa8047382c31185511bf9007e00f8023140504ce20495548047008c09989fd03d62674139c1a5277907ae09989fd0822008c04e89830bce02f404e8983074628a2099c1eb004602744c185e7296e23dc9a0933f266e27d2011c01f140604cc50e8023133a28a404d8a0e8047007c138809d204e1cb4011801112421e44055898313b216145144215823604a41774133943a07a40f2800901f218cc00f81330bee17bc8138271140607ae5148519133904ce33a86670c9a5c3c32740f9859e3794015401f8cea03e413c84690cce11ac02381e503ce007c392877f04e604cc4da401f802619d401180f904f211a4008801f0cce19e422f821508d6011c01581e903ca07ac664909d19960d8c4fa4279802619d401180f90576119c008801f0cce19e422e821504f227d215dc1e503ce0aec69589b4857700a402380f908ea10240f283f3005607a414f427983ce07ac1b24205808e00ac33a81e903ca199c10240f981f2011c015867503d2079433387250df903e6023802b0cea07a40f2866701f20cdc102c72b1bc903e6023802b003e07ac00c896d13b20bf413c89fd1c7210cc21a89f5133a03e407082bb040a26d4014833310763dca15dc1e903ca079c7af8f63054a3d3213cc96d008e00ac4ec82fd03d2079400881e700320fe413f90ff214244a419989b5040a089411389f5227637b4774421f8026087c00a80652005) (q (ReplayFast.packedGroup 6 0x1f24c558b7a81db0e8c1e9809d020a03b21e9c519053103b61f98b5f01da2a320b0c1a70c762d6c4e9870703a605bc0b043cd924633ca192c5db0bce2dfa14cc00907e6302c607829907964efa14cc009064a302a0bec00918160c9414c8009181618a41f993db075a059c00a8c091546176c60785612e22254409d936b032e39242fc817c853300246058299064b0a8c6074299853230045fe800918161f5420b83252d123022192cbfd0532300420b800918160fccbca87ad26590a66192800918160f3460485db08022ffc7568298879b002460583f32f2a303c3d693be864b30140238c0117fa258c19243cb8f5a5e54756432580620024605982115450a8e2f2800907e61f24192880d054652dc726840711ee23ec481841d0e1a4d0447688a5165a3ef43fe925708b21cbc361875705ee1e4c055432d8f922ffc49d88b6864b011c2f283f3064a5cf438d8c04864b100402383f30c52252c203871b1aa90a8e6008b7711821f0a0dfc2a3037e461c150914c837f0abc0df42a3a3a2450c151917a863f0cb418f875d06490f1e34c8794853b00243e58d6883e718944224013875e004a06cc29d01b105b614e81f2805705b401541c9853a07221e1ca09005505ae0b5802a87730a747c04047808e00aa1d8c29d29cd0d6e14e835a869f0a741a74399853a399a0b0c16100550e26428802a830b0a740c24371921e00aa1b5c36b00550d9614e8cda818f0a740634363853a5afa09cc13900550d6614e9442809b0a740264355853a556219ed29f00550a5614e8294865f0a74ab04329853a571a193d0eb00550c3614e93d686130a7448e42ff853a4ea216fc29d25610b4614e96c4859f0a7494d42cd853a4ee2164c29d2bf10b1e14e887885870a7436042c1859a00aa15ec2c30055080614e820085730ae401542b7858200aa153c2c900550a5e15e802a81af035c0154293856e00aa147c29d067908c614e8292843f1c7c0154219865e00aa108c3290055081614e872883f30a7439541f783ee00aa0f8c29d0ac507b6193802a819b033401541e1a8da62ba017c3fb005d014e99387370b8a014a0efd83f080a2ba2092c125032d061ebca9657030e61820e6c09120263f1497482a51fed06fe154912a8007218400141bb808e00ac014959f012106e6023959f039906ce1fc8b748363011c015809185a2413c7e582ad2025004e00980908327004c7524191802610ba0c3c013036505b600981e082d7004c27e4165802615d2039c01300e50586009828e82bf004c251414d8026400a0a4c01312f904e600988348263004c814412f8026523a092c0130b9d047e00983d8823b004c36e4119802658c207dc0132de903ae009818681d3004c7f040af80265d9a053c01302d5029600994908143004c9944099802649ba049c01324ed022e0099278804f004c0134081804a35fc00980470f92022c31485ed0102024c60293a3003e06c46a2807519ee0cdc04c839d1af62074216819f283a62dc633844b085e03ac06886c31ade0294299845f0f321af410f4099866e053491e409381161f0c2188cf6811700545bd40818e9a0094404804f809e011c9dc404f808e1d347d04025815e013c6be8081004a011c0158715040e360c3e487b307121332027c081004a013cae480250102013c023802b0e2e024c46693e9090a152c023802b0e2e022a049c8b905fd022e057971b2a4a6014023872923ee15b46c5404f815e364401280810d92152c023802b0e2e013c057863d0f92026c3b1873317e90206b8d8d6f009e5c6c601863d01365c6c6bc407f89f226fc242871b2939014e08e927a809f23fc21a821504e24a0c9d1971b300a02bc0048015008e1ca410281cd0232567c43c95530cbe1f42012d80503f900863169304802b00841d88014804300940108c70804b004c012802102ea011c01580150726007c2d68c6f27fa1c5463587bd0f66576c09d979b0dde3b747c39216804b004c1b880212f96005400f85750726011c01580252e3a1bd402787c918d61ecc70a8dae809f140464b934717a5009604e807e802b004c0298149003e58c407480250042011c015801501262d8404585f7009e11dc0408099249e2d244c480a6813303a40278025039a014c00f8081004a011c43c80a11f010206074804f002a0094023802b05263e1c04c8de4809f014c0a78b610b8616fc2de808b0126059400a80e9004a05d4023802b06620cdc1498f8107961ca408d8129027a1e3c02782a723ba3e2c8eb80811e2103a60dd8053832604940748009040a014a074c01f032604640238e2d2a4e0094010802b00ff071c6308c671cba3192012c0130042011c0158401035a009471681932c0a16eca93808b024e0494307846f2d8258c40b081391f02518c03f40258026011c00f8053004a0cdc39483311f02052420080cb037a58c45198b610b7e158c17c40258026100423b801f02920084023802b07fa15d406581bd2c624f145b08a430b7e158c0128f8101f2029e3c2807f9c2a2312012c013008e007c0a4840107fa032c9e2963130d615d403f8b8908de1024b8e802500ca04b429980a680ff004c200801f027661acb8e83fd0aea01fc0e340a782be071a050c0130cc60284a88951b029252a405382112c61029e009951b2a3206ec22197c88133011c0f280531f02) (ReplayFast.packedGroup 6 0x241dd8e1b19a1057e643815f213e0ac489f415f854a0aa4868410b821640647a081071d8103d619782cf306d038e0db80c3053215ac0048637122e18cc13e80e30c3a00c400b872d2b69038e31b856b036e030c319827d05260a6c31b856b036e030c319827d122e0a640f495c10c1200c4a9b97f3306e1c1425d81ad026e03ec31083e702fe4a04a39864b01c60dac07a815e82ff1cbc2b5877304ea244c39680578c7a4c9448b8031088a05fc145952500ae0c1c77c81a51df612fc77b429b8ad628f213ec32f03e2171c1b241b78ad606dc19782c30a5906de13e81b682bf38d40af427d8ad61704a4041b78ad614ac0db856b05d1015e31e820300ae34020dbc56b0a5e1cbc14c863d0bea17bc2fb81b70062080c02b8adb1a5e34a47678d3882230c1c08841b78ad614bc0db87730eda1dec2f785f50a5618343978b5b053200c419e813b2a6e09f2148d019203a141c80b427d88360024a92844504fa0a6c148901920963d0422682d920765ae47f5429b888a405c8248f3f089a0b6481c96b91fd10a4620d82911f8a407480d89df047e0f92148c41b060e0a4213ed01520b641647e6905720aa0c044ef41b78bee17bc2b5852f0e5e0a6431e876b04fa06dc14e841b3132256414d88ed03f622cc574429d88362bbc14dc3070526463213ec63d0bee080c2f785f500ae2b6c6978d291a7201e42a68485298e3c8202bc4450746015c358983f1af9015e02b8bf484073eac59541b78ad614bc29584ff0e92111414c8441081217dc3b5872f0c7a09f414d81fb060e20041f2895b072621cc10181b6853715ac14c852f0ed61cbc14984090bde17d400480e3053a0a8c14d82b5060e115c44d934131310ad602b8ae88547197457480570cba2bba14ec3a305360a8c2268307053a4752151cf7f231e038414ecfa515d10a6e5598a1b060e463a14cc611088a15ac31b89170c660bbc138825129ca193406180f70e5a016c09d84090b7a17040f894cb05720a4c14d8439076e1f7c0b8c445076e17440b882992bb22bbc6808e0718e10a66574881b18d50a2e55382ed01360b9a0d2cbc719165d945a2417f956e2a2454e8abf080a2af47b0417d9d623ad41118eae82bf011c1da8e1b219645bc78091b9236e46d47b5885882bb1a7c1e3415184023f3c1e3400790d2211c1a4834b000e196414541218176019401340f58b865d2a073c2371df503562ce87bc81730dbc40b40b7989602dc12090b28007000c42a40b7848e312a055c55303f902362079352810f021c0048d95010e00240558d69011a1464605408d8012021c0558d69013a2e040738aeb02a20a746a5815b07e602e40468d8719fa0c1c209844f113e4e1c9d98d7501ea03dc00f8d9502fe04ec44d88830f9a0da41a29477004e56642f682d30fc90236004808701ce2bac0558d69011a07f418e80b71ab60fcc45540b7811a07f40048087015635a406a871501ce2bac2a3831d013a2e041f98d9507461cc415a408d810e00240558d69013a2e040738aeb0e9a05446a5808d077e365405b8cfc811b02ac00480871ad2039c5758c5b010e00246ad81511b2a0fcc0438009015635a404e8b8101ce2bac6a5840b053a113c44f9387011a35d42f687cd024205fc45f84951b1905460438009015635a404e8b8107e605bc6ca83a327a60f4c6ad40b9810e02ac04e80b929c20a7205cc087001202e40558d69013a2e040738aeb07e605446a5816f03b2102467e8307089e227c9c383e509a24ccc3978d870b724fac9d98d7482a3002404380ab1ad205446ad840b010e00240558d6907e64cc20a8c087001202ac6b480e715d60fcc06a81db06264f3c6a540b9810e00240558d69305a49ec0b78d4b07e602740738aeb081207f418e829d089e226c9a080b881cf039c0048087015635a404e8b8107e64cdc3d28d4a81cf02ac07340b98012021c055933f1ad102ae0438009008e365420082f52916356c4ab9323116e35fa043c0b9015635b405580b9010e0fcc20380d50e36358a05cc401010f057404380b902a20fcc6af82a327b65f1c9df4087817205440be808702bb02e40a8969d02f9054605c809d274605446af8d4f0b962e120a8c0b9274618a435f40eda832255c99188b6817302ac6a880ab1ada18a434440ab81720354076862901560a641f981511b22176c0af415181da02ac14c80b901aa0fcc314815f003e179c5c293fd1b0612c457740b981da18a40558299088a0fcc1ed8d5f081e62945c280b91b225e543d6930d02a21fe205cc86f034a103c31485db247a22ecb9e930d11ee4a4c44697152642600c1e783d10172057416a987f10fa50b20e1cd912d36357a0afc4191a01019e0a98587015e0534033815e8157070c04e80ed088a00241f983db07ae0c945138a2b170a357c4068d912eb610449a688a3265a5cf49d888f711f60e7c43f82f70f621ed438685b50fa64d0445e88010e5e1d4c37980ab295624543c984fb0dce35e21ebc1c3013a03b42c78a2714562e141448d5e87a710e491d41c3813a03b41f98b850f4a36a2099c81519dd03b60768445001204cc28c8299013a4cdcc0e80d2826703b41f9813307a6027414c9745038504ce07683f30f4a22549e982991a7e05bc099923a87a703b41f993d316e903b622283a307a602742e8816f01da2a348b08b7d16be))) (q (ReplayFast.packedGroup 6 0x1e4448b8e35022a17042fa85ef0a52549407f80ad011238c47a08f3f0a0e3d12056c2f70136522c056895f04222294a07845707462c9a08ac791290102260fd8b1d1566022456d4103888a11041c989b308ae127c44d929311964d043ff85b902062c7451a8ada820738c40e58d35187902b6a4592f512ad01560048633005603442bb94810b8206b40e0872d006203040aa813500aa038c1f8861b15b258843b6828080ab18cc01581ad001207042bb80c1019652042de8031088a18dc0f88055066a1e1c43f83bd06b2057a02ac009088a00ac0468633035a070406580310c6e15dca4085bd03e205ec1b0872d01a203040aa81350652513408185d90b8a170cb8d80670e9a04b40f7806f2ca619f43718323228e231402a8fbd1f7200f429a8d8a80ab08842048445001218f466896b90a3e1abc05686d312162184a33820900aa0bec0d240ad81361f24a579446811b06b431980090c6e09c40268611266e00c42bb80c1042a520417785bd02da17441db81ef19a2197c330874b02b900ae31980090c6e00ac13881a7009a18440188577042a52041a785bd0336064c42b81ee805702b403381511abe05fc03380ad022a05441fb8891068a11140468393003e4c444a394b5170a4f94015873e82ff019c056974502a2111461183f7087e15020a8c63d01362cb41d185050c7a026c5ff411580ce02b4222843d0856002431e85d1076e46bcc46809b299102b603384450c7a245ca7280c10f1615ac3c883c5009a02b40a8842b087a1ef408a905e82a3111400483af087e07d2056c3c5015a1ef4004863d022a49a482841159d5a560404d83d51abd02b600483c5088a02b421e83b503e902b62fb863d015a3ab404d8d5f29920232056c7bd001218dc31e904320a2408472b907b311a1dd404d8ff307ee08bc63e406780ce0544a7280c1009a1ef42fb8d7d088a18dc18a8115027616ec0d696ab20be18644578167098a06540cb8037015a0de4b434115822a360a0bdc44129e505463198445001218dc0bd8271034e01340688577042a1844018948105de16f40b6819b032607bc32f86610cc61d2cb0881510fde379499b8693076e47840bf41ef801218dc1638de5257a07e20cdc66703ca19d40fc8de482f7019c6be817b18762cdc1d198c1083605c20bdc0671afa10746c1974d3181019ea728067078a05ea033c4df00cd05ee6028d83080a2dea0b8c63d040634bc5f8983f080a35f20b0c4a70ad614ac29487730c124c9202dcc0f009b539402d8d7900b6019c02680ef29ca35cc138813b022b4e2416284472bb1016e138811500b604ec131405b82c204540338271007e53940f7805b122e15ac0cd405b84e200fc03381ef0762036c00f80e90812043c3198161022a0134077813b29ca069c004805b2b6a05ec09a856b01c619342e094cb040e4cdc1f883b70c362b6407d877b078605c2103d4c920162e120f7c01f034e61dcafa814c833704ec06d809d02f7016c13e8d8282c3043c0048161019e02ec05f82ef0f0a1e441404161822a0584128840904e204ec33f4161822a019c0878271007e00243c5856b0f0a1e440b080f903d2053410584f504ea244c0bd416184e218cc004803f03ca0534a4f816082f72ae455d8abe82c3069c04e95b4822b019c08a8ae880cf043c0268271007e18cca7280090c6e17bc396856b0f0a1e4400f80e902f637ac0338161064e03e43d096fe82c3161c1c2816082f7002406780bf061a03e208ac10f009a03bca7281a70012045406780bb07f60bbcc3b879100b63fe208ac271007e539408a817b03de245ca83945f0ad635f4204819b1c1107be1388bad176e26542f7872d01d2019c2b584090f8a2ec4af18b7082f70454087804d01de5394004817500f2016c75d83f71b2209c400485ef0e5a1e1400f8d5f0e42019c99b9172822b0134077827102765394004809d00b6045403c900b07463ae40bd85ef003e0edc074837900cd05ee1d1807902f6210c417883d268235f40f7844929150456138803f16fe1cb42b5801f01d2053420480db2916256c4688b7b05e62df2087c04d01de09c409d81a70c6612f432786512b8646942e2853324f6075406d8409022a081c5748d7d0516043c5d793d105e5043e03c83a3021d0a2e25e820729ca35ca103c1150c66069c32785c503aa1024138813b2711045631994e52b86013407784bd0c66469432785c524f6036c08a805b0ca214cc2ec827102760024103828b1bd22c3c6f784f9053220ac08983071a510a6645c86d90a1e57a43f9905285170a2c58b82d716390a2e13e95d1175909f6aea88dd11960bcc5d880791d6504565748bb71bea35f42908e08809b18cc0048047100e218c02640ef84e2045452c80e9081253946eb8ddd01de3784396856b1bbe38bc69040ef822a377431794e51bae296415f8ae104e200fc09d858f2baa121424b88e3118e03bc93380cf1bbe05342b580f7122e2e7c40280791e310456570827102760454131d3890812007c07441159ace09c401f94e50e5a15ac00f80e90812522c4ab895b117223446b28d630a620454067814d01b60bcc68c401b9672006c5f941b787f635b2044c159011106960d281b71d3e3dcc7b38263054a3d420dbc1b71ed23a84152825f1ea506de12e82691d360a9474e41a59eea3a8c1348f8282ff) (q (ReplayFast.packedGroup 6 0xc1c019c03315a201345af801519e6027404d404d809a33f40198ad1015a009467940ad809a33f40198ad1010e007cb8d8cf519ee02b40c882710c22029467d813d05d633e2056c03315a2026e5f3981f1a01013667b80ad19e6179c0198ad101ba189c1df84110c86557447b8be711964d0421d87ff01b603cc2da84c919f100ce0268cfd01b2011c67b8033246623dc94980cf01ae33cc00f809b19e202cc5f3829f081202f204dc04d19fa036467b8033019e035c00f809b17ce0a7c99b8824813701340818cfc809b18f467b804d01362f9a026ccf701b2011c6798105003e013404e827101ae033c0fe8a6b16be03a40a685530812036c089882b105e4c8c4508457072a33bc99b80df19e103660888be701ca33c40718637021e0414043801f0c66013413881fd01d200fc18b845b01b20cfcb1f41118222038e67e811501c62f9a08accfd19ee02b404e8b5f0bce33cc0728cf107ea189c2548409081604ca088c63d19ee026e04d8d00821f0414043836301ca06b45f380e319fa18cc07fc1c1007e0bfa072c105003e039467e9337009a04c467781fd19e60c5c0eb40e5815a33cc189809d16be33dcc10982f1206036c45281db01fe33ba06ec627015a33cc67880dd0bce190c47b934101ca38d408787fe81cb33cc99b933f19dd03760568b5f013a2f9c67b80e5006702b45af809d19e62f9cc1080332ffa23da05ec5e7017a0e8c680403396be00cc0888605304223e445c85510c4e0374241850a81bb1544b2b817319f500cec1088f91172276c4eb81110c0a068406e80332469044605693bd19e5037606e9424821f1f246804103815a33cc67b978d11f222e447b86270bce276c4eb8551083a4d5422594d92f7618143e787d30a1e1c4c379871912361cf2071c0ad01c503fe679839507f61162056c087008e02b45f3845b274602740d3962b16be33dc2f380ff03fa591c47c932311ca33c41ad800d04a503fe0568be708b660b406d808719ee02749d1981d2f9211bc56882f7305d02b60568d0101fe33c40fe863d010e4df4677843302062b4408783ad2c45043e21981fd010e2d7c0c78c4d10120eac2384103802a5e1c5af8cf7189a189c28e40ff808e0d740fe40ad9a024df46778d010bca011c04380ad15a20cdc00a8b5f010205643e189552f1a102467888fb2f9245fc07d9387072606ec62687b703061dfc0378146815b34040568cf12aba25543128b5f27b633ea056c0fb189a03fc1c983ad16be01dc05686f681ff340407d8c4d0866011c04393a508e21e343c88a0d11f223ec99193872f522d7cc3583b90f7a47b467d8fd9208641ec8399415131a0aea07dc3ab03a1038e07180e5b0b22b42071ccf3083a17549f940ad8c4e33da039c08720a5019e4d585870be25e9425687d700e604749ac40618c4e3cf202dc2331d11015e3b7969480ab00d49c1402f83ce0482015c635071d006e812804680270094b244007800e4eb40878acb0c7a004c0fd8aef03be2a8a009c007275a043c565863d0026006c04d81712e9a36da00dcfbd1b6e2f9a009c007275a043c60780070c664cbc6bc8acb1b062e1409583471b15001e00380e300ce18f4009809b1b1618f403380130136340431e80670026026c20e8e2f29ca35e2009c05500b6001c0718055088a00ac0468067180e2a8c2988be6800f1114015808d0026303c00d8013088a00ac0468009000e2b2422081ad07e20db4204805500ce2bbc18380e1005e2e14a728d79251a1534030402f8bee245ca97856b0f2213d4088401b9a02004e0158445011a019c31e809b17ce1114015808d0012001c5648441035a0fc41b6837f002617dc48b952f0ef215ac3c884f505b5004e31e8067013600ac02a8445011a3ef46db8aa2800f0154222802b011a06b431980670012186c3f687eb015a001c009856b02c259c448b8e3501ca522c4af88a527da006cba0977129b603ec017813901f2057434c816b0e5a1cbc02b401b802615ac30d86332e3e14aa009c63d00ce001c04d8445005602340098c070036039631e809b17cd006e31e806701360154222802b011a0394551401380aa1114015808d01fe18f403380070136004c71a948b12b2256c476938711a22f9c081801b1559040e222802b011a01543e4863d00ce026c1798eef155215c42fa84f90f923bbc39d81fb0a4616dc3858318802706b4004933b0f7a3ab47a44007815a0154222802b011a06b40048007122e16ec3c2933b003e05ec3de80090506033c00989cb2042404c044c7f32039001e0568055088a00ac04680090c7a001c2b5857101fe02247188f371e760c1c226820317f634cc1a18d28800f0454222802b011a015431e80671c6a02b409a80891c62001c183820317f634cc0ac975d08f64aaa003c0ff1c62145c3f587ed077e11143a68f791eee3d9c2a6853b07c211040818a79176237bc7b883611ee60474003839f1ef6242c32a4135888a00ac046805500ce38d405687eb0fda186c0d68633001259c40a8852d0e5e1db440080f912ae079499180fb296a04d20a8d6712e825dc407d83b1026b111409c80f903ee05744e5872f13c20f9208ac4450056023402a863d015a186c0d686330012170432485f50bde070408a852b002e56d208ac0ff01124b4c08540ad8c360154222802b011a019c31e87870ef6) (ReplayFast.packedGroup 6 0x4b848a0406f80522f0400a806f00ee01ec596959b180501660148bc100b2019e59683a5181d0166003803d00522f04023808727b60ee42388c090c521e343c38c0f07961ef47ec823f18a60ac490b404b800e00f40148047010e008459693db077211c46048787181e0f2c3de91cb16020ac486a402180522f0460780150bce008201ec007002a011c0148bc1061e021c01e8889165a303c04d8077074a008631494b702c623ec09d93870042501201ecbc1008e021c2198bff03721edc019827f0612449c8928437047a08fc714825b039100a60038015010e0ccc014804b181600f4596888902ce623c2048c030c52303c2ab82ca8097021c00380290666201c23b403d8bce303c0198007008e005417e87c9141a393447b93410ffa301417884c0804305640ab80072746007c607803d1812012c603802100ce300a025c007274600542a2863502b216e45068daf11f61eb445e80f0807b0564312858f000e4e8c60785e7097223ec4768ead2aad00860038015008e5f44481883100660bf408b4007800e00846b48015020a03bc00383390043001c6b680211a8200f4600809d16ee05bc01980151c9a10240ec80db00b2012c6b24059800e00846a08d6d007a30040b78e4d0812076406d809d16ee18f40198015003e203450688f712064d0441882dd2e16358403385671ac655143de85512425012e39d8420807b00cc00a8431018100860038d6d0bca00cc00a80211802528494988f7296d00860038d6d0f9a0d842f280150e9a02745bb85d102b652c46b08d630aa2189cc10804b13164dd46d2944911ee23e409d86810f5a01c445c92ad1ace160c2c9884924ce1ab200ac033002a00f400380210aee15bc6b48d650d06358a010c015000e01640108d6880b301640d68015007a001c04380310c66358c38d872d038235b46f88d6680b300cc00a803d000e354402c8d690aee358cb8d872d1ac235b46b3979d12d1016600380150043008460081410079008600a803d000e021c00f8191013a01d41928d631aca5fbc1e688f6802b00f419b8047010e005423b80290f6e383cae081b0802b601400a8087003e016403f819100ea4e8c019981d2f92102430b8047002a00840cf80811a9e360c3808d8a810302043e488931a8e121c6ab4021970a4f740108b7e80ff0164c028015008e071c314808d00fe2e145ba81b327ba27c4b80408d808e303c1968c0480ff60140e38629266a23dc9a080592aba357cba3803280b3021c00681ad008e01fc02c8433003a0d4419440598066021c0068337008e01fc21980fb00b2303c6388431035d01660238337010e003403f80fb0f6e10cc9d29805038e06b400a801f010206ec3c2890701960464ae0805907de0e3446296052b6a186c2a4853701d658dc6b8407f810e60140e38015303a050c5d297c8801b58b4006403d80fe00f4551800715c258b456f93a315ba011c0768ae480ff001c570803d1546011c043800d06c6001c5708047007a2a8c0198087001a2b7c13f93a306ae2b7404e87d5151a223c12a83f9156a44dc01483c9073a2bba006d3a3034e011c08f8435060600341ad403d800e2b84023803d15d6201c572862f0346219c57184bd2b022b9c29a807f15d100f601984311c9a2bba003c0ad007a2bbc003808d1c99034e1208e70819302640e040c1af6e23dc25c85ff03c102b605680070182062460740c18182032400380ad0a320f2c7268447277d0326003863d088a2034043905307f6032406983bd0422013481140c990fe0844a7f40ad815a1114003863d013a0304026887f101a036448188a50066106c06493f3087208448c640d9813a001c04d94b6819323dc4819341114a0e84a458d5e8183001c019830708361fa422b40ad800e00f40608aef0bca02b2060c033000e0c1c0608d4f0836503422b89451a8a02744738bfc818300cc18384450826030404e85d108ae4e4c44d40c1800e287c0bb8c0e817b027454640b1a0a6420c1588fda815b22a456e408d883600ca003c08d007a001c6ca8aeb013a2e041d18db70065023600381c680fb03247a180f8807b00f4056808d01622e146078007083a3654a14895d1b062004bc6872f11ee5ff406d807d017a1834bf0960a817b06b4059c087038101f6058808d181e001c6ca803d170a360cbc688f72ffa036c20e942912ba2004397801f0276582c2b79259123e14b425784ff015e01f2058c0b1303e023405940b1811a38d4726403d811a111400f80c127fa02c40e3803d1812301405e8165180502f675686da816303046ca80d9011a1114188841d01620bdc10c81b708a902c600f93fd1b22360c05e8c7102ca54946bc8485016103660468c0e817b0304046801f02ca071c607801f27fa18a46c18d911af252542ed813b268a54046a740ad811a007c05e80c127fa02b460781c31b2902b604680bd003e4ff4056981f2e3230244ab93232a3d02f60468007015a02f45c08c0b12aa365205ec0ad011a02f459680d9181218944788c0e81b302344cd899f0b1e0a2205ec273015902ce0038c0a815b11140468bff007a357a046c075011a02b40598d551aae16ac39d8032816702b404383f70c7a11144069052815b0234043801f0322001c6ad8d8d1afe5ca46ca408d888a023404e9337303a11142e880d28137179c2f28b84809b)))) (q (q (ReplayFast.packedGroup 6 0x146314153800a2e7a0a8c0051aa1051600283bc828700145704141800a359a09fc00516ed04f6002880e826f001421f4135800a347a098c005185504ae0028c0081f3001422040df81f2484a05bc77f016d003e31a800e81b7037c31a8031054e06f4b6680072b5e5f7406d812b000a026cc348113800e29aa06dc0050c6a037c01880070c66026c3068d8d1ace2ba46be851b063a60bc6c280db0df25ef206fc023000a18cc00380a31022420a051c2cd013501fe051805280df13bc029c00500a606b40378633016604ec03f8007027a202c25e8fb91ae657646bc406f9aea04f4037809b16f25d6c47b9341026d01be02981350279014e002800700de202c25e86330c9e171409881a703aa102493d8c1300a618dc2de8b0d0afa24ac27994b30dd24afc0a082f701b614cc06f811300e620a492d813e82830014405813d023200841c98df9318237ca098c005000e202c601813d0a3204fc03940df800e2be409e81fd1612037c4a393412ad62b5a037c13d00de04c209fc13d07ee370a098c005000e04c209ec0051ac104d66ba8135247a23dc9a0809b026f105467a4135835a03bc6b9413387ee01ca098c81100e504ae81084cb1f5104861b792db0439022e0d6808a823f00146b44059800a0ed2014c1e503d20164014411d800a0eca02cc66700b103b605b804e8183001c404404f823a030402780ec818303045a5411d80b603048d1404589ca0112043c59b008d006e043801a801f021c007407b810e01ea08cc0872c35045e043818680ef021c03b4115810e4aca03ec08700f904460438ac88057021c015410f810e1c82081c0871ff103fe043837081f7021c0c040f9810e476a07ac08722b103c6043861481df021c99d408b810e022a076c08721c103ae04380f881d3021c72240e5810e391a071c08707d903860438fe481bb021c80940d9810e3aea064c08707e1031604383e88187021c8ef404f855a0202002c005009e026a060c2af06bd02de04384b681430284ba840b5800a202a058c0c3039e04dc25a40ad85be0ae2048c76101350206043904e80e3021c8264047810e0a02022c087073500a604386fc804b02dc05640218042486c90c87532339008688c91a30e9e1d748d3401b8cce19d4391808080275d346c14009801201fa007c0cf015e01da004c047001e0d540028029001202c2007c005008e004c00d8045004a003c490401b8026007c012804100e1004e0148005003612f43198009234a05143de86a7000e004a00dc4bd0c6656a4a924013800a12f4ad48047001218dc377813f0042004c37e4017a41e48243ae9196802b0fe46a84013802e011a002c013017e00140238087002a0244020801b0cc20802056cf072c323b4204dc00703f9023627c87310a7249d4a0b40858d1e1a448ff402d805a0214b42408183ca07a407c407f800e629a03dc6350016054c03bc1c12c76026203ad0f7213208d476d4071808e00241cc8633019101be1fb8d5280b7021c8c240598cea07e2025c36f2d4500f60438e128053011c011c0070409008602c800508e1007612486de801b021c0064013800a021c023800d80420312002c00508ca11b42358012800b0074006800508d6011c014828e803b0ccc00e8808801b11ac0238363001a011c05f8023065e1b5400e80f50f225ef41cc94c080531e1c37e4023800e00f400e800508d6011c2bf8023005100f600e878710110076403800508d618cc02397f1003a0be2002c047007a02d412f804b07d611ac2368465007a02d4025806f0496097c1308221008e01c403a82a91a463fbc02384ed00a2011c222800500b501d6025804708d600f47c94071807a012c683804680df09840238d07008e3e4c02382a920ed016e1b383a700b5012e0208fcf008d001602582c9008e1114002903f09da0fac7f78d0720ee1b941b380510d5e0b841d48865041d012e00297fe807b54dc198953c80533f4483782b1209500761b181ad01fd005e1978137065e0a549788230802b1bfc00d4007802e00540258007008e021c010400f803a003c6f540218502008415582a1249e3f0a010cff7054a493c7e240178052012c043801707d200843d58ac88043021c014804b002e0fa4010922721f2001a00bc0070666011c3db800708ca10240258278802b00a4025803d0042001c00a8105010e01bc17b833300661ce41f4881705c6005c0d6825280df021c0258007018a011a014c007008e012c00a803305fa01bc043802880df493c0038047009601bc0438021007a2fa40df83330f6e005401982fd005101be01e80210885019e043809080b3021c237404b800e011c00a81050042021cae080bf06c640943308355012206b46f5800f06b61194058403d810e001c0068047002a00cc17e810506c600a405a8333050500a637e81cd0f0e07ac8294021800e4e8c0148021000e005401980e1100e041443393d88053071c010800700524f6c0198629007a190c91e85e51b2100f64778014805300cc0108015013623bca5b4021800e00846058807034600846058007100e300c25e80291782005403d8c0f0d9e30142a68c091d5a180a010c015000e00a45e0803d07260eb45968077004100f60148bc1007a019c003803d00b210249ed8c0903e6303a01ec00700de00f40198047009610cc2328bff04fe) (q (ReplayFast.packedGroup 6 0x1fc04781930cde1ae4025811c810b026c1108027007a15640184083810608ac7f887591fd5020e6cd904080e33ad404d831b0105017e1108015001601c4498805e80e30884013803d001601c43bf80fe8107009c110803d006101c600a8d2b03fe002a013c0150016088401380ad00bf05f402ac055044e08b47e24055802a05e47ef402780be009c00582210106139c0388fc5010a06940c89017006a1a4402a885d1162122c14b8290810b08840058fc509ce1d343bf8773203a407c37980852cbe0a42042c00b0e3a00d4b2f901680e30884005808300be01c427382231fa2026c3ac875f1fae1ad47ea408380be0054695407180be005469580150016088403884e71fd501c600580151fbe088403886b501361d647f84071802a3f7c7f7875f013501ae00a806b1fbe08dc7e0406b845608947e2405f80160884056403b8fe6422200ac221001624c400586bb044200547e2803b202208f4b508eb4809700dc0b380a70152033201dc0151c7638f400586bb0442078cb5b96a1043600ec035815509c5005600586bb0442005402596a10075012e7df800a802b002c00a80eb04421aec3c092f88077042c05e40278016019c37f80b70abd0056110801501b2019a00ac0150442002c0f186bb00625a840738239046e3ae200ac22100161aec14280150016096411081e30d76079c013811501261a5434980670062039c11c810e804f005400582590442078c97480670062039c081823900963af200ac2211cf2002e1108015001600ec0a38071038a021406880e9018a00dc02f81e701d602fc013858d01ca21d40414085ab8200ec0a3800b00e2071400a80d10076002c03881c5018a0282038c22f04463f4a025c0770782021201dc2210b3601c401d804b002a022415c80d10141022600580a304420104bf4810f048e41dc3f9907a80e308843db403b802a002c01d80890fc202c403880b90fe641da05cc22f024a3fba01dc08900763f72025c00b002a088405c808900764b2c02540b19fe608bc83d404b8442005400580412592197c02580b10113022412388128163198c32f812081133fb41168ec28097002c00a82210096021c04d81270e061d7c3b0907680e3038411780708017005480d800b125a3f7c1148fc50076088496582291f8a1f84810808901b9002e71d8e3d002a0884062800b06ea0284a9e814700be21d4ae08083810602c2005c0dd04425a7c10b81470016166cbf4901d0fe64082062c01504420dbc0d8969f028d005607d80c52036404412480151d690316c1582210b36031207dc0fb08a240f41178fe281f7406c1959010802b0054c1540c58442031407d81258eba026a07dd03d048608ac7618fed00be086c35e80f18bf6026a062d03f048a41da050c0fb018a01da042c0850de2613a042c1e701e2017c01b808525d202fc0138067014202a401840f19e72403c75b8107010a4ba4033803081d341647e6823b2029038e1be836f06ea0dec309839101ca135430c80e91c7e038c09240e581e203947208125878201da077c63301dd044e2a7809a81031c4c04d407781361d3405a80810052054403b8caf022501de0148076810305443a680b51abe020403983fb063a161468990230e260e22077c181037d02760a6872c81032dd40a8809d1abe01de28c8bfe80b31e440964005800a0202008c01f029e17cc31a807701de004402c861f024906fe0a6864c820b04143cf41bd820a3f9a0ddc105200d02a608280a8837304146f5416b820a15fa07ec10501f904b6082816a817b04b405e408f811e02f203fc07f017900c601880bc836f15b405e4129825202f2093c127017906ce0f680bc819b033405e4029805202f200ac24f002902860d480a08027004c0b241b1849a02e2042c2d1057101ee34280848023004403d41af8966125a0d2c4b30ddd014e24980528347159c02941a189b6014a0cfc4dd00a5066e2678052832f1b9c02941958922014a0c9c4e900a506462708052831f1364029408f811e014a0c4c5f100a5061613795b682670fec040407582663c8202ec0750716090402e415594a21e2c0a3414d80a615cc05e41438ae2014a09bc37323dd04ce90484c323f504be2ac809a8237159402940f38bd60d342cb40e79f8a3abc0838f3081b3570401e40d184ae1efa012d02320ea1d8483e401d804a007462580e71dad032e83790710ea64062064c13d009d031e0d680c88147037406c824700e1020601180a3010102962788052810f026c03ec31b063a055201ec087007900161fd80048053032c01480d1053e05340c9811b01e60294097803100fa493c0c2803c80fb01f41aa82870cbe19843a580b1863e026a03ec58d0c7601f407580b1018e0f7c0de9476805300a40184113826e418204ac09500a502f657781430a322a8c0a180bd0266044c106413395ba04cc5774187882a026a099c143102a102472681328307129c02941338266001c05a84bd056504ce28c8aaf266e2bf4060813280ef18d40a785f32a5601da0c0c5f500a5005601d97eb148d0016002801482ff001470d417b800a27820bbc0050ba105ce002833a82e30014609416f800a39520b6c0052a8903c600280f082d700141a04165800a358a0b1c0051bb505860028d6482bf001468e415d800a30a20adc0051735055e0028de082ab) (ReplayFast.packedGroup 6 0x341fb8165001e047c089806111fa249c04180510061003e25e816c801b014c37d86ff0d26012400f805f00d20db4006863b01f10036024801f0d26014c37f805f0df601a41b683451d0a007406d805c800f4224002c0050d2a001c13581ab0109001e00d80050d2a00ec3de81ab132e162c31a808500de09940c480eb2c7602fc00386370012607405380650e59001e06087bd000a1a540d5806f031218d404282652c76003401d80eb017e06e4137980d003636d40079697000d0036002869500761ef40d5808500de099404e806b0061001600280bd00761ef4c06800d04ba06cc00a80c100890056094872c801b60340d5802f007603c2002c0bd000a167c06a801f00761ef400a80c1007e00340b7804a807f01c403b8183008e1f841348095009e003a00ac0050f7a052c01f803d124100163de8635002a001400e80b2802b1ef401d80c3018202f403f800d04d2012c35092bb2a660054036407f80ee000403f406d801a0a4c07a806c818718dc31987bd0a2a161c2f785a30f4648bc021864c817b051405cc01f022e1ef205bd0832046049483e40438002010c0dc40b5891a1ecc36b4099809a023c04c93fb030d026e0048d7e801b003404d40b1aade026a028c051013501de03b809a80eb01d404d407180e2026a025c04b013501be037809a808f011c04d406b80d6026a00dc01b01350236046809a80c3018404d40af8cda026a056c511013502ae303809a80cb019404d40a58706026a051c41f0135018e031809a80bb017404d405980b2026a050c1010135014e029809a8093012404d403b8076026a04cd47b0135025eb3a809a81270c6c04d408f8e66026a045c711013502262a5809a810f154c04d4085a5b2026a041c769013500be017809a80ff0624b6a407d81da01cc81182a1055e4034ab3908280b746a402d87f3234501de3a681ba80eb1d340de40718e9a05aa002c3bf000901be3a69168808f1d34023406d818e01da035c74d0191006e3a6801a80d3044403b40658e9a134a031c74d02e101763a692be80b31d34c5040538e9a6252024c74d033900ee3a697ce805f1d343a2401d835a01da00ccf5b018500468028104800f161c03192e70d7205243ed4001809200040a1818f0c6602d43274003a66e01da000c001003e045c0018031000e026c096807d028a04f40bd91788007004400b8049031e067c0cd81a1006200040018587303a038c003827502d60a4c31c813706ee0282008c049000200c40cf8017034209ec108816b0c72498413b8053032a161c0cd818f002206a40da8099005e1274034806d04261f6c2eb401180920004018819f002e068413d821102d618e49308277019e18d402985870336063c008852500ca00bc31080af0efa05a4a3b861307022262008c0490002067c00b81a104f60844930818f0336000c007806d02ee04f48224003829e0664008400181360c843de800100e600ec84140018002000c02481a30279000eb6682a70092014c2c380010346026c31c869d003a00c40d0819f002e0a5c31a8db500b2000c01781a9257d000e13a807d226a467477f90c5221a469c0018b0a8003010cb6585870062005c024818f033e06840b587890f0a010cb658db52d2618ec10f874d052e02ec31a81a7005603f498c801900ca4b9c13a87a702721f6408e817f2226471c86b9141000245e202cc07102461dbc075401d806201240d0819f002e088402c8031009206840cd819f031e005c03780170092067c0d08e17003a0884018819b031e026c18d806b1cfe39841208e1880b3244c02c805c80df08840968791012e0e1c0358e9501a63882035c4d521b1012601880070376009402181ae804b001c024402186a6026a00bc00700d604f4035802501360adc01882c100420034038806e801b003400b40718a4e05aa037c06b004a026c01882c100e201d4037800d2d02483a03ac75d0ebe48247ce9681020e3c9a038c06b01360adc018800d232e5a0441f8efe80df3e7c0838f2880d75ebc024c0b5097900963528049093206840128030801b154c0064067807601ca02fc08b00ed012e025806e80ab001cad74051861600ca01cc0390209012e2ac8074808f026c0528559037601d2016c757013500960138041002b001c04d80ab001b156c6bf400b80821cdc0169023001a0054023802520460434765800b04ce09bcb2f8fdb023241ac0ee8691006a2174458804b0916065c055404b8a9a155c0b14047805a0034018402d805a001cbf8402d805a026c0258030805b026c023873700821d342ac855b0aa60154841875b20fa0adc7ed868b005a09b4096402d856e3f6c0b18ecb02123d2c95781731fea50f413580511c0641141d1802c80ab0a9c023c7370082001c04d855b008d012e29e86d507b9011e1028f8f2105010683a803d800e02d2012c0250135003601e95c1001900f602380bf01360b3c02540158136005403e80310046019a013c6330302193200ac0410cae021c018400b80160884013803d01fe005402a82210b35012e06589af203e1d7c83f40158016009c00a80eb03fe01c200ac05f001608840d2804b00e20054005809b063601fc09382210d6a0514041404b8442166c0358071006e002c349805f004e00f471e8e3b2022061480c808503261bac35b86b9009640140c580a88097))) (q (ReplayFast.packedGroup 4 0xc54009904280072dec04d863d02ca030400a807307ee00645c38003002d00660b2813300160004b2b80b9062a422200bc165166e14645d640158c7a03040b28005208a0e5c6c1400f806204a403e400d801a365404080c1000a005c8e68055002a04cc00681c7094a00a48e780872bfa46fc000800e802f00346ca8015074600341828b80802b047c006c033001a018405288f6801b00cc089800d002a303c04c8017013e55cc0a9802b02ad005e47e8927015d00560068029181d003604081130c5e339447e892711f20014060800d005202b4361868d01021eb4a3e400d825618bc08982e519c9001e0ad8131026a01e40504005807a00340028023210500160068389000e02dc003801920d600547ed8005000e006400b90230062024c02680d700f600d40ee885d10be22c447a801f091a163c00d818d289a02a412b907d21123fd435780b4803f035c018812f00360634082944d001e41d200dd46f051a050200bc007002a408c00c8005006201340258017001e05b490e40198d3a000404b8020802f012c01690871b6a015c46a800904ea051200ac007000a00541608018802b00140068015002e00c4927922100b6024402680df001e05b200ac2bd2105003ea9d96ff00ee0622003c007001b00140334007a10601cc01186c3000e) (q (ReplayFast.packedGroup 3 0x18c00180290176010c02c827102ea4c9c25e818100ea01e407b80391e563c7404784850269000e0008003000a001c07780870102002c0ae80a302bd002e000862f01de13e405588c3016100160018001010218bc0b0800109420232001c12b000a000c003c00d00010016002800101120304003800f0081001e000808900ee0102002c63902ea18cc03181b7000a00940008089000d001600080790c6605640ba858f0c56121475980f3111604ec728906b0166192400e8037120a0042001c11b004d000600180c100060594099800b000241ac018804d00ee408c15b838901164bdc7ed4003804a000c0ba80050f7a) (ReplayFast.packedGroup 1 0x40018005013200ca002c003026600c2001c003027e0004004800c8007001c001803d264d000e00380030c66018c0d385c50c92074c00080070c66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39193 : (runProg 6 (evenMask 217) (s39193,get4 s39193 0) p39193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h63 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s39193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7325 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z934 u90 90),(R (R Z4429 u26 26) u90 90),Z7830,(R Z934 u90 90)⟩,⟨(R u78 Z1548 78),(R (R Z5237 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2306 45),(R Z5828 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z163,Z3561,(R (R Z7393 u16 16) u80 80),Z163⟩,⟨Z1045,Z4696,Z1045,Z1045⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5375,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z6476,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3763,Z7496,(R Z351 u87 87)⟩,⟨Z1206,Z4859,Z1206,Z1206⟩,⟨(R Z1939 u102 102),(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2718 113),Z6840,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z589,(R Z4040 u124 124),Z7656,Z589⟩,⟨Z1401,(R (R Z4986 u26 26) u90 90),Z1401,Z1401⟩,⟨(R Z2101 u102 102),(R (R (R Z5628 u26 26) u90 90) u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2878,Z7125,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R (R Z7341 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z989,(R (R Z4452 u26 26) u90 90),(R Z7851 u64 64),Z989⟩,⟨Z1584,Z5264,Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R Z6026 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z184,Z3617,Z7414,Z184⟩,⟨Z1097,(R Z4770 u87 87),Z1097,Z1097⟩,⟨(R u43 Z1789 43),(R Z5424 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6738,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3826,(R Z7560 u64 64),Z386⟩,⟨Z1223,Z4894,Z1223,Z1223⟩,⟨(R Z2021 u47 47),(R (R Z5548 u87 87) u124 124),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2773,(R Z6873 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4204 u26 26) u90 90),Z7683,(R u45 Z631 45)⟩,⟨Z1431,(R Z5021 u102 102),Z1431,Z1431⟩,⟨Z2202,(R Z5660 u124 124),Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R Z7172 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3434,(R (R Z7359 u16 16) u80 80),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1005,(R Z4504 u124 124),Z1005,Z1005⟩,⟨(R (R Z1623 u87 87) u127 127),Z5299,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6252 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3658,Z7431,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1133 70),(R Z4799 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1850,Z5450,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3864,(R Z7596 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1252 u87 87),(R Z4938 u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2056,(R (R Z5588 u26 26) u90 90),Z2056,Z2056⟩,⟨Z2819,(R (R Z7062 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4298,Z7759,(R (R u78 Z720 78) u80 80)⟩,⟨Z1467,(R (R Z5195 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2228 107),(R Z5714 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7293 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1028,Z4600,Z1028,Z1028⟩,⟨Z1656,(R (R Z5341 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u113 Z2507 113),Z6302,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3710,(R Z7460 u64 64),Z308⟩,⟨Z1159,(R (R Z4828 u26 26) u90 90),Z1159,Z1159⟩,⟨Z1879,(R (R Z5485 u102 102) u124 124),Z1879,Z1879⟩,⟨Z2666,Z6801,Z2666,Z2666⟩⟩,⟨⟨(R u107 Z542 107),Z3976,Z7628,(R u107 Z542 107)⟩,⟨Z1360,(R Z4967 u87 87),Z1360,Z1360⟩,⟨Z2074,(R (R Z5608 u26 26) u90 90),Z2074,Z2074⟩,⟨Z2859,Z7083,Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4384 u87 87),Z7792,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1505,Z5216,Z1505,Z1505⟩,⟨(R u43 Z2246 43),(R Z5776 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3073 u64 64),(R (R Z7309 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7329 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4434 u26 26) u90 90),(R Z7836 u64 64),Z958⟩,⟨Z1572,(R (R Z5241 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z5840 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z167,Z3581,(R (R (R Z7397 u16 16) u64 64) u80 80),Z167⟩,⟨Z1065,Z4735,Z1065,Z1065⟩,⟨Z1749,Z5384,Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z6554,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,Z3773,Z7507,Z360⟩,⟨Z1210,(R Z4868 u102 102),Z1210,Z1210⟩,⟨Z1964,(R Z5525 u87 87),Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z6844,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z594,Z4084,Z7664,Z594⟩,⟨Z1408,Z4996,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5634 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,Z7137,Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R (R Z7346 u16 16) u80 80),Z35⟩,⟨Z993,(R (R (R Z4458 u26 26) u90 90) u124 124),Z993,Z993⟩,⟨(R u63 Z1588 63),Z5270,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6172 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z188,Z3632,Z7419,Z188⟩,⟨Z1104,Z4775,Z1104,Z1104⟩,⟨(R u107 Z1818 107),(R (R Z5433 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6743,Z2575,Z2575⟩⟩,⟨⟨(R u70 Z395 70),Z3830,Z7569,(R u70 Z395 70)⟩,⟨Z1240,Z4922,Z1240,Z1240⟩,⟨Z2043,(R (R Z5556 u87 87) u124 124),Z2043,Z2043⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6880 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4224 u102 102),(R Z7687 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1435 u26 26),(R Z5031 u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2212 43),Z5676,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R (R Z7363 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1009,Z4554,Z1009,Z1009⟩,⟨Z1627,(R (R Z5314 u26 26) u90 90),Z1627,Z1627⟩,⟨Z2478,(R (R Z6261 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z239 65),Z3677,Z7444,(R u65 Z239 65)⟩,⟨(R u70 Z1137 70),(R Z4805 u102 102),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨Z2645,(R (R Z6777 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z486 78),Z3874,Z7601,(R u78 Z486 78)⟩,⟨(R Z1275 u26 26),Z4946,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,(R (R Z5592 u26 26) u90 90),Z2060,Z2060⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7066 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4320 u26 26) u90 90),Z7763,(R (R Z748 u16 16) u47 47)⟩,⟨Z1472,(R Z5200 u102 102),Z1472,Z1472⟩,⟨(R u107 Z2233 107),(R Z5735 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7297 u16 16) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R (R Z7381 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1032,(R Z4612 u124 124),Z1032,Z1032⟩,⟨Z1664,(R (R Z5345 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u113 Z2511 113),Z6326,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3718,Z7465,Z323⟩,⟨Z1163,(R (R Z4832 u26 26) u90 90),Z1163,Z1163⟩,⟨Z1883,Z5495,Z1883,Z1883⟩,⟨(R Z2675 u124 124),Z6809,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z3996 u87 87),Z7639,(R u107 Z551 107)⟩,⟨Z1383,(R Z4972 u87 87),Z1383,Z1383⟩,⟨Z2082,(R (R Z5612 u26 26) u90 90),Z2082,Z2082⟩,⟨(R Z2866 u64 64),Z7097,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4400 u87 87),Z7803,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1513,(R Z5223 u87 87),Z1513,Z1513⟩,⟨(R u43 Z2250 43),(R (R Z5793 u102 102) u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3078 u64 64),(R (R Z7313 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3316 u124 124) u126 126),(R (R Z7333 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z970,(R (R (R Z4440 u26 26) u90 90) u102 102),(R Z7841 u64 64),Z970⟩,⟨(R u63 Z1576 63),Z5247,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2317 109),(R Z5857 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z175,Z3595,Z7402,Z175⟩,⟨Z1077,(R Z4743 u102 102),Z1077,Z1077⟩,⟨Z1771,(R Z5393 u102 102),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z6649 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z376 u6 6),Z3799,Z7526,(R Z376 u6 6)⟩,⟨Z1214,(R Z4876 u102 102),Z1214,Z1214⟩,⟨(R Z1968 u6 6),(R Z5532 u87 87),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u62 Z2745 62),Z6851,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z611,Z4104,Z7673,Z611⟩,⟨Z1412,Z5008,Z1412,Z1412⟩,⟨Z2170,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2170,Z2170⟩,⟨Z2886,Z7153,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R (R Z7351 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z997,Z4476,Z997,Z997⟩,⟨(R u63 Z1592 63),Z5279,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u109 Z2356 109),(R (R Z6238 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z192,Z3639,Z7423,Z192⟩,⟨Z1113,Z4780,Z1113,Z1113⟩,⟨Z1833,(R (R Z5437 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R (R Z6765 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,Z7574,(R u65 Z434 65)⟩,⟨Z1244,Z4926,Z1244,Z1244⟩,⟨Z2048,(R Z5566 u87 87),Z2048,Z2048⟩,⟨(R u63 Z2795 63),(R (R Z7053 u16 16) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4244 u124 124),Z7736,(R u109 Z659 109)⟩,⟨Z1456,(R Z5039 u124 124),Z1456,Z1456⟩,⟨(R u43 Z2217 43),(R Z5690 u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u62 Z2952 62),(R (R Z7183 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R (R Z7368 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1020,Z4564,Z1020,Z1020⟩,⟨(R Z1647 u64 64),(R Z5329 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2485 u80 80),(R (R Z6266 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3684,Z7449,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1149,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1149,Z1149⟩,⟨Z1866,Z5474,Z1866,Z1866⟩,⟨Z2649,Z6783,Z2649,Z2649⟩⟩,⟨⟨Z500,Z3878,Z7612,Z500⟩,⟨Z1292,(R (R Z4953 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2064,(R (R Z5598 u26 26) u90 90),Z2064,Z2064⟩,⟨Z2843,Z7070,Z2843,Z2843⟩⟩,⟨⟨Z767,Z4344,Z7772,Z767⟩,⟨(R Z1490 u61 61),Z5204,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u107 Z2238 107),(R Z5747 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3015 43),(R (R Z7301 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z146,Z3528,(R (R Z7385 u16 16) u80 80),Z146⟩,⟨Z1036,(R Z4636 u102 102),Z1036,Z1036⟩,⟨(R Z1674 u80 80),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2515 113),(R Z6346 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z333,Z3733,Z7476,Z333⟩,⟨Z1168,Z4838,Z1168,Z1168⟩,⟨Z1887,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1887,Z1887⟩,⟨(R Z2680 u124 124),Z6819,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4000 u26 26) u90 90),Z7647,(R u107 Z558 107)⟩,⟨Z1389,(R (R Z4976 u87 87) u124 124),Z1389,Z1389⟩,⟨Z2092,(R (R Z5618 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2870,Z7107,Z2870,Z2870⟩⟩,⟨⟨Z906,(R (R Z4412 u87 87) u124 124),Z7813,Z906⟩,⟨Z1517,(R (R Z5227 u87 87) u102 102),Z1517,Z1517⟩,⟨(R u107 Z2270 107),Z5802,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 Z3175 62),(R (R Z7317 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,(R (R Z7337 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z984 u87 87),(R (R Z4448 u26 26) u90 90),(R Z7845 u64 64),(R Z984 u87 87)⟩,⟨Z1580,(R Z5255 u124 124),Z1580,Z1580⟩,⟨(R u109 Z2324 109),Z5982,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z179,Z3613,(R Z7410 u64 64),Z179⟩,⟨Z1093,Z4747,Z1093,Z1093⟩,⟨(R Z1780 u102 102),(R Z5409 u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3818,Z7544,(R u70 Z380 70)⟩,⟨Z1218,Z4884,Z1218,Z1218⟩,⟨Z2015,(R Z5542 u87 87),Z2015,Z2015⟩,⟨(R u62 Z2751 62),Z6863,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z615,Z4194,Z7678,Z615⟩,⟨Z1421,Z5014,Z1421,Z1421⟩,⟨Z2178,Z5653,Z2178,Z2178⟩,⟨Z2891,Z7164,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,(R (R Z7355 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1001,Z4496,Z1001,Z1001⟩,⟨Z1610,(R Z5287 u102 102),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6245 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3651,Z7427,(R u1 Z213 1)⟩,⟨(R u70 Z1127 70),(R Z4791 u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1843,Z5443,Z1843,Z1843⟩,⟨(R u113 Z2604 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z3860,Z7584,Z455⟩,⟨(R Z1248 u87 87),Z4930,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2052,(R (R Z5574 u87 87) u124 124),Z2052,Z2052⟩,⟨(R u63 Z2804 63),(R (R Z7057 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4280,Z7744,(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5047,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2224 43),(R Z5699 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7256 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R (R Z7372 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1024,(R Z4578 u124 124),Z1024,Z1024⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5333 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z6288 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3690,Z7453,(R (R u70 Z296 70) u102 102)⟩,⟨Z1154,(R Z4822 u87 87),Z1154,Z1154⟩,⟨Z1874,(R Z5478 u124 124),Z1874,Z1874⟩,⟨Z2653,Z6790,Z2653,Z2653⟩⟩,⟨⟨(R u43 Z519 43),Z3883,(R Z7622 u64 64),(R u43 Z519 43)⟩,⟨(R Z1302 u90 90),Z4960,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2068,(R (R Z5602 u26 26) u90 90),Z2068,Z2068⟩,⟨Z2850,Z7077,Z2850,Z2850⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4370 u26 26) u87 87) u90 90),Z7783,(R Z775 u80 80)⟩,⟨Z1499,Z5211,Z1499,Z1499⟩,⟨Z2242,(R Z5761 u102 102),Z2242,Z2242⟩,⟨(R u107 Z3045 107),(R (R Z7305 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z159,Z3553,(R (R Z7389 u16 16) u80 80),Z159⟩,⟨Z1040,(R Z4662 u124 124),Z1040,Z1040⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5360 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z6384,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3759,Z7484,(R Z347 u87 87)⟩,⟨Z1202,Z4850,Z1202,Z1202⟩,⟨(R u45 Z1892 45),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6823,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z579,(R Z4020 u102 102),(R Z7651 u64 64),Z579⟩,⟨Z1393,(R (R Z4982 u26 26) u90 90),Z1393,Z1393⟩,⟨(R Z2096 u102 102),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2874,Z7112,Z2874,Z2874⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4424 u26 26) u90 90),Z7821,(R Z930 u90 90)⟩,⟨(R u62 Z1528 62),(R Z5231 u87 87),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2277 107),(R Z5811 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7321 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7326 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z936,(R (R Z4430 u26 26) u90 90),(R Z7832 u64 64),Z936⟩,⟨(R u78 Z1553 78),(R (R Z5238 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2308 45),(R (R Z5829 u102 102) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z164,Z3572,(R (R (R Z7394 u16 16) u64 64) u80 80),Z164⟩,⟨Z1051,(R Z4700 u124 124),Z1051,Z1051⟩,⟨Z1731,Z5376,Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z6480,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3764,Z7502,(R Z352 u87 87)⟩,⟨Z1207,(R Z4860 u102 102),Z1207,Z1207⟩,⟨Z1944,(R Z5521 u87 87),Z1944,Z1944⟩,⟨(R u113 Z2719 113),Z6841,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4070 u26 26) u90 90),Z7658,(R Z590 u16 16)⟩,⟨Z1403,(R (R Z4987 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,Z7128,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z990,(R (R Z4454 u26 26) u90 90),(R Z7852 u64 64),Z990⟩,⟨(R u63 Z1585 63),(R Z5265 u124 124),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2329,(R Z6028 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z185,Z3618,Z7415,Z185⟩,⟨Z1099,(R (R Z4771 u26 26) u90 90),Z1099,Z1099⟩,⟨(R u43 Z1801 43),(R (R Z5428 u87 87) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),Z6739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,Z3827,(R Z7566 u64 64),Z389⟩,⟨Z1224,(R Z4895 u124 124),Z1224,Z1224⟩,⟨(R Z2022 u47 47),(R (R Z5551 u87 87) u102 102),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6874,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4206,(R Z7684 u64 64),(R u45 Z633 45)⟩,⟨Z1432,Z5023,Z1432,Z1432⟩,⟨Z2203,Z5663,Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3436,(R (R Z7360 u16 16) u80 80),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,Z4520,Z1006,Z1006⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5300 u124 124),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6254 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,Z7432,(R u65 Z232 65)⟩,⟨Z1134,(R (R Z4800 u26 26) u90 90),Z1134,Z1134⟩,⟨Z1853,(R Z5451 u124 124),Z1853,Z1853⟩,⟨Z2628,(R (R Z6774 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z483 u26 26),Z3866,Z7597,(R Z483 u26 26)⟩,⟨Z1253,(R (R Z4939 u26 26) u90 90),Z1253,Z1253⟩,⟨Z2057,(R (R Z5589 u26 26) u90 90),Z2057,Z2057⟩,⟨(R Z2834 u127 127),(R (R Z7063 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z724,(R Z4304 u124 124),Z7760,Z724⟩,⟨Z1468,Z5196,Z1468,Z1468⟩,⟨(R u107 Z2229 107),(R Z5722 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7294 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R (R Z7377 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1029,Z4604,Z1029,Z1029⟩,⟨Z1658,(R (R Z5342 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u113 Z2508 113),Z6304,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3712,Z7462,Z309⟩,⟨Z1160,(R (R Z4829 u26 26) u90 90),Z1160,Z1160⟩,⟨Z1880,Z5489,Z1880,Z1880⟩,⟨Z2667,Z6803,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z545 107),Z3984,(R Z7629 u64 64),(R u107 Z545 107)⟩,⟨Z1361,(R Z4968 u87 87),Z1361,Z1361⟩,⟨Z2075,(R (R (R Z5609 u26 26) u90 90) u102 102),Z2075,Z2075⟩,⟨(R Z2861 u64 64),Z7086,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4388 u87 87),(R Z7793 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1506,Z5218,Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R Z5789 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3074 u64 64),(R (R Z7310 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7330 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z959,(R (R Z4436 u26 26) u90 90),Z7837,Z959⟩,⟨Z1573,(R (R Z5242 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z5843,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z172,Z3585,Z7398,Z172⟩,⟨Z1067,(R Z4737 u87 87),Z1067,Z1067⟩,⟨Z1754,(R Z5387 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z363,Z3793,Z7509,Z363⟩,⟨Z1211,Z4871,Z1211,Z1211⟩,⟨(R Z1965 u6 6),(R Z5526 u87 87),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,Z6845,Z2731,Z2731⟩⟩,⟨⟨Z599,Z4088,Z7665,Z599⟩,⟨Z1409,Z4997,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,Z7140,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,(R (R Z7347 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z994,(R (R (R Z4459 u26 26) u90 90) u124 124),Z994,Z994⟩,⟨Z1589,Z5271,Z1589,Z1589⟩,⟨(R u45 Z2334 45),(R (R Z6233 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3633,Z7420,Z189⟩,⟨Z1106,(R Z4776 u102 102),Z1106,Z1106⟩,⟨(R u107 Z1819 107),(R (R Z5434 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6745,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z398,Z3831,Z7570,Z398⟩,⟨Z1241,(R Z4923 u87 87),Z1241,Z1241⟩,⟨Z2044,(R (R Z5560 u87 87) u102 102),Z2044,Z2044⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6882 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4232,(R Z7722 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1444,(R Z5032 u102 102),Z1444,Z1444⟩,⟨(R u43 Z2213 43),(R Z5677 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R (R Z7364 u16 16) u80 80),Z88⟩,⟨Z1016,Z4556,Z1016,Z1016⟩,⟨Z1630,(R Z5324 u124 124),Z1630,Z1630⟩,⟨Z2482,(R (R Z6262 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3680,Z7445,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1138 70),Z4806,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1862,Z5460,Z1862,Z1862⟩,⟨Z2646,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z492 78),Z3875,(R Z7604 u64 64),(R u78 Z492 78)⟩,⟨(R Z1276 u26 26),Z4948,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2061,(R (R Z5593 u26 26) u90 90),Z2061,Z2061⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4322,Z7764,(R (R Z749 u16 16) u47 47)⟩,⟨Z1477,Z5201,Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z5739,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3007 43),(R (R Z7298 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1033,(R Z4624 u102 102),Z1033,Z1033⟩,⟨Z1666,(R (R Z5346 u26 26) u90 90),Z1666,Z1666⟩,⟨(R u113 Z2512 113),Z6332,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3719,Z7466,Z328⟩,⟨Z1164,(R (R Z4833 u26 26) u90 90),Z1164,Z1164⟩,⟨Z1884,(R Z5496 u124 124),Z1884,Z1884⟩,⟨(R Z2676 u124 124),Z6810,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z3997 u26 26) u90 90),Z7641,(R u107 Z554 107)⟩,⟨Z1385,(R Z4973 u87 87),Z1385,Z1385⟩,⟨Z2083,(R (R Z5613 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2867,Z7098,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4406 u87 87),Z7804,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1514,(R Z5224 u87 87),Z1514,Z1514⟩,⟨(R u43 Z2251 43),Z5797,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3150 109),(R (R Z7314 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R Z7334 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z972,(R (R Z4442 u26 26) u90 90),(R Z7842 u64 64),Z972⟩,⟨Z1577,Z5248,Z1577,Z1577⟩,⟨(R u109 Z2320 109),(R (R Z5965 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z176,Z3598,Z7405,Z176⟩,⟨(R Z1089 u87 87),Z4744,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1772,(R (R Z5394 u102 102) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z6674,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3800,(R Z7530 u64 64),(R (R Z377 u6 6) u16 16)⟩,⟨Z1215,(R Z4878 u102 102),Z1215,Z1215⟩,⟨(R Z1969 u6 6),(R (R Z5534 u87 87) u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u62 Z2748 62),Z6858,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4108,Z7674,(R Z612 u80 80)⟩,⟨Z1413,(R Z5009 u124 124),Z1413,Z1413⟩,⟨Z2175,(R (R Z5643 u26 26) u90 90),Z2175,Z2175⟩,⟨Z2888,Z7156,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z998,(R Z4484 u102 102),Z998,Z998⟩,⟨Z1599,Z5280,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6240 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z193,Z3641,Z7424,Z193⟩,⟨(R Z1116 u6 6),(R Z4781 u124 124),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1837,(R (R Z5438 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z6766 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,Z7576,(R u65 Z437 65)⟩,⟨Z1245,Z4927,Z1245,Z1245⟩,⟨Z2049,(R (R Z5569 u87 87) u124 124),Z2049,Z2049⟩,⟨(R u63 Z2796 63),(R (R Z7054 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4260 u87 87),Z7737,(R u109 Z660 109)⟩,⟨(R Z1460 u90 90),Z5042,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2218 43),Z5693,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2958 62),(R (R Z7184 u16 16) u80 80),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z1021,Z4568,Z1021,Z1021⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5330 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2486 u80 80),(R (R Z6278 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u70 Z285 70),Z3686,Z7450,(R u70 Z285 70)⟩,⟨Z1150,(R Z4814 u87 87),Z1150,Z1150⟩,⟨Z1869,Z5475,Z1869,Z1869⟩,⟨Z2650,Z6784,Z2650,Z2650⟩⟩,⟨⟨(R u78 Z503 78),Z3880,Z7613,(R u78 Z503 78)⟩,⟨Z1293,Z4955,Z1293,Z1293⟩,⟨Z2065,(R (R Z5599 u26 26) u90 90),Z2065,Z2065⟩,⟨Z2844,Z7072,Z2844,Z2844⟩⟩,⟨⟨(R Z772 u80 80),Z4354,Z7774,(R Z772 u80 80)⟩,⟨Z1493,(R Z5205 u124 124),Z1493,Z1493⟩,⟨(R u107 Z2239 107),(R Z5753 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7302 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨Z148,Z3540,(R (R Z7386 u16 16) u80 80),Z148⟩,⟨Z1037,(R (R Z4638 u102 102) u124 124),Z1037,Z1037⟩,⟨(R Z1675 u80 80),Z5352,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2516 113),(R Z6348 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3735,Z7479,Z335⟩,⟨Z1170,Z4844,Z1170,Z1170⟩,⟨Z1888,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z6820,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,Z4004,Z7648,Z559⟩,⟨Z1390,(R (R Z4979 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2093,(R (R Z5619 u26 26) u90 90),Z2093,Z2093⟩,⟨Z2871,Z7108,Z2871,Z2871⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4421 u26 26) u90 90),Z7815,(R Z907 u26 26)⟩,⟨Z1519,(R Z5228 u87 87),Z1519,Z1519⟩,⟨(R u107 Z2272 107),Z5803,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u62 Z3176 62),(R (R Z7318 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R (R Z7338 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z985 u87 87),(R (R Z4449 u26 26) u90 90),(R Z7847 u64 64),(R Z985 u87 87)⟩,⟨(R u63 Z1581 63),Z5258,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2325 109),Z5984,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z181,Z3614,Z7411,Z181⟩,⟨(R Z1094 u87 87),(R Z4748 u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1781,(R Z5412 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6733,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3820,Z7552,(R u70 Z382 70)⟩,⟨Z1220,Z4885,Z1220,Z1220⟩,⟨(R Z2017 u47 47),(R (R Z5543 u87 87) u102 102),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u62 Z2754 62),Z6867,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4201 u26 26) u90 90),Z7679,(R Z616 u80 80)⟩,⟨Z1422,Z5015,Z1422,Z1422⟩,⟨Z2196,Z5654,Z2196,Z2196⟩,⟨Z2892,Z7165,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3420,(R (R Z7356 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1002,Z4498,Z1002,Z1002⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5289 u102 102) u124 124),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6246 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3653,Z7428,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1128,Z4792,Z1128,Z1128⟩,⟨Z1844,Z5445,Z1844,Z1844⟩,⟨(R u113 Z2605 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3861,Z7588,Z459⟩,⟨(R Z1249 u87 87),Z4932,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2053,(R (R Z5578 u87 87) u124 124),Z2053,Z2053⟩,⟨(R u63 Z2807 63),(R (R Z7059 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4284 u102 102),Z7746,(R u78 (R u70 Z714 70) 78)⟩,⟨(R Z1464 u124 124),(R Z5048 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5709 u102 102),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7270,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R (R Z7373 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1025,(R Z4580 u124 124),Z1025,Z1025⟩,⟨Z1652,(R Z5335 u87 87),Z1652,Z1652⟩,⟨(R u49 Z2502 49),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z300,Z3691,Z7455,Z300⟩,⟨Z1155,(R (R Z4823 u87 87) u124 124),Z1155,Z1155⟩,⟨Z1875,(R Z5481 u102 102),Z1875,Z1875⟩,⟨Z2654,(R Z6792 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u43 Z522 43),Z3884,Z7623,(R u43 Z522 43)⟩,⟨(R Z1304 u90 90),Z4962,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2069,(R (R Z5603 u26 26) u90 90),Z2069,Z2069⟩,⟨Z2852,Z7078,Z2852,Z2852⟩⟩,⟨⟨Z776,(R (R (R Z4371 u26 26) u87 87) u90 90),(R Z7786 u64 64),Z776⟩,⟨Z1500,Z5213,Z1500,Z1500⟩,⟨(R u43 Z2243 43),(R Z5763 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z160,Z3555,(R (R Z7390 u16 16) u80 80),Z160⟩,⟨Z1041,Z4676,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5369,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),Z6456,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z348,Z3760,(R Z7485 u64 64),Z348⟩,⟨Z1203,(R Z4851 u102 102),Z1203,Z1203⟩,⟨(R u45 Z1904 45),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),Z6824,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4032,Z7652,(R Z586 u16 16)⟩,⟨Z1394,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1394,Z1394⟩,⟨(R Z2097 u102 102),(R (R (R Z5625 u26 26) u90 90) u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2875,Z7113,Z2875,Z2875⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4425 u26 26) u90 90),(R Z7822 u64 64),(R Z931 u90 90)⟩,⟨(R u62 Z1534 62),(R (R Z5232 u87 87) u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R Z2294 u124 124),(R Z5818 u102 102),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7322 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7327 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z941,(R (R Z4431 u26 26) u90 90),Z7833,Z941⟩,⟨(R u78 Z1559 78),(R (R (R Z5239 u26 26) u90 90) u102 102),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2310 45),(R (R Z5832 u102 102) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z165,Z3575,(R (R Z7395 u16 16) u80 80),Z165⟩,⟨Z1056,(R Z4712 u124 124),Z1056,Z1056⟩,⟨Z1742,(R Z5379 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6530 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3765,Z7503,Z353⟩,⟨Z1208,Z4861,Z1208,Z1208⟩,⟨Z1949,(R Z5522 u87 87),Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6842,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4072 u26 26) u90 90),(R Z7659 u64 64),(R Z591 u16 16)⟩,⟨Z1404,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5632 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2880,Z7134,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,(R (R Z7344 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z991,(R (R Z4456 u26 26) u90 90),Z991,Z991⟩,⟨Z1586,Z5268,Z1586,Z1586⟩,⟨(R u45 Z2330 45),Z6110,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z186,Z3619,Z7417,Z186⟩,⟨Z1100,Z4772,Z1100,Z1100⟩,⟨Z1807,(R (R Z5431 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2558 113),Z6740,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3828,Z7567,(R u70 Z391 70)⟩,⟨Z1238,(R Z4898 u124 124),Z1238,Z1238⟩,⟨Z2026,(R Z5552 u87 87),Z2026,Z2026⟩,⟨(R Z2782 u126 126),Z6875,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4208,Z7685,(R u45 Z634 45)⟩,⟨Z1433,Z5025,Z1433,Z1433⟩,⟨Z2204,Z5665,Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z1007,Z4532,Z1007,Z1007⟩,⟨Z1625,(R Z5304 u124 124),Z1625,Z1625⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6258 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R Z7433 u64 64),(R u65 Z233 65)⟩,⟨(R u70 Z1135 70),Z4801,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1856,Z5455,Z1856,Z1856⟩,⟨Z2636,(R (R Z6775 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3868,Z7599,(R (R Z484 u14 14) u26 26)⟩,⟨Z1254,Z4943,Z1254,Z1254⟩,⟨Z2058,(R (R (R Z5590 u26 26) u90 90) u102 102),Z2058,Z2058⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7064 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4314 u87 87),Z7761,(R (R Z746 u16 16) u47 47)⟩,⟨Z1469,Z5198,Z1469,Z1469⟩,⟨(R u107 Z2230 107),(R Z5727 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R (R Z7295 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R (R Z7378 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1030,Z4606,Z1030,Z1030⟩,⟨Z1660,(R (R Z5343 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u113 Z2509 113),Z6312,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3713,Z7463,Z310⟩,⟨Z1161,(R (R (R Z4830 u26 26) u90 90) u102 102),Z1161,Z1161⟩,⟨Z1881,Z5490,Z1881,Z1881⟩,⟨Z2670,(R Z6805 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z547 107),Z3990,Z7630,(R u107 Z547 107)⟩,⟨Z1362,(R Z4970 u87 87),Z1362,Z1362⟩,⟨Z2080,(R (R Z5610 u26 26) u90 90),Z2080,Z2080⟩,⟨(R Z2864 u64 64),Z7092,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4396 u87 87),(R Z7796 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1507,(R Z5219 u124 124),Z1507,Z1507⟩,⟨(R u43 Z2248 43),(R Z5791 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3075 u64 64),(R (R Z7311 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z960,(R (R (R Z4437 u26 26) u90 90) u102 102),Z7838,Z960⟩,⟨Z1574,(R (R Z5243 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u109 Z2315 109),(R Z5847 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z173,Z3589,Z7399,Z173⟩,⟨Z1068,(R (R Z4738 u26 26) u90 90),Z1068,Z1068⟩,⟨Z1755,(R Z5391 u102 102),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6622,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z372,Z3794,(R Z7511 u64 64),Z372⟩,⟨Z1212,Z4872,Z1212,Z1212⟩,⟨(R Z1966 u6 6),(R Z5527 u87 87),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,Z6846,Z2734,Z2734⟩⟩,⟨⟨Z605,(R Z4092 u102 102),(R Z7666 u64 64),Z605⟩,⟨Z1410,(R Z4999 u124 124),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5638 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2884,Z7141,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3394,(R (R Z7349 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z995,(R (R (R Z4460 u26 26) u90 90) u124 124),Z995,Z995⟩,⟨(R u63 Z1590 63),(R Z5274 u124 124),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6234 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z190,Z3635,Z7421,Z190⟩,⟨Z1108,Z4777,Z1108,Z1108⟩,⟨(R u107 Z1827 107),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),(R (R Z6748 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3842,Z7572,(R Z404 u80 80)⟩,⟨Z1242,(R (R Z4924 u26 26) u90 90),Z1242,Z1242⟩,⟨Z2046,(R (R Z5561 u87 87) u102 102),Z2046,Z2046⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6883 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4236,Z7723,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1445,(R (R Z5033 u102 102) u124 124),Z1445,Z1445⟩,⟨(R u43 Z2214 43),(R (R Z5684 u102 102) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R (R Z7181 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R (R Z7365 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1017,(R Z4560 u102 102),Z1017,Z1017⟩,⟨Z1636,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1636,Z1636⟩,⟨(R Z2483 u80 80),(R (R Z6264 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u70 Z276 70),Z3682,Z7447,(R u70 Z276 70)⟩,⟨(R u70 Z1140 70),Z4809,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,(R Z5461 u124 124),Z1863,Z1863⟩,⟨Z2647,Z6779,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z496 78),Z3876,Z7608,(R u78 Z496 78)⟩,⟨(R Z1278 u26 26),(R Z4949 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2062,(R (R Z5594 u26 26) u90 90),Z2062,Z2062⟩,⟨Z2840,Z7068,Z2840,Z2840⟩⟩,⟨⟨(R Z750 u47 47),(R Z4340 u102 102),(R Z7765 u64 64),(R Z750 u47 47)⟩,⟨Z1483,Z5202,Z1483,Z1483⟩,⟨(R u107 Z2236 107),(R Z5740 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R (R Z7299 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z139,Z3521,(R (R Z7383 u16 16) u80 80),Z139⟩,⟨Z1034,(R Z4628 u102 102),Z1034,Z1034⟩,⟨Z1669,(R (R Z5347 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u113 Z2513 113),Z6336,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3721,Z7469,Z330⟩,⟨Z1165,(R (R Z4834 u26 26) u90 90),Z1165,Z1165⟩,⟨Z1885,(R Z5503 u124 124),Z1885,Z1885⟩,⟨(R Z2678 u124 124),Z6813,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z3998 u26 26) u90 90),Z7643,(R u107 Z556 107)⟩,⟨Z1387,(R Z4974 u87 87),Z1387,Z1387⟩,⟨Z2084,(R (R (R Z5614 u26 26) u90 90) u124 124),Z2084,Z2084⟩,⟨Z2868,Z7102,Z2868,Z2868⟩⟩,⟨⟨Z883,(R Z4408 u87 87),Z7808,Z883⟩,⟨Z1515,(R Z5225 u87 87),Z1515,Z1515⟩,⟨(R u43 Z2252 43),Z5798,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3151 109),(R (R Z7315 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R (R Z7335 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z982,(R (R Z4444 u26 26) u90 90),Z7843,Z982⟩,⟨Z1578,Z5252,Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R (R Z5966 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z177,Z3601,Z7406,Z177⟩,⟨(R Z1090 u87 87),Z4745,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1778 u102 102),Z5403,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),(R Z6686 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3810,Z7531,(R Z378 u16 16)⟩,⟨Z1216,(R Z4879 u102 102),Z1216,Z1216⟩,⟨Z1996,(R Z5535 u87 87),Z1996,Z1996⟩,⟨(R u62 Z2749 62),Z6860,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4110 u124 124),Z7675,(R Z613 u80 80)⟩,⟨Z1419,Z5012,Z1419,Z1419⟩,⟨Z2176,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2176,Z2176⟩,⟨Z2889,Z7158,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3415,(R (R Z7353 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z999,Z4490,Z999,Z999⟩,⟨Z1601,Z5281,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6242 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z194,Z3642,Z7425,Z194⟩,⟨Z1122,(R (R Z4786 u26 26) u90 90),Z1122,Z1122⟩,⟨Z1838,(R (R Z5439 u26 26) u90 90),Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R Z7577 u64 64),(R u65 Z440 65)⟩,⟨Z1246,Z4928,Z1246,Z1246⟩,⟨Z2050,(R Z5572 u87 87),Z2050,Z2050⟩,⟨Z2797,(R (R Z7055 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4262 u26 26) u90 90),Z7741,(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5043,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),Z5694,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 Z2963 62),(R (R Z7185 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R (R Z7370 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1022,Z4572,Z1022,Z1022⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5331 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6280 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3688,Z7451,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1151,(R Z4816 u87 87),Z1151,Z1151⟩,⟨Z1870,Z5476,Z1870,Z1870⟩,⟨Z2651,Z6785,Z2651,Z2651⟩⟩,⟨⟨(R Z509 u90 90),Z3881,Z7618,(R Z509 u90 90)⟩,⟨Z1296,Z4957,Z1296,Z1296⟩,⟨Z2066,(R (R (R Z5600 u26 26) u90 90) u102 102),Z2066,Z2066⟩,⟨Z2846,Z7074,Z2846,Z2846⟩⟩,⟨⟨(R Z773 u80 80),Z4356,(R Z7781 u64 64),(R Z773 u80 80)⟩,⟨Z1494,(R (R Z5209 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u107 Z2240 107),Z5755,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7303 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3546,(R (R (R Z7387 u16 16) u64 64) u80 80),Z152⟩,⟨Z1038,(R (R Z4640 u102 102) u124 124),Z1038,Z1038⟩,⟨(R Z1676 u80 80),(R Z5355 u102 102),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2517 113),Z6356,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z341,Z3756,Z7480,Z341⟩,⟨Z1173,Z4845,Z1173,Z1173⟩,⟨Z1889,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z6821,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z565,Z4012,Z7649,Z565⟩,⟨Z1391,(R (R Z4980 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2094,(R (R Z5620 u26 26) u90 90),Z2094,Z2094⟩,⟨Z2872,Z7109,Z2872,Z2872⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4422 u26 26) u90 90),(R Z7817 u64 64),(R Z908 u26 26)⟩,⟨Z1521,(R Z5229 u87 87),Z1521,Z1521⟩,⟨(R u107 Z2273 107),(R Z5804 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R (R Z7339 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z986,(R (R Z4450 u26 26) u90 90),(R Z7848 u64 64),Z986⟩,⟨(R u63 Z1582 63),(R Z5260 u102 102),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2326 109),Z5992,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z182,Z3615,Z7412,Z182⟩,⟨Z1095,Z4768,Z1095,Z1095⟩,⟨(R Z1782 u102 102),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2554 113),Z6735,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3823,Z7557,(R u70 Z383 70)⟩,⟨Z1221,(R Z4886 u124 124),Z1221,Z1221⟩,⟨(R Z2018 u47 47),(R Z5544 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2757,(R Z6868 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4202 u26 26) u90 90),(R Z7681 u64 64),(R Z617 u80 80)⟩,⟨Z1423,Z5017,Z1423,Z1423⟩,⟨Z2197,Z5657,Z2197,Z2197⟩,⟨Z2893,(R Z7166 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3432,(R (R Z7357 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1003,Z4500,Z1003,Z1003⟩,⟨(R Z1621 u127 127),(R Z5295 u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2435,(R (R Z6248 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3654,Z7429,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1131 70),Z4793,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1847,Z5447,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z463,Z3862,Z7592,Z463⟩,⟨(R Z1250 u87 87),Z4933,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2054,(R (R Z5581 u87 87) u124 124),Z2054,Z2054⟩,⟨Z2810,(R (R Z7060 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4292,(R Z7753 u64 64),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5051 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),Z5710,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7279,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R (R Z7374 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1026,(R Z4592 u102 102),Z1026,Z1026⟩,⟨Z1653,(R (R Z5337 u87 87) u124 124),Z1653,Z1653⟩,⟨(R u49 Z2505 49),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z302,Z3707,Z7456,Z302⟩,⟨Z1157,(R (R Z4826 u26 26) u90 90),Z1157,Z1157⟩,⟨Z1876,(R Z5483 u102 102),Z1876,Z1876⟩,⟨Z2660,Z6794,Z2660,Z2660⟩⟩,⟨⟨(R u43 Z525 43),Z3885,Z7624,(R u43 Z525 43)⟩,⟨(R Z1305 u90 90),(R Z4963 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2070,(R (R Z5604 u26 26) u90 90),Z2070,Z2070⟩,⟨Z2853,Z7079,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4372 u26 26) u87 87) u90 90),Z7787,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1501,(R Z5214 u102 102),Z1501,Z1501⟩,⟨(R u43 Z2244 43),(R (R Z5765 u102 102) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3061,(R (R Z7307 u16 16) u80 80),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z161,Z3557,(R (R (R Z7391 u16 16) u64 64) u80 80),Z161⟩,⟨Z1042,Z4680,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5370 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6460,Z2522,Z2522⟩⟩,⟨⟨(R Z349 u87 87),Z3761,Z7489,(R Z349 u87 87)⟩,⟨Z1204,Z4854,Z1204,Z1204⟩,⟨(R u109 Z1930 109),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6825,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4036,Z7654,(R Z587 u16 16)⟩,⟨Z1395,(R (R Z4984 u26 26) u90 90),Z1395,Z1395⟩,⟨(R Z2098 u102 102),(R (R (R Z5626 u26 26) u90 90) u102 102),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2876,Z7114,Z2876,Z2876⟩⟩,⟨⟨Z932,(R (R Z4426 u26 26) u90 90),Z7823,Z932⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5235 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),(R Z5819 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7323 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3310,(R (R Z7328 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z954,(R (R Z4432 u26 26) u90 90),Z7834,Z954⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5240 u26 26) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z5839,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z166,Z3578,(R (R (R Z7396 u16 16) u64 64) u80 80),Z166⟩,⟨Z1064,Z4734,Z1064,Z1064⟩,⟨Z1748,(R Z5382 u102 102),Z1748,Z1748⟩,⟨(R u49 Z2527 49),Z6552,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z359,Z3767,Z7506,Z359⟩,⟨Z1209,(R Z4865 u124 124),Z1209,Z1209⟩,⟨Z1955,(R (R Z5524 u87 87) u102 102),Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z6843,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z593,Z4076,Z7663,Z593⟩,⟨Z1407,(R Z4994 u102 102),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5633 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2881,(R Z7136 u64 64),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R (R Z7345 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z992,(R (R (R Z4457 u26 26) u90 90) u124 124),Z992,Z992⟩,⟨(R u63 Z1587 63),(R Z5269 u102 102),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2331 45),(R (R Z6170 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z187,Z3620,Z7418,Z187⟩,⟨Z1102,Z4774,Z1102,Z1102⟩,⟨(R u107 Z1815 107),(R (R Z5432 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,Z6742,Z2574,Z2574⟩⟩,⟨⟨(R u70 Z392 70),Z3829,Z7568,(R u70 Z392 70)⟩,⟨Z1239,Z4921,Z1239,Z1239⟩,⟨Z2032,(R Z5553 u87 87),Z2032,Z2032⟩,⟨(R Z2783 u102 102),(R Z6877 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4220,(R Z7686 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1434 u26 26),(R Z5026 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2206,Z5674,Z2206,Z2206⟩,⟨(R u113 Z2930 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3439,(R (R Z7362 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1008,Z4536,Z1008,Z1008⟩,⟨Z1626,(R Z5307 u124 124),Z1626,Z1626⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6260 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,Z7440,(R u65 Z237 65)⟩,⟨Z1136,Z4802,Z1136,Z1136⟩,⟨Z1858,(R Z5456 u102 102),Z1858,Z1858⟩,⟨Z2642,(R (R Z6776 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3873,Z7600,(R (R Z485 u14 14) u26 26)⟩,⟨Z1270,(R Z4944 u102 102),Z1270,Z1270⟩,⟨Z2059,(R (R Z5591 u26 26) u90 90),Z2059,Z2059⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7065 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4318 u26 26) u90 90),(R Z7762 u64 64),(R (R Z747 u16 16) u47 47)⟩,⟨Z1471,Z5199,Z1471,Z1471⟩,⟨(R u107 Z2232 107),(R Z5728 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3002 43),(R (R Z7296 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R (R Z7379 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1031,Z4608,Z1031,Z1031⟩,⟨Z1662,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1662,Z1662⟩,⟨(R u113 Z2510 113),Z6316,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z320,Z3716,Z7464,Z320⟩,⟨Z1162,(R (R Z4831 u26 26) u90 90),Z1162,Z1162⟩,⟨Z1882,(R Z5491 u124 124),Z1882,Z1882⟩,⟨Z2673,Z6806,Z2673,Z2673⟩⟩,⟨⟨(R u107 Z548 107),Z3992,(R Z7632 u64 64),(R u107 Z548 107)⟩,⟨Z1365,(R (R Z4971 u87 87) u102 102),Z1365,Z1365⟩,⟨Z2081,(R (R Z5611 u26 26) u90 90),Z2081,Z2081⟩,⟨(R Z2865 u64 64),Z7095,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4398 u87 87),Z7799,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1510,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1510,Z1510⟩,⟨(R u43 Z2249 43),(R Z5792 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3077 u64 64),(R (R Z7312 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3315 u124 124) u127 127),(R (R Z7332 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z962,(R (R (R Z4438 u26 26) u90 90) u102 102),(R Z7839 u64 64),Z962⟩,⟨Z1575,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2316 109),(R Z5854 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z174,Z3591,Z7401,Z174⟩,⟨Z1076,Z4742,Z1076,Z1076⟩,⟨Z1756,(R Z5392 u102 102),Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6624,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3795,Z7523,(R (R Z375 u6 6) u16 16)⟩,⟨Z1213,(R Z4873 u124 124),Z1213,Z1213⟩,⟨(R Z1967 u6 6),(R (R Z5529 u87 87) u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u62 Z2742 62),(R Z6847 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z607,Z4100,(R Z7672 u64 64),Z607⟩,⟨Z1411,(R Z5004 u102 102),Z1411,Z1411⟩,⟨Z2155,(R (R Z5639 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2885,Z7150,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R (R Z7350 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z996,Z4472,Z996,Z996⟩,⟨(R u63 Z1591 63),(R Z5277 u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6236 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z191,Z3637,(R Z7422 u64 64),Z191⟩,⟨Z1110,Z4779,Z1110,Z1110⟩,⟨(R u107 Z1828 107),(R (R Z5436 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7573,(R u1 Z414 1)⟩,⟨Z1243,Z4925,Z1243,Z1243⟩,⟨Z2047,(R (R (R Z5563 u87 87) u102 102) u124 124),Z2047,Z2047⟩,⟨Z2787,(R (R Z7037 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z657 109),Z4240,Z7733,(R u109 Z657 109)⟩,⟨Z1447,Z5036,Z1447,Z1447⟩,⟨(R u43 Z2216 43),Z5688,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z2947 62),(R (R Z7182 u16 16) u80 80),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R (R Z7366 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1018,Z4562,Z1018,Z1018⟩,⟨(R Z1646 u16 16),(R Z5328 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2484 u80 80),(R (R Z6265 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3683,Z7448,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1143,(R Z4810 u124 124),Z1143,Z1143⟩,⟨Z1864,(R Z5473 u102 102),Z1864,Z1864⟩,⟨Z2648,Z6781,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z498 78),Z3877,Z7610,(R u78 Z498 78)⟩,⟨(R Z1279 u26 26),(R Z4952 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2063,(R (R (R Z5595 u26 26) u90 90) u124 124),Z2063,Z2063⟩,⟨Z2841,Z7069,Z2841,Z2841⟩⟩,⟨⟨Z764,Z4342,(R Z7768 u64 64),Z764⟩,⟨(R Z1489 u61 61),Z5203,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u107 Z2237 107),(R Z5744 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7300 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3524,(R (R Z7384 u16 16) u80 80),Z141⟩,⟨Z1035,(R Z4632 u102 102),Z1035,Z1035⟩,⟨(R Z1672 u80 80),(R (R Z5348 u26 26) u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2514 113),Z6338,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z3722,Z7474,Z331⟩,⟨Z1167,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1167,Z1167⟩,⟨Z1886,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1886,Z1886⟩,⟨(R Z2679 u124 124),Z6815,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z3999 u26 26) u90 90),Z7644,(R u107 Z557 107)⟩,⟨Z1388,(R Z4975 u87 87),Z1388,Z1388⟩,⟨Z2085,(R (R (R Z5617 u26 26) u90 90) u102 102),Z2085,Z2085⟩,⟨Z2869,Z7103,Z2869,Z2869⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4410 u87 87) u124 124),Z7810,(R Z905 u26 26)⟩,⟨Z1516,(R Z5226 u87 87),Z1516,Z1516⟩,⟨(R u107 Z2269 107),(R Z5799 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7316 u16 16) u80 80),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R (R Z7336 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z983 u87 87),(R (R Z4446 u26 26) u90 90),Z7844,(R Z983 u87 87)⟩,⟨(R u63 Z1579 63),Z5253,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2323 109),Z5972,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z178,Z3602,Z7408,Z178⟩,⟨(R Z1091 u87 87),Z4746,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1779 u102 102),(R Z5405 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),(R Z6688 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3813,Z7541,(R (R Z379 u6 6) u16 16)⟩,⟨Z1217,(R (R Z4880 u102 102) u124 124),Z1217,Z1217⟩,⟨Z2006,(R (R Z5539 u87 87) u124 124),Z2006,Z2006⟩,⟨Z2750,Z6861,Z2750,Z2750⟩⟩,⟨⟨(R Z614 u80 80),(R Z4112 u124 124),(R Z7677 u64 64),(R Z614 u80 80)⟩,⟨Z1420,(R Z5013 u102 102),Z1420,Z1420⟩,⟨Z2177,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2177,Z2177⟩,⟨Z2890,Z7163,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R (R Z7354 u16 16) u80 80),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z4492,Z1000,Z1000⟩,⟨Z1604,(R Z5282 u124 124),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6244 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,Z7426,(R u1 Z206 1)⟩,⟨(R u70 Z1124 70),Z4789,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1841,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,Z7579,(R u65 Z446 65)⟩,⟨Z1247,(R Z4929 u102 102),Z1247,Z1247⟩,⟨Z2051,(R Z5573 u87 87),Z2051,Z2051⟩,⟨(R u63 Z2802 63),(R (R Z7056 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4264 u26 26) u90 90),Z7742,(R u78 Z703 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5044 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),Z5698,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2970 u26 26),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R (R Z7371 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1023,Z4576,Z1023,Z1023⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5332 u87 87) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z6286 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3689,(R Z7452 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1152,(R Z4817 u87 87),Z1152,Z1152⟩,⟨Z1873,Z5477,Z1873,Z1873⟩,⟨Z2652,Z6788,Z2652,Z2652⟩⟩,⟨⟨Z512,Z3882,Z7619,Z512⟩,⟨(R Z1301 u90 90),(R Z4958 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2067,(R (R Z5601 u26 26) u90 90),Z2067,Z2067⟩,⟨Z2847,Z7076,Z2847,Z2847⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4369 u26 26) u87 87) u90 90),Z7782,(R Z774 u80 80)⟩,⟨Z1496,Z5210,Z1496,Z1496⟩,⟨(R u107 Z2241 107),(R Z5758 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R (R Z7304 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z158,Z3548,(R (R Z7388 u16 16) u80 80),Z158⟩,⟨Z1039,Z4658,Z1039,Z1039⟩,⟨(R Z1677 u80 80),Z5358,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2518 113),Z6364,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z344,Z3758,(R Z7482 u64 64),Z344⟩,⟨Z1201,(R Z4846 u124 124),Z1201,Z1201⟩,⟨Z1890,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z6822,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z573,Z4016,Z7650,Z573⟩,⟨Z1392,(R (R Z4981 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2095,(R (R Z5621 u26 26) u90 90),Z2095,Z2095⟩,⟨Z2873,Z7110,Z2873,Z2873⟩⟩,⟨⟨Z922,(R (R Z4423 u26 26) u90 90),Z7819,Z922⟩,⟨(R u62 Z1523 62),(R Z5230 u87 87),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2275 107),Z5807,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7320 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3353,(R (R Z7340 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z988 u87 87),(R (R Z4451 u26 26) u90 90),(R Z7850 u64 64),(R Z988 u87 87)⟩,⟨Z1583,Z5263,Z1583,Z1583⟩,⟨(R u109 Z2327 109),Z6012,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z183,Z3616,Z7413,Z183⟩,⟨Z1096,Z4769,Z1096,Z1096⟩,⟨Z1784,(R Z5419 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6736,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z385,Z3825,Z7558,Z385⟩,⟨Z1222,Z4890,Z1222,Z1222⟩,⟨(R Z2020 u47 47),(R Z5545 u87 87),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2764,Z6869,Z2764,Z2764⟩⟩,⟨⟨Z618,(R (R Z4203 u26 26) u90 90),Z7682,Z618⟩,⟨Z1430,(R Z5018 u124 124),Z1430,Z1430⟩,⟨Z2201,Z5658,Z2201,Z2201⟩,⟨(R u49 Z2902 49),(R Z7169 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3433,(R (R Z7358 u16 16) u80 80),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,(R Z4502 u124 124),Z1004,Z1004⟩,⟨(R (R Z1622 u87 87) u127 127),Z5298,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6250 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3656,Z7430,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1132,(R Z4796 u124 124),Z1132,Z1132⟩,⟨Z1849,Z5448,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z474,Z3863,Z7593,Z474⟩,⟨(R Z1251 u87 87),(R Z4934 u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2055,(R (R Z5587 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2816,(R (R Z7061 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4296,(R Z7758 u64 64),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1466,(R Z5194 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z5711,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7283,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R (R Z7375 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨Z1655,(R (R Z5340 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2506 113),Z6296,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z305,Z3708,Z7457,Z305⟩,⟨Z1158,(R (R Z4827 u26 26) u90 90),Z1158,Z1158⟩,⟨Z1877,(R Z5484 u102 102),Z1877,Z1877⟩,⟨Z2664,Z6796,Z2664,Z2664⟩⟩,⟨⟨(R u43 Z531 43),Z3886,(R Z7626 u64 64),(R u43 Z531 43)⟩,⟨Z1306,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1306,Z1306⟩,⟨Z2072,(R (R (R Z5605 u26 26) u90 90) u124 124),Z2072,Z2072⟩,⟨Z2856,Z7082,Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4380 u87 87),(R Z7790 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1503,Z5215,Z1503,Z1503⟩,⟨(R u43 Z2245 43),(R Z5771 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,(R (R Z7308 u16 16) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z162,Z3560,(R (R Z7392 u16 16) u80 80),Z162⟩,⟨Z1044,(R Z4684 u124 124),Z1044,Z1044⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5373,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3762,Z7492,(R Z350 u87 87)⟩,⟨Z1205,(R Z4856 u124 124),Z1205,Z1205⟩,⟨(R u109 Z1931 109),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z6828 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4038 u124 124),Z7655,(R Z588 u16 16)⟩,⟨Z1397,(R (R Z4985 u26 26) u90 90),Z1397,Z1397⟩,⟨(R Z2099 u102 102),(R (R (R Z5627 u26 26) u90 90) u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2877,(R Z7117 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4428 u26 26) u90 90),Z7825,(R Z933 u90 90)⟩,⟨Z1547,(R (R Z5236 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u45 Z2301 45),(R (R Z5825 u102 102) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7324 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39193 ok39193)
