import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s26272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999922186387510) (lf 57349) (lf 57349)) (node (lf 33538393350181) (lf 7822338313941447966760) (lf 33538393350181) (lf 33538393350181)) (node (lf 7315496973) (lf 8855446078252865290324) (lf 7315496973) (lf 7315496973)) (node (lf 1144046262788374734) (lf 8560081973902582349860) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 900812294652502148) (lf 1008889885857398808) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703081) (lf 9150666019036560490540) (lf 7583703081) (lf 7583703081)) (node (lf 974871) (lf 1004399485067329574) (lf 974871) (lf 974871)) (node (lf 2089211) (lf 103365904662576) (lf 2089211) (lf 2089211))) (node (node (lf 12282159251) (lf 9150485864056349065240) (lf 12282159251) (lf 12282159251)) (node (lf 8120705049) (lf 8265042165009354391606) (lf 8120705049) (lf 8120705049)) (node (lf 843877) (lf 8560081958509419560968) (lf 843877) (lf 843877)) (lf 3457327)) (node (node (lf 127005875298439) (lf 1080969471201902622) (lf 127005875298439) (lf 127005875298439)) (node (lf 105565935583414) (lf 9150485886046581620800) (lf 105565935583414) (lf 105565935583414)) (node (lf 136905372803301) (lf 81373390077966) (lf 136905372803301) (lf 136905372803301)) (lf 774708756306296856))) (node (node (node (lf 1597587) (lf 1008911880586788928) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 1116987273641312300) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 1062965519663857672) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990184) (lf 8707718976887310499876) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5167751181) (lf 7084324427007554584600) (lf 5167751181) (lf 5167751181)) (node (lf 837769598262853778) (lf 918839882200645678) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002143725928598) (lf 1062972119417978928) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 137455329968316) (lf 134152364916786) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 12550627475) (lf 8855446045267516456984) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 9150539923744552026166) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 6272559594774731063308) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 26940786647049) (lf 1117009263874179102) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 103363622961166) (lf 7449960491) (lf 7449960491)) (lf 1144003925751349272))) (node (node (node (lf 11074117765) (lf 1117002671837872200) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 7379562415175108132908) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583932489) (lf 14161117196) (lf 7583932489) (lf 7583932489)) (node (lf 16712114405) (lf 134151559610406) (lf 16712114405) (lf 16712114405))) (node (node (lf 13825597578) (lf 1008889885857529880) (lf 13825597578) (lf 13825597578)) (node (lf 958525) (lf 1144026463994478638) (lf 958525) (lf 958525)) (node (lf 16711885001) (lf 1062972120357503038) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 134155988795496) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 900814488306286622) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 15906676933) (lf 6567806579146423091212) (lf 15906676933) (lf 15906676933)) (lf 3195235)) (node (node (lf 128104447385737) (lf 9150359772062875484200) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 9150512912042392404040) (lf 13490512007) (lf 13490512007)) (node (lf 16175177963) (lf 7010528441314304147476) (lf 16175177963) (lf 16175177963)) (lf 774711505823563816))) (node (node (node (lf 13356032135) (lf 1144030864524427348) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 8265060173910305767468) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 1062965520469164052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 8707709972986590625834) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 7822257240352062128152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 7084387493895012302902) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131)) (lf 3522847)) (node (node (lf 88255274378863047984037892) (lf 864791188308672542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956079) (lf 9371873833230728282170) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577781927) (lf 8707664920497642422284) (lf 16577781927) (lf 16577781927)) (lf 3375481)) (node (node (lf 837764100167843978) (lf 9371765736944066543656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1044953874296258756) (lf 8855392030659290234956) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999)) (lf 1116987276527599660)))) (node (node (node (node (lf 1138821) (lf 1008913531397734458) (lf 1138821) (lf 1138821)) (node (lf 59927477755949) (lf 9150512894450206359592) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871693) (lf 9372026969911710318676) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 6936777502612443775012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885804043) (lf 6346436649659320827928) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607917) (lf 864791188308672558) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777863) (lf 950356289807319082) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 130853695766576) (lf 17114816755) (lf 17114816755))) (node (node (lf 1677893641) (lf 8265060162915189489688) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399019) (lf 7600977392753112088630) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892581) (lf 8781496930589865377800) (lf 1892581) (lf 1892581)) (lf 3473723)) (node (node (lf 8486322021408760414342) (lf 1008916274136809502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139650796044470) (lf 8265060184905422045248) (lf 139650796044470) (lf 139650796044470)) (node (lf 136905372803273) (lf 8707601871202370748430) (lf 136905372803273) (lf 136905372803273)) (lf 878304192119652376))) (node (node (node (lf 4630585349) (lf 1116998271643877440) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998018190) (lf 950349690724188172) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507124957360) (lf 6567806593440074252326) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11610988677) (lf 7822194189957278826520) (lf 11610988677) (lf 11610988677)) (node (lf 499763) (lf 1080969471201902638) (lf 499763) (lf 499763)) (node (lf 8120901717) (lf 950362887414054962) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544365527102) (lf 107764756545596) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1548443) (lf 9372026936926361485336) (lf 1548443) (lf 1548443)) (node (lf 138001528610987) (lf 9371954895824997842998) (lf 138001528610987) (lf 138001528610987)) (node (lf 7047258181) (lf 8781316788803793485836) (lf 7047258181) (lf 7047258181)) (lf 3391829)) (node (node (lf 57727112224777) (lf 1144037459110920222) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 9150666030031676768320) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059)) (lf 100066497314846))) (node (node (node (lf 13221798021) (lf 1008918477656555596) (lf 13221798021) (lf 13221798021)) (node (lf 34637904994343) (lf 8265006130714777223212) (lf 34637904994343) (lf 34637904994343)) (node (lf 925773) (lf 950363984509779982) (lf 925773) (lf 925773)) (node (lf 2023543) (lf 8560081977201117233194) (lf 2023543) (lf 2023543))) (node (node (lf 3288457229) (lf 6863008534118911098904) (lf 3288457229) (lf 3288457229)) (node (lf 4093943829) (lf 1117005965339246638) (lf 4093943829) (lf 4093943829)) (node (lf 761883) (lf 15570985064) (lf 761883) (lf 761883)) (lf 3244301)) (node (node (lf 15033958552) (lf 1008900880973791262) (lf 15033958552) (lf 15033958552)) (node (lf 1548475) (lf 8855337977568157040698) (lf 1548475) (lf 1548475)) (node (lf 15369543845) (lf 8560054939110678544396) (lf 15369543845) (lf 15369543845)) (lf 3309929)) (node (node (lf 1044928033423917192) (lf 864783491727212584) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 9150539933640156676168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726061) (lf 6936768486617095995412) (lf 15906726061) (lf 15906726061)) (lf 837761900606865448))) (node (node (node (lf 4899151881) (lf 1117015865977405536) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 7822347323339725979692) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1004396186398179364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 8707718980185845383210) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 9371783742546483036184) (lf 117108257235091) (lf 117108257235091)) (node (lf 450585) (lf 8855274924974350483510) (lf 450585) (lf 450585)) (node (lf 6510321741) (lf 6493992579054663139336) (lf 6510321741) (lf 6510321741)) (lf 3309861)) (node (node (lf 1026915284316102818) (lf 864793387331960862) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216705591) (lf 9371900854828492554298) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642313) (lf 8707709956493916209164) (lf 66528037642313) (lf 66528037642313)) (lf 3187075)) (node (node (lf 1053944578863022218) (lf 9371783751342576058408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1044953874296258696) (lf 9150593979034708475980) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826438094895) (lf 6936723459416915230756) (lf 69826438094895) (lf 69826438094895)) (lf 123158389325870)))) (node (node (node (node (lf 1138823) (lf 1116999922454822970) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 9150666016837537234984) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049612) (lf 9372063005305799114848) (lf 129756131049612) (lf 129756131049612)) (node (lf 7584210993) (lf 9002812838871671652388) (lf 7584210993) (lf 7584210993))) (node (node (lf 13624254603) (lf 7527028270378879615000) (lf 13624254603) (lf 13624254603)) (node (lf 131954281685164) (lf 1144014369366392878) (lf 131954281685164) (lf 131954281685164)) (node (lf 2023635) (lf 1062965521945559082) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 8707709977384637136946) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 8265069170114444247064) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665770) (lf 9150503894947532996662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876131) (lf 104462731952136) (lf 1876131) (lf 1876131)) (lf 3375425)) (node (node (lf 2751782949) (lf 927853678659469342) (lf 2751782949) (lf 2751782949)) (node (lf 12953575601) (lf 7822347334334842257472) (lf 12953575601) (lf 12953575601)) (node (lf 9150666052579048063176) (lf 6936741461720796839950) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 900827138058944536))) (node (node (node (lf 2483200005) (lf 927851485340483656) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 9371765739143089799212) (lf 130304007577741) (lf 130304007577741)) (node (lf 647245) (lf 950357387305697292) (lf 647245) (lf 647245)) (node (lf 16443662515) (lf 96768163708966) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 9371720692151699734552) (lf 1171471) (lf 1171471)) (node (lf 4094058533) (lf 927851479636181038) (lf 4094058533) (lf 4094058533)) (node (lf 5973286937) (lf 950367286131720252) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388927) (lf 130854501072956) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1548437) (lf 900812289282998302) (lf 1548437) (lf 1548437)) (node (lf 9224227824150620029082) (lf 7379562422871689527354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 6567779557548658819084) (lf 7852564549) (lf 7852564549)) (lf 3391835)) (node (node (lf 97318121824421) (lf 774711497971826728) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 7822338331533634011208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846250155) (lf 6936714443421567451156) (lf 16846250155) (lf 16846250155)) (lf 107215269134366))) (node (node (node (lf 9597689991) (lf 1008919579315667022) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743847) (lf 7527172396562072010796) (lf 34637770743847) (lf 34637770743847)) (node (lf 925793) (lf 14966439950) (lf 925793) (lf 925793)) (node (lf 8523800679) (lf 6936777505910978658346) (lf 8523800679) (lf 8523800679))) (node (node (lf 401423) (lf 7600878297068635340824) (lf 401423) (lf 401423)) (node (lf 4228309031) (lf 1117009263874179118) (lf 4228309031) (lf 4228309031)) (node (lf 104576584825608356753915930) (lf 15839518828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375385)) (node (node (lf 352291) (lf 100059182383134) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 8265060181606887161914) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 6567833600744187363340) (lf 7449927719) (lf 7449927719)) (lf 3244397)) (node (node (lf 32438747504683) (lf 1008898681950552104) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 9150666034429723279432) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 97866467393556) (lf 132507057823917) (lf 132507057823917)) (lf 837764099630121004))) (node (node (node (lf 110511187370119) (lf 774702701744472088) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477615) (lf 9371873825534146887724) (lf 4362477615) (lf 4362477615)) (node (lf 972894631594852500) (lf 1004406082002976804) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1121531563521933528) (lf 134151828045866) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117108257235077) (lf 8855301930079440338968) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120623129) (lf 7527136373262611120182) (lf 8120623129) (lf 8120623129)) (node (lf 1040479) (lf 6936723444023752441864) (lf 1040479) (lf 1040479)) (lf 3227943)) (node (node (lf 1368103) (lf 1008908577555300382) (lf 1368103) (lf 1368103)) (node (lf 34638307647519) (lf 9150666026733141884986) (lf 34638307647519) (lf 34638307647519)) (node (lf 108807456308923179341512744) (lf 8707718963693170966540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3383707)) (node (node (lf 26941055131661) (lf 7822284270745919422504) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 8855392031758801862734) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735783) (lf 6936741473815424745508) (lf 140203907735783) (lf 140203907735783)) (lf 864791194952532022)))) (node (node (node (node (lf 1204363) (lf 918839888039215168) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 837764092583591980) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731087) (lf 1004399483054063624) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107241) (lf 8707709969688055742500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476885643) (lf 9371702677753190219800) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 1080966172666970158) (lf 3959873587) (lf 3959873587)) (node (lf 1826967) (lf 1004406082808283184) (lf 1826967) (lf 1826967)) (node (lf 16443613373) (lf 8560145031993947045938) (lf 16443613373) (lf 16443613373))) (node (node (lf 3959676955) (lf 8265096191712208519192) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559979) (lf 9150512902146787754038) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (lf 3178821)) (node (node (lf 2751782921) (lf 1144026463994478622) (lf 2751782921) (lf 2751782921)) (node (lf 1630403) (lf 9371873836529263165504) (lf 1630403) (lf 1630403)) (node (lf 9150666052579047833768) (lf 96766553096206) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 1008913529116033048))) (node (node (node (lf 10000343173) (lf 1008916278633300040) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 8264979109117012951084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7584096335) (lf 1004407179904008204) (lf 7584096335) (lf 7584096335)) (node (lf 8121131093) (lf 8707709970787567370278) (lf 8121131093) (lf 8121131093))) (node (node (lf 43433863667727) (lf 900803493190025240) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852154917) (lf 927853678659469358) (lf 7852154917) (lf 7852154917)) (node (lf 14564368537) (lf 1071972722408276028) (lf 14564368537) (lf 14564368537)) (node (lf 1148553160883421374) (lf 129755123646526) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960965571011592206) (lf 94561087356958) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575931) (lf 8265006138411358617658) (lf 4362575931) (lf 4362575931)) (node (lf 16443580645) (lf 9002749775282748817420) (lf 16443580645) (lf 16443580645)) (lf 3440993)) (node (node (lf 128104984289447) (lf 7379472340983537303592) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 9371864833728054919240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429734148749317144620) (lf 6936723450620822208532) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 131954482479134))) (node (node (node (lf 10134610055) (lf 1144027568137027662) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585067) (lf 8855337969871575646252) (lf 61027123585067) (lf 61027123585067)) (node (lf 1990867) (lf 950362885400789012) (lf 1990867) (lf 1990867)) (node (lf 16712130791) (lf 97867943788586) (lf 16712130791) (lf 16712130791))) (node (node (lf 401417) (lf 7084387477402337886232) (lf 401417) (lf 401417)) (node (lf 855784546461073558) (lf 1144037459110920238) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 5239505895649074839560) (lf 1728715) (lf 1728715)) (lf 3408159)) (node (node (lf 1400995) (lf 123151745138718) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 7822347331036307374138) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638257831) (lf 9002803818478277361676) (lf 15638257831) (lf 15638257831)) (lf 3244399)) (node (node (lf 90068884532266470469812234) (lf 6863008542915004121128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 8265069198701746569292) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 103364025614356) (lf 15906676941) (lf 15906676941)) (lf 1008900885470511148))) (node (node (node (lf 756688309476966532) (lf 864774695634059288) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362477613) (lf 9371900847131911159852) (lf 4362477613) (lf 4362477613)) (node (lf 729111) (lf 1062965521542905892) (lf 729111) (lf 729111)) (node (lf 136905708339416) (lf 7231970450385677025328) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3691241495) (lf 7600959361861928157208) (lf 3691241495) (lf 3691241495)) (node (lf 335897) (lf 8855301946572114755638) (lf 335897) (lf 335897)) (node (lf 2089183) (lf 7231889363602151653384) (lf 2089183) (lf 2089183)) (lf 3244331)) (node (node (lf 88859811084653856798556166) (lf 900825483422728222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691405495) (lf 7600959383852160712768) (lf 106115691405495) (lf 106115691405495)) (node (lf 132506789404841) (lf 129751768203276) (lf 132506789404841) (lf 132506789404841)) (lf 3506559)) (node (node (lf 59926403964965) (lf 9371810772940340330536) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 9150593980134220103758) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773452495) (lf 9002776810074652622884) (lf 140203773452495) (lf 140203773452495)) (lf 1008913531129298998))))) (node (node (node (node (node (lf 90117) (lf 864793393975787578) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 8855355982071061905448) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 9150593983432754987092) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788341966) (lf 8707655926492527198244) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1138699) (lf 1080947480969068568) (lf 1138699) (lf 1138699)) (node (lf 7583834161) (lf 9372026947921477763116) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038938879508502) (lf 950362886608748582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056435) (lf 104465416306736) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 9371846792941266337816) (lf 12282159239) (lf 12282159239)) (node (lf 8120508441) (lf 8855337975369133785142) (lf 8120508441) (lf 8120508441)) (node (lf 876645) (lf 96766150443016) (lf 876645) (lf 876645)) (lf 3506479)) (node (node (lf 819747502366670982) (lf 1144019866924613662) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1144019871287689398) (lf 9371846814931498893376) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 132506789388489) (lf 6272631653468280750094) (lf 132506789388489) (lf 132506789388489)) (lf 89620398587928))) (node (node (node (lf 7158066364012550996100) (lf 1008913531800387648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884139) (lf 1144008871808188460) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071978770998051014) (lf 14161084424) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1085498367919587504) (lf 104464611000356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887797121270128132100) (lf 7379472332187444281368) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1089973376620322978) (lf 927847081589604398) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 1098994319367241776) (lf 1777753) (lf 1777753)) (node (lf 16376496316) (lf 8707718990081450033212) (lf 16376496316) (lf 16376496316))) (node (node (lf 12550627467) (lf 9150593950447406153752) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 9371900852629469298742) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990819) (lf 6493920523659648335884) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 57727649128485) (lf 1144030862041055262) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 8855446067257749012544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 8560145012202737745934) (lf 16040960235) (lf 16040960235)) (lf 1144021517937393688))) (node (node (node (lf 13221601413) (lf 927853686511222860) (lf 13221601413) (lf 13221601413)) (node (lf 34637904994347) (lf 7527136367765052981292) (lf 34637904994347) (lf 34637904994347)) (node (lf 630857) (lf 14966423564) (lf 630857) (lf 630857)) (node (lf 16712114389) (lf 6567833617236861780010) (lf 16712114389) (lf 16712114389))) (node (node (lf 13825597574) (lf 1080947480969199640) (lf 13825597574) (lf 13825597574)) (node (lf 303125) (lf 954876376337989678) (lf 303125) (lf 303125)) (node (lf 14564270233) (lf 1062965523690389572) (lf 14564270233) (lf 14564270233)) (node (lf 3293449) (lf 134156257230956) (lf 3293449) (lf 3293449))) (node (node (lf 1581209) (lf 918828887084204062) (lf 1581209) (lf 1581209)) (node (lf 12953559227) (lf 7600959380553625829434) (lf 12953559227) (lf 12953559227)) (node (lf 15906676901) (lf 6936741460621285212172) (lf 15906676901) (lf 15906676901)) (lf 3178857)) (node (node (lf 128104984289417) (lf 9371720700947792756776) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 9371873840927309676616) (lf 15503843527) (lf 15503843527)) (node (lf 132507057873101) (lf 8707628896098669903892) (lf 132507057873101) (lf 132507057873101)) (lf 878296496611885096))) (node (node (node (lf 7305658333200028598407) (lf 1080987066810892384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585039) (lf 8855355984270085161004) (lf 61027123585039) (lf 61027123585039)) (node (lf 102762089264516544363790356) (lf 14161182740) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 8781496949281563050026) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 8264979098121896673304) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7600896327959819272246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056347) (lf 78074452492296) (lf 2056347) (lf 2056347)) (lf 3178789)) (node (node (lf 95119098552453) (lf 1008906378532012062) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823350956063) (lf 8265096210403906191418) (lf 69823350956063) (lf 69823350956063)) (node (lf 15503777959) (lf 97865930522636) (lf 15503777959) (lf 15503777959)) (lf 3424633)) (node (node (lf 1053944578930204834) (lf 7084387486198430908456) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 972888033719779464) (lf 9150539935839179931724) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574799) (lf 134150351650836) (lf 69826572574799) (lf 69826572574799)) (lf 100066497314862)))) (node (node (node (node (lf 1204357) (lf 1080966176089964602) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 9371873823335123632168) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 9372062998708729348180) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211053) (lf 7010564478907416199204) (lf 7584211053) (lf 7584211053))) (node (node (lf 9597722763) (lf 756688303369289752) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607913) (lf 954863182198259758) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023641) (lf 1004399485335765034) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 134152230699056) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573011789929414664) (lf 8855355973274968883224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 7822338321638029361206) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 103363220307976) (lf 1925349) (lf 1925349)) (lf 3506491)) (node (node (lf 1035927981061849222) (lf 1080973869248479262) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 136905372803241) (lf 90169483231246) (lf 136905372803241) (lf 136905372803241)) (lf 864780748853870616))) (node (node (node (lf 1409392645) (lf 1116999922857476160) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 1004392886252634124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506990739632) (lf 6936741474914936373286) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 13758472325) (lf 8264916047727113371672) (lf 13758472325) (lf 13758472325)) (node (lf 417829) (lf 1116998268757737518) (lf 417829) (lf 417829)) (node (lf 5973385241) (lf 950363986925699122) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 127555966140476) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10403094669) (lf 9372062965723380514840) (lf 10403094669) (lf 10403094669)) (node (lf 138001260109995) (lf 9150666024534118629430) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 81373255860236) (lf 7047258149) (lf 7047258149)) (lf 3424597)) (node (node (lf 3288670217) (lf 1117024657037197342) (lf 3288670217) (lf 3288670217)) (node (lf 117111478853765) (lf 9372026958916594040896) (lf 117111478853765) (lf 117111478853765)) (node (lf 16846282987) (lf 6272631656766815633428) (lf 16846282987) (lf 16846282987)) (lf 102265520603166))) (node (node (node (lf 1105927) (lf 1117004870861127756) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 8855301941074556616748) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096329) (lf 1062972117136277518) (lf 7584096329) (lf 7584096329)) (node (lf 8523817079) (lf 8707655929791062081578) (lf 8523817079) (lf 8523817079))) (node (node (lf 122893) (lf 7084369463003828371480) (lf 122893) (lf 122893)) (node (lf 7852236837) (lf 1144027563506122798) (lf 7852236837) (lf 7852236837)) (node (lf 1007691) (lf 15571083368) (lf 1007691) (lf 1007691)) (lf 3293453)) (node (node (lf 1335331) (lf 1080958476085461022) (lf 1335331) (lf 1335331)) (node (lf 12953559213) (lf 9150485882748046737466) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 8707628891700623392780) (lf 1892455) (lf 1892455)) (lf 3342697)) (node (node (lf 1044931881915957384) (lf 900812289283047464) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 8707655917696434176020) (lf 130307900154029) (lf 130307900154029)) (lf 1008913530189774888))) (node (node (node (lf 4899282953) (lf 1144037463741677664) (lf 4899282953) (lf 4899282953)) (node (lf 35737416622125) (lf 8265069181109560524844) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 950356289404665892) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131113) (lf 8560172049193664806954) (lf 8121131113) (lf 8121131113))) (node (node (lf 14295408787) (lf 7379562404179991855128) (lf 14295408787) (lf 14295408787)) (node (lf 991287) (lf 9150422830154240180278) (lf 991287) (lf 991287)) (node (lf 6241820749) (lf 6936714436824497684488) (lf 6241820749) (lf 6241820749)) (lf 3326245)) (node (node (lf 8412490009117514285188) (lf 900822184887795742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 8855446063959214129210) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642281) (lf 8781496932788888633356) (lf 66528037642281) (lf 66528037642281)) (lf 3219847)) (node (node (lf 1417261) (lf 7379562412976084877352) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 9371954907919625748556) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110620845065368920025317422) (lf 8560036937906308562980) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136350381572142)))) (node (node (node (node (lf 1204359) (lf 1144016570873266234) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 9372026945722454507560) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062962225558880396) (lf 9372063014101892137072) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194665) (lf 97867541135396) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403045515) (lf 8264898033328603856920) (lf 10403045515) (lf 10403045515)) (node (lf 131954281685160) (lf 864793387331960878) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728663) (lf 14161362986) (lf 1728663) (lf 1728663)) (node (lf 16846332141) (lf 8781496953679609561138) (lf 16846332141) (lf 16846332141))) (node (node (lf 14563877013) (lf 8855364980474223640600) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 9371864823832450269238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 8707745983091911983112) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 22542605918217) (lf 954875276826345502) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624304816) (lf 8265069192104676802624) (lf 106115624304816) (lf 106115624304816)) (node (lf 9150666052579048063144) (lf 8707628892800135020558) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 918841536568459288))) (node (node (node (lf 4630683653) (lf 927851487487967304) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 7084387488397454164012) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510207049) (lf 950362884863918092) (lf 6510207049) (lf 6510207049)) (node (lf 16846315699) (lf 7010564480006927826982) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154370575) (lf 819738698689396760) (lf 3154370575) (lf 3154370575)) (node (lf 4094058517) (lf 1008916274136809518) (lf 4094058517) (lf 4094058517)) (node (lf 15101272277) (lf 1044951124644003900) (lf 15101272277) (lf 15101272277)) (node (lf 1148555360443678942) (lf 134153036005436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1548429) (lf 927833887449874462) (lf 1548429) (lf 1548429)) (node (lf 9224227824150619963546) (lf 7527136375461634375738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 6936714439023520940044) (lf 7852564517) (lf 7852564517)) (lf 3318163)) (node (node (lf 92919941079177) (lf 6715389554328785485864) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 8265060189303468556360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 7010501419716539875348) (lf 15772246187) (lf 15772246187)) (lf 109964249595934))) (node (node (node (lf 10134560903) (lf 1080977173353726030) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 7600959372857044434988) (lf 25841409253391) (lf 25841409253391)) (node (lf 696403) (lf 950350790772703252) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 7010564482205951082538) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288440841) (lf 8264961083723387158552) (lf 3288440841) (lf 3288440841)) (node (lf 105015642841255) (lf 1144030862041055278) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827019) (lf 15973638254) (lf 1827019) (lf 1827019)) (lf 3408153)) (node (node (lf 417827) (lf 102258474074142) (lf 417827) (lf 417827)) (node (lf 35738356244535) (lf 8855355991966666555450) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040927463) (lf 6936768482219049484300) (lf 16040927463) (lf 16040927463)) (lf 3309933)) (node (node (lf 90067113590792198824411146) (lf 1080956277062221864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028745) (lf 9372026963314640552008) (lf 7047028745) (lf 7047028745)) (node (lf 16175177933) (lf 7010609506107596963860) (lf 16175177933) (lf 16175177933)) (lf 900814494413422636))) (node (node (node (lf 110512261111943) (lf 83565970964504) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446959) (lf 8265096202707324796972) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098997070630109332) (lf 950363985986175012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905708437736) (lf 7010564485504485965872) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295408773) (lf 9150449835259330035736) (lf 14295408773) (lf 14295408773)) (node (lf 532521) (lf 7600923349557583544374) (lf 532521) (lf 532521)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (lf 3326247)) (node (node (lf 30239724216359) (lf 1080966172666970142) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672815) (lf 9372026955618059157562) (lf 69823216672815) (lf 69823216672815)) (node (lf 108807751456828358694338600) (lf 104463000387596) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408255)) (node (node (lf 59926672416811) (lf 8265006128515753967656) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 9150539936938691559502) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058063) (lf 7010528450110397169700) (lf 132507192058063) (lf 132507192058063)) (lf 927848737836482614)))) (node (node (node (node (lf 1335435) (lf 918841539252813888) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 927836086473179180) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 950357387037261832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107185) (lf 8781496945983028166692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13624500363) (lf 774702701878804504) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 1116994970222805038) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023623) (lf 1004407182319927344) (lf 2023623) (lf 2023623)) (node (lf 16779215084) (lf 8707718984583891894322) (lf 16779215084) (lf 16779215084))) (node (node (lf 1269907) (lf 8855392002071987912728) (lf 1269907) (lf 1269907)) (node (lf 103916399648939) (lf 9371873831031705026614) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 7046766631) (lf 1008919572671741982) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 8265096213702441074752) (lf 1663171) (lf 1663171)) (node (lf 9150666052578913616040) (lf 7010564466812788293646) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 1080953530968047640))) (node (node (node (lf 11074084997) (lf 1008916280780783688) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 8855274919476792344620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794703) (lf 950367282910494732) (lf 794703) (lf 794703)) (node (lf 16712114419) (lf 8781496947082539794470) (lf 16712114419) (lf 16712114419))) (node (node (lf 9597698182) (lf 918817891967942680) (lf 9597698182) (lf 9597698182)) (node (lf 7852154901) (lf 954875276826345518) (lf 7852154901) (lf 7852154901)) (node (lf 15101272265) (lf 1098994320172548156) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 8707908145663846449220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 819749693805658142) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222026797) (lf 8855301948771138011194) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477)) (lf 3490145)) (node (node (lf 128104447402121) (lf 7822194198753371848744) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 7822347338732888768584) (lf 1630279) (lf 1630279)) (node (lf 110016382146554406048989228) (lf 91269397528596) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 136350381572126))) (node (node (node (lf 11208351879) (lf 1008922877850550356) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 9150485875051465343020) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 950363984912433172) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 7010609518202224869418) (lf 16712130743) (lf 16712130743))) (node (node (lf 1225005487863463944) (lf 7379535382582227583000) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1107989974220161190) (lf 1117024657037197358) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 6936606350433440595976) (lf 2056403) (lf 2056403)) (lf 3440927)) (node (node (lf 1466531) (lf 136347495284766) (lf 1466531) (lf 1466531)) (node (lf 35738356211759) (lf 8265069188806141919290) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577847527) (lf 96766418878476) (lf 16577847527) (lf 16577847527)) (lf 3342703)) (node (node (lf 90068884532267569981440010) (lf 7084369471799921393704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906181) (lf 8855365009061525962828) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 104463537258516) (lf 15906676909) (lf 15906676909)) (lf 1008913530458210348))) (node (node (node (lf 900803497552822404) (lf 900803493189894168) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446957) (lf 8855446056262632734764) (lf 62126769446957) (lf 62126769446957)) (node (lf 778263) (lf 1062972118612672548) (lf 778263) (lf 778263)) (node (lf 136905574121688) (lf 8560136023695180660784) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10268893331) (lf 7822320290746845429784) (lf 10268893331) (lf 10268893331)) (node (lf 991273) (lf 9150449851752004452406) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 8560054936911655288840) (lf 1843297) (lf 1843297)) (lf 3326251)) (node (node (lf 88859811120682653817520134) (lf 918839882200645662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117051) (lf 7822320312737077985344) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904835915977) (lf 134149814779916) (lf 136904835915977) (lf 136904835915977)) (lf 3539327)) (node (node (lf 33538124898317) (lf 7527172394363048755240) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 9150666037728258162766) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017742) (lf 93469494558756) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1080963977066709046))))) (node (node (node (node (node (lf 90119) (lf 878307492936286266) (lf 90119) (lf 90119)) (node (lf 59926672416805) (lf 9371864816135868874792) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 9371954912317672259668) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983758) (lf 9002803831672416895012) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1006739467) (lf 1116976278524903448) (lf 1006739467) (lf 1006739467)) (node (lf 106114751766697) (lf 9372062976718496792620) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777875) (lf 14161330214) (lf 1777875) (lf 1777875)) (node (lf 2056427) (lf 127555160834096) (lf 2056427) (lf 2056427))) (node (node (lf 819738705199775878) (lf 7600977376260437671960) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1531963) (lf 9150485880549023481910) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 8560136001704948105224) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 1035927981128999074) (lf 918844280247222302) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 139650863194298) (lf 7600977398250670227520) (lf 139650863194298) (lf 139650863194298)) (node (lf 136904835899561) (lf 6936714440123032567822) (lf 136904835899561) (lf 136904835899561)) (lf 107212584632344))) (node (node (node (lf 872488965) (lf 1080969474624847936) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 6863008545114027376684) (lf 130303739125901) (lf 130303739125901)) (node (lf 999912930287337614) (lf 1004380791624548364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1085498367919587504) (lf 129753378816036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11610988683) (lf 7527046284777389129752) (lf 11610988683) (lf 11610988683)) (node (lf 1089971177395601554) (lf 954868679756480558) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288981) (lf 14161412144) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 9002866895261339729980) (lf 2089087) (lf 2089087))) (node (node (lf 1269909) (lf 9371954879332323426328) (lf 1269909) (lf 1269909)) (node (lf 138001528610995) (lf 8855446061760190873654) (lf 138001528610995) (lf 138001528610995)) (node (lf 8929278100447367282850) (lf 6936642381429482881036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127)) (node (node (lf 2751766537) (lf 1080987063388209182) (lf 2751766537) (lf 2751766537)) (node (lf 117111747322053) (lf 9150593972437638709312) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846266603) (lf 8781505941087655018510) (lf 16846266603) (lf 16846266603)) (lf 94568939094046))) (node (node (node (lf 11074183301) (lf 954875282128011340) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349391) (lf 7600923344060025405484) (lf 26941189349391) (lf 26941189349391)) (node (lf 7584096333) (lf 1004392886386851854) (lf 7584096333) (lf 7584096333)) (node (lf 16443547861) (lf 6936768498711723900970) (lf 16443547861) (lf 16443547861))) (node (node (lf 113259295359110) (lf 1116976278525034520) (lf 113259295359110) (lf 113259295359110)) (node (lf 958501) (lf 1008919572671741998) (lf 958501) (lf 958501)) (node (lf 16711884953) (lf 14161576004) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 1843353) (lf 927836086473162782) (lf 1843353) (lf 1843353)) (node (lf 12685107373) (lf 7822320309438543102010) (lf 12685107373) (lf 12685107373)) (node (lf 16443547845) (lf 7010528436916257636364) (lf 16443547845) (lf 16443547845)) (lf 3211625)) (node (node (lf 792726454291169416) (lf 819747494782418984) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893165191) (lf 8265096218100487585864) (lf 13893165191) (lf 13893165191)) (node (lf 132507057873069) (lf 93468420816916) (lf 132507057873069) (lf 132507057873069)) (lf 92369915854888))) (node (node (node (lf 1122313) (lf 1080987068958376032) (lf 1122313) (lf 1122313)) (node (lf 91276186993368266130636814) (lf 9150503889449974857772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632852) (lf 1004393987374891044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 9002857878166480322602) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 8855274908481676066840) (lf 5704458261) (lf 5704458261)) (node (lf 532535) (lf 7822257256844736544822) (lf 532535) (lf 532535)) (node (lf 1126021966727823514) (lf 81372987424776) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3195173)) (node (node (lf 125905692598437) (lf 1080963973643681822) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148527) (lf 8855392020763685584954) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266164902) (lf 7010609501709550452748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251)) (node (node (lf 1053936882281627786) (lf 7600896320263237877800) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044945627757707400) (lf 9371900864724097204300) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574767) (lf 6494001601647080685604) (lf 69826572574767) (lf 69826572574767)) (lf 102265520603182)))) (node (node (node (node (lf 1335429) (lf 1080971125435793466) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 8855446054063609479208) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756131049668) (lf 9150666047623862812768) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584211049) (lf 8560090981101837107236) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403029131) (lf 7084306412609045069848) (lf 10403029131) (lf 10403029131)) (node (lf 105564995944616) (lf 1008906378532012078) (lf 105564995944616) (lf 105564995944616)) (node (lf 1777815) (lf 950362886877184042) (lf 1777815) (lf 1777815)) (node (lf 17114816699) (lf 7010609522600271380530) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893333) (lf 9150503878454858579992) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115755) (lf 8265060179407863906358) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990885) (lf 7231979435594699227144) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 1384489) (lf 1117002666804314142) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 9150503900445091135552) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789159081) (lf 6936723447322287325198) (lf 132506789159081) (lf 132506789159081)) (lf 878307490654584856))) (node (node (node (lf 2483134469) (lf 1144019869408149568) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 8855256905078282829868) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231113) (lf 950356287794053132) (lf 5302231113) (lf 5302231113)) (node (lf 16577896691) (lf 6567833615037838524454) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 8855211858086892765208) (lf 13758734477) (lf 13758734477)) (node (lf 417813) (lf 1144019866924613678) (lf 417813) (lf 417813)) (node (lf 8120967257) (lf 950367285460631602) (lf 8120967257) (lf 8120967257)) (node (lf 115457101795695841518534718) (lf 8781713131959281877052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684845205) (lf 774711497837576222) (lf 12684845205) (lf 12684845205)) (node (lf 7010609527555859234970) (lf 9372026953419035902006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 6272631652368769122316) (lf 7315693637) (lf 7315693637)) (lf 3539285)) (node (node (lf 7046832169) (lf 1144046255204073502) (lf 7046832169) (lf 7046832169)) (node (lf 125908377247941) (lf 9372062987713613070400) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943819) (lf 6493992585651732906004) (lf 16040943819) (lf 16040943819)) (lf 107214866432030))) (node (node (node (lf 2617319431) (lf 954876381639639118) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994319) (lf 9150449846254446313516) (lf 34637904994319) (lf 34637904994319)) (node (lf 794697) (lf 1071979316391034894) (lf 794697) (lf 794697)) (node (lf 8121147447) (lf 9002803834970951778346) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288457225) (lf 7379517368183718068248) (lf 3288457225) (lf 3288457225)) (node (lf 1499191) (lf 1008922871206674478) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 1099008065611399276) (lf 614427) (lf 614427)) (lf 3326221)) (node (node (lf 303139) (lf 1116987273641295902) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 9371846811632964010042) (lf 1581245) (lf 1581245)) (node (lf 7449944167) (lf 9002776796880513089548) (lf 7449944167) (lf 7449944167)) (lf 3178861)) (node (node (lf 1044931881915941000) (lf 918826688060964904) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7047028805) (lf 9150593976835685220424) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 96766955749396) (lf 16175177957) (lf 16175177957)) (lf 94568939110444))) (node (node (node (lf 79791760605869319544422404) (lf 1117024662070427760) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719405) (lf 8855364991469339918380) (lf 3288719405) (lf 3288719405)) (node (lf 134704470204565) (lf 1004399484933111844) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164312) (lf 8707908131370195288106) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268876933) (lf 7527136356769936703512) (lf 10268876933) (lf 10268876933)) (node (lf 4362526745) (lf 9371783759039157452854) (lf 4362526745) (lf 4362526745)) (node (lf 794719) (lf 8707601867903835865096) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 1026913085091496068) (lf 918836583665713182) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216705583) (lf 9150593969139103825978) (lf 69823216705583) (lf 69823216705583)) (node (lf 108807751488355205487820872) (lf 9002857861673805905932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3416479)) (node (node (lf 26941055131685) (lf 7527136365566029725736) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9150666036628746534988) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 6494019616045590200356) (lf 140203907735787) (lf 140203907735787)) (lf 136352529055790)))) (node (node (node (node (lf 1335431) (lf 900825489529700416) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 9372062974519473537064) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756131000460) (lf 950340894362599432) (lf 129756131000460) (lf 129756131000460)) (node (lf 7584194609) (lf 7010609514903689986084) (lf 7584194609) (lf 7584194609))) (node (node (lf 11476787339) (lf 8855193843688383250456) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863656) (lf 900822184887795758) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1827015) (lf 14966669354) (lf 1827015) (lf 1827015)) (node (lf 16846332093) (lf 103366038880306) (lf 16846332093) (lf 16846332093))) (node (node (lf 14563877001) (lf 9150512885654113337368) (lf 14563877001) (lf 14563877001)) (node (lf 94905178124558541550600218) (lf 7822347328837284118582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 57727112241189) (lf 1008918473160097822) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 8855365002464456196160) (lf 565315) (lf 565315)) (node (lf 8855486620552901755048) (lf 6936768483318561112078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 927848735823216664))) (node (node (node (lf 4630814725) (lf 954873083104755784) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 7379535393577343860780) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583948873) (lf 1004406080392364044) (lf 7583948873) (lf 7583948873)) (node (lf 9224480056519836713138) (lf 8560090982201348735014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301854223) (lf 837753097467314200) (lf 5301854223) (lf 5301854223)) (node (lf 7852236851) (lf 1117002666804314158) (lf 7852236851) (lf 7852236851)) (node (lf 14564368585) (lf 1062965523153518652) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443547838) (lf 8560172060188781084734) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12684796045) (lf 1008898681950502942) (lf 12684796045) (lf 12684796045)) (node (lf 9224218816401005428890) (lf 7600923351756606799930) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6778560549) (lf 7010501415318493364236) (lf 6778560549) (lf 6778560549)) (lf 3375457)) (node (node (lf 128104447402149) (lf 6862963506918730334248) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 8855355999663247949896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 9002749779680795328532) (lf 1941613) (lf 1941613)) (lf 113262784528414))) (node (node (node (lf 11208302727) (lf 1117005968225271886) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 7822320301741961707564) (lf 61026049810471) (lf 61026049810471)) (node (lf 1745107) (lf 950356288330924052) (lf 1745107) (lf 1745107)) (node (lf 16712130803) (lf 8560090984400371990570) (lf 16712130803) (lf 16712130803))) (node (node (lf 106505) (lf 8855256894083166552088) (lf 106505) (lf 106505)) (node (lf 105015642841239) (lf 1080987063388209198) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056415) (lf 15973736558) (lf 2056415) (lf 2056415)) (lf 3424537)) (node (node (lf 1351843) (lf 105557411610654) (lf 1351843) (lf 1351843)) (node (lf 35738356244527) (lf 9150503897146556252218) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577798375) (lf 7231916387398939181068) (lf 16577798375) (lf 16577798375)) (lf 3342701)) (node (node (lf 90068884532267570048622626) (lf 1116985074618056744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128106595147973) (lf 9372062992111659581512) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177901) (lf 8781496937186935144468) (lf 16175177901) (lf 16175177901)) (lf 918828892922937388))) (node (node (node (lf 92919001325701) (lf 819738698689265688) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703087) (lf 8855392013067104190508) (lf 7583703087) (lf 7583703087)) (node (lf 1098995421161226388) (lf 1004407181514620964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905708437720) (lf 8707664940288851722288) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954846693886673028) (lf 9371810764144247308312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 532505) (lf 7822284278442500816950) (lf 532505) (lf 532505)) (node (lf 1843423) (lf 6494019600652427411464) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 88858040197222780681601030) (lf 1116994970222805022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672799) (lf 9372062984415078187066) (lf 69823216672799) (lf 69823216672799)) (node (lf 136905372803303) (lf 8707908114877520871436) (lf 136905372803303) (lf 136905372803303)) (lf 3441023)) (node (node (lf 33538124898341) (lf 8855301938875533361192) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 9371900865823608832078) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735759) (lf 8560054952304818077732) (lf 140203907735759) (lf 140203907735759)) (lf 954863187500105782)))) (node (node (node (node (lf 1597579) (lf 927848738507571264) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 1008900880973807660) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 950362884595482632) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074417) (lf 9002857874867945439268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7453250302387237781643) (lf 6715389545532692463640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 1144016568389681198) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 1044957720908464176) (lf 1630359) (lf 1630359)) (node (lf 16779215036) (lf 104465550524466) (lf 16779215036) (lf 16779215036))) (node (node (lf 1269899) (lf 9150539907251877609496) (lf 1269899) (lf 1269899)) (node (lf 103916399648923) (lf 8265096208204882935862) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 78074720927756) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 57727112241161) (lf 1117005965339246622) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 7010609502809062080526) (lf 7449976939) (lf 7449976939)) (lf 1080971123154092056))) (node (node (node (lf 13221568645) (lf 1080973872671359048) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 9150422824656682041388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 925775) (lf 1062972117002059788) (lf 925775) (lf 925775)) (node (lf 136905641320661) (lf 103365233573926) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113259295359110) (lf 927825091356901400) (lf 113259295359110) (lf 113259295359110)) (node (lf 499749) (lf 1008918473160097838) (lf 499749) (lf 499749)) (node (lf 16711950553) (lf 14161510460) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 134153572876356) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777399822) (lf 837764092583575582) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094124077) (lf 9150449853951027707962) (lf 4094124077) (lf 4094124077)) (node (lf 15638241445) (lf 6936723446222775697420) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 97318121808009) (lf 8264916056523206393896) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 8265069196502723313736) (lf 13893181639) (lf 13893181639)) (node (lf 13429720636300764741676) (lf 6494019607249497178132) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 136352529055774))) (node (node (node (lf 13355835527) (lf 1117009266760155220) (lf 13355835527) (lf 13355835527)) (node (lf 34637770711055) (lf 9371846803936382615596) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 950367283447365652) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 7231970447087142141994) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013707411) (lf 7527109335172172431384) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 1144046255204073518) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 7231754255613330292744) (lf 1728667) (lf 1728667)) (lf 3473695)) (node (node (lf 1351717) (lf 139646432821278) (lf 1351717) (lf 1351717)) (node (lf 35738356211743) (lf 8855364999165921312826) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911047) (lf 6936777489418304241676) (lf 16040911047) (lf 16040911047)) (lf 3482023)) (node (node (lf 102815948431499) (lf 8264961092519480180776) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 9150512914241415659596) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 107762072190996) (lf 15906480301) (lf 15906480301)) (lf 1080958479508570156))) (node (node (node (lf 900812293645844612) (lf 918817891967811608) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703085) (lf 9150593961442522431532) (lf 7583703085) (lf 7583703085)) (node (lf 974919) (lf 14161313828) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 8707709976285125509168) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 8265042148516679974936) (lf 10268893319) (lf 10268893319)) (node (lf 991257) (lf 9371810780636921724982) (lf 991257) (lf 991257)) (node (lf 1585320401457348696) (lf 8707628889501600137224) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359023)) (node (node (lf 100616656707719) (lf 927847081589604382) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117047) (lf 8265042170506912530496) (lf 140200686117047) (lf 140200686117047)) (node (lf 136904835915945) (lf 6567707501054132387854) (lf 136904835915945) (lf 136904835915945)) (lf 89620398456856)) (node (node (lf 59927477723179) (lf 8265042157312772997160) (lf 59927477723179) (lf 59927477723179)) (node (lf 7315497029) (lf 9372026966613175435342) (lf 7315497029) (lf 7315497029)) (node (lf 1144046262788374758) (lf 6567833613938326896676) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1080971125167358006))))) (node (node (node (node (node (lf 1106053) (lf 927848738104918074) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 8855364989270316662824) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 9150666041026793046100) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 96768029491236) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 1143997876691779608) (lf 2885787659) (lf 2885787659)) (node (lf 132503030833321) (lf 837769590141796398) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827033) (lf 14966636582) (lf 1827033) (lf 1827033)) (node (lf 2056379) (lf 129754184122416) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 7822338305145354944536) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 9371846809433940754486) (lf 34638710399027) (lf 34638710399027)) (node (lf 106994141370981130044981282) (lf 8707709954294892953608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 1035920284480454790) (lf 927851479636181022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 139650863194294) (lf 7822338327135587500096) (lf 139650863194294) (lf 139650863194294)) (node (lf 128108474212521) (lf 7010501416418004992014) (lf 128108474212521) (lf 128108474212521)) (lf 837759151089598488))) (node (node (node (lf 2483101701) (lf 1080971125838446656) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 7084369473998944649260) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770998050958) (lf 950340894631034892) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507124990128) (lf 134151425392676) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13758472331) (lf 7600833261072361553944) (lf 13758472331) (lf 13758472331)) (node (lf 1089973376418857106) (lf 1008911876090232878) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385289) (lf 14966718512) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 104466221613116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269901) (lf 9150666008041444212760) (lf 1269901) (lf 1269901)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (lf 3375445)) (node (node (lf 7046766629) (lf 1117015860944044062) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 9371954901322555981888) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 127552879132686) (lf 15906726091) (lf 15906726091)) (lf 107213926793246))) (node (node (node (lf 13221666949) (lf 954875284275494988) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060971) (lf 7822284272944942678060) (lf 61026184060971) (lf 61026184060971)) (node (lf 794701) (lf 950356287928270862) (lf 794701) (lf 794701)) (node (lf 1117027414004498644) (lf 7231916403891613597738) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1006739465) (lf 1143997876691910680) (lf 1006739465) (lf 1006739465)) (node (lf 958485) (lf 1080977167783411758) (lf 958485) (lf 958485)) (node (lf 1007709) (lf 1062977069569114216) (lf 1007709) (lf 1007709)) (lf 3178765)) (node (node (lf 1843393) (lf 954857684640038942) (lf 1843393) (lf 1843393)) (node (lf 12685107373) (lf 8265042167208377647162) (lf 12685107373) (lf 12685107373)) (node (lf 16443547813) (lf 7231889365801174908940) (lf 16443547813) (lf 16443547813)) (lf 3228009)) (node (node (lf 1044931881915957412) (lf 837761893560336424) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503777927) (lf 8855392028460266979400) (lf 15503777927) (lf 15503777927)) (node (lf 15906726093) (lf 6567833605142233874452) (lf 15906726093) (lf 15906726093)) (lf 819747502097350696))) (node (node (node (lf 2751668233) (lf 1117015863829921888) (lf 2751668233) (lf 2751668233)) (node (lf 91277957943850287122169870) (lf 9371864818334892130348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974708232082422267924) (lf 950352990869733412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9372063017957968363702) (lf 103365502009386) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10268876947) (lf 9150422813661565763608) (lf 10268876947) (lf 10268876947)) (node (lf 450601) (lf 8264979114614571089974) (lf 450601) (lf 450601)) (node (lf 6510321749) (lf 6272631650169745866760) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 774711505958748292) (lf 1116992771199516702) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148511) (lf 9150539925943575281722) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 7231970430594467725324) (lf 1908841) (lf 1908841)) (lf 3506553)) (node (node (lf 8633913990596238000266) (lf 8855274917277769089064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 8855446073854818779212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856700463) (lf 6567788577942053109796) (lf 62129856700463) (lf 62129856700463)) (lf 105564055535662)))) (node (node (node (node (lf 1597573) (lf 1116994973108994106) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 9371954888128416448552) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713499443340) (lf 9372026976508780085344) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856913457) (lf 8781451909986754379812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476770955) (lf 7379454317788934766616) (lf 11476770955) (lf 11476770955)) (node (lf 131953275011240) (lf 1080963973643681838) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728711) (lf 1004406082405629994) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 8560136024794692288562) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893321) (lf 9371864807339775852568) (lf 10268893321) (lf 10268893321)) (node (lf 94902964506261946789871642) (lf 8855355989767643299894) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 8560145008904202862600) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 26940786663461) (lf 1144024264971190302) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575613) (lf 9371864829330008408128) (lf 12953575613) (lf 12953575613)) (node (lf 136904835670185) (lf 91268994875406) (lf 136904835670185) (lf 136904835670185)) (lf 900809545872900120))) (node (node (node (lf 4630618117) (lf 918844288233209928) (lf 4630618117) (lf 4630618117)) (node (lf 130304812916909) (lf 9150404810258172526636) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510207053) (lf 1004399483322499084) (lf 6510207053) (lf 6510207053)) (node (lf 16846332147) (lf 8560081975002093977638) (lf 16846332147) (lf 16846332147))) (node (node (lf 918828891447050372) (lf 9150359763266782461976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 958515) (lf 918844280247222318) (lf 958515) (lf 958515)) (node (lf 6510288921) (lf 1044951123972915250) (lf 6510288921) (lf 6510288921)) (node (lf 140204578824383) (lf 129754989428796) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1220749) (lf 92362064068638) (lf 1220749) (lf 1220749)) (node (lf 9224227824150620029098) (lf 9372062982216054931510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 6493992581253686394892) (lf 7315693605) (lf 7315693605)) (lf 3424599)) (node (node (lf 7046766601) (lf 1144050653250650142) (lf 7046766601) (lf 7046766601)) (node (lf 117111747289221) (lf 7600977402648716738632) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943787) (lf 6567779561946705330196) (lf 16040943787) (lf 16040943787)) (lf 105564055535646))) (node (node (node (lf 2617368583) (lf 954876383787122766) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 9371810775139363586092) (lf 61026184060943) (lf 61026184060943)) (node (lf 925769) (lf 1098994317085540366) (lf 925769) (lf 925769)) (node (lf 8523800691) (lf 96768432144426) (lf 8523800691) (lf 8523800691))) (node (node (lf 122889) (lf 7527091320773662916632) (lf 122889) (lf 122889)) (node (lf 3691405351) (lf 1080980466318344238) (lf 3691405351) (lf 3691405351)) (node (lf 1007643) (lf 15839420524) (lf 1007643) (lf 1007643)) (lf 3375377)) (node (node (lf 319523) (lf 1144008871808172062) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 7822338323837052616762) (lf 1548461) (lf 1548461)) (node (lf 7047274535) (lf 93467883945996) (lf 7047274535) (lf 7047274535)) (lf 3195245)) (node (node (lf 1400875) (lf 927833887449923624) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 9371954905720602493000) (lf 4899512329) (lf 4899512329)) (node (lf 132507057823949) (lf 9002812830075578630164) (lf 132507057823949) (lf 132507057823949)) (lf 819749701120606252))) (node (node (node (lf 92919001325703) (lf 756688302966554648) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719401) (lf 9150512896649229615148) (lf 3288719401) (lf 3288719401)) (node (lf 1098997070630109380) (lf 950362886474530852) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238745) (lf 129753781469226) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295441557) (lf 7600923333064909127704) (lf 14295441557) (lf 14295441557)) (node (lf 8120705079) (lf 7379562420672666271798) (lf 8120705079) (lf 8120705079)) (node (lf 778319) (lf 6494001586253917896712) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 1026915284114751620) (lf 954865381221548062) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216705567) (lf 9371954898024021098554) (lf 69823216705567) (lf 69823216705567)) (node (lf 108807751488355205487820840) (lf 103363488743436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359103)) (node (node (lf 33538393350187) (lf 7600923341861002149928) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214411) (lf 9372062994310682837068) (lf 13893214411) (lf 13893214411)) (node (lf 132507192090831) (lf 6567806592340562624548) (lf 132507192090831) (lf 132507192090831)) (lf 837769597188259894)))) (node (node (node (node (lf 1597575) (lf 900827140743299136) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 819749693805674540) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1004392885984198664) (lf 1695823) (lf 1695823)) (node (lf 7584161841) (lf 8560136017098110894116) (lf 7584161841) (lf 7584161841))) (node (node (lf 13624270987) (lf 9150341748868272947224) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1008908577555300398) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 950362887279837232) (lf 2023647) (lf 2023647)) (node (lf 16846266557) (lf 7231979458684443410482) (lf 16846266557) (lf 16846266557))) (node (node (lf 972861642219094152) (lf 9371873814539030609944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559987) (lf 8855364996966898057270) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892547) (lf 8707908112678497615880) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 3288670247) (lf 1080976068271767582) (lf 3288670247) (lf 3288670247)) (node (lf 1614019) (lf 9150512907644345892928) (lf 1614019) (lf 1614019)) (node (lf 9150634525732254580904) (lf 8781442890692871716878) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 1008895936929988632))) (node (node (node (lf 9463472261) (lf 954873085252239432) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 7822257251347178405932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 647241) (lf 950363984375562252) (lf 647241) (lf 647241)) (node (lf 2007157) (lf 7010609516003201613862) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 864774695634190360) (lf 5301985295) (lf 5301985295)) (node (lf 3422855189) (lf 1144024264971190318) (lf 3422855189) (lf 3422855189)) (node (lf 16711885013) (lf 1062972120223285308) (lf 16711885013) (lf 16711885013)) (node (lf 1148555359906676926) (lf 107764890763326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 103364428988556) (lf 1116985074618007582) (lf 103364428988556) (lf 103364428988556)) (node (lf 1548349) (lf 7822284280641524072506) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3408225)) (node (node (lf 97318121824393) (lf 7084324435803647606824) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 9150503904843137646664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722466349) (lf 90169885884436) (lf 62129722466349) (lf 62129722466349)) (lf 123158389325854))) (node (node (node (lf 13355786375) (lf 1117005970372755534) (lf 13355786375) (lf 13355786375)) (node (lf 34637770743823) (lf 8265042159511796252716) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728707) (lf 1004399483859370004) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 8707664936990316838954) (lf 17114800375) (lf 17114800375))) (node (node (lf 401421) (lf 9150404799263056248856) (lf 401421) (lf 401421)) (node (lf 135802505322675) (lf 1117015860944044078) (lf 135802505322675) (lf 135802505322675)) (node (lf 1826971) (lf 16376291444) (lf 1826971) (lf 1826971)) (lf 3359007)) (node (node (lf 1368227) (lf 109955994992670) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 9371864826031473524794) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257863) (lf 8707655913298387664908) (lf 15638257863) (lf 15638257863)) (lf 3162479)) (node (node (lf 90068884478223274941366282) (lf 1144006672784932904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 7822347340931912024140) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 9002857866071852417044) (lf 132507057627309) (lf 132507057627309)) (lf 918841537910636588))) (node (node (node (lf 110512261243017) (lf 837753097467183128) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 9150539918246993887276) (lf 3288703017) (lf 3288703017)) (node (lf 974937) (lf 1044957720103157796) (lf 974937) (lf 974937)) (node (lf 1121531563521933528) (lf 97868346441776) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080579607) (lf 7527172385566955733016) (lf 2080579607) (lf 2080579607)) (node (lf 991297) (lf 8265006136212335362102) (lf 991297) (lf 991297)) (node (lf 1827023) (lf 6936741458422261956616) (lf 1827023) (lf 1827023)) (lf 3195179)) (node (node (lf 88859811120685952419553314) (lf 1144016568389681182) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216607263) (lf 7527172407557188288576) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873)) (lf 3473791)) (node (node (lf 24741897609229) (lf 9150449844055423057960) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 8855446074954330406990) (lf 13893197963) (lf 13893197963)) (node (lf 140203773485263) (lf 8707628904894762926116) (lf 140203773485263) (lf 140203773485263)) (lf 1008906383028650038)))) (node (node (node (node (lf 1335443) (lf 954868685058244672) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1080958476085477420) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 1044957718224109576) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057856689) (lf 103365099356196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155085) (lf 6862963498122637312024) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 900825483422728238) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023575) (lf 1062965522348212272) (lf 2023575) (lf 2023575)) (node (lf 16779149500) (lf 129754318340146) (lf 16779149500) (lf 16779149500))) (node (node (lf 1532059) (lf 9371900836136794882072) (lf 1532059) (lf 1532059)) (node (lf 138001394393267) (lf 8855392018564662329398) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 6051198665889813790732) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 3288670245) (lf 1008922871206674462) (lf 3288670245) (lf 3288670245)) (node (lf 46734412161093) (lf 9150539929242110165056) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 8707709957593427836942) (lf 7315742763) (lf 7315742763)) (lf 1116999920173121560))) (node (node (node (lf 10000375941) (lf 1117002669690388552) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 9371783753541599313964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510190665) (lf 1098994316951322636) (lf 6510190665) (lf 6510190665)) (node (lf 16443662549) (lf 8560145025396877279270) (lf 16443662549) (lf 16443662549))) (node (node (lf 113259295359110) (lf 954846689523777560) (lf 113259295359110) (lf 113259295359110)) (node (lf 499733) (lf 1117004865827602478) (lf 499733) (lf 499733)) (node (lf 15101272217) (lf 14966816828) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 130857453863016) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777367054) (lf 864785690750451742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575917) (lf 9371810782835944980538) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 6494019602851450667020) (lf 16443613413) (lf 16443613413)) (lf 3539297)) (node (node (lf 128104984289445) (lf 8855211866882985787432) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 8855365006862502707272) (lf 15503794375) (lf 15503794375)) (node (lf 13429734148748914294828) (lf 6936741465019331723284) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 139648916504606))) (node (node (node (lf 11208417415) (lf 1117009268907638868) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585063) (lf 7822338316140471222316) (lf 61027123585063) (lf 61027123585063)) (node (lf 64327135043605) (lf 1044951121959649300) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8560136020396645777450) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 7600896311467144855576) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 1144050653250650158) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 8781280757807751200776) (lf 2056395) (lf 2056395)) (lf 3490079)) (node (node (lf 3020234789) (lf 837769590141796382) (lf 3020234789) (lf 3020234789)) (node (lf 35738356146207) (lf 9150512904345811009594) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040911015) (lf 7010564465713276665868) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 129205167038635) (lf 9150404808059149271080) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 8265096220299510841420) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 127553281785876) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080971124496269356))) (node (node (node (lf 900812294652502150) (lf 927825091356770328) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477609) (lf 9371954890327439704108) (lf 4362477609) (lf 4362477609)) (node (lf 581655) (lf 14966620196) (lf 581655) (lf 581655)) (node (lf 8523833403) (lf 9002857881465015205936) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282175639) (lf 8855337958876459368472) (lf 12282175639) (lf 12282175639)) (node (lf 8120705065) (lf 7527172402059630149686) (lf 8120705065) (lf 8120705065)) (node (lf 15101313240) (lf 6936768480020026228744) (lf 15101313240) (lf 15101313240)) (lf 3408175)) (node (node (lf 127005875314855) (lf 1008911876090232862) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866551) (lf 8855337980866691924032) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108608430249) (lf 6936642382528994508814) (lf 128108608430249) (lf 128108608430249)) (lf 107212584501272)) (node (node (lf 59926403964941) (lf 9371846801737359360040) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167947789) (lf 9372062995410194464846) (lf 5167947789) (lf 5167947789)) (node (lf 1080995317913796814) (lf 6936768495413189017636) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1116992774085738550))))))
set_option maxRecDepth 524288 in
private def p26272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2431a4fe38dbe3f8c1c64ff988aa11ca7f7c3a508dd128e2768ecf09fa26ec25184af08aa3fba7fbc0f91f953fd63898fb502793fce22a846e9fe31cf439d4fef91123fb6077847281030374150407f80fe001c04049b9897a13044de844d13713f363408fcc9f7316047dc4fcd8cae13e406486b30d3619d433984c10ebf154c29b875e937f131433a47c388f213f2064cfcd111205144de80c908a226fa3e0c45301ca1192064c0c913861f043e18fe98cae13e431d86410d023fa27f5c6810d693fa63598fe58bda17c429240c9819226d43218fe513753f9e2f286a89f7b129422980f701ca04ec7de84649fcb24b433f836f02323f1c4de84e7094a3f062788fc09fc31dc439a4fc7828e05144db82f5111105a627881689f8313f439a877102d31b5c3b78fc081933f344448fc7136e0b944d980ff0cb61f0432081690d0e190c4dd8fe1098a032431b87c3023e05144de8fc901c60b0c15f82ad022e04dc6388c6f1c1200dc04684a10536015c0114fcd9f8e3f327f1c73d0e253f86273814513793f1e0a188890c8626ec0a389bd0c6e3f1a7efc4c10b1219e27eec7710edd3f6e3438fd98ba61a7a7ebc7351d9d3f5615f810a9fa713c432983750d4d0326064864313753f4625784fc9f9f03b40738022819303244964729877a0fa2064c133069a26dc22983370c6e1f042798fcf111205144de84e7094a3b3c1a486410e6a1cdc39d89b502d21dc43b6873d06ae046436b87290e2604f4232838d0586032469d4fcf869a3f3617a89b69f8f12ac22984e71f8d3f2e2798357023204ea7e3c0e51f8d1cae3b2872a9f93114c2528fc788ca3f1677a8ece9f871db43b946d38e521db43694fc1827612043534fbf8d1a195c27c837b0d693ef6394876d0db13eee2a986b29f73195c27c85750a4a1a2c2f686b29f6f18ec32085249f6b1cf436f4fb38ee21c420b0c03502c13ec625a84709f5f0e942384563811e3c922b0c5630ac212827d6c5af0bf93eae34686630d693ea628f851300aa061a7d3c5370b253e9629b85de9f4711b43234fa18b52023c11281e69f1b0b442a88f8c9ee715647b94f9f813213927cec4c109413e6e2d481e29f33187c29b85590372164a3aac15b0ea93e5e2d1823c9f2b168412d808903ad3e4e2ac81b91ec13c26244848b1e113e46044825303ad3e3e32d84c10b1e19da7c6c14d0322097c0bb4f8b812a07927c4c6f50dc53e1e0ad863105491c7e399871e9f0b1bb43714f83881213927c0c40709c93dfe2cf85bc9efb15542924f7b8432079a7bcc3c100453dde04380a29dff12d4250475f8c32165233dc0471dfd19ce339848b0cf51d1e3af87469eeb048c09080229ee7016c0c54f718d5e17f27b7c6f90d7a3c827b6c5b109c914c63af875087730e5c20583b887470e54298845f07453b260aa8ec8880b10142724f6b89be10420b6c1550a7a05b27b4c5431ecf05540b64f65872e0ee27b1c06109413d8602d81869ebf151c7aec15502d13c9e0aa8f268eab037479845bf8b7e1afe35f87548ddb1da437646f182aa01242a4816c8d7b1af43784f5b8b4a169c2724f59873613927abc5250046060429280230cca3d5608182e09ea70f1c011416f82aa151c318816f00160a927a8c6ef0def1dac37b4f41836205547a8816b0a12142c7a04f51800e00240c3851303c93d3e2d481e49e9b0554004816e9e97047c1984f4982aa05ba7a3c397009215241da4f45872e01242a483b69e87055429e81688deb1da437a4f41830e00440f24f3f87e6104279ecef7026d3cee05187530d971ccc3654f39896a11ca79bc6c91e6b1d7c38e4f338026006405d4f318c620a9a797c08703fe028a0b3c15502cd3cb60aa80490a9205aa795c7510dcf1d7c3734f298b66026c0f34f278a8e18c4153800b02dd3c962d781e49e471bd43b4874c9e430544027825302f13c7e3b886d68187150434d40c1818200440614f1d8c62191a78ccf191e3a2ed42188bbe9e3b112421e8bae9e37056c08d811f054d3c662278443086e2f6a78bc04d0a9e05e278acb811e270bd44804f118b2206fc29b823c9e1f121c242811d1e1b026c2724f0b890e1214049809709c93c2627a86b309be108a2cdc017000e15141db45998b3614242cc4f07850609c44614f0584ea09b45254ef189ea115425984a09ddf13d477843db89ee3bba1eac3db07aa128261cc5af0bfd30de61b8c3909413c0e2d881e48bf716b42fd4f01866a0fae348868f0a490f961f5848907c93bfe1cb846d0a8a0ee277ec1550a9205ba2d6c5ad0b56139277dc3f509ca16ac2154ef98986045a439c873016e21fa77bc11b023a008a77ac7370e4b1db439446c18d821c9223dc48108f61a9a779c4f7077a3bc61f784249ddf0ef42144eed8d1a1ada775c4f509fd3ba634386a09dcf0fbc2064ee58d1a18cc1534cef99de066c68046038b5e07a2300c6030a261802771c66307093b8627981190cfe04f476fc6a71dbb1b7c39e8778865f07840f2811f0b6216cc2724321864202640f3432d865e138c19645b98b3e16e276dc54d0b4217aa76cc5390b213b5e2e385d90a493b562e485db0a493b4e24d848b1da301dc1f34ecf89da129427384fc9d9b3b3417a82e915f53b3647982e511ad3b2e07c813a811b023404884e49d9301140b74ec781ba0a92762c14d02c1) (q (ReplayFast.packedGroup 6 0x192c278506b8b5a107c1fc5069877a1092832c63720c9419e1f9840e8a0f15bc2838744a0cb0e74230410182060402831c4bd1dd5418678f873509f91a5e34b84e4a0bf118c82ec7250e6e13f282dc5450769400e1f784229fdb19fc1b382da9f931a0435b46d38da6042a7aac17d1ea93bf60248efc9f7b17d47cdc6810d653e4681d86b29ef7011c1da4f178bca0dcc3554f118c863fca782c6d51fd93bee1de83e09dc300e401e84708ee3040c3b6c0570941040608080228b333c442cc43a988aa0ea23b5c4e71f791da627690028e7713b439d432f82b20cba237c11908dd1d962738fc88ec713dc77d475b80823bf23abc36f1dc1058629a81608e9f055c7cd474b82b23e6a38bc1591ef51ab60a78f908d4f09c478244f3833a3c5a09ec4f3027905d60a7817482f3053c0bc4177829e05da0ebc15103ad074e0a881d283b305440ec41d582a207520edc15103b50e861ca83a088cf114c233446588a61192230c45308c111a6229846889e313c4353414189e6050209cc4f3027104fe279813e8d5313c435444ef89e21ab220dc4ef08351c3638b870c8a0f1dac283471b8ed61c6a372c76b0dc91d063b5874e89071d9424147338eca1d8a268c76d09a11c163b887048dfb1dc437e470f8e1e1d6a398c70f0e951c8638787208d871ccc361472f8ed21d5a283c7410a0d134639884d089071cbc24150598c961cf633f81190e79415e2a7817b829e05ea82ac0f9027713cc09d50538646078c28d81e11f77006415346ab89e21aaa7d8c4f91f753b7e2628ede8103056c04043a388aa3ec2019c03307453dce0ab8f729f2b05447ca4f8b82b23e2a7b0c1571ec1158e0ac8562a0a3151c78e4f3182b63cc2827c55f18713c0e0ac8f029ddb13e47764ee582b63b92301c1590c050ec61cb83b0876f0e5c1db463588b218d2190c1590641038622d80e082d705540b5418982ae06220c5c157031507860ac81e0830f055c0c3418582ae06120c1c157030511d622a847488e3115423843f987360fe21d9c39707650ed61cb83b4884b13dc21243c987320f220f4c15903d1078e0ac81e283cf05640f341e582b20792213c4f7084d108e27b8422885313dc214442b89ee10aa35dc4f90d751ace27c86b28d6f13e435b42a782b60a9a152c15b05490a860ad82a08547056c1514ec782b63b1a35ac4f90d691ae627c86b893631a044d84ffb8cba3fea7d0c1591f413e4e0ab8f929e5305647944f41842a3d02806c6750ce626f432a900ca09b190c33a4ff589f23fd2825c3bf0941412600980f4a08f40b44e083b4a08b0fbc2085043898241062c48670a07f1a0434e503d806e01e24d9c4550c8a26ca7ddc6611f7540ee322863f1fc940e62e09016a06f10ec522471da0321b62298c5310e3940d607f8116a06705cc71e44fd89da13f2818c4f301ee04ea817c711071940b634286830a4940ae27186a0a05317342e085249f8719fc27883690ca61a9a383cfc30e0d3f067e0847908ee0b6a76fc65b0cf111be256867f06de3f02231c45308c50ea62378edf0752177a813c5a3202d11ce25b8472a04b18642ef50238cf2155c25050138cae19d27e8c4f31fa13ffe19681231e4b05647924ff788aa404a765c4f306ea3b2a7d5c4f91f553fd621d8447148a3fdc5214fef81fe289a7e3c3bd1ffd3d3e0ac8f4e9f5f19c47fd8fb888e711542394edf88aa3fba677c4551f5d270e246849f0ce927062e9869a937b19642ba867093670ea423749b189f2195c35a44738c8611ca3aece2f035e33ba380c75d0e0124b6279827101663fd41c6488989ea3eaa064cfc701911cf61b782db89e23b7a064c2db136603244e186df86fa4072064c9bd0192270425682db0c9624b40a1888901ee26c436bc4ed06ee02cc36b813f0ee21b7c39a873d09fa1de426386a6a04318dc351501f87de13924dbc0e900451dbe05581368daf1b5c3b7813b099e1a9a16dc9b701920bdc4e042d985b2127c16d4edf9dbe04ea80ec6631fd713e47f54fab86fe3eaa80dcfb307193ce622a8f38a0331db4383500b88a60e7c23049b3a01603244e089b302860bc444450178cba19842924fd3899e3f4a80ac45501de404e25c8472a01726dc4d980c9201513fe27a84bb09fd404627386391f911c5638b87148eef1ddc391c75d0e45402e17789c09fef17d41de83ef08453fb6072810a9fcf13c41bb8fe69f9b13ec0a449bb88b213924dcc5590b2926d622a8fec82d3023401140c9819205a44d9865b137219d20b4c169125a051c4de8fcd2016270a251c6830d3905a606489b702d226f425e86750cb626cc7fb892c82d326dc06489b51f9a270c064867f06b224b42518119136605a432d87710cea1cd425b8ecf1375403e32d8674a01b16043e18524a00b0d0c80247c38b821a1434d473b8e221c4c3b8873d0dae1cec3e1813a9fa33f4407b873f02761b8638b86e0a0170dd425142cb8596384a36ac7650da9402632c90018caa1492251cfcd138613c406490011fa61dbc3bc87710e7a1cd436f84a309923b2a7fbcfcd138603247fb89b5a00e26d27fbc67f1fee3b747e950078d0e0d2434e50058d0e1a72801c7110e261dc439e86d70e7604ec26484fca0033f344e184f10192133c2638ecb1fc2128a7d9cfb30edd3ffe2fa84229fc33f8436b4ffd8d161a242924ffb88b2) (ReplayFast.packedGroup 6 0x294627f85d321123f6251ac65b1fbd28b62e9840c8fbf0de488547c1898216241f0476b86ee179488290308daf002403d46d38bca1aaa276c379072511be29b86a2877722840a390e1114243441dd86df09da11bc455894914fe29f407b864b0da643d2237c6df0dae22a443888b1115e139c23786d3113d1b5e36f86d7128e29e453b80f70da6416451b46d78dbe1b4c36b894d129e24f4325867f1d9e1cd47ee90e28daf1dac7f080f70dbe1b5c872476b9fc21b7c51f811920620dac51146d3869a047c3438379200e1a7c198853f1e3913b61dd86df21a2196c2768a7b115629cc4a48a7f1fbe1f0407b8a57147201a478244ed8776196c27688ad1fbe113445144ed8776196c36f90d109da251c53c8a7501ee3f7c3e08a55146e01a4851811906de19fc36c86db20321b54085c10b1faa0ab418944ed8cb60d343698fdf0f8213b4226894089db196c7ef84ed0dbe11342238a3514ba294408c836f0ba640843b547c18cb60d3408f868706f21a7c19983930b82187c0f28f0f0cf11b4e27384ed0cb61b7c4a58a8301ee1b4c51d811906de113452c84c10cea18dc3b546d38cb60d3408f868706f2401c34f83330c6e16a407287df0da601a452c43bba1a21f0486f83bb115221c444e848311610eee88183bb145a3b3c39a8f1f05fa43aa516d10f0d0e047c1a68a2d1fb2401c76787351e3e29b419886311d9529b61a880f7027e02cc51082f1142d297e04781e4945b2a0c51684839d9e114e7e98734877743fc52f838914be0eec07b84e7069a114c24144d180aa40f2241c6a30726187c33944538c6e0e4c14580c900ce41921f6c447089a29421ddc0f709ce114c2768a83145a28ec329867f06ea428c08c86d90db63ed426884830ef20fb41dd84ef087617842118a6c94bf297c803863b069a1a1c34f811f1fb21704765833503ca002400c808f01ea04da765cec7054a04dc00c800b015d297e1748a2c8f830d3434087c1115622b47ec844711491f0676587c114560bac53e47c18d020d343e08a751fb2111c52f47c1a2123b2c86d834d0d021a7c29f863721a2191c2918521204e0d443e0910f929a4406178893a8f83139c88087c10db1440607b9100a21b00f47b25109a1b60d34340869f0a7e13e408f837b1dda0ccc7f585a302b212447ac90169d97436c1a686810d3e195c35985a30fbe44243ed8a7b0fb23fa23efc4c11fbe19e43ee87df1d95442e1458392a1ef0ddc87b5109889a10ec52c85f514a5441e2fa8422946b28d42268a389fc33f8476750e19142051c87051059dba1aaa870d0e108a2113c52b4f05a1463c1436d510385d228a2880d031027e04640598a18a1ff0ba449d50fd9e3e42aa87dc5530a721492847c36d211d43e61b890f7816604fa870d0e108a222ac26090eca1eb1cf451c50f389ca0ccc878c5b301360792877c36b027943ae4a68a2f147a04641b39030a1c322848708451115629fc4a482e9145643ac51c90a30cfe3ed43bc8fe7143943ae1a687d90fb6047c3438379066643ac876c2fd14f943ae32d869d0d3e19e42d48ecb8af63eda3bac7751d9543a608c836f0cfe3f02873c0411e914396542894d214628f2871c4f106da24e236bc64b21461b5c50c45878afe161c29250e18dbe114486fc8ab21bb0ba45155027a1b60d34340869f0a7e3fac81386b6a1b71a041a6869ca1b314fc32347c18e4a1f0286ac00921a9435e3468330a1ab029c79e50d38b1e19e2851c1192145434686888a9095e29ca868c4ab094a22aa867c7210dd543362c58672a19717e42fb8524a19315041da4fef879212827f6c0f91fd924fe1ce8412914324fc0a288a0949b3c7c09e4a498a8a0ec2520c0b31b3128ce7f884fc927f292449f844d148124fe51980c9127e228407784731fde2932519c93f114203bc2398a32a18f1a3435d50c589360fa2861c3bd08453fbe03b88a105d63fbc77c50c180de03f452250bf8bea1aca81cc5cd207142f602183b2a177138420850b980860ede2a283b6a16f131485ac58b0cf1417682e8464a1670edc2a08410a163016c0c5493f927e29042268a48a15f427435050ad86fe1aea81bc6570cf13fd63408f3f8cae1aca527c29d0c69292e244849d022d291e2c28524948b131408b4a278a923d9249fca4b1492289c49f4a438ba6029c79f4a27914201dc0648a2714670bec5264a279142162476f82e7144d24fe49f8447148524fe5239037127e174c2738a4d08763fd45228a4f07de11bc2088a3302663f6a81bc8a1098616241f483bd206d42ae1b3811920a9292e52484511495127e24f8ef8a153168c2ef50a780aa071a852c4df0d41428e1b79030a143010c1da509f811602ba832c0e50da71b4c232449f8982127424f83e720ca19da84ec4df0825426e0bf86650ac9426601e807aa123047c1a4868721213fb608c8feca12f014403d50958d1a1ad2849c0b71b31424634f869d09ca14fc2d385dea11f1794354508d893619e2845c03d006e1052450c1491142418c17e8a4ca113137c208840d00860eda843c4cf09e1421604680ae9fa73c7c7ee8ecb9fa63b2a841c4b31dd54206292907f87ea17bc211507d81660ddc09f8edd09e100e601c807aa0f71a342725079814e419a83bc0951e4941d680b86b2a0e711cc32181310d4541c601b80af002201ea837c67f20db))) (q (q (ReplayFast.packedGroup 6 0x354c6ff82111cf90ed60f181e9011e08fa183c03d0a760f7c1da42498b52150c11085de82e70bac17e88d2829703bc23840c3869a26c486c84f90186409c1cd8feb09221a04272839709160c1a061c0c3069a1a040ad815502b2052c0b982491a621f22124c00d003602bc205869e82e7030c4d8851f02e609243f5451f869a3fac33089b1050a0a246b287c48493030c36f817305d61f8a0b9c15902ae056c7168e531c520924721414b869a3fac33086810d6e26c40b9814b0f521a7a0a5c17302b20d340ad832d0a3e05540a5851101863fac33086810d6e26c40c687c70f9a34c43e887811c163a5c7468d5f006a14d40b086e90e3e1f3c3ea8403204a20023e7c3fb1fb20e841e585908f9b003400d915b015d1f260ad80c31d3a1e061a6815902b60cb43e886df0f9e0d943e6417382b20d340ad832d02aa030c3e281730f8e1e047068e8f1d3239540fa83090fa11f1e1a6828507251e0628f8511069a1a043c085df0d3d1e063e2815902aa056c061834d1fd626c436f915b1a621f843e787dd0ad21f4c76982f10f011f161a680c302b2056c196815502ae1f1471a8def1c12382c6f3825110161f923e2c159069a056c19686df0f8e1f243e2815b01863a723e2c3650f8938d60d3815902b60cb40ab8e351d1e3a6472a830904a21f9270bc5410a8a1a8a6facdf51d02381c1068d5a9beb37d470f82031add37d610082071a7537a66f48e5f1c2e07b473d4de99bd207bc1008df49bd338040fa8e489b67176434f4d319a6236cc728820d1a8136ce0fa81f71ab934c66f78e0903f634c2406c80d1bf6353c1068e66901b20340fd81f51a7520364068e1e9b47368c6d98d4303f234ca6d9c1ff22ad368e6b48e1903ee3982432c86503f608346fb48659a9607d469b480b9c160c246f748019d360c2472b47ff8182018a3d4c6191f4d024e04980ba8ad71a0434f443582860eea186c015002e405a126c54302d5090e432883b086a21420b9c34d2215030e1a68feb0922122c34089b109f243640618159061a409a061c4f90dbe26c43408feb091612441a680c321b20a5c196830d204e006c00a869f0cc209342ea81730ffe1fbc3fd87a907260a1405d87e31f4e1f1c059836b0ad6368a0b9c34d0d021a7c36f80c3052e0cb427c89b11fd6122c24890d9061a409c12685dd0baa055400d81570cc21adc14c880b0f5605cc11b8127025e454412187e482e7203c0ab82850fca3e9c3e4817306e215ac71f430d87360e5c2728307824a11c2126c7cf05321f42121c24d05660ac46d68dab048636ca126c24d056e38546f482491bfd09366bf8dd3049a3722061cfeb0d021adc1a6880103d6124414b8fff0d3e122c4d890d9018645542d1914d1d46456c183830d1cce1a0435b834d0d3e168c0ac81e7003a409a183c1eb060e0c2c8ae820d1ce635128aec1eb1ce637ca406cd6f03ee399a405c80b101a409a400c1eb069a0a5c7ff89b121b220048ae86811fd6124436f84f9024a13941cd902705d61fba8aecfeb09161b7c2388143072e409c3c382f10fdd456e1a686810d3e26c486c8feb0922122c27c840b1f0604ac2384ea38b4607ac27c85df0c3639cc84291229acb0b2c2c9430d83d60c346b281ff03ee3a8c8aa8e14a2b307447335157842237c2400c9b10dbe455c3ff8801204d455e14b81eb1ffe26c414c880f1022409a7ffc34d0d021adc7ff8330a2ab168c2a1914d1e91454e73b82af055a0aac7458dcd2232381a061c64501863fca75cce071a76082c7124e839d0607b40f981f11c463ae48728d729ce716bc0f14e33837a059a716ce33048609447164e339ce609047194e1185d60bf44594dcf8a863b226d7cdcf1c220b1c6d74dcf858a0b0c6e75151a0d613928a7c5431eb94536006800f202d42c62af90b0a297111c228890a9f233e4434f51498b1a1ca28a3c045009211c28a2c0f90c9a12b41ba8fd508a7114c27e51438d3e3e4434e51419daa1a7a89fc58d07d133be25a8ceea27b12d41f4513b81c2008a01fc03f008611c27c8c68120723e4289cd0170d71439602090e4817f022c05f51378bea18a289ac4af09f9415639886ea9fc33f8482a51338a36191a82ec4e720b9433e86783a0a263177434f512f8baa1a7a896c51b0bbd39366ac81f71c9944ae6bd8e8b0406389a894c6e70d91448e891912b225239141068d3ea25707b410182011a8544a60fa81f71aa5448e8918dff1a5e07ec6f65123a24634b41038df0a24f07b410282011cc144960fa81f91cf9448e0f881ef1a6544860f682031a99447e1658591223b1454323511b9cfe35640fd8e4ca093001c8245119808a445e2a38f48a22b44541bb836d12bd44564a8836f150d444e889836906ea254a889c37106ca0dcc4bb51118012006407a50d9a1b61a047f5869f0c5a4362887c4c709f9440e2758464a1eb155c2aa84a088df139c23242cb8a7211ba0a8c15103da058215cc1f50402393a15acf1d056a0b2c74a42b5856a0ae470f4f1d9c4e3c7475950eb8ba6175405750e58a8608d47a450e389f20e22870c39f08c5437e325864d1651435e3188ec6a1a300240f250898d0e1a7c81e8334a0cb022412281d2a07b08947a750218d0e0cd27eac4c9098e0b6a78ec2b11d413c3e08f90d687470eac07983a29e0b12247754a6da21a0f8252cc34309d9) (ReplayFast.packedGroup 6 0xa7432351cb85120e4a2e2c5c50a49429e853807aa35f23a48d7836b118d45a6343813722d21a7a837c36f20dd46be47491af118d47261bd9094a38717d434086b320721a7a278c4f11746470c21f8b7ea387470c2788ba31302472407f91cd01de472a8e6c4f1173a18e48e184f1174626048e480ff095a13a427e87370e4a440c07191cb89860bec08b807713e9472657c84ad09d213f439a8f1f21f22aa28e3c4b901de46548e2cee1022d470e2788148a383074456a51bfa1f22a628dec4f90d1a3c3419951b39e8e11d2278c14309e146be08c91b6a1fb08c405744f1a36a13c48d9892109d2248425688d5235e13f4884873521fa23928d9c4f1236546ee0e8831489e30bf449084e90dbe24a432584ad09fa1cd478f8fdd09e2230a1d4c4b5075113c61bb84f12373133c8dbc0b3027946d617e8882a367111c1788b24a3630bc457451af924224a48a288d4a35b0bf48d5c2eb11a946a6139827b1135469e07b873ca34b001c00480baa34712ec39451a184fe09e4064519f81d603cc011519da0da133c818519b9e3e3f7409e84cf20d9463e08c83570676463a6cfce03222a392a6c9c64d0c962bf26c4cd9f1b1207d46c9519983ce142c7a451978732115c2505195829612e482d89b49ab3356422f8d22a2ab03ec0705133a29e3d742a3869a9cff056c0ab82de9cf3124422c82a705bd372673c8e7f08be3722892c3e907c614ec7b250e180a200dc03e4fff8a1644ca32ec6630cba0a927d3c4eb21c1323e0ab8fa68fd708443f5492d86be24b24e9c5a9191d178e2f189d29da70ddc7ff47cfa2aa3b4a3e6c7cf0f993c5e3298f169acb0b1c6b2511583da449287cc0f921f1444e88a86a52225462e27c918a89a306dc2684e33807638ca7e3c09503c1058627c8fc6829b05340b0474f84361d3a8c9c0e5095e139c23287271e3e40c28c8c4b308e126ce25a89b2a2f719fc1ac906c8e170c4c38590191f6a1dcc8bd518f9fc604f28c6c6610cba3ff47f286b69dff115477f506b89ca025e04b906aa317115c1cc84c50cae12828c4c4b31fe5461e27b8e92a30b36bc1558db4a30717f42155181837a05aa8bfc0bb085545f63cf85690f2145ee08c917986de45de2789175890204ea0aec15d1b46083c4324327864e13928b9c3b5047145c6343869ea2df130c1cb83990b1a3b427e8c4f908ae0e6464cc66319313a4e1cd84571c37047c707c68709c920ce3e08a2d1c1e10bc21f88329c1f210c219882e945b0e5c1cd8a2c829712e40a547c1872e0e643e04c37837e30da65bc4c508ae0e6432d8c9981fe1282647c21b0bbd322e64582ab0552386a645ce0f057a3a4a38bc08f0e2d0c463219006861f0c44267830e948f15f452345ab8aa616ac2924a6b89ee286c4a280b71271286e05a80b31435294e27b84f514a629ac21b8a5694a710ec2268a5298e3131c2678fd098d3322c6388c8f040231a2638c1ef18e1322e64c8c6d03ea322a650c007002202ba63dccb718f608041078ca098f731b41048c7a8773010c2a083b8a2db2e24660c44316f9313663f8cbf0402329a61ecc9503ea32fa612cc45041a309261ac0b90bd23132615ccc1186a30ac1078c3ca2d7334465f820f18fd45a62798332a2cf079419a503d82b6056419a44f3811e40f20a7c14f09e531c60f68c70996f32dc64c820518e1320627490e8849b01041264c75811e078261bc53d008205aa24bcc75092a125c24c8487190230da8b2c5590309458e1c38330985f45846178c35040230aa8b0d16118da081c63851618406083464c515f823240c20c4c1bb031133066608211041a32da8aec35912d9456e28985de998331c41098c7a990308446604c6598ca31b40c88c8098cb065c0cf8c648313156402a8188a2af167c0eb515598ee45541bb836d12d1455627c898306d62cfa8a8cf231f2943662af81849cf7016c0c14c779cf631da847c377167d409e05a8aa2a04b16742dd4fff86c60dd45444c7789f231dc54e836312a531de27c835706b2257260fc4191db5305e60b81af034a31da60bcc1f034e305a60ccfff033e06440d28c189fff32740c68c6d032e06ac6328a07182d30660c68c9d1902281c60c4a1380aa061a505c0550305281e02a89cf8ab2061a499c4d5225d178e27b84f90bc6273c4eb492f926624ba4e7c4f709f2282a2f1c5e50bc6273a4e9c4f709f2284c4e985e9140d282e2f38a0a926713dc05b80b312653fb63298fec9fd70c141c24a0b8bca282a7d3c187002e1492795c18105bd3c4627390e89da713e4549895506de2ab2751c38505b93a6e0268e289d3306dc02a8e978abe061a747c4f9070939ee27c836106be0d544bb4e5f809a05ea72ac4f70181394627b84f90c0139262d081d68c1f183c71fc54d0ae138d602782611c5138b612a8e298aa205e270ec0950c0524be27b892f016a273a706c1791c1315c439886f29bfb014405e4def8abe3d826f3c4c50cf1359615f82c31c3932766b28c9d034e31b26b2c19f035a31da6afc0271d8934c6030805b084920062d4821b1f151fae29787e31e5616ea3f1c02d1d891f762f486a88f9b1f345da843317b51f4e16182ad1bf91f3e222843908962eba3e6c42f087e2efa3e4c4b71e211f1e2f983c308450eb61f785cf075a10323e2c5370a7e19c23d4c67f211d1e0605681368a3f)) (q (ReplayFast.packedGroup 6 0x4a5a40cc6811fb2206485f8b84861b111c06186811fb21a7c36f830d217e24141788b0890870464855915f027a02cc459430d8b82173491b868109f2124424d86b1229a0c3484292a5207200741cd917f10854a960aa91230fa9496e87c8a92875b0eb492d49bb87de1f1c27b83bd20fe0fac2e783a71dcd0fae29283eb13754a8e331837d0d714a861d28cef025e103a883c26d03a2099a877c3ef220d206e05990ee90331a047ec869f1036206481c529fa00e3a4c81e92370d3e4a742e6851508b218c47868f00a53b1a7c34e85cd0c8d490e2308465073a038c921840ea537124c07e8168a5330f0c250529785d62bc27fdcffb1fc94a563408fd8a527171c0f2518da31a1ad2948c5411ec94a3e08f903ca51b2eac8ea8b3aa5170bf417d888ca3533ec49228ed90d3542b633190aca0db0cec13d838c8ecf46a4461826b11591d863b0906d0ecd1c3e38786f2a51311c482d8ff8946728cc3895287808a059a836cfdd1fe241b2543c35d150d4a161ab836316994a0e25488f69e73467c79c528182b60564196527f808a478293ec0e5146d49ee34089c0a4f319b432589f893e30bec4f85235a02e1282132cb3320b22e3a0b8c6d90dba4064380830f04ca0a5c0b882de83b7096c0ed506da21e41b2859d0b3081d2a1e1af8a86a45f0a0c1c64fe384f20e321fcc08d07f1016e02d80ba82773f8c09d51d78e6a475c16d5217874a052a900c48f09c91af635e8e2887470e946779079074547ce139838c8783047c27243a387460f048cf51d7899213f2254d235028a12a28ded06f166127be17d89ee93f30bec4fc44a985ee12a28a4c3371259431e19c892ca09746f42724ac595aa17d45624f558296465407792169983356c68180c71b31313e03b914895ef19948254a4d85062b5210fc21f23ad26d6138827f13a112a69008cc1149a0d2425492350d0e0fec57b84c3136a047c41188210cc60dfc19890c706660a6c14e85af05f627cc93480770b0e03b47aa8aa707ca3f3c8f980b30cf6025462744a9a40248d4660922f095249f45cd527783d64212254d22f24022e9c91a8cc1098626d4254927924d2038c93b9102a45f480457b4a4da40229345cd8af7246a03bc660920124f529369008af70952480491a8cc1098626d459c811924f249a4071922f154e440c0598a4d0e4d49e69009278936b18dc31c89b5173549f6077927ba4d249e617d89f29983480466052778e4e2a9c8cdc0b306ee466a93ac4b901de465401f9264a4e70d1409b5271897203bc8ca8ee120690ec62a083b0a4df158c199526d869e48da935c68107021ad2934c0ff00ee3be2932c11f069204da74ece9d1bb60adc7115235a40248d417b9264a4cf112447848cb85d6232a932c2fd09fe498e22188eaa4c30d24774525f8992131c09e8edd20d949661b19258a37b1a348de833324bb16cc1fc525b87d6139292cc35f118d495e25d83bd07c53de61cc8f78a4ab09e4511525386e22ab2919d02d246529b61de84bb14da468a928c0b519c5493e2fa924d9e123baa925c6630d6549261b58aaca48f07b470f4f0d9e1a0cba922c5370b2148fe91f827304f6287291fcad504d629ea35dc363247d198633086baa487138409b4f918d0e0d247c89006a4830d7c1ae8a8ca47f0d7c56c523d8c8a176c350519d9e3e3f748ce523b8c8a17343505239974e0ddc5534af785d62bda91bc681225d48d69008148a4671a7c34e863f1da948c62718136a45f48bc1af8357152d48be59c836b154d48b602091e0878304041e04f738a1e145c2c841c5838a3dcc0e651838a2e0e6428e839b230548060a19200a457022c5135229873e2d1a913c2291c65289e02880ba80930124513522587660ec47a3803d0a760732911ce17076148860228f66a43f14fc4e9521d84ea2a5a90dc27515b1486604580baa42f010c09b521581ba0a9a909c13709c61a72900c1472401484688c8f472311483e07b907ca41b060c0c2805f0ac104ae09584e4a417026c0f443c187823bfa896c50d2259482679484e4a40f080471252058bc63352901c15502b208da900c38b089205ca8ffc3971d26121c23851fd85d62ca28fdd0e5026d47e609b84e30d3d47de1fa84e4a3eb122c24682dea3e73c3c8de815b004547c602280f4a3a7123424582df1cfe474a8f7c3c100e60f9a8f6c05100f147ae17e82fb112547a610c91d685af15140218f6485ab0b5c16a84a0a3cf09d446051e5890e13928f1c53f0a8211d20b9c2eb02e5477e2a18f4882e7111c0b951d7811e02ba0afc27702be37fa8e6c1dd066505ce0b984f105fa234c8e686df124947368eb88e306f20d0433490070d0e473488586450d3e115407988931ece175445580a102be34ec63f91dea3c3151c7b351d1a3a20dbc1bb8a96a3a347445b751df811a43aa8b4c36512b105ce8b4844702e546ce79c91b28eeb1b6c3ba50758bea41d28eece671c9e08046fd4173859a05ca8b4c44722d2476a1dac2390d0a0ed28edc2fd110147667198e1ea2d3111c17e88d3069a47648b488e2a3b31b7c49291d78c961d5c05988c0a3ab192c8d351d382fa008a8e8c36b15b144de87c88b4a0eb058489b84df07ea160c83a437b86f63bb2853d0a70399473e1b5915ea35f1cd478f91aea2d3047c1bc9168a39b0de408f8341200e1a1c34f83310b9a) (ReplayFast.packedGroup 6 0x47fc8a290e915c148de5998b8f1e222e1a8ffcb3f21562bf28dfc041043d46f61b58ae0a0c313a4830881aa36f10fc5c151b1971e466c550430da36242ac18651b1a4b62b828d5caa110362cca578cb8f228a2bc2856c0f702751ce63318e7f0d020dfc856833106660a7417085af0e7145fe1af91b6a2c3177411e512b86762bd27acc4571eb141e60fd8e4e95eb09ac1c648b584d622d23d1c5f50f451ffe08f86870692401c34f8db30b8e177432384590c620cd414881e51e1a13cc004809509ee310c62891df22c2286a0e5c11103951e1608f83490d0e40f48aa9265014e02ac3ff80228f071e0c93240ed85ee03b2232d265200e038c31b846e81db05cc0768ecf08ca3f3457a92950ba604cc3c2446581da3b3c0b984651f9a1e142e98af596f6485c81d4785882a10441f7844d17220e948bf446b823e04dc07980eb15ea11543439007207a18fc236846b081e41e4269839b0046040476b8665078e1282232c0ed1d9e1e140b984fb025e049c0a4846516f633bc81dc45117392dee226845116fd1196226846516f6407c3bc8fb515492dee6778b831662192c3ab89bb81662a7a232ca2d015a22842328b7b103e26ec5c8c43b172140d634086b30bea17c427c8455097240ec250801507913d76242845b02be008a521cdfb1c4a07fc69d49ef81fe3a8a076c44d01d91ffe07f815f00de05f424487fe8a1f143c290864688cb047c8aa80ab015a029c1a486870ba640f425c91ff24761e0c0118f4918f60a340afc06f206903b67e687370e4a1cd478f878502e646ac076846502be290c7f189ef13e318e455249ef9e3e12b48d889f108de038c2568f1f236227c4543839d1eba0d3c45082952256104c1f7843b13dd44ae34c914f22553d76256813709c204744f88a87073a104c2ec85c70bba079c45082951eba448a8d8d26901c611bc552caa5166d290e33184f901fe4a542e98131069e3f8c934906f051a104431584d907a9057e232878501da05cc39a8f1f1f9a04bc09980ad01564a544508fe324d2059c14a90a5067a11440af89f488cb03b40b987850e6a3c7c7ee8fcd23561cdc39284ad1486407c273863908ca413e071904ea0df174c20a504fa4d227e6852906f13f1407e5d0906f166d290e8de8b8281db1e147d580ec8e73157c8278ed70a4a0fbc350854508251cce34390ad06fe407a076c11f06921a1c81e81730e6a3c7c7e691ab0e721ccc2568669237e499408880ed01ce044c521869f200e36cc2ee91df0c8e228428a84590a4218c47808291185e3c32521c11f06921a1c81e85d30d4218dc8d88a431ef20fa42b3858d24f146fe08f83490d0e05cc39a8f1f1f9a46ac33480a7200e36cc32386312111455614d9154a3632e0c8cd8a9ea357052c1d291ab1fc73f8c59851ab82960e94077811f24ca1a1c3c184f722ff10ec5bc50a585f6278a80fc11f026602b49374fcd82e63f327f1c81b153d2a9640d8aa49b271774350478585d61e1257ac415082211b48524aef823e49ca3c2c2f702e61e142288af8950f139c23048bd86ae2a1a412c45108762c5a40cc33b1fc51e1617b82eb02e61e1440c864924d6364a40cc1730f0a2b841fd882515fa10ec40c48258eae02cc544478589f605cc0a485d3095a1a1c1a486a10c6e1e1493280e301de417457a478582e60d2494a8afd025e1e1457a8ecf0e6a466c544478599de1134577478388aa3e040a5430d90362a220b9c4fb0716050c412860702e60c34325914505fa1e0c467878511ba1d5c05988ba8f0b0d340a1837922160bec4484783904a0d342e986a31fb21a0c26f86690f06191c70b840c8f0720941a68fd90ba63dac343812f05fa0c34325814319de1e0c0598757089a236a3c1c82505fa050c3c1878521de10ec45e49178b1a0f823d1c3ef084d0c3627d814307162094303817305fa0c3448787a30f4243bc21d8916875b115427b83ef0f8e0eb2773c4f7203d0ebe1d784708b9f13dc1f787c71dce173c2e183ea861b050c412834d0d024424061869f246e0e443a5843b061920960a184ad104a114417e8929118602cc1bb919b0e6a497c27e514d87de4a8289bc27501660ddc2f28266a17f16a427981e5205744449324c898bba40ac3c04b0389c2049c2094a8f8e361d12459c5a9082520968848143104a2a3c8a5437da156206c061837d11652a3e412844708a21b7c1788b0e904f1b7c413481b8232206a464c3ef2185210e42191bf15d1210e42190ab06d62a3a412c4511049209e89b88c8904b1b7c0a1843b089a20941f7882723622392413c0c306a21b7c0a188431e3e1cd4767914d05e22c0c9508b1e904b244c1788b168d6b0fbc2fc83ea8d4f2cec34084f907de1ad4094834f09ca228424886b31ce62aa414886a703a2322235ac1190d022094413869f1b6645fc2e388a1202e1acc35a85e106a22aa405986a703a242fa8bfc3ef220f177405684109f071b7438086d90e4a13dc77983bd220e1184921839d014e049c7c18a27090a0f8a8a6c6df23552c0e1788b02a20f0fbc95090c316ca2b3c1dd85e1220d43be2e983ef1dce1f1c20881331fb2385c8164b0989ee1f1c1f54af386d6441a40cc1190d0220641a788a116122bcc35985e10bea2a8c059826d03a20dac85fc13d04ce1c0436e4af38936198c87782eb15e52c265c285f52496)))) (q (q (q (ReplayFast.packedGroup 6 0x13e4749811f0d0e0d2481e80ab01da1e1477384590ffe36cc86547ff823e03b4055835d0b9e475c3c2c4f90d221e14767843b0e6a471c58c478585ca2c823c1c0b501662b22348c687023e03bc3c145cf86ba02ac0a180ed0b9e13e47498349252a047c343903d1e7e401c6d9869f0c76177421d90cb11420a4456180c1154609f452045cf86924a542288ba886bb27242f083490d0e02ac08f869106ba03fc2e78fd92476196c3008add06a21e148db89c90bc21a44055835d06921a1c2e78fd92476196c300811f01fe2b741a8878507de1cfc38a910708a22b1a3c2c4830e221cd4767845107de2b3c138838d067e441c53a45cf8156050c1ae869106921a1c08f878509ee3b9c74984550b9e1ffa1aec691023e1a1c1a480ab028603b491b8fd924760d722e7c3ef0d0e40f42e7469193920d2434380ab0286047c0768acb01fe1a447ec923b0cb62b741a88b1b173e11445d54b9fa00611445544add86660b84415c55f1f591a4608f8687069240f4415920107de3b9c22a87ff0b9f174c34885cf0d4215145844acb8d0e0d24055814301da2b2c7ec923b15ba2c6e39a8ecf20752b76228924295971a1c08f8bad15f648047e98ee70e6a11547678b9e958710ec5ca49c98d0e02ac08f8fdb24be27245614ac795ba2a0c1388fd4958748ec1a486871fb249bc91d83490d0e3f6439a873f0e2a10ec5658ac317fa2c6c5fa4ac395963f7478f8ac320061294563828320b9400e78f91b9217d2b0e5f88ac32006179424086aa95970d8c1af8aca86bb458c1ae926f9d9e10ec2288bf086bb1cfc38a843b06ba0b9458b8b1516370a0c252905c86bb0d741b18b1aa4bf3f6c34380ab0286047c076923713921e12504d21717811e1605580ed08761e1409780ef17e61294552478590ae1e141798a08a46f0d24343811f246e458e8b18ee6a46f48dc39a8ecf089a10ec5e0921717e548de21d8bff1fa62c627edc3490d0e02ac0a180ed246e3f647ed88c916f5496e170809500b5458e7e691629fb748ec1a486871fb2496c39a8fdaa4b73c7c7ee843b17322e54551925386ee46e47f3524397563f4c57c523b81de11ca91bc687023e2724900c43b172d47c65cf92171701475e34689c8a38f3c7c87c8ac8a36f3b3c2288c08a0bb41741c65175894a417615f82c120b9443e0dc82929fab0cfc1c6447988f211dc7ea501f827a04fc267847a9fc7047c1a2878095fb3b4c9298afc9fb73b3c5c840ab815613ec8848148815713ec055876987160522241cf1f1fba1aa435584cf22e911ae1b187110e261da47ee8ff1221e11ea055c4fb029202ac7ed8fe30906407c1a091b108d644441a0811f06f21a1c34f9293066511ae0978341023e1a1c34f90050bba373c31d83bb1d8e11aa7b4c23b1ed208da85fcfdd1e3e0ddc23d90f69a67082c699448381563f6c1a0811f0f02407c85f848308a224a285fc341023e0de43438333217e1a7a241c451090546ae32c86788907246c24188d4a03f0c447f1c0ed08a2249a235c33108d60e4461748b38042003c07a446581ba47c2055c0ab026204bc80f80ed09f605242328fe30d0e1a7c2ee88b29fc711446094465815604c423291b109f60524098812f11671a1c802863b2336047c8db846b1d8e0de48d5446b823e22cc19a4465a03e02ac235812f095e03dc076904f0e6a1cdc78f872508ca3f8a235c46b026246c6343913088d70c442354a118af619e2235c45505b613ec0a48131025e047c07682f90d0e401431f8a1108d646c451751b7997e0af463f51b19d8e09f4198839122a52846343869f023e40f44368a1116563b5c1bc866502fe0ccc17084991e1946ae4598332a33744646e786a0a28b0b0c6ec50a5862e0b82055c4fb01560522827cecf08a2301a055c11f068204dc0558781209e0afc16382c31c3e445c759504f8682413c08f8341026e02ac3c09117214a3762827d04f1bb142961608de2a09f0af46db503188a22fea80fc4fb02923f6e1a08fdaa0072b0c87b8bf49fc743dc5684fcd88b611641524f918d0e0d247ec4ef5873a2a1a578c48f085522ce786845b08aa136488880f503ca011c45943759fe23ed489a84c920610b6e25780f706ea194c2298c7109920b6a552cecf1dea119254fc54508191f761bb87dc8d231a442f789c893e3005c00e8399017610922c0c5810ce5272627b83ef2402400a076c2f701d90c3608f83490d0240f427c8e931f224a7a076c9f901da05cc2568fcd153e0c34578901f09d213f439a87371e3e1c9455289f1087e440c7f180e324d2429417d881b1391407e8d58af181fe198c27c84550972052c07784a1238e0f5c77c430d82e603b44fc8a9f095a0c3494b4a9f9f56111c94b48cb85fa232a3b0c4ad0ec127e617b80ed02e612b47e68a9f236227e491b84e909fa451439a87371fba1c9480f8639209e440a4fcd1b1095a03bc57884e909fa451439a92691fba27e2578d19b15e146c68d89237236e13a4874843f166146c68d884e924e245128d8d27115e12a7e0b98fcd153e03b42238af1236203bc8cdd26905f627b254fcfcd01da05cc25691d709d213f439a91b7233610fc54f51d7a4ea46c65c38ecf23621cd28cecc7101ee12b4325919d23ad47fe2618fd0861b13a427e87351e3e0c328d5cb871d9e1cd478f91aaa28b12b427e87351e3e) (ReplayFast.packedGroup 6 0x340574acf8a8a42820e9c6f11ece14f41f3417783a63d440bb4acba0320c3a564c6110c1a3a12563c63105452ab6293854f07a6184c2b84aa38a52053c54cc3a1152b1c6c377485d812a07a228fc51f10b92a1e2d881e68b03196432a85251f6e1602527c5f51fe928262d485a5066527962118427078a02ea4e4c21d06361fd415380192331270601d816c8a3f270428f8201040635a228fc9c11aae083428f49c1841e08441028d5290bb21744e08d2f0426147a4e0c2091a6521767018d37040e386242ac5611fdd21361c582f71d9920f62d881e28eef1a1c1a4869e89df1a0434d44cd9bc60b0c713448186c21b4a09fc13f027a11fc24084cd099e106c3bb84ee904f1a3435947f58016002418d821d03ce146c15347a387a20e82399c3230c051ae611091de8d4f195c85b43f186920fc224fc5a91f150fc634390f2874f0d24199437d82320d5c09e416186c620f209cc0ed074e058409c837d028602ac2268ecf07e2127c39c8fed0e6648ec3fa8b1a893f2e0c90b8ba087e32cc490b8b3686fb050c2268ecf23e105861d387351e3e0fc40b08119093e1ae41be81430156114435346b98cae17d43d186b901620d4409e47f5945a43ba399c7f10dfb03fc32d8e7e893f1cd478f816110360df40a18739155905861be8143074e02ac24f816108a22cea0b0c3ef02c21134598449f81560df40a18b3f0dfa1cd21f8c37d02861cd478f80ab01da2cf440d8aaa86fb1cd478f864909f6052409c837d027213ec0a487351e3e19240558826874f0e9c1f8843b08a2127c767884d093e3b3c05583a707e210ec22684510e6648ec4278bf517e22eec7f685891dbe1fd2399c43b0e66485c7678b58893f0e9c1f8843b089a11444e0849f06ae1cd478f8119027a034439f87151391127e39b8725074e0fc421d80ab10ba1ccc90b858916b21294273849f01560fc442e83a702862824055843b07e21ccc90b8b5909ce129442e83a7089a11444e08b6108a62b8c32d88549383050c0558b3516f22e5490b858917223f5c26290371381213691d884f109a27945f84a41870226c2504d18b0cae49ec9358e7f1fd127967f4927a893f043c086849e93930ce41c649c18e722e6242ad0b705e6279241ecfdd1e3e407a3c2c78506de0d5c5cc4785966a0d8c5b046fd906e2a4a1f8c3a70272195c27d814908761a041a68fd91e7e1a7c2d18784874f03b441e89c914121a0421d844d2062215c42a8bc10ba64a544e09217069e04cc31b8bf314de104483784a509ce0fc41ce83a7202e118435987270bc21e0c56486fd15e5282605580ed1481272621d80ed107a050c0558a41139204645ff867f1f82139c5f9844d1411290621d8b5e93930dbc1ab8bac907b192407689c88c9313ec08381490272192432b8681069a1a747ec8f3f0d3e168c21d878507de17e4520844d08a227c441e8fb694830fbc77989f11f6e210e00a801b01751e162ff85530cf213043c247ff81662bca324c4fb020e05241c58139095e02ac07686810dbe030c1a6869d06a21a7c7ec86370bba1ffc1f784510c924a84603884315b6139c0598f828fff03b408381390d0213ec0a4834d1fb21ffa04bc4e1012d11be252846e824304848aa491f894a2a1a430c65f149d217e2538fa68f9f31dc3e745b38b66482a3e0cf1b1d951e16228844d177d1ad6034810a8c9311442268bd0827302ac35a87850f821924430813910be247c8d78ece82731ad43c287c10c92218408c80f710be11446048ecf0e6a3c7c09c80b1016a3bcc5fe4861a1d219fc1b784e70876218442f8451123521861ba84510ef21aa42f088c910be2fc2324c7850d6a1f043248451089a2f4a324cfed21d2139c226864911f6233441ac4b71069192622690e909ce03dc228873d178e192425b904c8f831e1435a80ab0f8221842288b7290c3217c055845116ca3b3c39a88371531217e1d287c890bb114421d8b5c8f831e1405587c0906f0ddc80148358c86403a3e0c451089a2d223c2c6b510ba1cd452087850f82217c51a8ecf08761fd47f6886121de2fd23fac7f521de2c523c2c85d0e6a113476784fb02921ad43c28835106e10ec8778bba9483217439a8ecf0d6a13ec0a480ab1482217c51a8b6911c20b6c5724a418f0a2a5242ec6b51e3e217439c881b2156290451a8a909483206c2268ab690bb290435a80ab10ba16243e084c115460fbc3e38ef311923bec39485ef074e289c00d90011fbd2a8e5518ecf08762d62551caa30876237a551cf1f15463f4c87c8a9c954712bc39b8725098216247ef86730936196c31b83e11dea2b9242ec0ab10b92a56767844d16892176226885c948313ec0a487850d69217e25b8589074a42341f0485d9e3e236c5a680f721ee2a523c2c34d0ba6190c3514733887611345a146b581da1ad439987351d9e217442f904f087643bc5f946b581da1ad42268785229a1ffa4e4c43b12291ffe228843b17f51e162288bd08e673c7c076873310362b7c39cc1191fba3c7c33f91788e6703b40558f1f11ce2dd407b90f715351ad627d8149069a03b47ec85d31ed604bc677844d108220fc877843b1781173e7e6908886bb13e435a40ab86ba13e47498349252a02ac08f87850b9e03fc39987388f0b13e47498349023e1a1c81e8657200e1a7c31d8ed71f62379a2e7c5cf06ba)) (q (ReplayFast.packedGroup 6 0x20ce32d82a713dd20761cb87c910b51ed60638d0a8f2b04647f0450f8f6a1e5428782f51039201e08f83828f6b1ed40a288508f6b20cc42b80ed0f69143e42988570a1e1fcc89588508fe713d4749450f900e143c4278f1d0fe61b7c42c839722aa214c42b864b234e1ed278ec85305d6215a287c0210a420a9c28748b39b5e0ab48c2450f90a6117428788570c720d343518f1d0d3a43949188143116527060e089c090a720cc0a38850906720cc2288852a2ab052c3ca512b82e61ed212cc259153944561ab8b728b8b089c7af431b8ba2171210ec21d06364662879c2152001424e1158efa8ce3478433849cba126222c03489caa127019c03588b89d0b09cc8794d819eea0cd2452c147114a051445082e505ea22724a2c9b1129d22964529115028a40741a8868124961b7c4508889225613ec44d8e85249e03044a282690c36420c34f833702620e343888f1f2126286c1be8d8124fa227a849c8a5222a1b7c45082f510e125160609155128a09c48495155943609c46cc4e85828a22841488e85060222b2742c14509f6226c1398e8509fe0c044514e858d0219a41e5856923523a1288ad1152256051418088b0a25744ac36f81451142418c17a88aea2871b7c6ff512b828a051c6ff88b09c330bcc06448a59c3222923fecedd0ff92296452814520c622ba452c14509f6226c45288ad089e13fc45148a5828a192c27d8871095202cc45287571f22227a88ac147114142d632d91149faf196c85a4b2d965a3f5a88ac4bd216940be39c902ea21b20dc50c510784e2226a879d01b0d513e167c28d5e9ec7451c88b48559ec62152877c589098a379c24d867307c20fa43218641221942fe19a8631253942be32c85750cf11e8e01487a2978f2f1c1864105802e0084082919697eb195c5fa8de68767011c1d95047896e1f243218473137a19c429d904301e6411a846d14f1ebe1a8a844c6812285421e5d08384a0df168c30d85dea0bb2794060504f884a18122fdc4e50d0217ea7c0c53b2141053e2a685710e861bb412a814e9c13010c7c09084954712e47f945b7833a16da362c6ed0e921b1472f857305e201b22dbc54f07a200a42968aa3029e16dc704504d808240f60f58166a07707ac77e503183d638ca706c1950a9e013c70649b9837226e280fc7210d8a01b27d2c61f1f49400601d91809ff300f48644fcb8a863b248d949f98bbe1a14046431f863e18cc153490f933227e44874b358a5e3c8c59a49f993f205145f5490f8602243a7d7c33b23752cb61b18482965746541d94b258ffa3b747f347738ee61b64929447b8ee61b6433f847b1f952c7e260865b21a52c5e1a5912e961f195c80986811fea18ec33c869f0b46291a57cc0ef0972045a574c34f05192a9632b8fae92cb09c41c648d58bba2e7a202c45508e6190c3e4869b008e101486448258cae42523fec0b3027b0ddc09e4763904a1d8c32b8b2b11aa051459280ed12c91fee3228ff88ec72cb44b28b0f15f24004412901f16562a9458f8ecf0e6a058405884e721d22ba408f8659093612443fd87fd08762c5c3b18fb7200d407e0769001a03e2c92412c965203e2c944128b1f154b2a9446ad03111a92a9691d9000904b407c592845d094a03b4595903b0692401c3bb86370c761d9455280e30772439458a80ab104a1f0281dd01f164a2c3c57484e721d249ac5965031961e0bd457c501f961e2be40a282f511a92c3e4b2814311aa051c5928649088e2c3a801c67b07c940060768b2a904b111c4128b0f07de02b42074fef8bba42ba5a2c15b02ae0b623d1c5290f451ab62a885a104aa2d12330c6ed0dea3c8428286ac893b1254244849d091e43d40e183d90b2906160c290d90cc13f6e2ea8b9e9fab03b42544fc1874a10327dcceb11cce095471e4fa7815a3daa7cec355225527d679485a91f3e079a4a8c459054d22f65c5898104fb12a45d44277a342228413b827d13e90d4e45e835312be0d544a8435386a60d6c4a94f83859e3b2a79bcf370145326627c8c989eff07fc6f64a89952625541b38a889ef303fc1c04a1d81f64a6a44dca1d1ef2051444d4f799c3228727bac11f06523c3270cc1471bff0bd445046b39f5620f473986b28b2716542c9865b1f3937c66f89127222a39126f8cdff1c3207cc6f84f6f9c3e064471e4f678c3a2fd277dc1bf1e853b1e06e8ec706f20a9a77ac0231eea4732765c0271cbe3e147624e27844e38ca711c31b054d36ce29782110fc5368e07f82dc9a673a9c15e82bf1c4648846ed470b8cfe04641b7870a98ef0d2c8e54c0980263cc2519ca3307192ff6030818697eb3ee43448f3e97e711642504bf188b2432a5e3cfe9200d11ae388846b0e763f7423b90868aab1a7433986750aaa40b25dfceaf1c3e07e47334ba18d023e6c35b866307012a7e80b8f9a94a3174c34f86a314a2137c54f4b9f8d0e0d1c34f4b9986c6120c8174b918a6e19ca5b0cf6f0d5911d68f184751ff2102c25a90a096bb07ac2ef4b598022002403e48658022002403c46fb9b46219410981fd1a59182e30590248de71bcc37d8b4582f200140eb4b3789863de4011807107c52cd60fc8f7e96370b0c1558dd0962b2c54164c2c91b6e0acc70942c985920ac46e84b159c3e376415b8e9495e7342c1e88ea895cb0efc1f34ae3803a003c0574add8036) (ReplayFast.packedGroup 6 0x140e1c88021060a0e047c9877e804320441c882930386063414881eb1f2600842818c83191a20cc60e4503804217840ec435d89ca1a1c340838483b30e4403680c109ee07542728687210d07561c884e3023e20ea010c1d500420e441c082cd070a20444048293037e070c0c6829103d63e4c060823d0a6e0d74210855303b230741ea85910f22140627f814887ab418c0a484c51931076673382cd03b2140c2828ecb0b35076633182cd03b2140429a853307aa1bdc3778e5f0b37035469e43d58d1e154c27b8083010e02ec6198d671ada005402c83d50b363b6431e90ca83b3357c37186f503b2021c6b7435d9cc6342471d8d6b010e1bdc3778e5f0a0214146af8f8903b10086036881107220a4c0df8291018213dc0ea823d0a6e047c420867b0b961b0c2fe80210d1a4a3c1ae467b87220a4440881d5052606fc11e80c109ee01b437c8149105e070c42583bd07c6401c33d926490970e441498291037e08f408f8841029220bc2cc868f1096168c2fe8687251e2c3a425c11f09ee1b0a420c4f70aa61b0a417c11324c91be608f86c30aa6168c77585fd090a41ea361ccb909ca0c9464546bd824e16b20eac12f1012022c03680c1024e16b41618c5880db20444048391052606fc0e1818d052207ac7c980c109be0fbc1fb841f0176012c41785b5047a04bc420830500da0b0c6ea406d8b3a01b46788cf703aa095435e86f880db14bc0138d5f0dc61ba437586ed0dea1b0c35f884b0d5a36fc305844300d9212e1618db890830e4441d482f87220a4c0e1818d052220bc182883b8702492c1c2482f83d620bc1188e611c72341c75688338b4209540ea8f511d3520be0f5882f106620ec6788e2d19ed20ee06a8d3d1a86095474d46f78dca1bdc6af850303b120be377882f1067342406a8d6a905f1bdc4178cf119ee16840ea482f8dca053437b8d5f0a0614cc41781d903aa021c69e482f9cca397433d82c31b7d075612a81d4902320241c88293037e070c0c6829103d63e4c060821b043220442d9841f064620bc1558e90905f14bc4198401105d20ce69e8cdb1ad635742a88f82905f14bc6d986eb0d7e182c6454811812a27943998811055632a240bcee30701204627b841f064e3872404c391052606fc70f45ad89ee27942a984e50b5a3dc23fcc5a104aa1fe2402c65b0cae0e1a3fcce9b1ea2075a193c329064d1fce32f8f7c8fdb09c452647e9879a14723cfcd591aa9005e00b801d01761e7a3e5c01d002e02ea3dcd187001d11ae1b1846a8f6f0d4c54447b381da226a28ec0350a391eb604a8a268d67198c359477f88b61dfa3aec01d0eb908763fa821c8d1f0e6c347479fa306003a04bc4d9012d1e761148c36849b08d4126409b813649723ccc27104da22821aec5f706b91e4e5a28f568f1b115c7ae4789868646c23bfc4931cf11d7600d90d48d1f27c40074605869e32222f3c2f7251515a6347886080db0424036451d8a6a433c0a6450f80860ee4205913d21910c762978ec481bf0c7406f8f308337066c3ae81ad035633ca0cdc1970336066468042ff85fe06440cb819b1c010bfe17f819f034e38ba17fcde5035a37aa0b9d14b1242112448440c58a5e357a03dc5a10d51003e062800f109e05cc03d8809100a0514180878882e7051c007807b101205cc17f800f0fe61eb2062c7f3018901ee03d9063018b213c0078809018a008443540c58d4a213c3db800f1012143c28e801d0a2e005c74987e9018a181461a42438cae209a09ec0b9027901ee2b484f5001e3a4c4084021823e13e43468f58801f008400787bd0042003c121886d0a1e147400e8517002e17fc03d87ec8487003c010850f0efe21a42178a2d109501ee06285e7017236a2007c77f00f6090c00780ed0f3203dc82c886b0dbe0bc43fc477f828e003a121c00f0a1e051c21d87b680f7050c007c84f048601ec3c6850f001e1dfc05a837d0dc21dec8bd84ff029247fc435477f85fe090c3c6814506021dfa17fc84f0f6d003e00782430a1e10f41758762801f143c21d807b05fe003c0a442ff848601ec3c6814522de0bfc3e5400f872e003c1cc80170976205c419479189863262121c021048615a6287843b10d1090e27f807b8a1e10ec03d8793048501ee3c6814500f60bd43c8407b8f2601ea05ece251af207dc737407b828a005c010850f003a02f4007801700f63dcc2b4877f0f3a02d48be8da68ad315a403492508ad31ef43dc80690ad234623c9c78d10761ecc5168021105e051427d87930f3e12a43bf482f8042143c180842d10951ece41d8021108213ec3d984a9145a20ba41dc02110a2210441d80ed0f65215e7338e8103e63aba429c3551f5d214621b850e906701e41f1481da32244648c44817872e0e6440b478d909e1e3441148178976245a3c6c50f09fe10dc40b45218982434a258c4b10d69008601083050a420a9c3c68851001e213c40e845d01ea21443c6879901ca20cc411850f003a005c1a680bd0f6e02d46be82a91afd1bee45982af1b5d05760ae86fa90a3050c3c688330a1e10ec41147b183560664718478d828a20cc3c681470f611e36419850f003a005c05e800f002e13fc03d878d016a051c40b806919c51e360a3878c9067418c42782f50f320c1441982e50ff120ce262838b0a42115c0108399193220ca427c43b0a1d))) (q (q (ReplayFast.packedGroup 6 0x138c89849178d0e364a459c9d1126a0ddc507486d88a2111c501486b8dc21dec78b48698cfe2c920e7c1cf226d216e70a885b058a0b0c75287551ba5216e70a82ab1d190d961b289c5138e0da44eb436590b60db41b289e090b727641b989e88e5b177420a470d8e1a1cb23dbcfe910b516f620f8e031c9607dc6ab43218a6216f2091c1e521e2078c09184e486330c64190920886a70d4c3db886906ca0dc44b44869a37a2582430c86110d237cc0ff8d3490d308440fc8d4490c335c471081f71cd1216e260865720812166304902490ab14b401783a090a321441b0836312ad214655b835f131d213e29581a91d8909562d0825503ad212e284915a8ff3021c0c981f70ff121065e5839f180118d631d8634906714f40df85948467150c1198ec8905f153c5b0468b80da485415a46898d121a2c7f29138902f0ab4709481182fe0b82404c0ff10aa0b8a3e5c399001e1f2c2fa842a8a7314e480747f3801601f229cc5390cf11fae1568dd88f2342c471e478d808a05b2399c45b12a1088e111874a88af3184666845f19850bfe22c845721f5071e0e382ff01911c3e0d98a128df3091c72446f7951e15c22d6c45508b600ec2d646c38926121409781168d7b49fc09b46af807a4a4233dc52b032a153c2b8465d89ba04da2ffc61b0b4617fa31ec1b7140d16b608880f48b37116422d8317054d16662cc8c7903fa319a2ccc20f03ea32422c8cc5902123072299c48523c914162a88e350e1e17aa280c1ef1ad1129e0f581f31d923482246c48d094e34fc0fe8d52894f084c0ff8e44891b355c72581fb1cf9107e20f8203041607c46fb441f883a34dc0f68d4a883b07cc1028d2c87d73d1c93f8ff287ab069c3f5437f824a2e3a1aec447089a2ec2194c5090a1617f202dc08b00b5076622684511769075622a84e482273904760819d1a350176253900a80430e440898f330042205c32e805c8043044c7cd811300420e4406085f50d620a4c0ec81490652379c0ea4329898601dc39441d5872207640a480c1022617d41488421234a075422a919501de12e47f18c990701075608981d506fe0304357841f09ee047c2728fcd00b907561c881d90292030408985f505261ac4357841f234a13dc1c08f791cfe0ca485980c109ee469420f81130d5e0e442fa829303b205241c08f790d6239fc0ea8329811604bc093878d09c907561c881d9029246945958113018210841c085f500420ca41ae8cc91aee326408a81d486bb0f4c1e68cc51a2a045464c4329864a2f2c5e880ed13150c962248451176507661c880c1022617d414982910d5e107c34780211e66469427b908320c63bac7858485144e016c272811f070207248e9905104561a6a089c39101820e14089814921063bac79991a501ea121408f86870eee49947858ee721f9075606a8d1882270e441c380ff00423b7c1c2811302b60b4c18b829d064a075457c81d90392414480341d9a53a0a4a0eac68f234a014491581111e79044e1c88112824b243c5f74113870a017608f86870eee0d244008334804303041c880210c3e0172049c12f00db024c6b28db1058a375a02ec777070a205c7de402187220a441a7839101820084036805d07020e1408984df2495044e1c28381024a075426d924a80bb0084092839105260a447c980c109ee01741c3811302b20254194832303be02ec7ac805905be07643f94113872201740368021024a04bc14981bf03860a447c980c109ee08f429b811306ba0f54649808718810f560c681eb1846334c64987f91909075627b835c82270e441c38125234a030427b84d90736137c1fb83f5083a4a3c19a81010fe6037416a811302923bc407a405d804204941bf868d00ba0cd486b900680bb025405d805900ba0e4414881df06461a3494780c109ee00840928f5900da0a4c0ea84d9249a0524089923503b306fc29c82b483ab13dc34684e50922209a036c021024a04bc1c88293037e0a4406084f7083e154c347806d03aa1abc2fb928f07d614dc29c823d012a1ccc15a41d58bfa3eb47cb406d8d1e030420f8021024a04bc1c88293037e0a4427b8381070a205c70e848d0d5e08f473f84e50a6e2fc2010c3910526070c01084850926045c282402180420e4414981bf05224694036814903b207541c283871fc649a48ca911f012507661c88293038605248608a45017607647bc41d5872201b40a482930386075477c8f7900b202ec0ecc08b24c907561c8829103aa047c34681d9066a086493241d983aa1a341c882911fc6047c03680c109ee41ac1c8829102920dfc14981c31496030421183f715de02ec11880131f0e3ba20eac1d9072201b40ea82910f020f542808be7089e2eca280c5010a0711444cb450181da11345db43d5888e0f545e6844118190f567ea8989088226920ecc3910522030427b85531c3a1abc2cc80ad024e41aa036c39105223e4c8d280c100da02ec02c8eeb091612f425d81d907020e1416f8f090e66107c2a986bd0b3107668d2806d07220a44060811f15de16b411884df0d3d024e6b282bd058236d2036c011003600740458f3c8043140c0ec850307220084182838500da030427b85530d5e13941c8829300420c141c08385091a140c40881bf03860a440498127024a017411e83d5248a3be4280448d891a03fc282ceeb0291) (ReplayFast.packedGroup 6 0x50c6c9455d8aba12fc775435386a6307a2aec1431b7213147fa89b10cae1a0465e8cbf0d3e1a743e2863b21523de41c0918b09421bf42ae8ed49b73050c6dc8dc79b8e3f545c48b511a022af26e3cba516da340456b4db9934a11244ca4d4d991235347334d659aca29826a6cb6d1a9a2b5a6dbc95912e225243a591589b6b10f45ec4db1a4522d8a6d6c07f01a6342a5c7d15d133126b64d68db1222a2eaa5abcdad171e0d5c5ab49ad930226b41ac89729b630d8c1b78b3a9b5f0e147534dad86c60dbc5994dab9c3e3dbc0d28e991a1536a648488811b4f12a44914d93870a364a6d2c1eb0521306601b90a697c730645f14da386ee04f42f491049b3f09d41378a0c9b2f09d41b889929b2730dc7534d7f981a09d456b4d7d80d2019c4f54d7787de3f026b8c9c11a15204633288109ad724e41b0894e9a4f1aec69389a88f233ac43c88da09ad3059411f4ac5816602d45624d65957a07445a84d5da19208fa50fc28304e2287a6a2c8cd073e233a60fc3811d4d2b962e48ed50b0e2b92526c21b066512062408fb31a892266034806b113118b62eb8fa68ab7156c3164a078716281a42cc52710b10cae1958a4c883b082c20e45398cb614e2556c60d183d28760ce8aac909f009c42748558806215231ac6550c691d76008875c875f12e41d7409789a6025a2f8cff50bda17c4527800f1f6d27e605289f887e3047c1f8414f833a053a24cc499143935662958e0c983f096c60f447b86de11ea24dc6650935197e4748357110d126e24d865f2101355e4ad80b713393556074812087e7174c1f98fc0966f13dc332929887e70fcc67783a501d22cda1ccc2831a590d761cc839b06b904ee1ab813a9a9b074453e47c38c8611cc3e186870b9a1a6a6a5c9070dfa13147e88fe89a8b0d848f943af81e20eba6a1c5f51e7d0ed62ea912f050e0ed269fc39f1d5134f61cf8a5a9a73077c0ee8525004619947954d3786b20d8c4ba4d35862a091c3544d2f86be09ac5194c4f8986313a696c363205d349e1b0836312b1347e1b089649a3309c492a4d158bd2365a213cfed16d50fd61fa842699ff196c6d14cf597c60b7a5fecfc312752f9630080c10bd236925f1c4a10ac22ff22cac53b0b292f861398a3297bf17941b08e8497af09c413c8a2097633e6c2e4901682db08e40b6823a973308e4916823a8f970e6c3e54b878f8a190434d4b4f9fb62292369c3770da52c2e6ad80d11a392b2e26f84e10661280626f869c8ffb154c33c46d38ffa1b4a4e9d1a5212d1a26344918c93273a041c88ea6922f0d544b249078cb626fa423d0ab03a22b2c36c484586961b6e2ee856a8dab0d1c48b44399bea13cc15c435d8856003a085c10b17322e1a085c99302860d745a7843917ca0dbc08c867f19ea2f7c48384af2146467407b86d90db62f8c80c86d505d22c2c085806700d2280458f8bb086bb047c1ae8cf517be2e645c3834102860de44c9890701da2f8c17c8a010d0e0ccc80387770726442c32089d286bb264c585843917ca33d45ef835d170e050c16d89068873264c68a8b8719ea2f7c42388451a322f8c67f8ff517c210e45eb85f90bee3edc86d4d19932634545c386df05d62c2a67accf5028e2e1a5ccc35d13252aee2f2827317310d761ae8be105ca2c2c67a8bdf1576241c2258bb105e60bdc5008be300ee49a47c7858f20052aee1ae8be119ea2f7c68a8be506c60dd463887791fce2aea1aecd1917c633d45ef82f5120e43bc1ae4d1999ea03b45ef4d1585ca2c2c7d58b4f1576342619c8d01823224b267fc847108a293c3db8bd708662ec267ac14505ea241a1f5d14707d647848d94cf3a24608dc064416d808205b20d4cd0b1c3e06a47554cf19ade3abc0ff8e66953f3edc3514a078bce0bd417988968d63003c27b8f588ccf3fec54f462d8d6218b433347eb9a3e281c6d647c98f920aa43f547c99d2a0afc6e845cd8b9a174c3e49009008e410c8644cdba3be445c3514cd399fe07d467a4cc999063a0483c8d5a9907320c73382071a9d0ae68ee82b9248e3a0215cc2b903de381a65ccdf1197233240f782091bed332670181fd1bd932e66f89127041e367a543c08f1f422a1c34f4ca98d0e20f20f3c08f03cd32662118c91a0ee43c42124c8da1a205aa645cc8906870d0c8b8405d89d60172644c74b107a1a7a61bcc3723a225641b689a8990b446c6428d6d03e23992642c20703de3532641c1f10a0307bc6b7448d891a320c64281f10a0132166418e61040e352a641c209041607cc6a14c678d32107a2c0c4c5215e3edc2c089be986f47444b8467589722c6a2ded0090ce9107e20f85bc96373bf458d4c358416390a611cc2303e207fc6e54c239a4607cc6934bf19d92143490a4b2583c607842858f4c96373d8c7f949c38cb6270c1704b0f83da080c6a74a4b9496381a2dec5bd161e08447bf4b0f9a5e07e469f4a899a7207c46fc48179636205c6db4a4d8d063eec54347d38fa60b0c1558dc68fa71f4c6d64a4b9c9e07dc6ad4a139d0e08446ad4a0f9a76381c0f88dfa81bf1ccc06f45758aea3eda503c1f11b5513362668a03858a0b1c6db49f19f76079a4f0c54721cd276679481e303c23ffc04c81d4836b06d47a140df81be13924ebd0e51bc1271e1348eb9040a080c6bc49c5823e0cca498c069126121a608c886892a3)) (q (ReplayFast.packedGroup 6 0x3a040c28149035e071412183870496201448390b71fbe26d4524424b872a09c40cc4243832e3a040c281c50292047c3e5868d04964a3c6d091a5018241d42fa8f551656090c754839504e20d4a0e2c95904e225fa0c2c19709da06120cccabd09522b5a0c2c197038a050c740824f030a162c0cc87911cce02cc6d087ad0c5602540e682211e9d06162d88589098206146d091a5018247b4394424f8a0e0ba460f41c59d02256413789350fbe258c0a182e91101065e0cb81af0042368412780b3049e065c0a481c5157a12a456b8edf0c3e1dda127c197035e00846d0811f197a32fc4ac86870eee3f6c786861b1cce096c758424b8166181c55e84a9158a090c56b41c5835e0e1c3e5868d251e2f1a0cbc2690516050c4c985b1032e07147d58a351166092c1bb85208497220418189a6838b07141bb837116523efc28341c5888222020cbc85d13a1054e03d8153032e3a043f68ba304ea2a9a0cbc153035e00840cb8da0835f3a9c0d781c51f56349c91c41c5a4823b4c1ca8825174d06be4ac897f1a4e0d6c7d58962832f065c0598ad508922af20cbc1530f0626944bf8dd70eed054e3c1814302a63a046dc8d7f1f7e065c1c98379035e368412587911cce1eb40e282210eed092e6e5844915a906be740819904961e441278e3d1cce20ac7584199951a0ba446041979d0236e42d884c1030a36848d291ed1a160e4c1bc8e7b0f6228344e88d9713b906167408393197a32fc1bc920d1c7a092c0cb89d082a7050c0a98783197e09a414289930b620ef40c291a523da342c1bd88b3033206bc71e8f931d5506161c8826913261e0c14281431b420614459885d04ae098c7338eb1042a36aa42ec2f9118106167d5868d030a38f412e82d115190dee08f91c906f61a34245809703aa44923c1ccbd197e424235ac1eb015d16c62d8807f1a16019c4fe46518196033c6b790711a1516c603f88930d6a342a1a9cabd15660e7c566428195e63aaa132c5b110b9054e0a98be708622fda0a9c4491b6901ee140807b02a6418c0a983530ca21e0c13283851d4e2d5c1b1835f09522b7a2aed2831201099627f814504ca42d403f855d1a1601ae475806b1119099627f81451b4e03dc1328873971a110c5c0485186022632411c87d088621ea3c1caab070a3a9c5c784ff08862142328c35302a613fc0a2924f0182368405b86510f0642d403f8d0b0166272a3c1c0b3016a1e0c2548ab88ca303046d088730ca242d403f8d0b00ce24c2328c0c11b4221cc1808d56816f02dc0599026816f25f405b89548c9f239c25488dc885b2e042168b968abb01fc6be8d0a82a7054c6c98149197e1a9c2ae83530dfa32dc76f89b51ece3a022aec1490d4e195c410882313e649ac76f8aa71ece09bc740415382a6364a290cbeb095230420a9cdc702a5141e58684a9164d0e565c484a91749054e1a986631f7a157203dc5210502266c56d81470cd2181c61b8ea7071228d40a1899307222dc40c690cd1fae162c31b84b71d564894754815300f636c20a9cabd176602cc57989d31b4101ee08c8529072a2e6c38587390cfe054c3938bad2146469c36c86e10c9e194480c877b0a0e01ec18a4bad91fa017448c4b9b980a0e7c5e74adb828e265461b8ea7071228d422189889337051c2908c371336367c08c81431326307c6e9915f18222b5c36c86e10cfe40643bd8d349337269c0a191da8a43051c140899b0a42050c3038adb149e03046d08b9b0b160a2c5628628973701fc0678d0a96e301fc68581ab112627f603489fc95b7195c7ef46b580d623f2290c28113361ad40a18881132a195c220858b0a420a2c81b862b131212dc1d88d3f133d266e0a38281133649b46a68c8909523594733499ba4da36dc2b546b5a54617d42aec9591336030435a4441926a019c685893512c62564505903285031574140814920c6110239ec1eb163e0a5235ac0b71b4111062ae82810292110456d86b505ea1cf209dc11902751cf639e88e7124e0e64495473d89520494180890b0732237235acda701ee09945d68b3d0e720dbc33f81190e7a428c36884770db2406427f86b517010996254826495b72aac56d8deb11052b6e56d89af1a6e36ba56dc30110ee221c1ac917b1f6648ba555c98312d20e144aa836d1d4d11062ae8281173611045558ded06022dc408c892d15b537b61418e810d021a7c1a982911bae4072555c55d05022e6c13e83531542379480e427d84fa2e2a550caa109522aaa6f2c0b304ea3792220cb9b1b4e0d4c2208f07203a02cc6f2ce81004236826d3c8ed095223ca5cdcb9b1b4e1a0434f903f0a7e0d4c80e924b215237946f5c30113553796340869f1baf0a0c7408021046236846e8c0cb1add369e4c0844912f52e6e43e8449110529265be8b890c86292469f8b9a8957039425591029b3f2d442548b6c983f369c4844281828e0a02220c8bb09522312140cc1f0aba374461b8ea713260e246dc8dcb106a196c1408ad51b3e148491188411d510a068f3921b243a457c370877b0f520a0422089d10a422aca6eace991c79374e7ea8beb16a247544844dd1986e264c6dc8d7f9b9612a46bf4dcb97ce09d455e4db9934a09d44ac4c1f828e307a3c8c241048a091c3c84c1f8aba030c1a886df1326307c49082e90ec5307e13a91e705d22a322aec1450aba) (ReplayFast.packedGroup 6 0x387c0c6803723d2399c0fc852f0b3e0c1c754803507fa05ec1e58321074105ee1838ea907fa00dc8f48e670b3e076487086070c3a36842dd91511d6105ce0d38eaa809f3abc01b91e91cce07e429784fb035e3aac30981b30796013c43686211d3238f433d87450e8216e2027c03723d2399c0fc859f036e013c03b8e3d0e861d142a786ed0dca06b418e817300020ba40bd41b39d563abc01b91e91cce167c1f681d9050e18848708e9904ee36820d7c1c310da181c1a941ad806e47a473381b7050e38f40578b61035d054e017830300963a041238153138206b475541539d5e3a0430a8037043e399c42b859f02a60f2c1228eab0c56149c130886d036638f2122ce811d5e0c1c0e08ea910da0ff431382451399054e0ec862b02a6070422689fa86f748ac1b9c0d11b41076622381d886a714bc1838ea9029a0ff42df86ea860700bc123804101b208a41818167831a059a181cd0b1d5e1e747558229008247a40578e670116167c6d0830306a638f412985b70eb63aa21a9c229008202bc00881b102d614240c34303819206c413bc82f1c790986120854f0ae21cc437940d99d02036468542479c3e00bc097914480f7023c0f58cbd197e0cba02bc6091c7d00be6b7802f1d520c0c2a0824700ae09dc03d4245848a09046d08e3d036637ba02bc02f1d52091c1838eab00ae0c0c01e8541072e0f2c6b78cbd197e387c1a981eb1bea07dc8378e671d6220043068da106e638f41308d5886e7056402a874f1dee1a1c7864353805e3aa412383071d5635bc181804b00f614ac6b7802d030a0d4c1adc6c90dce069c7624353888e028a063c0c71b410c0e0178ea900ae0f2c6b78eaf048e0f7401e830708020c0c03d81bd0de100ae043859f1bb216ec0158f3a86073aac75786131ade387c10883031c7a0d4c11f862b14c50d4e65e8cbf019636840db8f611cf647b407f85608607065433d90551b650a6e10a8095065d00be0178e8104df035c6b7402f84de091c0178eaf04fb150c13bc22b200100be137824700ae0f2c6b78401005e07ac0ff90011cce142c7c5827c805f215438f87530a5a00bc3058087010a3ac47338da1042a41da137cd6f00f635bc02b824704de3abc70f827703ee399c400827d8196368213bcd6f00ae091c1378eaf030a387c29a83cb07fe00be0178f37074109be70f802f0796100442a82110e421b340518083010a289c6d04263818e3e4c6d0424f83d6477a125c3cd0741015e6b7805700f7035c7404057848e093c7fc8ea9048e35bc125824f00f6187c75581850c36012c01783cd0a52032c21d83a11b422ebc390880100ae1b347338e1f03ee028a127c24b048e093c6b74057837a00ec03f807d00ae014421584e1022204da127c07b0096093c31080cb089a10ec6d08baf004217d45578ea717720ddc4c2424f8096070c03d80cb089a36844fd80511f2601f401d8f6e8497091c6b7804b00f607620c2c087010a061473342479a16071606a8d6e82a73abc31583fd02a506ae2a090a082a73e04754407b88020ffc7578ff91d51013e1e581c3036e3aac71e86130cf5012e0a98145009613fc03f8d0b009e01ec74081ab0192091c0e284f3049a0ae20e2c1450389091e7408cbd197e3abc42b820b03430cbc0478d6e80f7051c146404f82a6012c03d8fdb009e0a3c740814704ed013e0a2811f060a32f465f81eb009e3a041258e670eee3d6c27f807f1e32342c34387b9200e176c810928f0c6214942a582470dc6098c70f81a1049d098e12686bc849f387c679814d159e3aa2123ccbd197e105c37a872f20ca36848358eb1048e168430885ea8497013c74081450eee08946b784ff1b5907166d68d6e809f051c149404b82a601ec027804a835f022c6d0404f997a32fc0d78fdb009e051c45083f11d0232f465f8f750495013e7ed81af09fe051408f8cbd197e093c7ba832f1d4e013c04781c5026e37d49089110849f3f6c0d78e81220e092e42b8c8321ca0ae2027d24f009d06be1438cbd197e06bc1f841c591360d7c6b541af850e13fc0a280210ca23682027c68d2095012e0a9814702a613fc0258e8102a606bc831804f12f2113c4c041af9d02051417a8f06809f09f413a8aa08097054c27f804f00f6054c0a381af023e32f465f824f1c1e051c9408291028a047c26f8acb06660a6c10c8137009636848d2908301e9012e78c83f707360b3414881eb0162092c02581c5233e0eca127c147023e00846d0824f049726ec4bc404f80f6054c0a381af09fe051c148811f197a32fc0278e0f023e137c199821b0eed013e0a3811f0042368414882cd031a05141278103097a196c33c910f037e092c71e8e1f009e3aa2127c29103d63c64010804b1b420b340a281c504963aac84c83d31a15092e29d8f811ef604da0e2c291031a3aa40be8e1f009e38f488781b7050105f60de81bf0501013e0f5814d0dc61bb4027410385ee3c52027c04f038a05d2025c2cd031a001c025810302fa0f1471e8063038606f47558e1f20ae1bbc372814d1d520b1482d8eb2835f054c0d7824b070e3a9c57e896112aa0dcc4c1424b80f6054c0d781450496418c76691ad1c22379443c82f112c1092e84a848b1dd506be0a281ae8487157443d41c584a6399c10c8dd0835f418c426419785ee2c9a0c2c8011b41054e03d8153032e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b411e400f809e000c758802f001e09f4685804b1d5601ec71e819d038a153468583fb08163aa4579860d0a521bdc3d1407b809e00bc007827d1a1606c412681c48097013c0179093001f00bc758804f0006387c025800f1d5601ec71e80831b42200473381f71ade102c01a8ea90e3e18341e687490cf5020e70f800f1d5601ec71e8195005e3ac40018e350dde1c6c6e880358a560fec2058ea9006a092a03dceb1001e3aac2a68e1f0a56012c017804f00060fec03d8e6703ee35bc2058ea90c1a00d41e683a10e321c7c3978749155a15c46d0811d035100c602788011b4213cc6e8400f8096387c018802f1d62013c00183fb0c3e003c71e807b1cce3ee40fb8d6f08163aa40418d0b0117070c14740838a6a00d40c9804d079e2a64714407b809e00bc4008da11ba213cc017400f8a6e187c65e8cbf1f2606e42ac89b91b422324007807b1cce07dc6b780cf1a1612740c484d101fe164a03dcf990ab206e40ab85370b521d3c64791651f6e15a2025ce1f005e000c1fd804b1d5614ac03d8e67010638f40ca808b1ade054489487e281170fec0454083805e020c6858031009e06dc0d380c88107000c1fd884f0dd21b2c38f81510f46020a03dce1f009600c403d802e81073aa42058d6e80f7387c755852b00060fec2798f4f1ade020c016835b0145012e70f8031005e013c001861f009601ec0c6828e80f7399c75880c9038606e46858e3d1f721fe474d8d6f0dde102c372814d1d51012e0278e1f0062012c31e81c31ede0322025cd0b009e00bc4008033819e3682018c02f1d62013c00183fb03d608c410d8d6f1cce06142d081510d921b1c37386f503ae3e547dc8da11f263aac29581a70fc500be0278eaf006207ac01780331cce07e48ec403383d638cc0f58eaf197a32fc70f8211034100be01881eb1d623abc027800307f6342c02580331cce07fc6b780410f3a3aac293860900f6059c017407b8f3a3aac79681b11c7a0f4c0a740339a1600cc6b780c7009e32f465f829a8097387c757803103f2399c108807b1add00ce65f8cbd015d00be685802f1d5100c67588eaf0b3a013c00183fb00963aac2a6860910b21d343a886f50e5e3cd401881531a1605cc71e80331cce3ee47ca82550bd63684043841700a202fc6b74033837a43cc10a85470a923acc7548033250e37620b9c03b037a32f465f8f4100aa399c7ca8da11ec247b403e8a0b01fe130c2b0415380623ac400183fb10b21d4c36587511e6a1d1c3d18ea902a6287471e4153809e000c1fd81b11e823cb473382291ade021c01280a280633ac400183fb10b21d4c36587510dce1d3437a86ed009e387c4278d0b0062399c7ca8da102a235bc08e8e3d032a1ab20a8c02d1eed04760db8051017e2324870403180060fec42c87510dce387c4278d0b0e8e1d3437686090b3a056408e8e3d032a19ec6d9831d1c6a05341e58d6f00623684754808f1bb201441cb8fcf2131047670f884f1a16013c00183fb036e3ea406c83d51add036610c8a5e80973abc0258d71009e1e746b78eb100060fec0128151037e08547a1404b9d5e3ac4027800307f6387c0258d0b01b235bc016811d02a3399c04380a30d8e1bd47ca91571b423e4c7dc411d9c3e000c0278eb11d5e012c68580d91ade00b41fd863d0f5a368404280a30d921b9c7b78db281b3070c70f852f0b3a0fec06c8e67023a38f42a881511b423dbc5b041518a5e43841e583df1d52182c01a8531074104767c98da11f2a3c8c30540d9997a32fc10c80af811e0cba025ce1f0a5e3ac40258d6f01b202bc71e40d9809e064c6af86e30dda3a6c71a825f1b42008475340af84c6013a025c52f1d62013c001804b1cce02bc71e8fb9009a064c2a88f8502f102be1fd8f931b422cd47ca404b8a5e013c65e8cbf043202bc71e81931abe1b8c3768e351f1a368475390f1009502be027821903720694064408b88161fa475440578de23aa2027ce8104de3a041bd80d880970c9c7e3402f95e61e8c54780568007012c017804f02a6000c0458e1f037a0932045ccbf197a000c1188153006e02bc0a88eab0122022c08e91e91cce05cc30d81d9109641a42fd41738a563684758860d0832168412d8edb0eb21d1c0d3854d0a0a15c471e83cb036e2d620a8c61f0a6e27e2001c153000608d4740803702a1000e0a98e81006e000c0a8c0af01160dca001c1531c3e3a040f58225014a399c0a88eab0c2e068c00185a302f60f2c0b98ea9072e0ee42a0819f1c7a055c02a855f1e7218fc292419f83460904295854f0cf61d0c3a286ed0dca05e40008ec482f700dc87581d880073aac2958e8103463ac431481d90796183c3a187450dea1b9437c80031d8905461128e6703d60c1c75481511d6218640cf81d907960c1c0b98ea882a305441e5819f02e7111c28e4151806e05440c6818f00fa015471e415182a21b8c37686f50d5a3e5471e8da1037643820a9c0d90462054c126879d0a8606340d88eab20de3ac43068eb11c7a010410f80af1cce3ee404585a11b42106428241539c3e054c755852b0352342c06c8231197a32fc5718add02e60f9402185410a1e42141df902c82e70f4c27d81d903560c9430d8ea91d6215342b887450e36111c3d1415381b208c465e8cbf1f4a049c7ad404f805e012c1818153244e3abc70f804f02e6) (q (ReplayFast.packedGroup 6 0x139c69741e58e3a067a0f1cfed164d075e21d8b84839b271c5098eb8838b292c5878a0e82f70d640bd41b99a9e08446fd41b7871a06ce388846b1e3e3f7426484c722ed05c68bf80b302e106be26484c710a506b61af8be083531324263870510a5069e0f58bd6832b09e45194193889a04ee2238b76805b0d340c9802d0276418c0a2819524ce23b20cac4ff05fa21ca09dc193027600b40a2924f09fe418c0ca926311d906560ca82fd085906962548914834312a4473419385ea00b40a284ff20c6064c221810283270bdc48641878a124472027ce73009d06166628ccf080631020bec2c700b905d631b805c8277418c1a68145005a04ec0ba84ff10e505d609d802d09f60bf40ba413b86920cdc09d82f511ce24ac1a788af04f2061a09dc349005a0cdc180834f114a13ec09d890f0952221a09dc27909f605f43278876805b05141a6813b005a069c47784ff086e23aa09dd063005a069c27f813b086e0bdc48a413b85ee2402065c2f711cd00b683184f5005a0fbc7758485026604a434b9044805b00b417a82fd034900b627f802d05ea2dfc0d38437172900b6016924f20c613fc06580d7086e064a06bc2fd1701032e27f802d20c604cc9278337030a032c0818069027609a40d4814d1bfa035c58540cb805a418c927813309fe420c428806924f6174c0608415076e422c67080cb19c506167d5884c827704ec180843716bd00b6831802d06920bd40d0402d805a0d241c2402d826613fc1a4818505ea00b45c14185826606b40d7802d869e22942e98185208a10dc01641af82660d3c45285d3030a0c0469b41ad826613fc1a785d3114a06140d689791702475459841ada50a21420d4cce101ae340a0d3ceeb09123bbc84183ef09fe469409990b2834b10f45cb41a197524a344c0419f8cfe0c520c2c411082a3ca40c2419d98b632ac15b8c72832b0bf45c6419385fa2e5a0c4c18911e1062e4658ecc83130bf45d4417b86de05ea0c3cd2d1109061677e8860827703dc09d417d86b205e20bdc36d12a905e680d917a81a3034406b8cd882eb369c43c4173906e1c4468f416b913227fa0b3c0a51dee04bc89d41538862111c5c9411b823613920a8cfb70b79053e1e089f4805716a4015414d80221b5a08ecc6f192e080c61941159a4a359c22f8d6c81ab124c08b40c7801a007c07a40c58c76128a05fc53f1721028e2ed8bb0811711245f54085842235ba041c1eb03c9014e029876c80fb1a8c88c91f880f7113c192405f80be01ec6c682511b2101ee12e82571c5501866758d0703f233da02fcd9d1c6e094c72d40578bce281c17c88f2809f3bb441e86b6809736140fc8d90806b1a0c16585aa806712cc1f54031822a043c250402f83d6078a016c78512f9009e1fc8002804b154c29e8596801f38742d785b3209d001e60c81cc800b32ec658845f18b1000e09384e48003013c0078001000a09f411585431a163bec7558003031a06740b58e3d000e3a5a001c04f0002001413e8d0b0006071413e8d0b07f6102c3ce824d1d523aac0d8817d0a5200a43d18e3d0e321c7c390804d0a9e1b12002c00f009e36ac70f8001001e013c00183fb000a342c0178e67004a35bc01681f702a21b243738ec5029a14ac7548eab03860f7c3af40259d3238f470f8231245636840128eab0a9e00d454a8f20804b186c04540059c3e013c000800300ca009471e80051cce071401383fb08163aa429a83cf07421c6437680cf00be3682002c001009e20042798004805f00c4000402b8e961a1c09140259c3e003c00085a3009e186c001855f0bfe17f41f78d3103163eac16282c305563acc6ec87551d2900166b787b51b410006007804f00060fec75780251d56149c0008d6f000a00cc0c6802f1a16105430985491e5a43cc91081eb0056399a019c0050006013c0078eaf004a3aac000852707f600bc6858e99037a00ec71e854f082a184c2a48f2d21e607ac733859f16c216ec6d0875100a21d1c03e83cb0ae100be001804f001e3abc0128eab00020712002c0251d56003c0278e1f000a06a40ca8dd4800b000c027800f1d5e009475580011ade00b410883fb1b661b8c37486ed0d96028c00280851b4203546858e99004238f475382d120ad00060008e1f045200bc7198d0a805f000470f822907f600bc71e8a1d0e8a1c6c3d18efd1d5100be0d88def006500060258e670b3e0fec0fc802f1a163a6471e81951d3238f42a7804b1cce07e42cf85270c2616ec3a687510dda1b9c3a3831d0ade00041759056805f149c1fd884f0dd61afc30985ba804b3abc007804f000618742a9802f1c7a01846b7807b018a20cc05f804f001e063429e80831cce154c30e88330796000c1fd80251e5e1b2479a885500ad031603d804f1b56003a03dc003009e003c0178e3d00c235bc2a9861d00f6387c41980d5017f342c1ef8414810708542d78c8c80f7000c027800f005e38f40308d6f0aa6187475783fb042236cc37486cb02a2399c8228c3880c33abc3ce8dab0f3a387c0258e6703f214bc2a9861d00c2368433086e3018a05346858ea903860f7c2ca40618096399c3ce8e1f00c248ac68540619abe1b8c376805f809a0084753825105a205d2025c5af01b100be0078553009e18740018cbd197e06e486c81870022018402f85930a7a0ca47d58603051e) (ReplayFast.packedGroup 6 0x2a8c0238af709aa1a7204dc0d30d26026c26b80ef026d026e25c845501fe2cdc04d86650a32145c57b84a109ca4a241e38099136d034e07f80d2839f07f46c1419183de348422f8d468307081c0fd8dbd08be391a0b6c20d03f637ea069c4b901a504160ff8e4e81e3003414740d381e24712040c1df124d01ee48880b9118101b656384a30545007e32c87fc803b02b42ee913112a21e0484e86a30d06385c7d14017a106096a006c00d05120e4406180170102051c1a5801d168a01b431d864101a20dc400f406d8ce6270c80782cb04c10076006839101860a140a18081028e01ec1a5801d0c86190456386371a661f2412f911306ca038c93f911120921d9405d818313462b4c0598190803b1a8c115806c801b0204006801d0cde034c2ea862a81a7020400684c10696051c00fc3c1015a17747b59130803b020400684c10696051c35185d50bba0f02006c08106960e4c006807b201e007c2ea8fd7215e2c5c5cc868502b207a400e8a9e803f02041a58393001a403c31d85390dbe20d40a1801701a60d2c00f87c881a704bc8889049240602ec06880cd06e20ebc03f401f801a1b7c00b8081201e18ec29c81470696056c7638f1b01a21e041b883c0801b050c040814700f60d2c1c490e3108a49b486d856b0c76190c563800d003e13041e0401f8cae1a0481b81051f623b52006c00d003e055407a88168117136c26a90f5205901ee069868701023efc3c483110696051c0a190070eee1ee49478fdb0c763b541b8808b00f60dac18e407b80f6042c0b68447163905b63298447159a24641dc8c0080f705b403d876282db3f4c39a8ecf0639022e0ec808a81a71a1c1a58a5906f21ddc08f8a4c8103051c04040d1a05a4502040c1dd01a22b5c0ee80d1134e050c49180f701021b7c608837721ee1b843bd80d307d62db4606867f0512175435485e10c4d034e36f8c11124603dc87b86dd0e020d2c3438379023e2c5c19981cf181903460ee80810dbe034414482850286034c44282f9126d034e1c5813906e503460ee8081069603443de87bb01a60de422889ab0baa2c5c35184df0d0a1a0c8b985470a4a0adc2f983c30856188c132857902d9034e0ee80d118ee11444d540d183ba020436f838b01a212bc1d9835106f231c41ba877906421aa42f0813901a613a455f8fe705e21754313432195be0c845ba437388a20bc62238bec81a30e2c09c80d083bb0dcc0a180810dbe07741788b170c5a0eda178c2f10c96476c1ef80b30eae238c1dc8b6a85e30bf449241dd86e60bc4142814301020d2c3438379023e0cc414e81dd076f0bf46d441dd8f7202b42ee81dc86e712b40a182f1050a020436f834b076e175463b86a306a218dc1b9864b0ec219b42b3862a876f050c076845123690ece1a5839285e30bc40a191ea86e70bf41b942f1828603b417d82fd10dd03e625c86f1228e4784551408181f202044b380f90102050c17e887481f3051c07c808107e60bc44d58451134d0bc617880f90102050c44083f308a2220a07cc147108a02040a1926d01f20bc41b589a681f349b48a58da881030edc07c83b302860fe41c48c770ec6051c5468b290102234c86f83b887f303e41d98845028e141a1dbc0f90766050c1db8147164d0ede0a3910911a6437c07b83b687ab24ac7f688e681f30ecc1ea80f907f2051c04043f9828e21145f4926d0892303207cc3d50766050c0a38687221203e44918ad71822194c83e8b17099e1dac60643d587660fec1fe838918ee051c1fc83d521f21b843bd8f1723f90ff632680f9028e0ede34384a9162e23545f58be7157a0edc83e43fb8766050c422814705e236a21d9c14301da0ecc46b8649088e2c421d9c14301da0ecc422844705d224321d9c0ed071604e406882db07650fe656c8fed152d0fce63b8fdb07110fae4348b6c87bf23048d38a9687ab109c60743c590d643e21e0c1d906390ee690783b7899e1b4a045c08b181d0c8609c8320876b0de44e2431d80f62f2c2218be681a744d439a8f1f063a43a48e78ade81a3050c223890c819b330406880cd01a63472040c08116d9078e05681e30f010ece2238bee83c7175c85d408183c6269a036c2b5010201b21d7c57d23550e8666b8cc508be318a070c0e901c107766b481dc86e319642608a1084bf097c4b8825f152e0dc457341919b1e06446c5439b8a4226a2185ce770616393a1cbc4e909ce042a0f1c1e318210e565b6897109522d421b5c4470a05097e12f896306d62a3212fc36722d1011e023825e86f712ec8924373910e03b4495435b815a1e047b48045046d077e278890a83bb4a0411d823f03ba077c0b18525020220421a9cac106e22c4a194d2811de90c963aa8f3105a2045a190d06117dd0c7654d883716e90c56517845315090c0e51186df142d0b4600987f2856f10ec4ce42778e1a11ba137c4c504c717c48094261898226e212fcf471ab9015e0c6805682070e2c0814247945a091a122cfdb0489087e105821e831721340c5411b88b6046a12ec7b9178d096e0168a5084af00b489741ab881606aa12ac6830c69094e016903e84a3056469c424d8b9a11ca125c83d13b1091e1d783f2848b00b41da421f894e107210dc6592045086605389f8842312f45c34203a2422a22027c6b30702013a0dbc363036d06ce1b181b283ef))) (q (q (ReplayFast.packedGroup 6 0x111c03280370fae299453387d508a21edc531417780ca03b488040eb820e44241c5803700ca0eec0768311150900de01b817710e203ac17e894c82ef00dc0a188a101d60bdc4a64037806e034c22a806509f603b407587e102ee052421d814b01de29bc27b818f147a43a422884e915021134532824714b5063e08f86871c1249920bbc06501da03ac352838b02720712075c03701a612dc2398643163603ac098883506220a8415a4161869a2282058c5d31aed02463cc8a18806f063c4508065094a139c27e8735035605dc01b809101da2cb487481610bc202c451e81c7815607162238a64816302c41ae80650cb61bf42628677201a07142288a3a838b02c41ae8065015615a4930884b0a6e14941fa8a1a806f00dc048c065094a139c27e873f0e2a063c45081c5127100de03284a509ce13f439b87250c6e11bc0718461035605dc07f8735031e228459690e902c2178405881c70dfa131408b910d01620d7403280ab0242499465080370046024450d8a6b15e2386a0e3c06501da28f421d80ab14de29941ed8d3c82ef07240bb8065094a139c35281c7039603b418a41cb82fe24ea0e4c065094a139c27e87351fba43a45fe41c7835601940e38451039105de03284a509ce05dc51241c980ca1294273876308a6252a0e3c3490d0e4a3c3dc87770b8216020e2d1751a3d06ae03284fb0292063e22e838b086905fe175894c82ef114c49e4065914a019206dce09026d01b67c3900680cb01b445080651472252419c8065147201b44508119125a226a036c0651472050c455894900da29fc8ea8fed14fa05dc515406d82860e2c1dd806514721f643ed834d2112030c36f8a7b11360e440368c8904ea0c2c740406582fe22ac0a188a100ca0b94515406581b6063c530817f1156226c03280ef01a613ac071818114fa22844a48fab14fe05cc41b82f305821c9c064805d08d2295c1ce81a38b1e0f9206dc17f1156226c08880658f322524059817f1156060453e80ff098a045c03292651f56027c53f80db106e1b3a0c7c89b0f322524059811f0d0e3e441488ca51dce03046cc418185ee22820bfc10702fe041c876817721b905fe3b488a082ef20d41c583ba827f1f74070cedd027d034e06988a514e5034e4a380d314f203845148fed146e02ac0b4c4470215038607088a905ea0eea070c0e101da29dc32d8e19216e2c7c53a844b14a903a6385829713dd03860a188a081a703b453b843b14d2293c2288a7481371ecc510408d90ae07bc1048e6e810f02b48b04047977e011c71281fd1bf5011e0fa820f1cdd004e0a18013008e021c33a828d02fe01dc2bf81c8810f021c06980470026115425c80ff15ee13546aa8143011a135c1df86650a2e1454284834702d20b4c4998e510aca15fc149408d8cca145c07f881105c2060414683470651021e0a1801308aa12e407f8af70cca145404392151d1e0b72043c0870026115425c80ff15ee011c934808d0baa0a32046c4d515d21a7a043c455097203fc0098af709aa011c2898087011a1a7411783a8811b021c00980470d32115425c80ff15ee135c0778137242e08c4425408788aa12e407f801315ee1354023869f069e03bc934829480271454069809b01c205dc04682a70026021a046c17701c2026c0a180e901f2011c33285190a2e034c07f84b908aa1a1c6aa818f06460a4c2ea8933047a12840468f52831f1a1c332851706520f1c2508933052505de023814301d20a32070c14301d22ba4023409b828603a402384b908aa03fc59b86650a32145c069809b10120b8c26984d703020304070828d004605dc1168217013905de0748047028603fc332809b05c60a340c080d3010d026e0a180e9008e0a340a180e9008e03fc33285190a2e144c284809b068e0a4c1c290350ccd026e06980ff08aa12e43328047028603a41498933013505a61a38251204103a602380ff10220e4406980e902d201bc1a7808682d303fc57c40e982d2011c148866501fe05fc16f88110a2e03a418b8ff7206a0e120b4c047052203fc40884b901a603bc944816909aa3f620b4c2910a2e14648448691070903a6332851505c20b7c18b921481bf2b2474486171d7d011e02380ff0972115406f85610abe05fc2ac80f9193a405434c86232409037e02380ff0cca0b8416f8317071e3a3c023866501fe0b8428a82df062e48547fb8695097211c422a851301a62bdc87a80df2512101c1a784550cea0c640e281c6808f199428a851301a603fc25c8455008e19d40bb82e105be063c57b90f50942071c1e380e9064627c2074c5190a2e12e422a9123197206ac55184710d2603a40b4418f8cca03fc22a84b902ee0b7c1708c65031e03240e3857f14a5063e6178c7b18d20c8c7d041778cca15840bf8be3189a0322023c177008e135434f417781a6115425c80ff15ee199404dc4a1078e021e28c851701de465477b8780808f12e422a80ff0cca152c06985d50bba026c07c8249046a05fc02382df010e2bdc87a81cb2511021e0c681eb059a135c6218ca7192a321c043824102ee0c143aa81368137026c2ee85d501a603fc25c8455031e2bdc8ca418f844a07ac2a58c7f194e32547288cd50b42068c2ac8c87031e2d8472a8c508347335424a909b1996068c2f1409b8bba08dc04d80478bba03fc25c84551fee) (ReplayFast.packedGroup 6 0x85e3478f0084071a3c76b41e98d1e3b520dcc68f0a49008e3478022817b02f452181f90371077e0f78ce683bb003452f41cb933e12a460141c985ce0bec57d41c582f649244c141ab8bce281c4fb418189ee055a075c41f0d3203ac16282c70fd502160428e1f1a76084c7124085830202147574181841e08346bc417f82fe0604156821f1b79060661a8d4082ff308c0f981ff055a35420b0c17f055a05820bfce751ac207c472b41799bc20ab474f41619846370a0abc15d02ae10c421d8be682bb10f4224845117b1055e5fb844717b5041e016869c81d7080c7268e04802b03ac08380150f5d04b62ea8026802b041c075801b02ae1fc40968829002a057440f923b05d21e2a0aec80302ba04643f8829902aa056c0b08179148220b41c1867f1c160c4c162827682f31fc4401829902b205540ad8a4107060af4405416181c6200c0ae815502b629041c18e9c82af03ac08381570036200a0abc10701d61ebc00a810701d604b441486fd0f16055c0ad811902ba47d40b090130c6e190c8c9881e82c33fac5a2415d86a20dbc4d8882c825b03ac083812d0f5d05469368026825b03b400a4107820e036c098815502b6205a083c01b05ee0bd440787870dfa0b943f740db86720002063c1d10676399a02fc473035604b406d401b8692054200ac161002a418c291851104a6420c323401581d6031c0b0817f005a054401683850fce1ebc0ac81550036055c0ad8015017602cc02f8d870562366a063c15d02c205fc0c081c5018e05143be40c7805a09a40aa815b020e05443d581790f762c5415a8643018d071617a815d02c206040a28269038a1e1c0e3c3391a590716016815082f30ce40bc418181d605fc0b0802d02ba05640ad87bf0302204c08f9020830320b41348339023242b40a287a082ff058401680eb02b2056c1a8832d02fe20b440983570f7d05fe0ac815b02c200b41a8832d01d605fc401836d0fcd05fe0ac815b005a0d44196836106b21f920b0c0eb10420b940b0415d82ba00b40bf812f02aa056c58a415d82ba03ac41081618fee0bdc17a88670dfa1e5a0aec0eb02ba058416680eb100e05640ad9021070505fe0ac81552406448c0134177847232e4013416181d60574172815902b60cb40aa8803105a0a641b4885b057a382a0aec02d05ca2082075c34d02aa056c07582bd0552384a0a8c687251d03ae0aa815b1c3e0aac74a40e78daa009a06dc4f90d0211540d5864309de10147ad834f0751034e1a2802681931a3c35180bf097a1552058c3cd1a1d026e1078e0681230d3c013408d891a08ec013406d811a215c72781fd1d0d019611e815d004d00de01b8953153a0d8c5494037806e0d7c847403792ee0d844b44027804e058401b8091013601941a8835712890196013809b016201b4032923b01a612942738337146603246a58a1e819300dc68c40b187160244182809b006e0b945208a308137009c048833705ee253408c892d0135024603280b101a6139c0648027066e00dc1a48a3f01b628f44d88351012228ca06dc06501da24f2058c2e500da009c01b8349247628fc0588a248193019425280d3095a01b40138349247628f2036c0c911420bd406488a100da0bdc45740c9869a009a036c02702c200dc03282f511620bcc17280c9113a2c7c4518433114e293c22588ac804f03ac0368fab01ce009c03280db038e01b2073c1c901b7036c49d406d81d613e4032806d127a036c49d86630dbe228419c80e70e263fc47678447089a05dc06940e7922e24e206dc02702fd01b6013806d01b601940e48a2f06ce1e5421d80d314de111c2268a65229a296a06dc06501da28f2036c02701d601b4058ca3d0dbe0602036c06508a2009c07586df114201b417b8a8080db1b7c45086631f7a030450d83391b41009e0e581510162009c172889c804f072c013815105ca24ea013c1cb02a203ac03281c5004e1f44228826f1475009e075868d251e047c03281510396036c06984a509ce1314358802701c61d9431b806d1f9a3c3c5528351143e0b04519406d81ce01b40ef402781d61a3408f806502a213e409b80ab03ba421400581df054a143428d80271a86177c2b541df8d1a047c27c8d811e1d0776346811f0cae3f3419a8563104d036e27c8455029603bc0ee811f0d1a036a0eec0ef202a131458d8ac7162907160e2835700ca139c25287950672114451987630d4e46820e5c8a1028602c4075815111423efc0328871113e22741b387950389054607580b100021b7c45084f91f563fd42b580bf0b46072c37e8cb7098a007c0a841cb8672227a0bbc7a50f4e250c1d1894081d702c401b80651162253c0bb87370e4a03ac53384e901da050c54288a12476034c0e5839f14ba07743b280e305ca28c49348e1883bb18dc01b81dd05ca28c20eecf8f1c31072e03284a508c60b1c23040eb806e02c445881770e6a3c7c01b8065015603aa0e4c0ed00c905de01b80651d9e111c22680d314ce485c52e40eb947e206c51140b19bfe00dc0bb894f01d602c20bbd14302ed02c60bb82f511421b7c01b82f5114228fc01b806503923b3c22380b0839300dc0bb894f059a1cd478f91cf060502c653380d308a2113421d8a8314ba02c453841c581a606ae321903e81230e2c048418f820e05220bbc17721fe019432483ed00ca)) (q (ReplayFast.packedGroup 6 0x22c06d82f71355036e0a2808b01b60bdc60940db828a036c1b1814500fa06cc1c682790122000206dc08b00fa036c0f582f701b60bc20f5cb8b09e22ea206dc337003a0cfc19e8b3b01562602045c07d098a00540ec80db03d6241c07f8edf0c76190404581cd086a086c19f833d1675073676f80ff120e13140488699026604c408b89c11b4a073210dccbd197e1a7c10d820286e30cdc19f843483d71d8c17281ea81b701f40f580db077e0054262890701fe3b7c320808b0d3e02440998131022e27041e0873d0399036e03e81d906e2036c48383bf85ca1d8a06dc07d03b20dc434c83bf01b62dca1dfc07d03b248ec1cb83bf132e43a45a943bf83b21a6403e837124760e5c1df8b6512e6129421f8b4908a61d8c58f82f313cd0efe0ec807d01b60dc691d839717562cec874898083b301f40f5834903b20cfc00041d980fa0efc0ec90070c761ddc00a81e986e207a2237c38519fd07ae4c08139088e2e2a0c1c1eb0305079e0f581e685c707ac17140af83d602ba235c1eb1951009e91e802685bb0b74013401d803a009a0f1c1e3004d0d6e1ad8026801b0034013446983d6427a027c1eb009d059e0b3802688cf07ac650402b83d600aa231c6db004d11860f58674857b0af4013444b83d63462122c245004d028e0518026888307ac7a74435a262009a216c1eb19b510ae0f58c90884f07ac644441f83d6326220ec1eb10950cae0f5832a883307ac40e441783d6278220ac1eb17e110160f58b24824707ac09141b583d606d2200c72d004d0ffe0f58b1a849707ac12543fd83d631d214ac295004d0fee0f5928687f307ac7a143f583d6127a1f9c1eb1f950fc60f58fa487db07ac85443eb83d641ba1efc1eb20010f6e7ed8026878f3fbc01343bf91aa009a1ddc1eb1df50ee60f58f5e876f07ac87343b383d61aca1d6cb9f004d0ea60f5883c874707ac878439f83d60fc21c9c1eb15b90e3e0f5911687132bbc013437583d61d9a1b9c605004d095e12b802686d707ac786436983d6373a1b3c1eb0e950d960f5913286bb07ac739434f8f02009a1a5c1eb20ed0d1e0f58f24868b07ac8a9434383d6453a199c1eb1f8d0cbe0f59118865b07ac3e0432983d641c2190c1eb1e510c760f58f2682df07ac0b7431b83d63c0a0f4c1e9004d0a362e58026850f17240134235846a009a115c22b004d058e0b1802684db07ac7a44227844e009a114c229004d08c61188026844b089401340ad815a009a054c0a9004d08861108026842b085401340a5814a009a124c1eb051907860f581e0847f0a1c0134237847e009a0eec5db004d05960b28026834717440134171846e009a0a7c1eb065d051e2ee802681a3034401340e9828e01f643180e9001a053c1a6807d0306009c0b886870eee271487283910571060e5438777200e212c89685a90a7e06e203ec0e9029e0d340068027030601f46fa818301d2053c1a6800d0346487c64541a381d200340c1900505c501f6124807c830703a40a7800d004e060c5b591c1034505c65b580e9069a00340b88026834703a40a7834d03062dac0068027067a399a0c1c34d001a1a1c08f877724ca40844e2912d1d8d053e074834d001a009c0a78b6b02e30cf4000414f81d205c41c880e9134a05c456a80b3001a009c13681a32212303c343811f069a053c8108fcd1dce2fdc30080c11a29053e0a785a90685053e00690f120a61a1c08f834d004e060c0ee875d012a466c6ca8c25188e053c28f417181d244240d18687023e0d341988fcd1dce05c20d1c0e9069a1a1c1bc89c52212303c4d2811f15aa0ddc05981711dce124c248925b189105c64d28ad50166303c1bb8be517ed03a60748c0f0d0205c4013834f1746218c0d1831b181a195c31d864101a20bd47d88de712410c6e17b8ba2834703a4607868102e2009c1a7869c81d303a449082f5174503a618d89a501d22e8c1b1831d24762b546008173106e0afc160872703460c6218ec171004e303425488d517cd03a65d1831d17462dac19c865b16d6269435280e882e32e8c0b8831d85ee30320b8c17106371d8c1728ba282e32e8c19f8ad5134a0d7c0b88fab181e2e8c0b989a482e3196c5d181eb247e2b5419f8b6b03a2269417a892101fe04640b841a388ba0bdc19c833f05ea0bcc6068b6b004e248450688d517ce068c03b8840863311a423c8466834711745f384eb08d20e740d18840862b0d7c8ba896486230d7c13884a509ce0c2a043c087004d0c2e8ba8a3286070cec69641ed99260c0c0f781ed18dd0c0e64b81f518d50ace17382b31b7a07ec69142fb85663482173c2e71aa207bc6a042e7840e07ec7214191869a003484641838d0e00348b34115990a060c6e4811503e236fc22f8e5c8307060c0c8879e85c71d2c41e869a81171a3c04542dd8d1e48ca068c68f01a1059e3478166806b1a3c01a42bd8d1e2b9215bc68f09350ad634787c281471a3c05142b18d1e15d2154c68f0b010936347824c85431a3c34442958d1e0c6a149c68f20510a463479046851f1a3c5fa42898d1e1262142c68f161109de34783ac84eb1a3c8e142658d1e467a080c68f020109863478a4684bf1a3c2c3425b8d1e40e2128c68f2195091e347900c84831a3c816423d8d1e3eda11dc68f202d08e63478ffc845f1a3c3c9422d8d1e3cf210fc68f1ded) (ReplayFast.packedGroup 6 0xbdc05f80750716032c0d3405f809e0bd405f807500aa0c141c582f7012201ec02f88bf01962b4202fc0eb118a085c02f40eb812213e4065901508c2092c06dc699026602f2065cd4b039902fe027830507160e1402a811906ae0cdc04880bf036e11ec13490191d06067a05fc091009e0c141c5838500aa0d5c19b82f5017e01ec065844b0719032e0488119066e1c4439d8705098e139c1898ad3052e03bc2308e9c80f704641ab807b1f3902fe08c8357118e0a4403dc71103521cea03ac055009e0b9403a876300f6024408c835720da1c440d9873b0e0a06bc548407b80aa0e2c0278305070226c4076807a80eb0e2c027830506ae01d41c0801501222e84340926b06ba0a8412d826480eb0b94027805500ea0cdc04880bf1646032c54840bfa1d206cc2738f9d151501d610b807480f7013c17a807509f201541ab830505ca0cdc46b8681012201ec06d8b2080f7024480a84610d3204cc09480bd0642075203ac055009e0d5c18282e507160cdc1c182f500ea0bdc874870b11ae139c1568b2101de376a03ac2e505ee2cba02ac091005a01d403e827b05ea01540fb804f02320d5c19b88c103a208444928ff50bc202fc488807b028102fe3408ff50122074400a83370bee17e411e869b01d61c24187829704aa02fc0dc40eb9fea178438087fe80eb0bd404881f700aa013c016833700ea23040758a4f03ca2492075c8c103a204641ab83050716244403d80eb0283099c37f870320323ed442984cb028103ae46085e10bd22e844924075805a09aa02ac04f060a0e2c02a838101220b94016805503ee013c19b89b116520794546405581d607dc10c80ff0cb61314027830507160e1403a82df00aa06ec4e790368377086407f865b05be06ec6f34075809e0c140fb80eb07160e1427c82190cb6131400a873305aa1dc4123807500ee087c11c8ee5054e008c28a83c907ee139211cc01501d6013c182838b070a13e40fb82190cb61314399877105aa091c03a821f01fe01dc14f903709f2161487a8261047247dc1e442478cb6091c79889be848f086426282d107b240da10cc0ff043103ae07f81f70cb60b8467f804f060a091c048804f060a07dc1ab838b005a01f413d809119fe1ccc07f865b05c213146d28c9b0ac2024467f873301fe196c1708133026204a4522870f01d5091e32d89071dbe42dc60489ce83ef0bdc0fb4211833e1c1c3d4414181720504133847f0e061b0420d40eb81d61f4c190832b09ca31b41618c5683ef00b456b804f023245220d6d0a505bd032e25281f6809f0d24172804f0422032c0768aea81970b9410881ad009e032c00a826f08a21d8a108c247035a032c1c582110399091e02780ed012206b43408129026613e40658a9b06222d9c22a901508c20dac34c80bc835b0244027833704f206dc17b804f01960b9419b8aed16ea131491d8b69094a139c17989e91fae2dcc0d68a9c809f00b402782f716d9013e027802d01960b9457380ff071600542628299146a3f5c123832508dd0a66172802d15ce032c1c581cc809f00b40998131019602441728ae701fe0e2c17b8b6d1a96131476f89071b4a045c02789c118cd072e0e5810a81970d24065426b84d62302148d25915ea231a065c02d0532032c19b82f105ea0244040827b071a1c4c0d98ff111d23b3c470805f05210bc61a882ff13620d7c0768a9a8197032c17882ff86c60bd432f42f185e2032c19b82f5012223a40d988b507190bc6016829985ea238a065c28f05ea032a148c0ed11cd0a3e00a827f8d023fd42f8869b0c3219ca132c69b0a8e04cc4304219898a04c408b41e586de04640e881e51035085e0488349002a12dc1ff864308e60a4417189bd026a195414980bc8423198c27c80ff002a1a9c262828f206e17b44838fdf05fe0c9467a41e98d0e07661a489c4832b358c69582bb1af504061ce80e99f8a247a062c11f050902064418081125203143b180e911e2003488480c311ca230c1a8833d0532211a074c3bf018b020449486df11e2031449380e900fa3fd4340879b05e6225458f88ff0866244c2fc85f7047a404c34e869b090a024409480bf1dce2d72074c08112523fd433186810f3600b41298211097a15ac31d85a3003e06e2062c08112521b7c17b88f0810303144418081043223c2062c0e911fe0314221890a818b0314343808106e223c2074c0c5110603a405584ff00f903a604088f1067e220c4858fd5124e0314803863b0eee1e6c0f440c591ca0204478888306c61a943cd8fed0e721d8c3888735032a076432d845d1d9e01f40168819067234b4385827f052e0aac3e488951c3e4444751816302010206040834d11ca003419e88c3084e4562040c34d001a1e6c08f8265010240143bb80c50c822d7420e85a91412085c1bc832c810303a427d838b0101099644180ab01d1086e05681472089076649381d911e203b4074421982e6230a0cac6a50116246c0ca908300f9076617b8926832b1a94045888308aa1a940458015032a239487484e90876242c226891311fe13dc1f783bd096a26cc6778d77074a3bcc20783e304320144132419588aa1a94045811f0d0e111c21d890b1dce244a045c14301162eac0a2807d130204e40ca81eb03b22cea0cad0e909ce13a45ce8b8b242e11345bf40db894a139c0ca408b828a)))) (q (q (q (ReplayFast.packedGroup 6 0x5b60c58c930452010422a80571e8a05b41c7845682db08a409981fd02d9062e114804102aa3d0404787170666142c1ef806282db08a4020845500ae3d141c7800480af015c0b6903b012105b60b6805708aa012426d843482db40ec02b414389b61a82061c0c3199d0296052802280af015c0a1816d031600ec0c8838f049e06ec0db8c27058e30fa0c5c485091e0f9c0b6805709ba1244249813703220fe40da858f1df20d340c581ad0efd06ee63082c7199906de1058c55058e328a0c8c05709ba05b4048813682df309c61f82bb186105b60aa84db08b211542478485008a16b41f381d30a7a163c136864702620af4350414388aa116c0a1804501ea04440a18045091e12141f381bf03a5050e247848507c6015c26e80939c4e04da02bc48f090a015c3ce822920620f9a02bc09300ae050c0064057891e12141f18093090a27040a181550082116c24880a5004601c48f7867100ad050e8df81330375024e0aa845b090a024c0a18041209a0edc29e91ef0499050e049815509b2116424784850826093c1a1803b07ce171c12f40c384123292049c15509ba1364056841301220884146822b069e011426e834f08b2115422d848f090a0d6c07a825f1da1004600683671019002600680c30012004490f816e80230024061800d06ce0d04220828b028621940008801032216a41f88093002211540158c25182e24ba008c00d01860d9c0a18441012640aa004c0c3001a00241a083668013030c0ac8093001a05b40f78011001208b4197816fa00e0d9a0b6c00d012637d208ac1cd0239030e049834d018605c408a800d065e48c40b781b705ce05b417d800d036e030c08a8093069a05c4197923102de081c15941b782da0d34733416d869a024c006816d0a0205b41a680c3012605c408a800d065e48c40b782b31aa505be006831d076a05ba0b6c34d001a030c0fd81f11d01045600680c301260d340db809301860d340068c8502e20fcc02481150216028416082c71a49030e1a6816d012600041c88143001a030c0f482370b4a168c100869d04b209f4197831d03620b646a78d7322260c2412a88e919be04246944259901a003212ac30904b108de0498237001908060068093040105b6049800d02da1a743428237901a00342a1819105162d720b6c39103d2000411b819102d908de00683910126000411b831d101908de29f83eb1f9207ec406832f03620b6411b911301420d4c4cc42379b820ab47294201832220320efcc7d18fe13920e6cc2d040230a20c1c1cd0402077c6744093a1ca060c1a6809283070d340c184f3001a1a4c0dd823724ee010415c4237a1ca31a20c1c693069a0034093839304ba060c872823704aa139412d8cbc84bb00340978391069a170414580d9032207a400082610d6a006412e4261872203640f4828b032204bc005825d9e620b2212dcc9303ea31f212ac4f709ea055a126c0a70045070e1f181c307c100a61e887a30052407a0e7cd171a0a07f467d40798a160eda029c05300f1018e249848f08b6018a025cd890096083c0e7424799ce07f467641cf839e362211cc2391a92084c736423983fa07ec6ba42378b4e280429f8b5c843b0e8c1938216843307f46bc416d82da003210bc3a307523e7c0f041ef8b5207ba0f6c1ed0571084622080090d7107e6235869e83db01b48728cc883ab131415490af0a16146c0ea41bb83da43940dd40878122021a0f2c5c103c907de00d825c83df020c0064171a24605c20adc15b0c6206e20b3c0a902cd0796321824c827f02e42f4813e82ff17cc0bf40e181c207920eac29304821a7a070c2f501c105d65a584a9168103860ba81ef09fe051400b81f701c2003c83190830886243432581f911ba1d5c05981d483f300b4343811f217e401a0fbc01709f6090c85a88cc81c307dc00b814508862434482864b016a038445d41f782ea07bc0a28017097a3f5c4688431119d05d6831817482fb05f442f41758eea1cac35282ed05de13fc27d8017028a090c1ea890d2106401c0ba891c83df079417a8145002e13ec17988910952418c44b41e585ea051427f80171045076e28f823683ab0514831801703aa2afc18088ba83ab3f542218ab483a320dc55a41cd99a633a20ddcc93037607bc0fe8c9e8377325c0f98cb481c30ddc2f480e10d5506de04683692245018e031802280d735f403541b3836631ac63c820918dd06ce0d98201041e327a0d9ccb5040a325a0d7c599192632d40fc8c6e83570e8c1a389e4801f003c27a8095035206ac26f8256824b049456f41ab801e025482e84f5001e02540d48b4f1c3906a61d1814f091e107a0b1c0a902c608da092c95d09520492007d24f1dd6058424485f3001e10ac5a741a793d6110c4f6417f878615e484d41619e0a10a2044c5a10112076a094c69902520e3c0048417065e0d2418e81e102c105066e282ad1cb104a609485b5082e0cbc2a3817f063a0c5c0f44129871e002410e8417065e0d1410580eb9ac60ab469540d59a9e07cc6bc40cb890a035202bc057035502fe1d18410809f00dc0e2817b06aa013c4ae4075888e112403e405f95860156228843d1725013e02a8337009e0d5c02f82f705e6139c2528a3305ea02fc00a809100f601d4462888b06ea17c48664075809e0154048805f09ce0cdc1ab84a51466) (ReplayFast.packedGroup 6 0x2c5004035801600d20edc00b19910236005808c83a7002c0ed41cd801648c20e4c00b2539071600592228377002c13a404b8016012a0dbc00b185506d60058de88363002c1654171801605c20d6c00b04590676005869c832b002c754419380163ac20c8c00b1c3d0196005806482ef002c0bb418d801632fa0c5c00b197904de005813682f3002c19a41418016399a09ac00b1d5504ce0058da08263002c740412b808a003408f81350016003400483690ede093a08dc20501790116005800d084e002c02280110012062a022c00b001a10b4020804524260c74089c00b0f91029e00581ec8137002c0bb80110011021e57580ed12bd01b6005806d0019011e104809a8033002c00c8cf08023002c0538011010e011c2e98da4814f002c08940118016021c023801100161a1c34986830d150046008809f80161a7a008c09f001605c40538010813f021c204809f0016135c61e81de814f002c1c889c4813f002c0538409013e271408f8e1b06f2173a04fc00b010e102408d869d1e622c54095809f1925044e15c80868213002c406410580162c0c1a740eb801610e2000c00b00010396005856a81b7002c0a6807f047e06f4194814f00c903560a2808081a70bd404040c99e8e01240c88efe817b002c75740a180160cbc6fa832f09e6002c15c409f801631f40fa8cbc8133002c036408580160214014808f06360e8c0a180030123002c8b540858016019493083a9009f002c350404d89ba047c10b402f80160212014c00b008d006600c8e6f0426353a00cc1fb0431002e098804f0032024404c8133005239c46bd800b03e23a2a014c34900321a6418e80eb02f207fc0a0400b877604cc81d802f1bc6346c6bd82ad02123a8400581b11c82013405080288133024400c80db0999013e048813101320b1c501809f1b9a07c40f989d7009d026604f8099058e378409981ff009d026650183bb207643941a1804f031a06c431b802f058e026406a8ce51b7619ac072409f8692006416382c5055e37146fd84151cb100be099802f013e006469d82c505860aac6bd8d2b1ac603747988699017a034a04fc0910192006404f80bd0d3204c426640d59d820b1c6ef402f9c4e00ba064ce27013e00be01d8091049e00ba04ccebd058e3772027c2c71a5500be00c80d51d0e04146ad4019812200641a4822280331ddc1a682e3080a0ff4098869506ba0c840f08099005e092c2728f3f003100be3e7883b092d00660f08019005e146c711869506ba20ec027819c805b00b408982cb0191064624590c48317011c0064185875e08f2005d03d06ca002c18f40b1816234341e98eb481630f3c0584153811e419a094ccf903fe3372072c52901c9017e0a98b8880ab017c02a807c8217174c00440d584d2271c06a82690416081c0f88eaf1cde04a47618185008a1fd408541858416081c757826902523b0c0f88e6f04da14344e482af1d3d035606a8d79041235bc0948d7b030a09b428689c9055e358a0c2c0450fea06520bdc8b711b20db447a40e587a2153c0728572824b191431f80130371032625e802d075e032431d80d0806f00dc0e2835502f6049209fc377027d05ae2b585a3047901ae048846280cf01ac070816b1132019c481416f808211a2030c061048e083c0fa8cfc82db281422189fe8227196c25e86788053044c68d8ebd00523b020a1ccbd18fa083c6674135a4c20cbc932411d823a0bcc17b82e513bd04760e489f705d6276a08ac19322d9042e74f82bb1bc103963a2871b01421e8a049c093005a15aa049c253002a195c25e802d0f8a024c7fa863b003e0342049c4bd0cae1f14129801501263fd431d83ed003e080a065c115023a081c1068c6a813b1c8c20d4093897a0054131406383ca41ca002c093045240c4049813301261b0c22a809304521e7403180571e8a1364097809d000a07f4649840d237d0016049812f0f3a018c002845500ae3d146618cc7184231841e8810911f50276002845500ae3d146588c1d0b2232cc1e888fa8127015c22a8f4500c6001422a84d90826061408540638126137403191fa812708cc34c8c63058e335a002c09d000a024c34c845500ae3d141d0409d8126001426e91fa81270014031c369045500160aa845908aa116c24884930126001402280f5242a0a94098812f0222018c7a0832305c1018e26e84db09b227141698021013a018a002c0e5199e115402b8f45026a08a406583b7000a142c0fe80d9192504d632e80e5999e024c22a80571e8a116422d84910926089c0998e230b360a9464982e103fe06c461d8c270772117c61f40cb882e08a2049cccf026a136c04981b11e82324c07280cb1e82324c0d8865d01cb089c1fd85c503fe05ba049c0930262024c26c845500ae3d1409a841309b60394350804500ae115422d927f01ea08fc0a283c081cb050c04940cba4fe1a82049c13509ba024c09a84d908aa015c7a284130196089c32e40cb8196124424982df07760394174818b02da30c20c5c2ad059e314a0b6c45500ae3d146568c1b195e100c1e888f681cb115402b8f4502da062c07282ad1a8a32b20c5c45500ae3d1462e8c5f182a100c1e88afe82db115402b8f451876309c0728d44826b055426e84db008204d49138133066a0cc47a0808f0042018a09ac22902da04d40a1c32f0285)) (q (ReplayFast.packedGroup 6 0x138c09181088047174c81d802300ca074c0db802e804740ec01184db09aa02bc00840238012102c20380430a660274247845b08aa015c0d981af02b2023c0428249004642e4039913e80af115402b8f44813b102c2038ee709ca002481d80c1031a0cfc05b8c4b041e3112033c00900cd026e04d83e50035022626f809e80f704fc26780b9027e04f46d184cb0dba11f404e4063a186006e004807b011225ac06b801b00c605445d0835d018e255a031c07b00c6262a03dc06300f6035c05380a9828a034a053c06300f6006c081808101e2007c5e8407b803602cc06b80a70152054403d80ed0156006a059c0a70152006c044828f01da2d2a053c01b0126005c27d808902ea002406b801b249e030c05a837d0dba1c0400b80890d022e8412b85e108621ffc557401b803602245a680d70672006c05980d701122d346808ab68113029c0758089014f018c00d80d7017a2f4c0a28093014e020205ed063003602f40a2890305fa2f5205ec093061902ae1478ab4811302a4031801b01122f4a053c30117a102264c580ab176a10bc06180ed00522f42031c06305ca035a031c063014e022446681450152035c21d80c300520bdc58240898112035c18080a70126035c03182ed160902ce00d898e814f006c06b806305ca2c1a031c0890036018c0a281031205018e04488890126051406b806310a221ea031c093028a035c78980d70602024c0a284fb0c0e035c12188b911b63c1c03580b3231d006e00d8103014e02f4031801503aa21ea031c0d70506262a00dc103017a035c14180d7002a029c06a80a9003603cc46d80811e22018c47d40f3802a1a9405380e783aa022a05ec0e7017a03cc08188b881e7035c0a281008037006c06b40e7817a035c08180e701aa006e080801b0101039e08180d7014e039c0a2887b15760f14466878f01ae0cfc179802d111d039e06b8103017a029c33480a90202043419f80f31d9e111408580e711ed03ce05e80d70202040c2f283610e6a120c43d40eb8036035a05ec0bd028a02a405380150d4a075407940bd817a040c43d40bd81d602f2081c2f501ad03ae0e380d6817b035c17a88da814f035c17b80d7023a040c06b80bd17a209ec4c68303014e2d2a05ec103131a035c35280eb16960cec1ac80a902320c0c874847b09d240645db819f0ba607cc05e41038d4a035c08d812b131a2d2c09880a91e2243a45e484e9020602240778bb703c2022a098c12b01ae046c5a58339131a03841cc8bd082570bdc06b411b81ae046c054811d828a040a08dc0d709f6029a06ac0e101a904361b0848117be09cc23b84c71465042e480864311f5035e004810b12f2035c05480ab0012035c09d80a8821700244bc80d701522cc40858b8321d213a409c8b768217002406b80a9102a10ec06181bb16f5035e004814511d6418c06b40a78036029a080c0a90d4a006c079c451011503c607680a8814f022417b8bd081131144054402189ce0d8425282710615006e34380f10c0e0c1400d81f701d63e4415a83db038a1ddc80385c1056208f42a5833f031a062c0ca8135073e048c294856d0282029c3a1861b0dea064c0448021026503c633480f10cd20c32078c2f701d702a45ea898d0876030c07581d10e6903ae08f883f1d9e111c5e48277176d02a600480eb168e2df407880a9131103c600480eb168e2df47d582e5160103ae5598009131204648638b7c815302a406e88fc815303c45e780a9015a0f6c1e040a9867e03aa052c0a9014903c607882f7179903c65e78363107249940ea923b01c601f45e28ab30ee62aec39282c1067e0c641ce8401078103ae0b98ab281bb00240c740d980123692061c0c3177a051406e40c3930e03c40798bc301d62d0c06180d881e700245bc80eb16860bd447c8f1105ee2eec91d8bc081e303b45e040eb8156111c5d740dd91f2002417a8b7881b32ebc27490e9178620c413f87cc818700245a18b7900d601e41d980c715610286319862f0df5026e0da83d30306002a048c0090291017e004805f088e075a041c637020101e60048a4080db002408e404786be0d8c56f80ed0d750116086813680533fd434080e5033a14fc31d801504a1007e00a8681033a3fd4262801f02d500360758046801301b40068009005201140368009011e00340488143029d0116041800980f2011404d800900da003408f81370d0e401c2ec85c7002202841c881fb01ba435c318864701e611b40a9822e8137002403684f30021011e04d804702360642023c047240d026e09880471d0d00be1d1802f02863db406c407980f201140368777001a00242e3801102b240140c28485090e00aa03cc04500da003403c809b03f2401c27980a124c901e6078810b00f1020e006806d005d01e63bb804480db04ac03c8083001a01b40ff821d0186062a0ffcca7031a0824668406d8256020c036412ba1ca04aa041c39100f304ac022800d03d2023c03c80828017002c14041838016060a065c00b019506ce00581b28287002c0a1416b801605aa0fdc00b1e95058e005816283f3002c0fc41af801606ba0e7c00b039d0186005806083ab002c0ea41f580160d3a00ec00b003907c6005843483df002c21641ed80160f1a063c00b018d009e005802683cb002c34541e380160b72068c00b01a1078600581e283bf) (ReplayFast.packedGroup 6 0x3eac01d802ba1ee0212008c0930021009e013819d0d0200aa013c0270057022c06940278002009c076802a804f009c015c0a900f9009e0138015001201ac0158ff50c761904128802d89f6055a015c0090c6e301c0c38fff0eca039407181dd02b6044a013c015001201ac3408643004e078c01585f905ee2fb45fd9083085e01f2000c02d12e601a419c8000805b01a41df8fab0116020417a80688057002405180e4804b005401640238bd201ea00cc00900d5004606980c4801b003400880491e8e01dc07c4011801a0444006803d165601c400a81ad00220b5c26640118012003401e8b2b002a40544d9863f0022144c0684011801a405431f803d16560054008800900e206b40878167024a0eb415140118012003401e8b2b00e206b4052845b021e059c1eb83dd00ee0514183828703ba04b4357847504620894092923b0c7e0a8c0c081e9004a156c11d80df0115003600c803d001a3d942a2801124c214340f24019801a1aba008c049001b420c048400980120034008809f0d0a1a1c0f3809880230064006c01100120032008c04b00130024008801701b10046004802b0036113c22680bb00fa174c011840d074600bc00840098056006c21b8443089a00cc5ec83c1001221240dd8beb157a010c0b98994808700ac0298033a0c600ac00d84370886051406c8003120a02e41808bdc805f06fc0de80010066073c02183cf03fa39aa015c02b0176016c02c8011005e017c030806507c2121c05740658056016c02c8011017600bc02f8495015d018605d858d01b1017e242848f038500be017802a80b700ac02d8059805e016202dc02b00b6174c06c405b817e0042015c0d909fe02ec01584ff00be0cfc0004059817606f40df83e480af00540ea8090803307e400c4053867e0022025d0e50422076a022c4c30035010e68b83cf1d7500ce1e983cd1a2607f467c403189ce417a017c02301b100ae6278090804b00c4029400f81fa087c144804480170ef400d400780ea02c422880b28007000c002c4ff0035000e1e58007000a000c0a2807f029a06ac1224007800a000c003817700ca00bc11f802a800b003c8418003000e019400b8005217a010c1de837a800b495c00281450006001c0bb8065249e005c033823f08ce033c90c804a800b3bac244906324ae006c001800702ee493c00b84fb000a015c30e808908450016001800700c22d3a001c155000e493c00b84f509f6418c0018025000a002c11486250bde025c21092192456016c02c91a30192006c02b811f050a05940cd803280170514012800320c6493c00b84fb210613fc0248f33234a006c84b805701ea4992002c0250006001c00b816f011a02ec0de91a3000e000c012801702de023405d81bd000a13d400d8f470536002c11c83cd07a604a4689408d8c4a0d2c04640258006001c012862a8013002408a40cb801222f2063c00903d501560048054818b00240c440c3801226b2060c0091d4502f6004837e8177002412440b980122e1205bc00912f502d60048b8c816700245c540b180122e22055c009172d029e0048b3c814300244f1409d80122b8204dc0091665025600488d8811f002459c408580122aa2039c00912fd01a6004898080a300244b4404d80122e92020c009173900ee0048baa8073002459f403780122cea019c009249e005c0b680e1034d00ae0a2807e804b009400b84ff005600dc01d8215047e00cc0a2811f00720e2201dc037004a00ac00b84ff1e8e001427a8419028a047c932836b007311940bc40378056001400b84f5008249dc114402b89be00aa012c017004a13fc7a380050006001c27a84ff0036418c927801709f6051406d8056804b000c003862a8007418c00b84f509fe000c01584d909be00940e081bf019a010493b8256804b14f42cb80250aae10a2015cf050849000e0158017012e17bc29e81550006031470e400389ea005c003853d005617bc2f9861d02aa06e422c8097011a04bc0018633022500ae0158095000e13d40d482150c4d00ae01b84ff0a7a418c003808d037e165c3e384e1005500de003879d0c4d00ae3c68136800f0024003861902c200ac841924f070a418c09686871dd60fd4244842309c201340e4402b800e186427f81610a6e3bac24484bf20fe00dc028807f007215e40e0802a806f001c30c8eeb0912108c1fb84e1097e420c0b080bb006e13cc8248136806f002400386191dd6122421184df03b212fc83184ff0036493c01b8069007605ec070865e807713fc00d801721060ec41e78eb6806f002400b84fb006e3442015c4cd02b6205a003c4fb002e493c00391a30036420c1d8906300ae00ec27084df1dd61214039802b009901ce01d84df2106418c0e4404d801205e41d3829d070d00ee775848920fe12148318017000e468c84183b10036493c27d87c70846109430d8843007601342a180c500af00241c280370161013627a8171013604bc00180a1052900ee1a58e1d03460312003c03b002e420c026800714da00bc11a404d834613fc017403b825a015c01d804c80af015c30d8171019600aa02bc1610c522004084404d83de04b2015c4f5005604b2003d083002e29b40178231028a420c00b8a6d000e01fa017c017028a0ca2011c023024e00bc01184d7009a0062017c0230816170c81d84d709ba))) (q (q (ReplayFast.packedGroup 5 0x664014c01d01da2afc6408ade803f181c00f400180520002024c0e10001010e0bf8000806f00dc000403b860a079201cc2b70001005e1c480168067048400b402da0fe0002015d007002d00967d58016803700ac000400f81de2be400d800e803f000403a84511091007601d8009015a0224208400f839a003c08b40038006000200dc0fd01f6029200cc02d0001005e00d801700320be40504019802e037400c8017003a0bd404e4019804a006200ec2e500a2005c00f801d05ca0b3400c82db00f200e200fd0630033006400dc2f5002d006605382fd002d0036019800d0035005e00b8019028a007200cc0170032010c00a801f00920106004901501de052c25c8ee10c7e003405681f5035a3c6c03780f9102d007e223801e8033005c021804100320b9404340418032012c767873f0e2a0104071901112ea0c5454d4053887e0112020c04b003e03fc21f8045022d007e004801f00a600ec02080830209014e5aa80ed12d9007e071801f20222d5200fc009015a007a025c049002703bc25c87fb00260054025404996ce03b44b7404389f6015c228800080330144223809b003204e200bc01700860004024805711cd012617b8094802f010c000809509f6035400b887711d2237404981a08087024402188dd009210f446f40438086418c473404389f612a443b403180ae000200fc765006218dc1ce8042803b014c00e8b6d00aa007c471403d807a000202dc00b0065016611f800080a7014c02a88e280a725c45b7808f23a200745b684c52476014c5b18283087a2d6c27b82e515ce03fc32d80c10e6612840058059106e2a5a02cc009011e1c44393817d071a2d4416082bf015a00ec1f7893f06310076334801d0729015617a808e80a700540734031894a00c200ec0090039012e00481e2804b002401240498012086a021c00903d901060048372807b00240a8403b8012051a01bc0090259006e1f4801a80670f8400d402f8756006a016c58d003500ae2bb801a8053160c00d40278af6006a008c4c10035001e00480d08003009c004800101161a040a2807d03e2031c014802c8003000400880908003000404080f7000e009c017802b0cfa1a1c01b80c30232457c36c901909fe12c400d402b8002009c040802b005e1c9c0049083020e07c40208637095602ca015c03b010203dc78f802a800f009c00086d11e3e001c01d808b010203dc0154007800e009c004802f09f601ac065402f801201f422380b304360152003c6d11e3e009c01787630066024c00c80068067009c0008fd3007500be0178081003e022a017c027000200bc01b915f06a226c4061402f81ee) (ReplayFast.packedGroup 4 0x7417b82e500da2c4458c80191641008e00e8397002618dc01182f705e605a400e800300621d9401080e3157e27540298032804700741cb80130c6e000c018803d0876007405e82f705e62ffc6058a15003310fc074804500320e7402d4013800600c401e843b006e002400a802b009e43a434182f705ca0bcc01d8bff165e28540b280430481000600e80490036000c0008637202a004c0118907007a00ac1cd8339055e1c2a011c637202a004c00e8003007a00c4015839b1fda008a009c003133e18e401889a68003012400d802d0002004a011c01d0006141a009c00305ca065a000c01b0072012c6848025003a00e402580030026072c00d80ff002a0e6c0238023106e05cc39382f7057e0c645f48bf9073a017402280008097007400181988067002402c803702c60054001815f035a02940198d09009500e600d800305ee269a00dc00300360134016c0030061006e00d8447003a000c01880b4803703b402a400189ee016c0058001003600b401c805080ab007422380b680930244001c003086e0012001c01d000601244c8844300090126831800300ae02ac024805480af007402b800309f612a418080b880af00748318145000613ec43f81a51209015601e8bfe80a32fcc0dc404d80e6007405884a90099012e00e803d0062)) (q (ReplayFast.packedGroup 2 0x1144058844f002201145f483011211000e0ef819d006a018a000c049000200b4001801b007a002417b89af134200844ad4009801200540a584b900821134017800e8007006c00a8003007a00c40098041002e34240144017801203bc25c8015002e00fc0074013803a000c018801b08760e5c00986370046) (ReplayFast.packedGroup 1 0x4227800500020074228844f0892057400f800b0012003400e80b10006001c17b8be8800f06c431d8027000d0026000801d0892))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26272 : (runProg 6 (evenMask 217) (s26272,get4 s26272 0) p26272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h40 h64 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4504,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1106,Z5391,Z1106,Z1106⟩,⟨(R u40 Z1959 40),Z5853,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R Z2837 u87 87),Z7429,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4932 u79 79),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1220 8),Z5503,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2224 43),Z6356,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7659 u64 64) u128 128),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u107 Z554 107),Z5026,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1432 28),Z5675,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u49 Z2490 49),Z6824,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3540⟩,⟨⟨Z982,(R Z5273 u79 79),Z982,Z982⟩,⟨(R (R Z1619 u79 79) u87 87),Z5758,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨Z2665,(R (R Z7052 u64 64) u128 128),Z2665,Z2665⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z5428 u87 87),Z1128,Z1128⟩,⟨Z2041,Z6014,Z2041,Z2041⟩,⟨(R (R Z2887 u104 104) u128 128),Z7464,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u8 Z263 8),Z4956,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1301 u90 90),(R Z5543 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2241 107),Z6480,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R Z3209 u110 110) 126),(R (R Z7732 u64 64) u128 128),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨(R u109 Z663 109),Z5047,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1500,Z5695,Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z6904,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨Z1001,(R Z5300 u79 79),Z1001,Z1001⟩,⟨Z1754,Z5778,Z1754,Z1754⟩,⟨(R u49 Z2694 49),(R (R Z7144 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4612,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1149,Z5464,Z1149,Z1149⟩,⟨(R u40 Z2061 40),(R (R Z6098 u64 64) u128 128),(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R u126 Z2983 126),(R (R Z7566 u64 64) u128 128),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4974 u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5565 u87 87),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2276 107),Z6616,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3337,(R (R Z7848 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z750,(R Z5213 u79 79),Z750,Z750⟩,⟨(R u78 Z1548 78),Z5717,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2554 113),Z6960,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩,⟨⟨Z1031,Z5324,Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z5799,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u126 Z2762 126),Z7219,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5483,Z1167,Z1167⟩,⟨Z2176,Z6218,Z2176,Z2176⟩,⟨(R u107 Z3042 107),Z7601,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z455,Z5006,Z455,Z455⟩,⟨(R Z1411 u92 92),Z5653,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩,⟨⟨Z906,(R Z5248 u79 79),Z906,Z906⟩,⟨Z1581,Z5737,Z1581,Z1581⟩,⟨(R u113 Z2616 113),Z6988,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3858⟩,⟨⟨(R Z1089 u87 87),Z5362,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1884 u104 104),Z5824,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2787,(R (R Z7289 u64 64) u128 128),Z2787,Z2787⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,Z5400,Z1110,Z1110⟩,⟨Z1979,Z5859,Z1979,Z1979⟩,⟨Z2841,Z7435,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z206 1),Z4937,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1242,(R Z5522 u87 87),Z1242,Z1242⟩,⟨(R u107 Z2228 107),Z6402,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),(R (R Z7686 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u28 Z579 28),Z5031,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1468,Z5680,Z1468,Z1468⟩,⟨(R u113 Z2506 113),Z6853,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3594⟩,⟨⟨Z986,(R Z5280 u79 79),Z986,Z986⟩,⟨(R (R Z1624 u79 79) u87 87),Z5763,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨Z2671,Z7078,Z2671,Z2671⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z5448,Z1133,Z1133⟩,⟨(R Z2047 u104 104),Z6042,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R Z2891 u104 104) u128 128),Z7490,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u78 Z290 78),Z4960,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5547 u87 87),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2245 43),Z6498,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3235 u64 64),(R (R Z7781 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z5053,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1507,Z5701,Z1507,Z1507⟩,⟨(R u49 Z2525 49),Z6914,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩,⟨⟨Z1005,(R Z5306 u79 79),Z1005,Z1005⟩,⟨Z1771,Z5783,Z1771,Z1771⟩,⟨(R u113 Z2714 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4630,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1153,Z5468,Z1153,Z1153⟩,⟨(R u40 (R u8 Z2065 8) 40),Z6138,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨Z2999,Z7573,Z2999,Z2999⟩⟩,⟨⟨(R u8 Z356 8),Z4991,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1324 26),(R Z5569 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2301 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3375⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R Z5217 u79 79),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5721,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u113 Z2558 113),Z6966,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩,⟨⟨(R Z1039 u92 92),(R Z5330 u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,Z5804,Z1833,Z1833⟩,⟨(R u126 Z2769 126),Z7229,(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z4270⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4700,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1201,Z5488,Z1201,Z1201⟩,⟨Z2180,Z6300,Z2180,Z2180⟩,⟨Z3052,Z7608,Z3052,Z3052⟩⟩,⟨⟨Z489,Z5011,Z489,Z489⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5659,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u45 Z2331 45),Z6781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3495⟩,⟨⟨(R Z931 u90 90),(R Z5258 u79 79),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1585,Z5742,Z1585,Z1585⟩,⟨Z2645,Z7005,Z2645,Z2645⟩,Z3866⟩,⟨⟨(R Z1094 u87 87),Z5372,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1888 u104 104),Z5829,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2807,Z7402,Z2807,Z2807⟩,(R Z4404 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4544,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5412,Z1114,Z1114⟩,⟨(R (R Z1993 u104 104) u110 110),Z5867,(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R u40 Z2850 40),Z7442,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u65 Z227 65),Z4944,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5531 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2233 107),Z6434,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),Z7701,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u80 Z602 80),Z5037,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1488,Z5684,Z1488,Z1488⟩,⟨(R u113 Z2510 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩,⟨⟨(R u28 Z991 28),(R Z5285 u79 79),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u80 Z1659 80),Z5768,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2675,Z7098,Z2675,Z2675⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4594,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1137,Z5453,Z1137,Z1137⟩,⟨(R u40 (R u8 Z2053 8) 40),Z6058,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨(R u113 Z2928 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4965,Z300,Z300⟩,⟨(R u26 Z1312 26),(R Z5552 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2251 43),Z6574,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3255,(R (R Z7795 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5199 u79 79),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1515,Z5708,Z1515,Z1515⟩,⟨(R u49 Z2530 49),Z6935,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩,⟨⟨Z1016,(R Z5313 u87 87),Z1016,Z1016⟩,⟨Z1778,Z5790,Z1778,Z1778⟩,⟨(R u113 Z2725 113),Z7193,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1159,Z5473,Z1159,Z1159⟩,⟨(R u40 (R u8 Z2069 8) 40),(R (R Z6168 u64 64) u128 128),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R u43 Z3016 43),Z7579,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4995,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u28 Z1365 28),(R Z5574 u87 87),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 Z2312 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5223 u79 79) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,Z5727,Z1572,Z1572⟩,⟨(R u49 Z2588 49),Z6971,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3813⟩,⟨⟨Z1044,(R Z5335 u87 87),Z1044,Z1044⟩,⟨Z1853,Z5811,Z1853,Z1853⟩,⟨Z2773,(R (R Z7247 u64 64) u128 128),Z2773,Z2773⟩,Z4326⟩⟩,⟨⟨⟨Z176,(R Z4922 u79 79),Z176,Z176⟩,⟨(R u8 Z1209 8),Z5493,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2203 u110 110),Z6316,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3099 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z500,Z5017,Z500,Z500⟩,⟨(R u28 Z1423 28),Z5664,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6797,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3501⟩,⟨⟨Z936,(R Z5263 u79 79),Z936,Z936⟩,⟨Z1589,Z5747,Z1589,Z1589⟩,⟨Z2651,Z7012,Z2651,Z2651⟩,Z3881⟩,⟨⟨Z1098,Z5376,Z1098,Z1098⟩,⟨(R u109 Z1924 109),Z5839,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2818,Z7414,Z2818,Z2818⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4558,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R Z5420 u87 87),Z1124,Z1124⟩,⟨(R u40 Z2006 40),Z5984,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2867,Z7457,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z237 65),Z4951,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1255 26),(R Z5538 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2237 107),Z6460,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3202 126),Z7707,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u45 Z634 45),Z5042,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1494,Z5690,Z1494,Z1494⟩,⟨(R u113 Z2514 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩,⟨⟨(R u28 Z997 28),(R Z5291 u79 79),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5773,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2679,(R (R Z7117 u64 64) u128 128),Z2679,Z2679⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1143,Z5459,Z1143,Z1143⟩,⟨(R u40 Z2057 40),Z6072,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨(R u26 Z2962 26),Z7535,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z320,(R Z4970 u87 87),Z320,Z320⟩,⟨(R u26 Z1316 26),(R Z5559 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2272 107),Z6590,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3262 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5208 u79 79) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u26 Z1520 26),Z5712,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2550 113),Z6944,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩,⟨⟨Z1022,Z5318,Z1022,Z1022⟩,⟨Z1782,Z5795,Z1782,Z1782⟩,⟨(R Z2756 u62 62),Z7206,(R Z2756 u62 62),(R Z2756 u62 62)⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1163,Z5477,Z1163,Z1163⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6198,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3033 107),(R (R Z7587 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5002,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R Z1407 u92 92),(R Z5580 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),Z6713,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5230 u79 79) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,Z5732,Z1576,Z1576⟩,⟨(R u113 Z2605 113),Z6980,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3821⟩,⟨⟨Z1067,Z5352,Z1067,Z1067⟩,⟨Z1873,Z5818,Z1873,Z1873⟩,⟨(R u126 Z2777 126),(R (R Z7264 u64 64) u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z4350⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4927 u79 79),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1215 8),Z5498,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2214 43),Z6334,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7653,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z5022,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5668,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6811,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3521⟩,⟨⟨Z959,(R Z5268 u79 79),Z959,Z959⟩,⟨Z1599,Z5754,Z1599,Z1599⟩,⟨Z2661,(R (R Z7033 u64 64) u128 128),Z2661,Z2661⟩,Z3885⟩,⟨⟨Z1102,Z5381,Z1102,Z1102⟩,⟨Z1939,Z5844,Z1939,Z1939⟩,⟨Z2830,Z7421,Z2830,Z2830⟩,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4514,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,Z5393,Z1107,Z1107⟩,⟨Z1962,Z5854,Z1962,Z1962⟩,⟨(R Z2838 u87 87),Z7430,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z194,(R Z4933 u79 79),Z194,Z194⟩,⟨(R u8 Z1221 8),Z5505,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2225 43),Z6366,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7666 u64 64) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z5028,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1433 28),Z5676,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u49 Z2491 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3542⟩,⟨⟨(R Z983 u87 87),(R Z5276 u79 79),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1621 u79 79),Z5760,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨Z2666,Z7069,Z2666,Z2666⟩,(R Z4066 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1130,(R Z5430 u87 87),Z1130,Z1130⟩,⟨(R Z2043 u104 104),(R (R Z6026 u64 64) u128 128),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2888 u128 128),(R (R Z7467 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z272 u14 14),Z4957,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1302 u90 90),(R Z5544 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7772,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),Z5048,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,Z5697,Z1503,Z1503⟩,⟨(R u113 Z2519 113),Z6905,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨Z1002,(R Z5302 u79 79),Z1002,Z1002⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨(R u113 Z2708 113),Z7147,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4624,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1150,Z5465,Z1150,Z1150⟩,⟨(R u40 (R u8 Z2062 8) 40),(R (R Z6100 u64 64) u128 128),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R u126 Z2984 126),Z7567,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4975 u87 87),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5566 u87 87),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2277 107),Z6638,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3357,(R (R Z7851 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z5214 u79 79),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u126 Z1549 126),Z5718,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u113 Z2555 113),Z6962,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩,⟨⟨Z1034,Z5326,Z1034,Z1034⟩,⟨(R u107 Z1827 107),Z5801,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2763,Z7223,Z2763,Z2763⟩,Z4256⟩⟩,⟨⟨⟨Z139,Z4694,Z139,Z139⟩,⟨Z1168,Z5484,Z1168,Z1168⟩,⟨Z2177,(R (R Z6230 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u107 Z3044 107),Z7602,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z459,Z5007,Z459,Z459⟩,⟨Z1412,Z5656,Z1412,Z1412⟩,⟨(R u109 Z2327 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3488⟩,⟨⟨Z921,(R Z5253 u79 79),Z921,Z921⟩,⟨Z1582,Z5738,Z1582,Z1582⟩,⟨(R u113 Z2617 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩,⟨⟨(R Z1090 u87 87),Z5363,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1885 u104 104),Z5825,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2795,(R (R Z7292 u64 64) u128 128),Z2795,Z2795⟩,(R Z4374 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,Z5402,Z1111,Z1111⟩,⟨Z1988,Z5861,Z1988,Z1988⟩,⟨(R u40 Z2843 40),Z7436,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4938 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1245,(R Z5526 u87 87),Z1245,Z1245⟩,⟨(R u107 Z2229 107),Z6404,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),(R (R Z7687 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z587 u16 16),Z5032,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,Z5681,Z1471,Z1471⟩,⟨(R u113 Z2507 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3595⟩,⟨⟨(R Z988 u87 87),(R Z5281 u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1625,Z5764,Z1625,Z1625⟩,⟨Z2672,(R (R Z7081 u64 64) u128 128),Z2672,Z2672⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4580,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,Z5449,Z1134,Z1134⟩,⟨Z2048,Z6044,Z2048,Z2048⟩,⟨(R (R Z2892 u104 104) u128 128),Z7492,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u78 Z291 78),Z4961,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5548 u87 87),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2246 43),Z6502,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z5055,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1510,Z5702,Z1510,Z1510⟩,⟨(R u49 Z2526 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩,⟨⟨(R u28 Z1006 28),(R Z5307 u79 79),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1772,Z5785,Z1772,Z1772⟩,⟨(R u113 Z2718 113),Z7189,(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4210 u79 79)⟩⟩,⟨⟨⟨Z88,Z4640,Z88,Z88⟩,⟨Z1154,Z5469,Z1154,Z1154⟩,⟨(R u40 Z2066 40),Z6156,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u43 Z3005 43),Z7574,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4992,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u26 Z1325 26),(R Z5571 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2309 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3378⟩,⟨⟨Z830,(R Z5218 u79 79),Z830,Z830⟩,⟨(R u126 Z1560 126),Z5722,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨Z2575,Z6967,Z2575,Z2575⟩,Z3800⟩,⟨⟨(R Z1040 u92 92),(R Z5331 u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,Z5807,Z1837,Z1837⟩,⟨Z2770,Z7234,Z2770,Z2770⟩,Z4296⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4708,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1203,Z5489,Z1203,Z1203⟩,⟨Z2197,Z6302,Z2197,Z2197⟩,⟨(R u28 Z3067 28),Z7613,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u78 Z492 78),Z5012,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5660,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u45 Z2334 45),Z6784,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496⟩,⟨⟨Z932,(R Z5259 u79 79),Z932,Z932⟩,⟨Z1586,Z5743,Z1586,Z1586⟩,⟨Z2646,Z7006,Z2646,Z2646⟩,Z3868⟩,⟨⟨Z1095,Z5373,Z1095,Z1095⟩,⟨(R Z1889 u104 104),Z5831,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2810,Z7406,Z2810,Z2810⟩,(R Z4410 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,Z5414,Z1115,Z1115⟩,⟨(R Z1994 u110 110),Z5870,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u40 Z2852 40),(R (R Z7443 u64 64) u128 128),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z231 65),Z4947,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5532 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2234 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3189 126),Z7702,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u80 Z604 80),Z5038,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1489,Z5686,Z1489,Z1489⟩,⟨(R u113 Z2511 113),Z6865,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨Z992,(R Z5286 u79 79),Z992,Z992⟩,⟨(R (R Z1673 u92 92) u128 128),Z5769,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2676,Z7103,Z2676,Z2676⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,Z5454,Z1139,Z1139⟩,⟨(R u40 Z2054 40),Z6066,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u113 Z2937 113),Z7514,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4967 u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1313 26),(R Z5554 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2269 107),Z6582,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3258 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5201 u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1516,Z5709,Z1516,Z1516⟩,⟨(R u49 Z2531 49),Z6937,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3756⟩,⟨⟨Z1018,Z5315,Z1018,Z1018⟩,⟨Z1779,Z5791,Z1779,Z1779⟩,⟨(R u113 Z2726 113),Z7194,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,Z5474,Z1160,Z1160⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6178,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),Z7580,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u8 Z365 8),Z4997,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1397,(R Z5576 u87 87),Z1397,Z1397⟩,⟨(R u109 Z2319 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5224 u79 79) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1573,Z5728,Z1573,Z1573⟩,⟨(R u113 Z2602 113),Z6973,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816⟩,⟨⟨Z1063,(R Z5336 u87 87),Z1063,Z1063⟩,⟨(R u40 Z1856 40),Z5813,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u126 Z2774 126),Z7257,(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4334⟩⟩,⟨⟨⟨Z177,(R (R Z4923 u79 79) u87 87),Z177,Z177⟩,⟨Z1210,Z5494,Z1210,Z1210⟩,⟨(R Z2204 u110 110),Z6318,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7635,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z503 78),Z5018,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5665,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3506⟩,⟨⟨Z941,(R Z5264 u79 79),Z941,Z941⟩,⟨Z1590,Z5749,Z1590,Z1590⟩,⟨Z2652,(R (R Z7015 u64 64) u128 128),Z2652,Z2652⟩,Z3882⟩,⟨⟨Z1099,Z5377,Z1099,Z1099⟩,⟨(R u109 Z1925 109),Z5840,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2819,Z7415,Z2819,Z2819⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4560,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R Z5424 u87 87),Z1125,Z1125⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨Z2870,Z7458,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),(R Z4952 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,(R Z5539 u87 87),Z1292,Z1292⟩,⟨(R u107 Z2238 107),Z6464,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7708,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5043,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1497,Z5692,Z1497,Z1497⟩,⟨(R u113 Z2515 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩,⟨⟨(R u28 Z998 28),(R Z5293 u79 79),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5774,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2680,Z7120,Z2680,Z2680⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4604,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1145,Z5460,Z1145,Z1145⟩,⟨(R u40 (R u8 Z2058 8) 40),Z6074,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨(R u126 Z2973 126),Z7536,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4971 u87 87),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1317 26),(R Z5560 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2273 107),Z6594,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3263,Z7823,Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),(R Z5210 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1521,Z5713,Z1521,Z1521⟩,⟨(R u113 Z2551 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩,⟨⟨Z1025,Z5321,Z1025,Z1025⟩,⟨Z1784,Z5796,Z1784,Z1784⟩,⟨Z2757,(R (R Z7214 u64 64) u128 128),Z2757,Z2757⟩,(R Z4242 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4676,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,Z5478,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6202,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3035 107),Z7597,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5003,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1408 u92 92),(R Z5581 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),Z6722,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5232 u79 79) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1577,Z5733,Z1577,Z1577⟩,⟨(R u113 Z2612 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3825⟩,⟨⟨Z1068,Z5353,Z1068,Z1068⟩,⟨Z1877,Z5819,Z1877,Z1877⟩,⟨(R u126 Z2778 126),(R (R Z7271 u64 64) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4352⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4928 u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1216,Z5499,Z1216,Z1216⟩,⟨(R u43 Z2221 43),Z6336,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7655,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z5023,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5669,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨Z2435,Z6813,Z2435,Z2435⟩,Z3525⟩,⟨⟨Z960,(R Z5269 u79 79),Z960,Z960⟩,⟨Z1602,Z5755,Z1602,Z1602⟩,⟨Z2662,(R (R Z7036 u64 64) u128 128),Z2662,Z2662⟩,Z3886⟩,⟨⟨Z1103,Z5382,Z1103,Z1103⟩,⟨Z1943,Z5847,Z1943,Z1943⟩,⟨Z2834,(R (R Z7422 u64 64) u128 128),Z2834,Z2834⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4516,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,Z5396,Z1108,Z1108⟩,⟨Z1975,Z5856,Z1975,Z1975⟩,⟨(R Z2839 u87 87),Z7432,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4934 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1238,Z5507,Z1238,Z1238⟩,⟨(R u107 Z2226 107),(R (R Z6398 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7681 u64 64) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z559 u79 79),Z5029,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1466,Z5677,Z1466,Z1466⟩,⟨(R u49 Z2495 49),Z6851,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3589⟩,⟨⟨(R Z984 u87 87),(R Z5277 u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1622 u79 79) u87 87),Z5761,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨Z2669,Z7073,Z2669,Z2669⟩,(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,Z5443,Z1131,Z1131⟩,⟨(R Z2044 u104 104),Z6032,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2889 u104 104),(R (R Z7485 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u78 Z281 78),Z4958,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1304 u90 90),(R Z5545 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2243 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,Z7774,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5050,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1505,Z5698,Z1505,Z1505⟩,⟨(R u113 Z2521 113),Z6908,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3686⟩,⟨⟨(R u28 Z1003 28),(R Z5303 u79 79),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1768,Z5780,Z1768,Z1768⟩,⟨(R u113 Z2712 113),Z7149,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4626,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1151,Z5466,Z1151,Z1151⟩,⟨(R u40 Z2063 40),Z6112,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R u126 Z2989 126),Z7569,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4976 u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5567 u87 87),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2278 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3359⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z5215 u79 79),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u78 Z1553 78),Z5719,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2556 113),Z6963,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩,⟨⟨(R Z1036 u92 92),(R Z5328 u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1828 107),Z5802,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2764,(R (R Z7226 u64 64) u128 128),Z2764,Z2764⟩,(R Z4258 u87 87)⟩⟩,⟨⟨⟨Z141,Z4696,Z141,Z141⟩,⟨Z1169,Z5485,Z1169,Z1169⟩,⟨Z2178,Z6296,Z2178,Z2178⟩,⟨(R u107 Z3045 107),Z7603,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u26 Z475 26),Z5008,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5657,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6763 u64 64) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3489⟩,⟨⟨Z922,(R Z5254 u79 79),Z922,Z922⟩,⟨Z1583,Z5739,Z1583,Z1583⟩,⟨Z2626,Z7001,Z2626,Z2626⟩,Z3861⟩,⟨⟨(R Z1091 u87 87),Z5366,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1886 u104 104),Z5827,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2796,Z7399,Z2796,Z2796⟩,(R Z4378 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,Z5408,Z1112,Z1112⟩,⟨(R (R Z1990 u104 104) u110 110),Z5863,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u40 Z2846 40),Z7439,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4942,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5527 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2230 107),Z6414,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3147 109),Z7697,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u80 Z592 80),Z5033,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1477,Z5682,Z1477,Z1477⟩,⟨(R u113 Z2508 113),Z6856,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩,⟨⟨Z989,(R Z5282 u79 79),Z989,Z989⟩,⟨(R (R Z1649 u16 16) u64 64),Z5765,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2673,Z7086,Z2673,Z2673⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,Z5450,Z1135,Z1135⟩,⟨(R u40 Z2050 40),Z6054,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2921 113),Z7501,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4962,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5550 u87 87),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2248 43),Z6506,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3237,Z7791,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z703 78),(R Z5193 u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1513,Z5704,Z1513,Z1513⟩,⟨(R u49 Z2528 49),Z6933,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3715⟩,⟨⟨(R u28 Z1007 28),(R Z5309 u79 79),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1774,Z5787,Z1774,Z1774⟩,⟨(R u113 Z2719 113),Z7190,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4650,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1156,Z5470,Z1156,Z1156⟩,⟨(R u40 (R u8 Z2067 8) 40),Z6160,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u43 Z3009 43),Z7576,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u8 Z359 8),Z4993,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1360,(R Z5572 u87 87),Z1360,Z1360⟩,⟨(R u45 Z2310 45),Z6694,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5219 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5724,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u49 Z2576 49),Z6969,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3810⟩,⟨⟨(R Z1041 u92 92),(R Z5332 u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u40 Z1849 40),Z5808,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u126 Z2771 126),(R (R Z7237 u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z4314 u87 87)⟩⟩,⟨⟨⟨Z165,Z4712,Z165,Z165⟩,⟨(R u8 Z1204 8),Z5490,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2201,Z6304,Z2201,Z2201⟩,⟨(R Z3073 u64 64),Z7623,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z5013,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u28 Z1419 28),Z5662,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6789,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498⟩,⟨⟨(R Z933 u90 90),(R Z5260 u79 79),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1587,Z5744,Z1587,Z1587⟩,⟨Z2649,Z7007,Z2649,Z2649⟩,Z3875⟩,⟨⟨Z1096,Z5374,Z1096,Z1096⟩,⟨Z1890,Z5832,Z1890,Z1890⟩,⟨Z2815,Z7411,Z2815,Z2815⟩,(R Z4412 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4554,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,Z5416,Z1122,Z1122⟩,⟨(R (R Z1995 u104 104) u110 110),Z5962,(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨(R u40 Z2856 40),Z7453,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4948,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1253 u72 72),(R Z5533 u87 87),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2235 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3191 126),(R (R Z7704 u64 64) u128 128),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u80 Z609 80),Z5039,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1490,Z5687,Z1490,Z1490⟩,⟨(R u113 Z2512 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨Z993,(R Z5287 u79 79),Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5770,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2677,Z7109,Z2677,Z2677⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4598,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5455,Z1140,Z1140⟩,⟨(R u40 Z2055 40),Z6068,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2942,Z7517,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z309 8),(R Z4968 u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1314 26),(R Z5556 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2270 107),Z6586,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3260 u128 128),Z7798,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z714 78),(R Z5203 u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1517,Z5710,Z1517,Z1517⟩,⟨(R u49 Z2532 49),Z6938,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩,⟨⟨Z1019,Z5316,Z1019,Z1019⟩,⟨Z1780,Z5792,Z1780,Z1780⟩,⟨Z2734,Z7200,Z2734,Z2734⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4662,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,Z5475,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6186,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3028 107),Z7583,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4998,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1398,(R Z5577 u87 87),Z1398,Z1398⟩,⟨(R u109 Z2320 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5225 u79 79) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1574,Z5729,Z1574,Z1574⟩,⟨(R u113 Z2603 113),Z6975,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3817⟩,⟨⟨Z1064,(R Z5337 u87 87),Z1064,Z1064⟩,⟨Z1866,Z5815,Z1866,Z1866⟩,⟨(R u126 Z2775 126),Z7262,(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4338⟩⟩,⟨⟨⟨Z181,(R Z4925 u79 79),Z181,Z181⟩,⟨(R u8 Z1211 8),Z5495,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2206 u110 110),Z6320,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7639,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z509 u90 90),Z5020,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5666,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6806,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3517⟩,⟨⟨Z957,(R Z5265 u79 79),Z957,Z957⟩,⟨Z1591,Z5751,Z1591,Z1591⟩,⟨Z2659,Z7027,Z2659,Z2659⟩,Z3883⟩,⟨⟨Z1100,Z5378,Z1100,Z1100⟩,⟨(R u109 Z1930 109),Z5842,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2821,Z7418,Z2821,Z2821⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R Z5426 u87 87),Z1126,Z1126⟩,⟨Z2035,Z5994,Z2035,Z2035⟩,⟨Z2873,Z7459,Z2873,Z2873⟩⟩,⟨⟨Z244,Z4954,Z244,Z244⟩,⟨Z1293,(R Z5541 u87 87),Z1293,Z1293⟩,⟨(R u107 Z2239 107),Z6476,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R Z7711 u64 64) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5044,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1498,Z5693,Z1498,Z1498⟩,⟨(R u113 Z2516 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩,⟨⟨Z999,(R Z5295 u79 79),Z999,Z999⟩,⟨Z1731,Z5775,Z1731,Z1731⟩,⟨(R u49 Z2682 49),Z7137,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4606,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z5461,Z1146,Z1146⟩,⟨(R u40 (R u8 Z2059 8) 40),Z6088,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨Z2975,(R (R Z7538 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4972 u87 87),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5561 u87 87),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2274 107),(R (R Z6598 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,(R (R Z7832 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R Z748 u16 16),(R Z5211 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1524 26),Z5714,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2552 113),Z6950,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩,⟨⟨Z1027,Z5322,Z1027,Z1027⟩,⟨(R u107 Z1815 107),Z5797,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2759 u62 62),Z7215,(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1165,Z5480,Z1165,Z1165⟩,⟨Z2155,Z6206,Z2155,Z2155⟩,⟨(R u107 Z3037 107),Z7598,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z440 65),Z5004,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),(R Z5583 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),Z6724,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3464⟩,⟨⟨Z883,(R (R Z5234 u79 79) u87 87),Z883,Z883⟩,⟨Z1578,Z5734,Z1578,Z1578⟩,⟨(R u113 Z2613 113),Z6983,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3830⟩,⟨⟨Z1076,Z5358,Z1076,Z1076⟩,⟨Z1878,Z5820,Z1878,Z1878⟩,⟨(R u126 Z2780 126),(R (R Z7277 u64 64) u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4354⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4929 u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1217 8),Z5500,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2222 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,Z7656,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z547 107),Z5024,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5671,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6814,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3536⟩,⟨⟨Z970,(R Z5270 u79 79),Z970,Z970⟩,⟨Z1605,Z5756,Z1605,Z1605⟩,⟨Z2663,Z7042,Z2663,Z2663⟩,(R Z4054 u79 79)⟩,⟨⟨Z1104,Z5385,Z1104,Z1104⟩,⟨(R u40 Z1955 40),Z5849,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2835 u87 87),Z7423,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z4500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,Z5399,Z1109,Z1109⟩,⟨Z1976,Z5857,Z1976,Z1976⟩,⟨Z2840,(R (R Z7433 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z200 1),(R Z4936 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1240,(R Z5521 u87 87),Z1240,Z1240⟩,⟨(R u107 Z2227 107),(R (R Z6400 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7684 u64 64) u128 128),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z565,Z5030,Z565,Z565⟩,⟨Z1467,Z5679,Z1467,Z1467⟩,⟨(R u49 Z2505 49),Z6852,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩,⟨⟨(R Z985 u87 87),(R Z5278 u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5762,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨Z2670,Z7074,Z2670,Z2670⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4576,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,Z5444,Z1132,Z1132⟩,⟨(R Z2046 u104 104),Z6034,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u78 Z282 78),Z4959,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1305 u90 90),(R Z5546 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2244 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3234 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z5051,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1506,Z5699,Z1506,Z1506⟩,⟨(R u49 Z2523 49),Z6913,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3707⟩,⟨⟨(R u28 Z1004 28),(R Z5304 u79 79),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1769,Z5782,Z1769,Z1769⟩,⟨(R u113 Z2713 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4628,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1152,Z5467,Z1152,Z1152⟩,⟨(R u40 (R u8 Z2064 8) 40),Z6122,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨(R Z2996 u90 90),Z7571,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4978 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5568 u87 87),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u45 Z2300 45),Z6674,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3372⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5216 u79 79),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u126 Z1554 126),Z5720,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2557 113),Z6964,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3795⟩,⟨⟨(R Z1037 u92 92),(R Z5329 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1830 107),Z5803,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u126 Z2768 126),Z7227,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z4266⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4698,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1172,Z5487,Z1172,Z1172⟩,⟨Z2179,Z6298,Z2179,Z2179⟩,⟨Z3047,(R (R Z7604 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u78 Z486 78),Z5009,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5658,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u45 Z2330 45),Z6780,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩,⟨⟨(R Z930 u90 90),(R Z5255 u79 79),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1584,Z5740,Z1584,Z1584⟩,⟨Z2628,Z7002,Z2628,Z2628⟩,Z3863⟩,⟨⟨Z1093,Z5369,Z1093,Z1093⟩,⟨Z1887,Z5828,Z1887,Z1887⟩,⟨Z2797,Z7400,Z2797,Z2797⟩,(R Z4382 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4542,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,Z5411,Z1113,Z1113⟩,⟨(R (R Z1991 u104 104) u110 110),Z5865,(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨Z2847,Z7441,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z226 65),Z4943,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5528 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2232 107),Z6416,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),Z7700,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 Z596 80),Z5035,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1487,Z5683,Z1487,Z1487⟩,⟨(R u113 Z2509 113),Z6858,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩,⟨⟨Z990,(R Z5284 u79 79),Z990,Z990⟩,⟨(R u80 Z1654 80),Z5767,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2674,(R (R Z7094 u64 64) u128 128),Z2674,Z2674⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4592,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1136,Z5451,Z1136,Z1136⟩,⟨(R u40 Z2051 40),Z6056,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u113 Z2924 113),Z7507,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4963,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5551 u87 87),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2249 43),Z6514,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3252,(R (R Z7793 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5194 u79 79) u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1514,Z5706,Z1514,Z1514⟩,⟨(R u49 Z2529 49),Z6934,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩,⟨⟨(R u28 Z1009 28),(R Z5311 u79 79),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1775,Z5789,Z1775,Z1775⟩,⟨(R u113 Z2720 113),Z7191,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4214 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,Z5472,Z1158,Z1158⟩,⟨(R u40 (R u8 Z2068 8) 40),Z6162,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R u43 Z3011 43),(R (R Z7577 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4994,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u28 Z1362 28),(R Z5573 u87 87),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2311 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5221 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5726,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u49 Z2579 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3811⟩,⟨⟨Z1042,(R Z5333 u87 87),Z1042,Z1042⟩,⟨(R u40 Z1850 40),Z5810,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2772,Z7246,Z2772,Z2772⟩,Z4322⟩⟩,⟨⟨⟨Z175,(R Z4921 u79 79),Z175,Z175⟩,⟨(R u8 Z1207 8),Z5491,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2202 u110 110),Z6314,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3092,(R (R Z7629 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u78 Z498 78),Z5014,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u28 Z1420 28),Z5663,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6794,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩,⟨⟨(R Z934 u90 90),(R Z5262 u79 79),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1588,Z5746,Z1588,Z1588⟩,⟨Z2650,(R (R Z7008 u64 64) u128 128),Z2650,Z2650⟩,Z3880⟩,⟨⟨Z1097,Z5375,Z1097,Z1097⟩,⟨(R u109 Z1918 109),Z5836,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2816,Z7412,Z2816,Z2816⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4556,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R Z5419 u87 87),Z1123,Z1123⟩,⟨Z1996,Z5972,Z1996,Z1996⟩,⟨(R u40 Z2859 40),Z7456,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4949,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z5537 u87 87),Z1254,Z1254⟩,⟨(R u107 Z2236 107),Z6458,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3193 126),Z7705,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R Z615 u92 92),Z5041,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1493,Z5689,Z1493,Z1493⟩,⟨(R u113 Z2513 113),Z6874,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R u28 Z994 28),(R Z5288 u79 79),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5771,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2678,Z7115,Z2678,Z2678⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4600,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,Z5458,Z1142,Z1142⟩,⟨(R u40 (R u8 Z2056 8) 40),Z6070,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2946,Z7531,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z310 8),(R Z4969 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1315 26),(R Z5558 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2271 107),Z6588,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3261 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z5205 u79 79),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1519,Z5711,Z1519,Z1519⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩,⟨⟨Z1021,Z5317,Z1021,Z1021⟩,⟨Z1781,Z5793,Z1781,Z1781⟩,⟨Z2750,(R (R Z7201 u64 64) u128 128),Z2750,Z2750⟩,(R Z4236 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4664,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1162,Z5476,Z1162,Z1162⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6188,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3031 107),Z7584,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4999,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1399,(R Z5578 u87 87),Z1399,Z1399⟩,⟨(R u109 Z2321 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5226 u79 79) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,Z5731,Z1575,Z1575⟩,⟨(R u113 Z2604 113),Z6978,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩,⟨⟨Z1065,(R Z5339 u87 87),Z1065,Z1065⟩,⟨Z1867,Z5817,Z1867,Z1867⟩,⟨Z2776,Z7263,Z2776,Z2776⟩,Z4340⟩⟩,⟨⟨⟨Z187,(R Z4926 u79 79),Z187,Z187⟩,⟨(R u8 Z1213 8),Z5496,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2213 43),Z6332,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3102 u92 92),(R (R Z7642 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u43 Z519 43),Z5021,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5667,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6809,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3519⟩,⟨⟨Z958,(R Z5267 u79 79),Z958,Z958⟩,⟨Z1592,Z5753,Z1592,Z1592⟩,⟨Z2660,(R (R Z7030 u64 64) u128 128),Z2660,Z2660⟩,Z3884⟩,⟨⟨Z1101,Z5379,Z1101,Z1101⟩,⟨(R u109 Z1931 109),Z5843,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2827,Z7419,Z2827,Z2827⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z5427 u87 87),Z1127,Z1127⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨Z2879,(R (R Z7460 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z247,Z4955,Z247,Z247⟩,⟨Z1296,(R Z5542 u87 87),Z1296,Z1296⟩,⟨(R u107 Z2240 107),Z6478,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R Z7729 u64 64) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5046,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1499,Z5694,Z1499,Z1499⟩,⟨(R u113 Z2517 113),Z6902,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R u28 Z1000 28),(R Z5298 u79 79),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1742,Z5776,Z1742,Z1742⟩,⟨(R u49 Z2688 49),Z7141,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1147,Z5463,Z1147,Z1147⟩,⟨(R u40 Z2060 40),Z6094,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u126 Z2978 126),Z7541,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4973 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5563 u87 87),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2275 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3328,(R (R Z7847 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z749 u16 16),(R Z5212 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1530 26),Z5716,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2553 113),Z6959,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩,⟨⟨Z1028,Z5323,Z1028,Z1028⟩,⟨(R u107 Z1818 107),Z5798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2760 u62 62),Z7218,(R Z2760 u62 62),(R Z2760 u62 62)⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4684,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1166,Z5482,Z1166,Z1166⟩,⟨Z2175,Z6214,Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z7600,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z449 65),Z5005,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1410 u92 92),(R Z5585 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),Z6728,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465⟩,⟨⟨(R u26 Z894 26),(R Z5247 u79 79),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1580,Z5735,Z1580,Z1580⟩,⟨(R u113 Z2614 113),Z6984,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3854⟩,⟨⟨Z1077,Z5360,Z1077,Z1077⟩,⟨Z1879,Z5823,Z1879,Z1879⟩,⟨Z2783,(R (R Z7286 u64 64) u128 128),Z2783,Z2783⟩,Z4356⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4930 u79 79),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1218 8),Z5502,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2223 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3121 45),Z7658,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z548 107),Z5025,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1431 28),Z5672,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R (R (R Z2482 u104 104) u110 110) u128 128),Z6820,(R (R (R Z2482 u104 104) u110 110) u128 128),(R (R (R Z2482 u104 104) u110 110) u128 128)⟩,Z3538⟩,⟨⟨Z971,(R Z5272 u79 79),Z971,Z971⟩,⟨Z1611,Z5757,Z1611,Z1611⟩,⟨Z2664,Z7044,Z2664,Z2664⟩,(R Z4056 u79 79)⟩,⟨⟨Z1105,Z5389,Z1105,Z1105⟩,⟨(R u40 Z1956 40),Z5851,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R Z2836 u87 87),Z7425,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26272 ok26272)
