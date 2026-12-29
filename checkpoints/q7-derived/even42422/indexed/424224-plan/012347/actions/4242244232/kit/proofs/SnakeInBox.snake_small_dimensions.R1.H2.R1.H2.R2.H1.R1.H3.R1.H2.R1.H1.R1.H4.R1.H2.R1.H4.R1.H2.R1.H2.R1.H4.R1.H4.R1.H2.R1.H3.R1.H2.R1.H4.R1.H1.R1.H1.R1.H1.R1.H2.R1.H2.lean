import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31066 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 200005) (lf 12663458394126) (lf 3589)) (node (lf 14105727527) (lf 12526286298128) (lf 14105727527) (lf 14105727527)) (node (lf 7473132551373956) (lf 16521157978152) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29150759) (lf 14521858541582) (lf 29150759) (lf 29150759))) (node (node (lf 7047339141565572) (lf 202101) (lf 46692402) (lf 7047339141565572)) (node (lf 6319525391) (lf 8877339877325848) (lf 6319525391) (lf 6319525391)) (node (lf 11757088458443790) (lf 16517131430958) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 8882986310277292) (lf 15350793537574) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 54862479) (lf 25007256616) (lf 6204154091426854) (lf 54862479)) (node (lf 64317077) (lf 15413595389976) (lf 64317077) (lf 64317077)) (node (lf 6128138514200037396) (lf 17341768331318) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13097123769010260) (lf 31733897276) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 15482395) (lf 14183643782220) (lf 8388197859500080) (lf 15482395)) (node (lf 17205014647962) (lf 14589766969374) (lf 17205014647962) (lf 17205014647962)) (node (lf 17209720673434) (lf 8458432386473032) (lf 17209720673434) (lf 17209720673434)) (node (lf 206083) (lf 6485625043702792) (lf 206083) (lf 206083)))) (node (node (node (lf 75403) (lf 215375) (lf 6204151675507732) (lf 75403)) (node (lf 87595) (lf 7049675586696208) (lf 87595) (lf 87595)) (node (lf 14112034313) (lf 16515789249580) (lf 14112034313) (lf 14112034313)) (node (lf 6489131342348980264) (lf 15348104454164) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 44906123) (lf 217471) (lf 31993683006) (lf 44906123)) (node (lf 6589010449) (lf 7189452077160472) (lf 6589010449) (lf 6589010449)) (node (lf 13040393801) (lf 14183076237358) (lf 13040393801) (lf 13040393801)) (node (lf 123505) (lf 16247771682858) (lf 123505) (lf 123505))) (node (node (lf 76309) (lf 23128240172) (lf 14315952306214) (lf 76309)) (node (lf 24878337687) (lf 11840968480798) (lf 24878337687) (lf 24878337687)) (node (lf 114393) (lf 14043769247802) (lf 114393) (lf 114393)) (node (lf 31773241) (lf 16386432490600) (lf 31773241) (lf 31773241))) (node (node (lf 19662099985430) (lf 17347415701600) (lf 14319173532732) (lf 19662099985430)) (node (lf 16545335) (lf 23116929064) (lf 16545335) (lf 16545335)) (node (lf 30257295568) (lf 8458845240207436) (lf 30257295568) (lf 30257295568)) (node (lf 217369) (lf 12662653087752) (lf 217369) (lf 217369)))) (node (node (node (lf 84613) (lf 212315) (lf 22860551206) (lf 84613)) (node (lf 6588487205) (lf 7472850127589392) (lf 6588487205) (lf 6588487205)) (node (lf 29180138121) (lf 8457466555695148) (lf 29180138121) (lf 29180138121)) (node (lf 65919723) (lf 108092) (lf 65919723) (lf 65919723))) (node (node (lf 4165213707) (lf 19358828048) (lf 8314941286140964) (lf 4165213707)) (node (lf 5480321169996402704) (lf 12527377345560) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 6056784125626454032) (lf 17344989535278) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 15195218481) (lf 16385212210224) (lf 15195218481) (lf 15195218481))) (node (node (lf 55913093) (lf 33874049070) (lf 12254899627050) (lf 55913093)) (node (lf 16257413687) (lf 15414394379294) (lf 16257413687) (lf 16257413687)) (node (lf 23374409) (lf 7895069038252096) (lf 23374409) (lf 23374409)) (node (lf 34023009005) (lf 22315813896) (lf 34023009005) (lf 34023009005))) (node (node (lf 87715) (lf 7891764060893200) (lf 16386939738172) (lf 87715)) (node (lf 25684438174) (lf 17341768297512) (lf 25684438174) (lf 25684438174)) (node (lf 118435) (lf 8459670947676244) (lf 118435) (lf 118435)) (node (lf 200999) (lf 8316999112361992) (lf 200999) (lf 200999)))) (node (node (node (lf 43855495) (lf 202089) (lf 26351274026) (lf 43855495)) (node (lf 46488229) (lf 7895887229528080) (lf 46488229) (lf 46488229)) (node (lf 14651005509) (lf 14179329154092) (lf 14651005509) (lf 14651005509)) (node (lf 6561611630829410348) (lf 15349182394404) (lf 6561611630829410348) (lf 6561611630829410348))) (node (node (lf 14177456430730) (lf 21917397016) (lf 12254094320676) (lf 14177456430730)) (node (lf 15450533427) (lf 7895063669542936) (lf 15450533427) (lf 15450533427)) (node (lf 32405562001) (lf 8457467897872438) (lf 32405562001) (lf 32405562001)) (node (lf 8495820645179568) (lf 15349992946744) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 3361483273) (lf 14594751899712) (lf 8601227433662506) (lf 3361483273)) (node (lf 8202774059) (lf 7261196016713758) (lf 8202774059) (lf 8202774059)) (node (lf 47643) (lf 8458843629594688) (lf 47643) (lf 47643)) (node (lf 57953) (lf 6485212726839304) (lf 57953) (lf 57953))) (node (node (lf 5299825684777029154) (lf 13763241594896) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50688176) (lf 14183076237352) (lf 50688176) (lf 50688176)) (node (lf 30722629) (lf 15347295998984) (lf 30722629) (lf 30722629)) (node (lf 197939) (lf 31981100046) (lf 197939) (lf 197939))))) (node (node (node (node (lf 9735) (lf 209221) (lf 15962004813838) (lf 9735)) (node (lf 7663276581) (lf 14038120553488) (lf 7663276581) (lf 7663276581)) (node (lf 101959) (lf 30096277544) (lf 101959) (lf 101959)) (node (lf 62770855) (lf 15348102881294) (lf 62770855) (lf 62770855))) (node (node (lf 13764334260868) (lf 211321) (lf 48265272) (lf 13764334260868)) (node (lf 14910510607) (lf 12802238992408) (lf 14910510607) (lf 14910510607)) (node (lf 32132931215) (lf 14181197181998) (lf 32132931215) (lf 32132931215)) (node (lf 15195741743) (lf 16247770634278) (lf 15195741743) (lf 15195741743))) (node (node (lf 46473865) (lf 27431573544) (lf 6274935152992294) (lf 46473865)) (node (lf 64309909) (lf 17337741799448) (lf 64309909) (lf 64309909)) (node (lf 16796599297220) (lf 7472306008916026) (lf 16796599297220) (lf 16796599297220)) (node (lf 17350255036628) (lf 32807643196) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 79507) (lf 17344739735628) (lf 8601228238968880) (lf 79507)) (node (lf 21723960603692) (lf 8881876168130590) (lf 21723960603692) (lf 21723960603692)) (node (lf 24422989) (lf 14595404113992) (lf 24422989) (lf 24422989)) (node (lf 222127) (lf 8174474916549640) (lf 222127) (lf 222127)))) (node (node (node (lf 6836920372497540) (lf 203089) (lf 8315626333429780) (lf 6836920372497540)) (node (lf 5370334616419582986) (lf 12801181512720) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14114132489) (lf 7190141956287532) (lf 14114132489) (lf 14114132489)) (node (lf 32407669449) (lf 15972888006676) (lf 32407669449) (lf 32407669449))) (node (node (lf 88715) (lf 51141667) (lf 31729965136) (lf 88715)) (node (lf 8737020457) (lf 8456089481795608) (lf 8737020457) (lf 8737020457)) (node (lf 13040393745) (lf 26875039790) (lf 13040393745) (lf 13040393745)) (node (lf 15195757105) (lf 15348380230704) (lf 15195757105) (lf 15195757105))) (node (node (lf 18977855382532) (lf 26222821422) (lf 16789862905894) (lf 18977855382532)) (node (lf 33201942195) (lf 7048715393062942) (lf 33201942195) (lf 33201942195)) (node (lf 108231) (lf 8458842824288314) (lf 108231) (lf 108231)) (node (lf 63035) (lf 16799283079276) (lf 63035) (lf 63035))) (node (node (lf 25677344399) (lf 32263434352) (lf 16793084132412) (lf 25677344399)) (node (lf 8470158879) (lf 26862443560) (lf 8470158879) (lf 8470158879)) (node (lf 54887) (lf 15420574711884) (lf 54887) (lf 54887)) (node (lf 213279) (lf 8597649457442824) (lf 213279) (lf 213279)))) (node (node (node (lf 51726981) (lf 207763) (lf 43546662) (lf 51726981)) (node (lf 14641550885) (lf 8880225021628432) (lf 14641550885) (lf 14641550885)) (node (lf 7614145052117128) (lf 7895066353897516) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772939) (lf 58564688) (lf 62772939) (lf 62772939))) (node (node (lf 10615529999) (lf 17339223439376) (lf 11704338502692) (lf 10615529999)) (node (lf 25950509713) (lf 7894101596861464) (lf 25950509713) (lf 25950509713)) (node (lf 32401366729) (lf 17345794844718) (lf 32401366729) (lf 32401366729)) (node (lf 32409246441) (lf 15349186064434) (lf 32409246441) (lf 32409246441))) (node (node (lf 14433815) (lf 16518894641206) (lf 8597654020845610) (lf 14433815)) (node (lf 8739115545) (lf 6556821374921758) (lf 8739115545) (lf 8739115545)) (node (lf 31769177) (lf 7262025213843520) (lf 31769177) (lf 31769177)) (node (lf 34022746348) (lf 24731742216) (lf 34022746348) (lf 34022746348))) (node (node (lf 10280714513697314) (lf 10877015178256) (lf 8177093504442430) (lf 10280714513697314)) (node (lf 17071677) (lf 16517668303912) (lf 17071677) (lf 17071677)) (node (lf 124611) (lf 8882982927523924) (lf 124611) (lf 124611)) (node (lf 216361) (lf 8600947992350728) (lf 216361) (lf 216361)))) (node (node (node (lf 9804452357) (lf 199021) (lf 31988440106) (lf 9804452357)) (node (lf 16241464267940) (lf 8459661820870672) (lf 16241464267940) (lf 16241464267940)) (node (lf 11688645606021706) (lf 8881053413451820) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 34020383461) (lf 14527769911332) (lf 34020383461) (lf 34020383461))) (node (node (lf 6581132809) (lf 26213896222) (lf 8597653215539236) (lf 6581132809)) (node (lf 10774259677545490) (lf 7473126079240216) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8459670569719952) (lf 8458292531599414) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 124531) (lf 16385214307384) (lf 124531) (lf 124531))) (node (node (lf 9857679021583380) (lf 16518897262656) (lf 8175442357940272) (lf 9857679021583380)) (node (lf 5660817894048293914) (lf 13215377424414) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 38427) (lf 15418964099136) (lf 38427) (lf 38427)) (node (lf 32830049) (lf 8314800089090056) (lf 32830049) (lf 32830049))) (node (node (lf 31052353159) (lf 15412515328016) (lf 31052353159) (lf 31052353159)) (node (lf 102083) (lf 26875039784) (lf 102083) (lf 102083)) (node (lf 64344805) (lf 15349175054344) (lf 64344805) (lf 64344805)) (node (lf 213303) (lf 7329638468569102) (lf 213303) (lf 213303))))) (node (node (node (node (lf 71301) (lf 216393) (lf 8388193296097294) (lf 71301)) (node (lf 14107824677) (lf 19358833680) (lf 14107824677) (lf 14107824677)) (node (lf 60658375) (lf 33855434792) (lf 60658375) (lf 60658375)) (node (lf 119401) (lf 29967808526) (lf 119401) (lf 119401))) (node (node (lf 19682827) (lf 221561) (lf 49839164) (lf 19682827)) (node (lf 14914706959) (lf 14176633770008) (lf 14914706959) (lf 14914706959)) (node (lf 8389164252632206) (lf 17342305170478) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409245391) (lf 15348110221354) (lf 32409245391) (lf 32409245391))) (node (node (lf 14317311564936) (lf 32263430184) (lf 8597103728156710) (lf 14317311564936)) (node (lf 32795871380) (lf 12803044298782) (lf 32795871380) (lf 32795871380)) (node (lf 45639) (lf 8879680902955066) (lf 45639) (lf 45639)) (node (lf 64874167) (lf 16385215880254) (lf 64874167) (lf 64874167))) (node (node (lf 41760395) (lf 17345008171086) (lf 13493731358776) (lf 41760395)) (node (lf 97855) (lf 23097530408) (lf 97855) (lf 97855)) (node (lf 114383) (lf 8882981316911176) (lf 114383) (lf 114383)) (node (lf 215313) (lf 12112897269768) (lf 215313) (lf 215313)))) (node (node (node (lf 9710085) (lf 217429) (lf 22860026916) (lf 9710085)) (node (lf 25144153739) (lf 7261194137665552) (lf 25144153739) (lf 25144153739)) (node (lf 5912387943877871624) (lf 12530061700140) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31333140680) (lf 58543142) (lf 31333140680) (lf 31333140680))) (node (node (lf 88721) (lf 13425300239376) (lf 32810002536) (lf 88721)) (node (lf 15183667757) (lf 14039194295320) (lf 15183667757) (lf 15183667757)) (node (lf 10891858449) (lf 15420568410158) (lf 10891858449) (lf 10891858449)) (node (lf 29679185) (lf 29976721456) (lf 29679185) (lf 29679185))) (node (node (lf 55913107) (lf 28505319470) (lf 12117460672554) (lf 55913107)) (node (lf 8668436978558118) (lf 7893140329486366) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126687) (lf 15418158792762) (lf 126687) (lf 126687)) (node (lf 65922747) (lf 5991119685426184) (lf 65922747) (lf 65922747))) (node (node (lf 15281266961550) (lf 6062176698642448) (lf 16381571008572) (lf 15281266961550)) (node (lf 25954186935) (lf 30089960488) (lf 25954186935) (lf 25954186935)) (node (lf 118501) (lf 17344721121356) (lf 118501) (lf 118501)) (node (lf 220447) (lf 15961199507464) (lf 220447) (lf 220447)))) (node (node (node (lf 10231303) (lf 217441) (lf 31182082086) (lf 10231303)) (node (lf 14645748269) (lf 8458287431325712) (lf 14645748269) (lf 14645748269)) (node (lf 8177645701662856) (lf 7262022529488940) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8812479994762410) (lf 62504558) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 21378702983) (lf 13425302336536) (lf 8315216164049956) (lf 21378702983)) (node (lf 25816291472) (lf 7050088977301528) (lf 25816291472) (lf 25816291472)) (node (lf 30253882057) (lf 32243769390) (lf 30253882057) (lf 30253882057)) (node (lf 32409244337) (lf 14527773581362) (lf 32409244337) (lf 32409244337))) (node (node (lf 48050839) (lf 15419384053818) (lf 15965762910250) (lf 48050839)) (node (lf 50688695) (lf 8878989950086174) (lf 50688695) (lf 50688695)) (node (lf 31765017) (lf 14044574554176) (lf 31765017) (lf 31765017)) (node (lf 26267245665342) (lf 27952979976) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 45435525) (lf 7469963909544976) (lf 8390126299830352) (lf 45435525)) (node (lf 17070649) (lf 14044563013672) (lf 17070649) (lf 17070649)) (node (lf 117349) (lf 17347405475936) (lf 117349) (lf 117349)) (node (lf 204075) (lf 22854259726) (lf 204075) (lf 204075)))) (node (node (node (lf 9808654857) (lf 207213) (lf 46168112) (lf 9808654857)) (node (lf 14911036971) (lf 8882973800718352) (lf 14911036971) (lf 14911036971)) (node (lf 54893253) (lf 16515791380524) (lf 54893253) (lf 54893253)) (node (lf 32408705709) (lf 16385209064484) (lf 32408705709) (lf 32408705709))) (node (node (lf 18698144586760) (lf 14182426123294) (lf 15964957603876) (lf 18698144586760)) (node (lf 49112723) (lf 8458425944022040) (lf 49112723) (lf 49112723)) (node (lf 109267) (lf 8458842287417398) (lf 109267) (lf 109267)) (node (lf 64349875) (lf 29980392508) (lf 64349875) (lf 64349875))) (node (node (lf 24870465161) (lf 14045667956808) (lf 14317294483504) (lf 24870465161)) (node (lf 33738815155) (lf 8880226900676638) (lf 33738815155) (lf 33738815155)) (node (lf 128735) (lf 17343110508608) (lf 128735) (lf 128735)) (node (lf 32817729) (lf 6485350165793800) (lf 32817729) (lf 32817729))) (node (node (lf 15829951136902) (lf 11839089432592) (lf 15829951136902) (lf 15829951136902)) (node (lf 13578312261) (lf 16520084232232) (lf 13578312261) (lf 13578312261)) (node (lf 62245573) (lf 15352396292104) (lf 62245573) (lf 62245573)) (node (lf 212283) (lf 6485625849009166) (lf 212283) (lf 212283))))) (node (node (node (node (lf 71303) (lf 216397) (lf 38828052) (lf 71303)) (node (lf 14105727497) (lf 7893825645210640) (lf 14105727497) (lf 14105727497)) (node (lf 102985) (lf 14041878649900) (lf 102985) (lf 102985)) (node (lf 15194165801) (lf 15972886433806) (lf 15194165801) (lf 15194165801))) (node (node (lf 104075) (lf 210303) (lf 61921340) (lf 104075)) (node (lf 6589012521) (lf 17337741758488) (lf 6589012521) (lf 6589012521)) (node (lf 10892384841) (lf 15418957791278) (lf 10892384841) (lf 10892384841)) (node (lf 16524813913294) (lf 15350794586154) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 47000211) (lf 14044990838828) (lf 8175441015762982) (lf 47000211)) (node (lf 5588619561984091158) (lf 14589757509662) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 60999) (lf 13768891338810) (lf 60999) (lf 60999)) (node (lf 31780457) (lf 16247781644368) (lf 31780457) (lf 31780457))) (node (node (lf 79509) (lf 16522781974624) (lf 16379960391736) (lf 79509)) (node (lf 17071663) (lf 14179318126632) (lf 17071663) (lf 17071663)) (node (lf 30257295568) (lf 8458432923343948) (lf 30257295568) (lf 30257295568)) (node (lf 206101) (lf 8315624722817032) (lf 206101) (lf 206101)))) (node (node (node (lf 39129733) (lf 214359) (lf 25544391716) (lf 39129733)) (node (lf 16103487915146) (lf 13213498376208) (lf 16103487915146) (lf 16103487915146)) (node (lf 31327621829) (lf 7050091661656108) (lf 31327621829) (lf 31327621829)) (node (lf 29153899) (lf 58548272) (lf 29153899) (lf 29153899))) (node (node (lf 105093) (lf 14182422453264) (lf 6203878945082404) (lf 105093)) (node (lf 15179469329) (lf 16513104895000) (lf 15179469329) (lf 15179469329)) (node (lf 15192072777) (lf 14596199980078) (lf 15192072777) (lf 15192072777)) (node (lf 15195230801) (lf 15352406777904) (lf 15195230801) (lf 15195230801))) (node (node (lf 55915157) (lf 32263430190) (lf 8174891796815914) (lf 55915157)) (node (lf 8668436843023510) (lf 12528165346334) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126615) (lf 17342305202234) (lf 126615) (lf 126615)) (node (lf 32828013) (lf 8172550771186696) (lf 32828013) (lf 32828013))) (node (node (lf 22051) (lf 7047339124469776) (lf 16795500060732) (lf 22051)) (node (lf 25819968694) (lf 13218583964712) (lf 25819968694) (lf 25819968694)) (node (lf 117411) (lf 15420843147342) (lf 117411) (lf 117411)) (node (lf 204069) (lf 6909211901459464) (lf 204069) (lf 204069)))) (node (node (node (lf 52236935) (lf 200035) (lf 23935345706) (lf 52236935)) (node (lf 31856089771) (lf 7895474912664592) (lf 31856089771) (lf 31856089771)) (node (lf 61710027) (lf 8880503657633836) (lf 61710027) (lf 61710027)) (node (lf 15195216429) (lf 15347303339044) (lf 15195216429) (lf 15195216429))) (node (node (lf 27824823943) (lf 14182424550424) (lf 6697147352768548) (lf 27824823943)) (node (lf 32262677136) (lf 8457463871340568) (lf 32262677136) (lf 32262677136)) (node (lf 32401365649) (lf 7894105623393334) (lf 32401365649) (lf 32401365649)) (node (lf 32408707761) (lf 16385212734514) (lf 32408707761) (lf 32408707761))) (node (node (lf 48053911) (lf 13769684059712) (lf 6909216464862250) (lf 48053911)) (node (lf 25818393752) (lf 8457052359783454) (lf 25818393752) (lf 25818393752)) (node (lf 59093705) (lf 8458431312731200) (lf 59093705) (lf 59093705)) (node (lf 64065) (lf 32784836616) (lf 64065) (lf 64065))) (node (node (lf 7394316839) (lf 8877338803584016) (lf 7394316839) (lf 7394316839)) (node (lf 25953923248) (lf 16518473613352) (lf 25953923248) (lf 25953923248)) (node (lf 27576869) (lf 35694088) (lf 27576869) (lf 27576869)) (node (lf 198961) (lf 26343933966) (lf 198961) (lf 198961)))) (node (node (node (lf 20573393541) (lf 209263) (lf 31184703536) (lf 20573393541)) (node (lf 8468585999) (lf 6766277536267288) (lf 8468585999) (lf 8468585999)) (node (lf 106063) (lf 13218583964718) (lf 106063) (lf 106063)) (node (lf 8882986311862444) (lf 15349182918694) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 9575653213215752) (lf 16518888349726) (lf 8316590553594916) (lf 9575653213215752)) (node (lf 48588437) (lf 8458838260885528) (lf 48588437) (lf 48588437)) (node (lf 109141) (lf 15417621921846) (lf 109141) (lf 109141)) (node (lf 16808995413) (lf 29985120316) (lf 16808995413) (lf 16808995413))) (node (node (lf 14868143221908) (lf 26875039779) (lf 16791205083184) (lf 14868143221908)) (node (lf 13081846043802) (lf 8458426749328414) (lf 13081846043802) (lf 13081846043802)) (node (lf 108187) (lf 8458294947518536) (lf 108187) (lf 108187)) (node (lf 13519336232763456) (lf 8314937528044552) (lf 13519336232763456) (lf 13519336232763456))) (node (node (lf 5513169417) (lf 7259819748120592) (lf 5513169417) (lf 5513169417)) (node (lf 5840189336935760900) (lf 15420836846632) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60132005) (lf 16385201724424) (lf 60132005) (lf 60132005)) (node (lf 205117) (lf 6486038165872654) (lf 205117) (lf 205117)))))) (node (node (node (node (node (lf 5637) (lf 202053) (lf 13075775780878) (lf 5637)) (node (lf 7661178377) (lf 12801165253648) (lf 7661178377) (lf 7661178377)) (node (lf 8036082504795268) (lf 28485658664) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62771943) (lf 15346492262414) (lf 62771943) (lf 62771943))) (node (node (lf 13763258682500) (lf 205173) (lf 25548061746) (lf 13763258682500)) (node (lf 14910510631) (lf 11840162648088) (lf 14910510631) (lf 14910510631)) (node (lf 11759150178276366) (lf 24459111470) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 122479) (lf 15352404156454) (lf 122479) (lf 122479))) (node (node (lf 23794622089) (lf 26221245480) (lf 11704606938150) (lf 23794622089)) (node (lf 48581269) (lf 8881875362824216) (lf 48581269) (lf 48581269)) (node (lf 6128983214411523092) (lf 7050093540704314) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66448115) (lf 31999188028) (lf 66448115) (lf 66448115))) (node (node (lf 15480339) (lf 15420594372684) (lf 8319478382252080) (lf 15480339)) (node (lf 8740173357) (lf 8881051534403614) (lf 8740173357) (lf 8740173357)) (node (lf 25475669) (lf 14183087250504) (lf 25475669) (lf 25475669)) (node (lf 207763) (lf 11700580406280) (lf 207763) (lf 207763)))) (node (node (node (lf 83595) (lf 216399) (lf 11702191019028) (lf 83595)) (node (lf 7931189803) (lf 7471888054907920) (lf 7931189803) (lf 7931189803)) (node (lf 14114132549) (lf 23116930092) (lf 14114132549) (lf 14114132549)) (node (lf 6489413298765205544) (lf 15349983509524) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 53302923) (lf 219519) (lf 31189946436) (lf 53302923)) (node (lf 8737021457) (lf 7259820821862424) (lf 8737021457) (lf 8737021457)) (node (lf 15187877449) (lf 14595394670638) (lf 15187877449) (lf 15187877449)) (node (lf 15195757161) (lf 16385210637354) (lf 15195757161) (lf 15195757161))) (node (node (lf 11415071251) (lf 26217607212) (lf 15965226039334) (lf 11415071251)) (node (lf 33200369319) (lf 6415396690745374) (lf 33200369319) (lf 33200369319)) (node (lf 111303) (lf 8880505536682042) (lf 111303) (lf 111303)) (node (lf 6777679273082794040) (lf 16798746208360) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 19662099985422) (lf 17347424090208) (lf 15968447265852) (lf 19662099985422)) (node (lf 8471207455) (lf 24441805864) (lf 8471207455) (lf 8471207455)) (node (lf 52837) (lf 14595940984908) (lf 52837) (lf 52837)) (node (lf 218393) (lf 6908799584595976) (lf 218393) (lf 218393)))) (node (node (node (lf 100997) (lf 215387) (lf 23665860646) (lf 100997)) (node (lf 8200149547) (lf 7895062595801104) (lf 8200149547) (lf 8200149547)) (node (lf 31327621769) (lf 13217256472620) (lf 31327621769) (lf 31327621769)) (node (lf 62248651) (lf 114236) (lf 62248651) (lf 62248651))) (node (node (lf 4165213703) (lf 21915299856) (lf 8385310030842916) (lf 4165213703)) (node (lf 5480322201191733264) (lf 8878989144779800) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 30253883085) (lf 15421642156078) (lf 30253883085) (lf 30253883085)) (node (lf 29676113) (lf 16795918460976) (lf 29676113) (lf 29676113))) (node (node (lf 77335) (lf 14182432414774) (lf 12667216490538) (lf 77335)) (node (lf 7664849433) (lf 16513910201374) (lf 7664849433) (lf 7664849433)) (node (lf 31765077) (lf 8458018995867712) (lf 31765077) (lf 31765077)) (node (lf 34022746348) (lf 22852686856) (lf 34022746348) (lf 34022746348))) (node (node (lf 91811) (lf 8454714018508816) (lf 16799258171452) (lf 91811)) (node (lf 98881) (lf 13219120837672) (lf 98881) (lf 98881)) (node (lf 124651) (lf 15421648453716) (lf 124651) (lf 124651)) (node (lf 202023) (lf 8177086256685064) (lf 202023) (lf 202023)))) (node (node (node (lf 52252295) (lf 204137) (lf 27961892906) (lf 52252295)) (node (lf 31856089765) (lf 8458837187143696) (lf 31856089765) (lf 31856089765)) (node (lf 5984586550283113540) (lf 8880641096588332) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34020383467) (lf 28362962980) (lf 34020383467) (lf 34020383467))) (node (node (lf 14177456430726) (lf 26212364312) (lf 12666411184164) (lf 14177456430726)) (node (lf 10770410849977362) (lf 8458013627158552) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 8459670569720008) (lf 8458017653690422) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 16593399685296) (lf 15972897443896) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 7656974857) (lf 15418975371328) (lf 12255704933424) (lf 7656974857)) (node (lf 8202769947) (lf 7472302250819614) (lf 8202769947) (lf 8202769947)) (node (lf 63059) (lf 14594330372160) (lf 63059) (lf 63059)) (node (lf 57921) (lf 11288263542792) (lf 57921) (lf 57921))) (node (node (lf 5299825134215644166) (lf 14038120550416) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 99907) (lf 14595394670632) (lf 99907) (lf 99907)) (node (lf 30722597) (lf 15348101308424) (lf 30722597) (lf 30722597)) (node (lf 199987) (lf 32786409486) (lf 199987) (lf 199987))))) (node (node (node (node (lf 9739) (lf 211273) (lf 16236883769358) (lf 9739)) (node (lf 6587435529) (lf 14587878464528) (lf 6587435529) (lf 6587435529)) (node (lf 20746823) (lf 17347405463592) (lf 20746823) (lf 20746823)) (node (lf 64868007) (lf 15348371317774) (lf 64868007) (lf 64868007))) (node (node (lf 71179) (lf 213369) (lf 31186800696) (lf 71179)) (node (lf 8468057615) (lf 13214557425688) (lf 8468057615) (lf 8468057615)) (node (lf 32132404879) (lf 15418152481838) (lf 32132404879) (lf 32132404879)) (node (lf 29152847) (lf 16385209588774) (lf 29152847) (lf 29152847))) (node (node (lf 54862473) (lf 28505319464) (lf 6486041387098150) (lf 54862473)) (node (lf 24742807700) (lf 11840967954462) (lf 24742807700) (lf 24742807700)) (node (lf 14872050501780) (lf 7894518477127738) (lf 14872050501780) (lf 14872050501780)) (node (lf 62071) (lf 15352410447934) (lf 62071) (lf 62071))) (node (node (lf 79499) (lf 15420862808142) (lf 12668290232370) (lf 79499)) (node (lf 11126791401141292) (lf 16513912332318) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 32815701) (lf 8459669337063496) (lf 32815701) (lf 32815701)) (node (lf 206089) (lf 8315212405953544) (lf 206089) (lf 206089)))) (node (node (node (lf 68101) (lf 211285) (lf 13076581087252) (lf 68101)) (node (lf 5372024291182269986) (lf 8879262948946960) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5912387943877872708) (lf 7471616935095340) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16524007557320) (lf 16247765915668) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 105099) (lf 13420736819216) (lf 31998401616) (lf 105099)) (node (lf 6588486161) (lf 11840182573080) (lf 6588486161) (lf 6588486161)) (node (lf 15187877393) (lf 17344184225838) (lf 15187877393) (lf 15187877393)) (node (lf 29679209) (lf 14524551819312) (lf 29679209) (lf 29679209))) (node (node (lf 18977856170500) (lf 26894700590) (lf 8319477040074790) (lf 18977856170500)) (node (lf 33199842983) (lf 7189452882466846) (lf 33199842983) (lf 33199842983)) (node (lf 126675) (lf 14593525065786) (lf 126675) (lf 126675)) (node (lf 66451187) (lf 16799286225004) (lf 66451187) (lf 66451187))) (node (node (lf 15277104901262) (lf 17349571573872) (lf 14319978842172) (lf 15277104901262)) (node (lf 16543279) (lf 27400363048) (lf 16543279) (lf 16543279)) (node (lf 58983) (lf 8881882342146124) (lf 58983) (lf 58983)) (node (lf 215327) (lf 13074970474504) (lf 215327) (lf 215327)))) (node (node (node (lf 69127) (lf 211297) (lf 25544916006) (lf 69127)) (node (lf 14645746219) (lf 7262018771392528) (lf 14645746219) (lf 14645746219)) (node (lf 8177095005538440) (lf 8458016311513132) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772907) (lf 60925544) (lf 62772907) (lf 62772907))) (node (node (lf 10615537167) (lf 17343518406672) (lf 6696735035905060) (lf 10615537167)) (node (lf 32397157037) (lf 8457051554477080) (lf 32397157037) (lf 32397157037)) (node (lf 32405562063) (lf 16522768597038) (lf 32405562063) (lf 32405562063)) (node (lf 32409246417) (lf 15349991373874) (lf 32409246417) (lf 32409246417))) (node (node (lf 40185491) (lf 26220228662) (lf 13079533877290) (lf 40185491)) (node (lf 16257413673) (lf 6767927609027614) (lf 16257413673) (lf 16257413673)) (node (lf 25473561) (lf 7473131447949376) (lf 25473561) (lf 25473561)) (node (lf 66447596) (lf 35682312) (lf 66447596) (lf 66447596))) (node (node (lf 5263725831013024772) (lf 6062589015505936) (lf 8319481066606660) (lf 5263725831013024772)) (node (lf 8740696625) (lf 24995984424) (lf 8740696625) (lf 8740696625)) (node (lf 124579) (lf 17345794863188) (lf 124579) (lf 124579)) (node (lf 197931) (lf 10189557213198) (lf 197931) (lf 197931)))) (node (node (node (lf 5509489161) (lf 200045) (lf 32793749546) (lf 5509489161)) (node (lf 6589011495) (lf 15412521648144) (lf 6589011495) (lf 6589011495)) (node (lf 11688645606021700) (lf 8459665578967084) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32408717997) (lf 15972892200996) (lf 32408717997) (lf 32408717997))) (node (node (lf 10876100105) (lf 13425303909406) (lf 13078728570916) (lf 10876100105)) (node (lf 49114803) (lf 8458288505067544) (lf 49114803) (lf 49114803)) (node (lf 8459670569717904) (lf 8880504999811126) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 31255155) (lf 16795920558136) (lf 31255155) (lf 31255155))) (node (node (lf 5047131659050690568) (lf 25812594752) (lf 8316179847344176) (lf 5047131659050690568)) (node (lf 5660817894048289818) (lf 8879677144858654) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 63003) (lf 8881880731533376) (lf 63003) (lf 63003)) (node (lf 32830017) (lf 8385168833792008) (lf 32830017) (lf 32830017))) (node (node (lf 24471487622) (lf 16512031150096) (lf 24471487622) (lf 24471487622)) (node (lf 104131) (lf 17344184225832) (lf 104131) (lf 104131)) (node (lf 61196997) (lf 28355622920) (lf 61196997) (lf 61196997)) (node (lf 214327) (lf 8314800894396430) (lf 214327) (lf 214327))))) (node (node (node (node (lf 75397) (lf 211277) (lf 8601223675566094) (lf 75397)) (node (lf 14103628297) (lf 17336668019728) (lf 14103628297) (lf 14103628297)) (node (lf 52792967) (lf 12530044394540) (lf 52792967) (lf 52792967)) (node (lf 16267921961) (lf 15349981936654) (lf 16267921961) (lf 16267921961))) (node (node (lf 73355) (lf 199555) (lf 51415100) (lf 73355)) (node (lf 5444222897855681550) (lf 14588952203288) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8389164252630158) (lf 14044563013678) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409243343) (lf 15349183967274) (lf 32409243343) (lf 32409243343))) (node (node (lf 75283) (lf 51179560) (lf 12254362756134) (lf 75283)) (node (lf 32797444244) (lf 13765120643102) (lf 32797444244) (lf 32797444244)) (node (lf 61017) (lf 7191380785926202) (lf 61017) (lf 61017)) (node (lf 64868023) (lf 16797532743742) (lf 64868023) (lf 64868023))) (node (node (lf 49102491) (lf 15421668114516) (lf 14318368225336) (lf 49102491)) (node (lf 8740697631) (lf 12530044393512) (lf 8740697631) (lf 8740697631)) (node (lf 114335) (lf 17344184250440) (lf 114335) (lf 114335)) (node (lf 216337) (lf 6908249828777992) (lf 216337) (lf 216337)))) (node (node (node (lf 18098693) (lf 221525) (lf 23665336356) (lf 18098693)) (node (lf 31590275755) (lf 7472300371771408) (lf 31590275755) (lf 31590275755)) (node (lf 31327621831) (lf 7049679344792620) (lf 31327621831) (lf 31327621831)) (node (lf 32273452232) (lf 55399466) (lf 32273452232) (lf 32273452232))) (node (node (lf 105105) (lf 13426105548816) (lf 32005741676) (lf 105105)) (node (lf 15179471377) (lf 14176633773080) (lf 15179471377) (lf 15179471377)) (node (lf 15192072781) (lf 16520084232238) (lf 15192072781) (lf 15192072781)) (node (lf 29679153) (lf 15349990849584) (lf 29679153) (lf 29679153))) (node (node (lf 40184453) (lf 30107549742) (lf 6697148158074922) (lf 40184453)) (node (lf 8668436978558102) (lf 8456090287101982) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 114327) (lf 8881879926227002) (lf 114327) (lf 114327)) (node (lf 65918651) (lf 6202225919532040) (lf 65918651) (lf 65918651))) (node (node (lf 7824008685366414) (lf 10464699887632) (lf 15970863194172) (lf 7824008685366414)) (node (lf 25954186911) (lf 32241638440) (lf 25954186911) (lf 25954186911)) (node (lf 120549) (lf 8458845508642894) (lf 120549) (lf 120549)) (node (lf 198949) (lf 16236078462984) (lf 198949) (lf 198949)))) (node (node (node (lf 37556871) (lf 220075) (lf 31718955046) (lf 37556871)) (node (lf 14645746213) (lf 14038132103184) (lf 14645746213) (lf 14645746213)) (node (lf 104011) (lf 7895341231806508) (lf 104011) (lf 104011)) (node (lf 121453) (lf 64077428) (lf 121453) (lf 121453))) (node (node (lf 27821153927) (lf 13426107645976) (lf 8385584908751908) (lf 27821153927)) (node (lf 32262677164) (lf 7190826466705432) (lf 32262677164) (lf 32262677164)) (node (lf 32401365705) (lf 17349552955438) (lf 32401365705) (lf 32401365705)) (node (lf 32409232049) (lf 15971285258290) (lf 32409232049) (lf 32409232049))) (node (node (lf 41758355) (lf 16518895689786) (lf 16240641865770) (lf 41758355)) (node (lf 48590489) (lf 6768202486936606) (lf 48590489) (lf 48590489)) (node (lf 59093717) (lf 8880506341988416) (lf 59093717) (lf 59093717)) (node (lf 64121) (lf 31174217736) (lf 64121) (lf 64121))) (node (node (lf 60119717) (lf 7892176377756688) (lf 8390129521055848) (lf 60119717)) (node (lf 17070641) (lf 14182002491432) (lf 17070641) (lf 17070641)) (node (lf 28627557) (lf 17349552959600) (lf 28627557) (lf 28627557)) (node (lf 208171) (lf 23659569166) (lf 208171) (lf 208171)))) (node (node (node (lf 4758337232222555140) (lf 209261) (lf 25547537456) (lf 4758337232222555140)) (node (lf 8468586023) (lf 17336668057616) (lf 8468586023) (lf 8468586023)) (node (lf 62235341) (lf 8882977558814764) (lf 62235341) (lf 62235341)) (node (lf 34019330733) (lf 15347303863334) (lf 34019330733) (lf 34019330733))) (node (node (lf 18702439554056) (lf 14594742986782) (lf 16239836559396) (lf 18702439554056)) (node (lf 63796915) (lf 14176644799512) (lf 63796915) (lf 63796915)) (node (lf 108227) (lf 14592988194870) (lf 108227) (lf 108227)) (node (lf 65922739) (lf 28371355708) (lf 65922739) (lf 65922739))) (node (node (lf 24870464137) (lf 14183106911304) (lf 15966568216624) (lf 24870464137)) (node (lf 25684694683) (lf 7473126884546590) (lf 25684694683) (lf 25684694683)) (node (lf 114331) (lf 7262026287585352) (lf 114331) (lf 114331)) (node (lf 31777377) (lf 11425702497288) (lf 31777377) (lf 31777377))) (node (node (lf 15829951136902) (lf 6767238535206928) (lf 15829951136902) (lf 15829951136902)) (node (lf 11428727301) (lf 27411912744) (lf 11428727301) (lf 11428727301)) (node (lf 62245541) (lf 15972884860936) (lf 62245541) (lf 62245541)) (node (lf 215355) (lf 11701385712654) (lf 215355) (lf 215355))))) (node (node (node (node (lf 75399) (lf 221517) (lf 31177363476) (lf 75399)) (node (lf 14107824649) (lf 8456775602826256) (lf 14107824649) (lf 14107824649)) (node (lf 10890808901) (lf 14179318127660) (lf 10890808901) (lf 10890808901)) (node (lf 16267907625) (lf 16247764342798) (lf 16267907625) (lf 16267907625))) (node (node (lf 40705675) (lf 211867) (lf 62446652) (lf 40705675)) (node (lf 8737021485) (lf 11840163174424) (lf 8737021485) (lf 8737021485)) (node (lf 13040393805) (lf 16518473613358) (lf 13040393805) (lf 13040393805)) (node (lf 32275027150) (lf 15352405205034) (lf 32275027150) (lf 32275027150))) (node (node (lf 47001235) (lf 15416291016748) (lf 8316178505166886) (lf 47001235)) (node (lf 5588619561984085014) (lf 16513910198302) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 36375) (lf 8880230658773050) (lf 36375) (lf 36375)) (node (lf 31779433) (lf 16385220598864) (lf 31779433) (lf 31779433))) (node (node (lf 78996) (lf 16522790363232) (lf 8319479455993912) (lf 78996)) (node (lf 17071647) (lf 14591636559912) (lf 17071647) (lf 17071647)) (node (lf 30257295568) (lf 14183624121420) (lf 30257295568) (lf 30257295568)) (node (lf 211225) (lf 8597099701624840) (lf 211225) (lf 211225)))) (node (node (node (lf 43324037) (lf 217431) (lf 27960320036) (lf 43324037)) (node (lf 8245948021818506) (lf 8879675265810448) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28104297097) (lf 7190829151060012) (lf 28104297097) (lf 28104297097)) (node (lf 28628523) (lf 58549298) (lf 28628523) (lf 28628523))) (node (node (lf 105133) (lf 15415078076432) (lf 6485353923890212) (lf 105133)) (node (lf 15183667729) (lf 20432575512) (lf 15183667729) (lf 15183667729)) (node (lf 13040390673) (lf 15420836846638) (lf 13040390673) (lf 13040390673)) (node (lf 15195230769) (lf 15972895346736) (lf 15195230769) (lf 15195230769))) (node (node (lf 76421) (lf 42790958) (lf 8315629286219818) (lf 76421)) (node (lf 94777) (lf 12803044301854) (lf 94777) (lf 94777)) (node (lf 8670640303869078) (lf 7191381591232576) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32827965) (lf 8383657005292552) (lf 32827965) (lf 32827965))) (node (node (lf 26147) (lf 7188076613873680) (lf 16248963387452) (lf 26147)) (node (lf 13219823971486) (lf 13768341875752) (lf 13219823971486) (lf 13219823971486)) (node (lf 120551) (lf 16520354783310) (lf 120551) (lf 120551)) (node (lf 207141) (lf 8175849306094600) (lf 207141) (lf 207141)))) (node (node (node (lf 39657095) (lf 207203) (lf 24740655146) (lf 39657095)) (node (lf 45438629) (lf 8458424870280208) (lf 45438629) (lf 45438629)) (node (lf 54367883) (lf 7473266202549292) (lf 54367883) (lf 54367883)) (node (lf 16805829165) (lf 14523474927652) (lf 16805829165) (lf 16805829165))) (node (node (lf 10877042234502) (lf 14594741413912) (lf 7330466055086116) (lf 10877042234502)) (node (lf 16518490708112) (lf 13214572118040) (lf 16518490708112) (lf 16518490708112)) (node (lf 32405562057) (lf 8457055581008950) (lf 32405562057) (lf 32405562057)) (node (lf 32407659185) (lf 16795918985266) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049799) (lf 13770118172736) (lf 8175853869497386) (lf 48049799)) (node (lf 95803) (lf 8879264827995166) (lf 95803) (lf 95803)) (node (lf 59093657) (lf 14182013508672) (lf 59093657) (lf 59093657)) (node (lf 62065) (lf 5851894024521736) (lf 62065) (lf 62065))) (node (node (lf 7392742919) (lf 11839088906256) (lf 7392742919) (lf 7392742919)) (node (lf 25953923248) (lf 25801293864) (lf 25953923248) (lf 25953923248)) (node (lf 30726757) (lf 58527752) (lf 30726757) (lf 30726757)) (node (lf 201009) (lf 27954552846) (lf 201009) (lf 201009)))) (node (node (node (lf 27017941637) (lf 218023) (lf 31721576496) (lf 27017941637)) (node (lf 14914708015) (lf 7047752515075096) (lf 14914708015) (lf 14914708015)) (node (lf 14919441935) (lf 14180660309038) (lf 14919441935) (lf 14919441935)) (node (lf 8460567284127916) (lf 28363487270) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 18702447682056) (lf 26213937182) (lf 8319476771639332) (lf 18702447682056)) (node (lf 64320179) (lf 14588961663000) (lf 64320179) (lf 64320179)) (node (lf 12504566293) (lf 8881879389356086) (lf 12504566293) (lf 12504566293)) (node (lf 13097123769017444) (lf 31193878588) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 14868143221896) (lf 26875039811) (lf 7331842055243824) (lf 14868143221896)) (node (lf 17205419664554) (lf 14177450105886) (lf 17205419664554) (lf 17205419664554)) (node (lf 128715) (lf 14045648296008) (lf 128715) (lf 128715)) (node (lf 197891) (lf 8385306272746504) (lf 197891) (lf 197891))) (node (node (lf 14103629349) (lf 7893138450438160) (lf 14103629349) (lf 14103629349)) (node (lf 28642218693) (lf 16520352668712) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 16795907975176) (lf 118375) (lf 118375)) (node (lf 208189) (lf 12113702576142) (lf 208189) (lf 208189)))))) (node (node (node (node (node (lf 9733) (lf 204101) (lf 13488094214158) (lf 9733)) (node (lf 14107824679) (lf 13213483686928) (lf 14107824679) (lf 14107824679)) (node (lf 8036632260609156) (lf 17345794844712) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64869095) (lf 15346760698894) (lf 64869095) (lf 64869095))) (node (node (lf 13764332424324) (lf 207221) (lf 31185227826) (lf 13764332424324)) (node (lf 8468059663) (lf 20413173784) (lf 8468059663) (lf 8468059663)) (node (lf 11759150178274318) (lf 17341768297518) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 29679183) (lf 15972892725286) (lf 29679183) (lf 29679183))) (node (node (lf 28089589385) (lf 26222821416) (lf 6696735304340518) (lf 28089589385)) (node (lf 64320165) (lf 16513107025944) (lf 64320165) (lf 64320165)) (node (lf 6128982939130169364) (lf 7190831030108218) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66448101) (lf 32002333756) (lf 66448101) (lf 66448101))) (node (node (lf 15480331) (lf 16520106008652) (lf 8389847126954032) (lf 15480331)) (node (lf 16794286651) (lf 8459663699918878) (lf 16794286651) (lf 16794286651)) (node (lf 25475661) (lf 8880644854684744) (lf 25475661) (lf 25475661)) (node (lf 209815) (lf 6696731277808648) (lf 209815) (lf 209815)))) (node (node (node (lf 99979) (lf 218447) (lf 8315214016566292) (lf 99979)) (node (lf 7930664459) (lf 7894100523119632) (lf 7930664459) (lf 7930664459)) (node (lf 10890807817) (lf 17340426116140) (lf 10890807817) (lf 10890807817)) (node (lf 6489413298764681256) (lf 15350788818964) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 74379) (lf 221567) (lf 31726819396) (lf 74379)) (node (lf 15183667759) (lf 7470927055968280) (lf 15183667759) (lf 15183667759)) (node (lf 10892382737) (lf 15420031537198) (lf 10892382737) (lf 10892382737)) (node (lf 29679213) (lf 16797527500842) (lf 29679213) (lf 29679213))) (node (node (lf 11415071237) (lf 17343525746732) (lf 16240104994854) (lf 11415071237)) (node (lf 25683650215) (lf 6556134180149278) (lf 25683650215) (lf 25683650215)) (node (lf 126681) (lf 8458430507424826) (lf 126681) (lf 126681)) (node (lf 128635) (lf 16798749354088) (lf 128635) (lf 128635))) (node (node (lf 19662099983374) (lf 32243769379) (lf 16243326221372) (lf 19662099983374)) (node (lf 16545327) (lf 24979725352) (lf 16545327) (lf 16545327)) (node (lf 54885) (lf 8881057708419148) (lf 54885) (lf 54885)) (node (lf 220441) (lf 8175436989231112) (lf 220441) (lf 220441)))) (node (node (node (lf 43330181) (lf 217435) (lf 23934297126) (lf 43330181)) (node (lf 14642600491) (lf 8458012553416720) (lf 14642600491) (lf 14642600491)) (node (lf 31329718921) (lf 7261747651579948) (lf 31329718921) (lf 31329718921)) (node (lf 62248619) (lf 58555454) (lf 62248619) (lf 62248619))) (node (node (lf 6316368399) (lf 19358844432) (lf 6204153822991396) (lf 6316368399)) (node (lf 5480322201191731216) (lf 6768201681630232) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 32401366733) (lf 16521157978158) (lf 32401366733) (lf 32401366733)) (node (lf 29676081) (lf 16797529073712) (lf 29676081) (lf 29676081))) (node (node (lf 8139287) (lf 15419383005238) (lf 8175441552633898) (lf 8139287)) (node (lf 16255315497) (lf 21237881886) (lf 16255315497) (lf 16255315497)) (node (lf 23374361) (lf 13769696645184) (lf 23374361) (lf 23374361)) (node (lf 66450676) (lf 23657996296) (lf 66450676) (lf 66450676))) (node (node (lf 84517) (lf 10464719286288) (lf 7331843934292030) (lf 84517)) (node (lf 8740698681) (lf 13768878748712) (lf 8740698681) (lf 8740698681)) (node (lf 120515) (lf 8881883415887956) (lf 120515) (lf 120515)) (node (lf 207143) (lf 8319473013542920) (lf 207143) (lf 207143)))) (node (node (node (lf 6977933276680327) (lf 207209) (lf 31183130666) (lf 6977933276680327)) (node (lf 62218925) (lf 14587887921168) (lf 62218925) (lf 62218925)) (node (lf 11687544482993220) (lf 8458840945240108) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 34019333837) (lf 29973575716) (lf 34019333837) (lf 34019333837))) (node (node (lf 14177456166022) (lf 17339225536536) (lf 8175440747327524) (lf 14177456166022)) (node (lf 10774259678340642) (lf 13764327936024) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 7895689420968080) (lf 13768354467894) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 16593398636720) (lf 16246164740152) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 9855475836790792) (lf 15419385626688) (lf 8386136275182640) (lf 9855475836790792)) (node (lf 16524801579) (lf 7894514719031326) (lf 16524801579) (lf 16524801579)) (node (lf 42523) (lf 8881056097806400) (lf 42523) (lf 42523)) (node (lf 49729) (lf 6696318960945160) (lf 49729) (lf 49729))) (node (node (lf 5299825683971458054) (lf 14175560028176) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 35395) (lf 15420031537192) (lf 35395) (lf 35395)) (node (lf 26511909) (lf 14523736024072) (lf 26511909) (lf 26511909)) (node (lf 202035) (lf 5992632319232014) (lf 202035) (lf 202035))))) (node (node (node (node (lf 4650039322884967428) (lf 213321) (lf 16374323247118) (lf 4650039322884967428)) (node (lf 14105727525) (lf 15412515331088) (lf 14105727525) (lf 14105727525)) (node (lf 20745735) (lf 32243769384) (lf 20745735) (lf 20745735)) (node (lf 60657319) (lf 15349176627214) (lf 60657319) (lf 60657319))) (node (node (lf 11279883) (lf 215971) (lf 31723673656) (lf 11279883)) (node (lf 14914706983) (lf 13764315336728) (lf 14914706983) (lf 14914706983)) (node (lf 8389164252632262) (lf 16517668303918) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29138479) (lf 16795915839526) (lf 29138479) (lf 29138479))) (node (node (lf 54878865) (lf 30115938344) (lf 12116923801638) (lf 54878865)) (node (lf 32797451428) (lf 21218480158) (lf 32797451428) (lf 32797451428)) (node (lf 16796599297172) (lf 8457468434743354) (lf 16796599297172) (lf 16796599297172)) (node (lf 31780407) (lf 15972899016766) (lf 31780407) (lf 31780407))) (node (node (lf 95899) (lf 16520374444110) (lf 6909217538604082) (lf 95899)) (node (lf 21732013667372) (lf 8882975679766558) (lf 21732013667372) (lf 21732013667372)) (node (lf 32815693) (lf 15420037840968) (lf 32815693) (lf 32815693)) (node (lf 211217) (lf 8385581150655496) (lf 211217) (lf 211217)))) (node (node (node (lf 9703941) (lf 212309) (lf 14313536387092) (lf 9703941)) (node (lf 5372023466279846922) (lf 7050087903559696) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5911824443228325896) (lf 7893829403307052) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32273452260) (lf 55396388) (lf 32273452260) (lf 32273452260))) (node (node (lf 74373) (lf 13421542128656) (lf 31736256616) (lf 74373)) (node (lf 15179471401) (lf 8878301950007320) (lf 15179471401) (lf 15179471401)) (node (lf 13040392777) (lf 14183613110318) (lf 13040392777) (lf 13040392777)) (node (lf 15195755089) (lf 15349185540144) (lf 15195755089) (lf 15195755089))) (node (node (lf 40184467) (lf 27431573550) (lf 8389845784776742) (lf 40184467)) (node (lf 33201942183) (lf 7259821627168798) (lf 33201942183) (lf 33201942183)) (node (lf 108183) (lf 8881055292500026) (lf 108183) (lf 108183)) (node (lf 66451179) (lf 19094576136) (lf 66451179) (lf 66451179))) (node (node (lf 15281266963606) (lf 33874049144) (lf 15969252575292) (lf 15281266963606)) (node (lf 16543263) (lf 27669322792) (lf 16543263) (lf 16543263)) (node (lf 58987) (lf 16520086347852) (lf 58987) (lf 58987)) (node (lf 217375) (lf 13487288907784) (lf 217375) (lf 217375)))) (node (node (node (lf 3936775) (lf 213345) (lf 26350225446) (lf 3936775)) (node (lf 8200149541) (lf 7473125005498384) (lf 8200149541) (lf 8200149541)) (node (lf 8177644761352328) (lf 13767012290604) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65918635) (lf 60931688) (lf 65918635) (lf 65918635))) (node (node (lf 21378702987) (lf 13421544225816) (lf 7330053738222628) (lf 21378702987)) (node (lf 32392960657) (lf 12802255254552) (lf 32392960657) (lf 32392960657)) (node (lf 30253883025) (lf 30096277550) (lf 30253883025) (lf 30253883025)) (node (lf 32409246385) (lf 14526162962482) (lf 32409246385) (lf 32409246385))) (node (node (lf 41759383) (lf 13770116599866) (lf 13491852310570) (lf 41759383)) (node (lf 16257413657) (lf 7893827524258846) (lf 16257413657) (lf 16257413657)) (node (lf 31765065) (lf 7895343916161088) (lf 31765065) (lf 31765065)) (node (lf 61039) (lf 25537051656) (lf 61039) (lf 61039))) (node (node (lf 10280713976038404) (lf 6766276462525456) (lf 8319482677219408) (lf 10280713976038404)) (node (lf 17071665) (lf 17342305170472) (lf 17071665) (lf 17071665)) (node (lf 100003) (lf 16522770702432) (lf 100003) (lf 100003)) (node (lf 199979) (lf 22048950286) (lf 199979) (lf 199979)))) (node (node (node (lf 9804456457) (lf 203117) (lf 23936918576) (lf 9804456457)) (node (lf 8468586027) (lf 8881874289082384) (lf 8468586027) (lf 8468586027)) (node (lf 54893259) (lf 15416279744556) (lf 54893259) (lf 54893259)) (node (lf 34020383437) (lf 16246159497252) (lf 34020383437) (lf 34020383437))) (node (node (lf 10884489743) (lf 13770109259806) (lf 13491047004196) (lf 10884489743)) (node (lf 48064147) (lf 14039205845016) (lf 48064147) (lf 48064147)) (node (lf 8459670569193616) (lf 8458429970553910) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 30729779) (lf 16797531170872) (lf 30729779) (lf 30729779))) (node (node (lf 9857679021583368) (lf 26222850112) (lf 13080339183664) (lf 9857679021583368)) (node (lf 5660817893911712794) (lf 8458014432464926) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 12182188888462362) (lf 16518475735104) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 32825953) (lf 5992768952880136) (lf 32825953) (lf 32825953))) (node (node (lf 30917873314) (lf 19358830608) (lf 30917873314) (lf 30917873314)) (node (lf 100933) (lf 14183613110312) (lf 100933) (lf 100933)) (node (lf 61196965) (lf 29966235656) (lf 61196965) (lf 61196965)) (node (lf 217399) (lf 11426507803662) (lf 217399) (lf 217399))))) (node (node (node (node (lf 83589) (lf 212301) (lf 22318959636) (lf 83589)) (node (lf 7663276553) (lf 6556819495873552) (lf 7663276553) (lf 7663276553)) (node (lf 60661447) (lf 12804923350060) (lf 60661447) (lf 60661447)) (node (lf 16270021193) (lf 15350787246094) (lf 16270021193) (lf 16270021193))) (node (node (lf 79499) (lf 201607) (lf 54566972) (lf 79499)) (node (lf 5444222897855679502) (lf 16513104891928) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8389164117101710) (lf 14182002491438) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16524813913294) (lf 29975148586) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 13380115) (lf 33865660456) (lf 8175028698899494) (lf 13380115)) (node (lf 93751) (lf 14039999598622) (lf 93751) (lf 93751)) (node (lf 45591) (lf 7261749530628154) (lf 45591) (lf 45591)) (node (lf 33215335606) (lf 16247778498628) (lf 33215335606) (lf 33215335606))) (node (node (lf 49100435) (lf 16521179750484) (lf 15967641958456) (lf 49100435)) (node (lf 17071675) (lf 13217241782312) (lf 17071675) (lf 17071675)) (node (lf 115297) (lf 7473270497516620) (lf 115297) (lf 115297)) (node (lf 220433) (lf 7330462296989704) (lf 220433) (lf 220433)))) (node (node (node (lf 18106885) (lf 210263) (lf 24739082276) (lf 18106885)) (node (lf 12804953031818) (lf 7894512839983120) (lf 12804953031818) (lf 12804953031818)) (node (lf 28104298121) (lf 7894104281216044) (lf 28104298121) (lf 28104298121)) (node (lf 32273451208) (lf 58545194) (lf 32273451208) (lf 32273451208))) (node (node (lf 53828241) (lf 13770105589776) (lf 32811051116) (lf 53828241)) (node (lf 8737018385) (lf 14588952206360) (lf 8737018385) (lf 8737018385)) (node (lf 13040392721) (lf 27411912750) (lf 13040392721) (lf 13040392721)) (node (lf 15195742769) (lf 14526162438192) (lf 15195742769) (lf 15195742769))) (node (node (lf 78485) (lf 30115938350) (lf 6908254392180778) (lf 78485)) (node (lf 8668024526163094) (lf 11840987879454) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126663) (lf 16517670428730) (lf 126663) (lf 126663)) (node (lf 17351060346042) (lf 9776435043336) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 18979) (lf 6554757911556112) (lf 16245742149692) (lf 18979)) (node (lf 25954184863) (lf 31480872) (lf 25954184863) (lf 25954184863)) (node (lf 124645) (lf 14596209420366) (lf 124645) (lf 124645)) (node (lf 199973) (lf 16373517940744) (lf 199973) (lf 199973)))) (node (node (node (lf 39654023) (lf 221537) (lf 32792700966) (lf 39654023)) (node (lf 23801976485) (lf 8880499899537424) (lf 23801976485) (lf 23801976485)) (node (lf 20748875) (lf 8458291189422124) (lf 20748875) (lf 20748875)) (node (lf 16806894157) (lf 15346766466084) (lf 16806894157) (lf 16806894157))) (node (node (lf 27824824975) (lf 13770107686936) (lf 6486041118662692) (lf 27824824975)) (node (lf 32258742416) (lf 7261195211407384) (lf 32258742416) (lf 32258742416)) (node (lf 32405562061) (lf 33855434798) (lf 32405562061) (lf 32405562061)) (node (lf 32408720081) (lf 15972895871026) (lf 32408720081) (lf 32408720081))) (node (node (lf 48049811) (lf 26221277242) (lf 16378081343530) (lf 48049811)) (node (lf 25952611993) (lf 7049677465744414) (lf 25952611993) (lf 25952611993)) (node (lf 56994505) (lf 7473268886903872) (lf 56994505) (lf 56994505)) (node (lf 64113) (lf 31711090696) (lf 64113) (lf 64113))) (node (node (lf 15691169481860) (lf 8455126335372304) (lf 15691169481860) (lf 15691169481860)) (node (lf 17068593) (lf 14594320924712) (lf 17068593) (lf 17068593)) (node (lf 30724709) (lf 15343537888264) (lf 30724709) (lf 30724709)) (node (lf 216367) (lf 23928005646) (lf 216367) (lf 216367)))) (node (node (node (lf 20573393543) (lf 197999) (lf 26352846896) (lf 20573393543)) (node (lf 6589009423) (lf 10878088920088) (lf 6589009423) (lf 6589009423)) (node (lf 62233285) (lf 17340426154028) (lf 62233285) (lf 62233285)) (node (lf 34019318445) (lf 15348109172774) (lf 34019318445) (lf 34019318445))) (node (node (lf 9575653213215752) (lf 15419376713758) (lf 16377276037156) (lf 9575653213215752)) (node (lf 8527424342803602) (lf 8880638412233752) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 124627) (lf 8881054755629110) (lf 124627) (lf 124627)) (node (lf 8813030826419378) (lf 29981968444) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29173822089) (lf 15420057501768) (lf 16241447172144) (lf 29173822089)) (node (lf 33738815147) (lf 8458289310373918) (lf 33738815147) (lf 33738815147)) (node (lf 108235) (lf 7473132521691208) (lf 108235) (lf 108235)) (node (lf 31777345) (lf 6696456399899656) (lf 31777345) (lf 31777345))) (node (node (lf 6587436581) (lf 7048713514014736) (lf 6587436581) (lf 6587436581)) (node (lf 5840188786643076100) (lf 17344721098792) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342725) (lf 16246152157192) (lf 64342725) (lf 64342725)) (node (lf 198973) (lf 8174475721856014) (lf 198973) (lf 198973))))) (node (node (node (node (lf 83591) (lf 210255) (lf 31714236436) (lf 83591)) (node (lf 5334235587691431944) (lf 12526303603728) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 14112034373) (lf 14591636560940) (lf 14112034373) (lf 14112034373)) (node (lf 6489413298765219912) (lf 16385203297294) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 44899979) (lf 213375) (lf 64022588) (lf 44899979)) (node (lf 6589012497) (lf 6415395885439000) (lf 6589012497) (lf 6589012497)) (node (lf 15187877453) (lf 25801293870) (lf 15187877453) (lf 15187877453)) (node (lf 32275025102) (lf 15972893773866) (lf 32275025102) (lf 32275025102))) (node (node (lf 47003283) (lf 15419380383788) (lf 13078997006374) (lf 47003283)) (node (lf 24878343847) (lf 21237878814) (lf 24878343847) (lf 24878343847)) (node (lf 12041175985327126) (lf 7473130642643002) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 31779385) (lf 16248990390376) (lf 31779385) (lf 31779385))) (node (node (lf 81439) (lf 30107562080) (lf 8601229312710712) (lf 81439)) (node (lf 8471211567) (lf 15416273426472) (lf 8471211567) (lf 8471211567)) (node (lf 59096280) (lf 8880645391555660) (lf 59096280) (lf 59096280)) (node (lf 213273) (lf 12250336224264) (lf 213273) (lf 213273)))) (node (node (node (lf 51712645) (lf 221527) (lf 31181557796) (lf 51712645)) (node (lf 16105366963338) (lf 7191375148781584) (lf 16105366963338) (lf 16105366963338)) (node (lf 31325522569) (lf 7261197895761964) (lf 31325522569) (lf 31325522569)) (node (lf 29152811) (lf 55406648) (lf 29152811) (lf 29152811))) (node (node (lf 14041896522884) (lf 15419373043728) (lf 11429460593700) (lf 14041896522884)) (node (lf 5478632320136138768) (lf 17337741761560) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 15187874321) (lf 16520352668718) (lf 15187874321) (lf 15187874321)) (node (lf 29678161) (lf 16246162642992) (lf 29678161) (lf 29678161))) (node (node (lf 55913093) (lf 51179566) (lf 8385998030921770) (lf 55913093)) (node (lf 8739122729) (lf 13215362735134) (lf 8739122729) (lf 8739122729)) (node (lf 111193) (lf 7261750335934528) (lf 111193) (lf 111193)) (node (lf 32823869) (lf 10188751906824) (lf 32823869) (lf 32823869))) (node (node (lf 84643) (lf 7258445358575632) (lf 16386402865212) (lf 84643)) (node (lf 25819968670) (lf 16517131430952) (lf 25819968670) (lf 25819968670)) (node (lf 124647) (lf 8882982122217550) (lf 124647) (lf 124647)) (node (lf 208165) (lf 8386955540200456) (lf 208165) (lf 208165)))) (node (node (node (lf 43851399) (lf 199017) (lf 44595242) (lf 43851399)) (node (lf 31855040165) (lf 14175571057680) (lf 31855040165) (lf 31855040165)) (node (lf 8247326714725514) (lf 7895478670761004) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6561611630829422636) (lf 15348108648484) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 7258857692533894) (lf 15419375140888) (lf 8174890991509540) (lf 7258857692533894)) (node (lf 91699) (lf 8879676339552280) (lf 91699) (lf 91699)) (node (lf 30253879953) (lf 12806281786422) (lf 30253879953) (lf 30253879953)) (node (lf 16593399697616) (lf 28368205880) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 6414433838244998) (lf 14044996081728) (lf 8316591358901290) (lf 6414433838244998)) (node (lf 8471737907) (lf 7050089782607902) (lf 8471737907) (lf 8471737907)) (node (lf 56988313) (lf 8880643780942912) (lf 56988313) (lf 56988313)) (node (lf 62049) (lf 5992631513925640) (lf 62049) (lf 62049))) (node (node (lf 13838864935) (lf 19339431952) (lf 13838864935) (lf 13838864935)) (node (lf 50691256) (lf 17343110479912) (lf 50691256) (lf 50691256)) (node (lf 28625477) (lf 15346490689544) (lf 28625477) (lf 28625477)) (node (lf 203057) (lf 31175790606) (lf 203057) (lf 203057)))) (node (node (node (lf 27017945737) (lf 199029) (lf 31990012976) (lf 27017945737)) (node (lf 14911036943) (lf 8455127409114136) (lf 14911036943) (lf 14911036943)) (node (lf 14918913551) (lf 14592978742318) (lf 14918913551) (lf 14918913551)) (node (lf 8882986311850156) (lf 29974100006) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 38084233) (lf 17343522076702) (lf 8389845516341284) (lf 38084233)) (node (lf 47008405) (lf 8881050729097240) (lf 47008405) (lf 47008405)) (node (lf 15725791765) (lf 16517133557814) (lf 15725791765) (lf 15725791765)) (node (lf 13096848487663700) (lf 31197024316) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 14868143220872) (lf 26894725192) (lf 8177091625394224) (lf 14868143220872)) (node (lf 17205419664538) (lf 8880639217540126) (lf 17205419664538) (lf 17205419664538)) (node (lf 104091) (lf 8880507415730248) (lf 104091) (lf 104091)) (node (lf 199555) (lf 8596412506852360) (lf 199555) (lf 199555))) (node (node (lf 7663276583) (lf 8456088408053776) (lf 7663276583) (lf 7663276583)) (node (lf 28641168005) (lf 27680349224) (lf 28641168005) (lf 28641168005)) (node (lf 29151847) (lf 16797518587912) (lf 29151847) (lf 29151847)) (node (lf 209815) (lf 8597100506931214) (lf 209815) (lf 209815)))))) (node (node (node (node (node (lf 5639) (lf 206149) (lf 14312731080718) (lf 5639)) (node (lf 14103629321) (lf 13763241597968) (lf 14103629321) (lf 14103629321)) (node (lf 8036632797480068) (lf 16522768597032) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197991) (lf 15347297571854) (lf 61197991) (lf 61197991))) (node (node (lf 13764334260870) (lf 203659) (lf 31722100786) (lf 13764334260870)) (node (lf 14914706987) (lf 12527360036888) (lf 14914706987) (lf 14914706987)) (node (lf 28105873039) (lf 13219120837678) (lf 28105873039) (lf 28105873039)) (node (lf 29679151) (lf 16246160021542) (lf 29679151) (lf 29679151))) (node (node (lf 28097979023) (lf 26894700584) (lf 8174478943081510) (lf 28097979023)) (node (lf 64320149) (lf 8882974874460184) (lf 64320149) (lf 64320149)) (node (lf 32939281045) (lf 7261199774810170) (lf 32939281045) (lf 32939281045)) (node (lf 66448085) (lf 32804497468) (lf 66448085) (lf 66448085))) (node (node (lf 81563) (lf 27431596108) (lf 8390122004863024) (lf 81563)) (node (lf 16793237037) (lf 15414400696350) (lf 16793237037) (lf 16793237037)) (node (lf 32817757) (lf 8458844703336520) (lf 32817757) (lf 32817757)) (node (lf 220075) (lf 6907837511914504) (lf 220075) (lf 220075)))) (node (node (node (lf 99987) (lf 221519) (lf 12114507882516) (lf 99987)) (node (lf 14376786475) (lf 8457050480735248) (lf 14376786475) (lf 14376786475)) (node (lf 14112033289) (lf 7049404466883628) (lf 14112033289) (lf 14112033289)) (node (lf 32407670473) (lf 15352399437844) (lf 32407670473) (lf 32407670473))) (node (node (lf 45425291) (lf 199041) (lf 31995255876) (lf 45425291)) (node (lf 15179472401) (lf 7893139524179992) (lf 15179472401) (lf 15179472401)) (node (lf 15192072783) (lf 16519547359278) (lf 15192072783) (lf 15192072783)) (node (lf 15195757137) (lf 14523746509872) (lf 15195757137) (lf 15195757137))) (node (node (lf 9716662359303172) (lf 26221245486) (lf 16377544472614) (lf 9716662359303172)) (node (lf 25683650199) (lf 6767240414255134) (lf 25683650199) (lf 25683650199)) (node (lf 111255) (lf 8880642975636538) (lf 111255) (lf 111255)) (node (lf 32831035) (lf 16386969361516) (lf 32831035) (lf 32831035))) (node (node (lf 10066995192540174) (lf 32243769411) (lf 16380765699132) (lf 10066995192540174)) (node (lf 16545311) (lf 25786604584) (lf 16545311) (lf 16545311)) (node (lf 58981) (lf 8459669873934412) (lf 58981) (lf 58981)) (node (lf 210207) (lf 8316174478635016) (lf 210207) (lf 210207)))) (node (node (node (lf 51718789) (lf 221531) (lf 24739606566) (lf 51718789)) (node (lf 8199099941) (lf 13763254194192) (lf 8199099941) (lf 8199099941)) (node (lf 8177645701663940) (lf 7472853885685804) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65920747) (lf 58558532) (lf 65920747) (lf 65920747))) (node (node (lf 10611335695) (lf 26210267152) (lf 6485628801799204) (lf 10611335695)) (node (lf 5480322201191206928) (lf 7049676660438040) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 30253883081) (lf 28485658670) (lf 30253883081) (lf 30253883081)) (node (lf 15194169905) (lf 14524552343602) (lf 15194169905) (lf 15194169905))) (node (node (lf 14430743) (lf 16517144830006) (lf 8316179042037802) (lf 14430743)) (node (lf 16255315481) (lf 17338547067934) (lf 16255315481) (lf 16255315481)) (node (lf 25473609) (lf 8880231464079424) (lf 25473609) (lf 25473609)) (node (lf 66450668) (lf 23926432776) (lf 66450668) (lf 66450668))) (node (node (lf 10276865685341188) (lf 8876926486720528) (lf 8176268870715454) (lf 10276865685341188)) (node (lf 8740698673) (lf 15418152481832) (lf 8740698673) (lf 8740698673)) (node (lf 120483) (lf 16521160089684) (lf 120483) (lf 120483)) (node (lf 208167) (lf 8389841758244872) (lf 208167) (lf 208167)))) (node (node (node (lf 70153) (lf 209257) (lf 31720003626) (lf 70153)) (node (lf 62216869) (lf 8881049655355408) (lf 62216869) (lf 62216869)) (node (lf 11688643994620996) (lf 14591646017580) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 34019333805) (lf 15349987703844) (lf 34019333805) (lf 34019333805))) (node (node (lf 74257) (lf 17343520503832) (lf 8316178236731428) (lf 74257)) (node (lf 10774259140674578) (lf 8880226095370264) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8458639374389392) (lf 8880230121902134) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 16593130201264) (lf 16247775352888) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 9857674860046344) (lf 16518487007296) (lf 12668021796912) (lf 9857674860046344)) (node (lf 8471209515) (lf 8457464676646942) (lf 8471209515) (lf 8471209515)) (node (lf 63051) (lf 8459668263321664) (lf 63051) (lf 63051)) (node (lf 32830065) (lf 8174062599686152) (lf 32830065) (lf 32830065))) (node (node (lf 5299825684776764422) (lf 14587878461456) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 101059) (lf 16519547359272) (lf 101059) (lf 101059)) (node (lf 62247653) (lf 15348369744904) (lf 62247653) (lf 62247653)) (node (lf 210231) (lf 11289068849166) (lf 210231) (lf 210231))))) (node (node (node (node (lf 69253) (lf 214345) (lf 16786641680398) (lf 69253)) (node (lf 7661177353) (lf 16512031153168) (lf 7661177353) (lf 7661177353)) (node (lf 54366919) (lf 17349552955432) (lf 54366919) (lf 54366919)) (node (lf 8671741968485542) (lf 28357195790) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 11286027) (lf 217465) (lf 32797419576) (lf 11286027)) (node (lf 14910508559) (lf 14039194292248) (lf 14910508559) (lf 14910508559)) (node (lf 7825252091006094) (lf 24995984430) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6597218146260130862) (lf 16797526452262) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 28097979017) (lf 32255041576) (lf 8174891259944998) (lf 28097979017)) (node (lf 32797451412) (lf 12528165343262) (lf 32797451412) (lf 32797451412)) (node (lf 16796195850388) (lf 13219135520826) (lf 16796195850388) (lf 16796195850388)) (node (lf 60983) (lf 16247776925758) (lf 60983) (lf 60983))) (node (node (lf 41760403) (lf 27700031566) (lf 8175854943239218) (lf 41760403)) (node (lf 21732014455340) (lf 17338547105822) (lf 21732014455340) (lf 21732014455340)) (node (lf 115423) (lf 16519549476936) (lf 115423) (lf 115423)) (node (lf 213265) (lf 6274931126460424) (lf 213265) (lf 213265)))) (node (node (node (lf 18092549) (lf 214357) (lf 22323153956) (lf 18092549)) (node (lf 5372024290913567754) (lf 7190825392963600) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5912387943877872648) (lf 8456779360922668) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16524007557320) (lf 58542116) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 45425285) (lf 26210229264) (lf 32004693096) (lf 45425285)) (node (lf 8737020433) (lf 13764315339800) (lf 8737020433) (lf 8737020433)) (node (lf 15187876425) (lf 14595931543598) (lf 15187876425) (lf 15187876425)) (node (lf 15195755057) (lf 28366108720) (lf 15195755057) (lf 15195755057))) (node (node (lf 76435) (lf 27700010030) (lf 6486041923969066) (lf 76435)) (node (lf 6697699689188502) (lf 7470927861274654) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 114375) (lf 8459667458015290) (lf 114375) (lf 114375)) (node (lf 66451131) (lf 5780013451320328) (lf 66451131) (lf 66451131))) (node (node (lf 15281266963598) (lf 10464698314768) (lf 16244131530812) (lf 15281266963598)) (node (lf 16539167) (lf 28476202024) (lf 16539167) (lf 16539167)) (node (lf 6381115388755739682) (lf 8882981853782092) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 218399) (lf 14311925774344) (lf 218399) (lf 218399)))) (node (node (node (lf 10228231) (lf 215393) (lf 27960844326) (lf 10228231)) (node (lf 14642600485) (lf 7895337473710096) (lf 14642600485) (lf 14642600485)) (node (lf 8177645701663880) (lf 8880228779724844) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61707947) (lf 61980268) (lf 61707947) (lf 61707947))) (node (node (lf 27821153931) (lf 26212326424) (lf 8174478674646052) (lf 27821153931)) (node (lf 32397157009) (lf 8879264022688792) (lf 32397157009) (lf 32397157009)) (node (lf 32401366673) (lf 17347405463598) (lf 32401366673) (lf 32401366673)) (node (lf 32409244369) (lf 15350796683314) (lf 32409244369) (lf 32409244369))) (node (node (lf 40185479) (lf 14182433463354) (lf 14316489177130) (lf 40185479)) (node (lf 16255308313) (lf 12528182651934) (lf 16255308313) (lf 16255308313)) (node (lf 23368217) (lf 8458293873776704) (lf 23368217) (lf 23368217)) (node (lf 56895) (lf 26342361096) (lf 56895) (lf 56895))) (node (node (lf 10280714512909316) (lf 7047751441333264) (lf 8389851421921360) (lf 10280714512909316)) (node (lf 8740172337) (lf 13769684058152) (lf 8740172337) (lf 8740172337)) (node (lf 8530729332999330) (lf 8882984538136672) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203051) (lf 22317386766) (lf 203051) (lf 203051)))) (node (node (node (lf 9808650761) (lf 204141) (lf 24742228016) (lf 9808650761)) (node (lf 6589011471) (lf 16512033284112) (lf 6589011471) (lf 6589011471)) (node (lf 62233291) (lf 8881878047178796) (lf 62233291) (lf 62233291)) (node (lf 34020383405) (lf 16247770109988) (lf 34020383405) (lf 34020383405))) (node (node (lf 10884489737) (lf 14044987168798) (lf 14315683870756) (lf 10884489737)) (node (lf 63794867) (lf 8880500973279256) (lf 63794867) (lf 63794867)) (node (lf 43603) (lf 8880642438765622) (lf 43603) (lf 43603)) (node (lf 65923827) (lf 28369779772) (lf 65923827) (lf 65923827))) (node (node (lf 9857679021582344) (lf 17343530989632) (lf 13492657616944) (lf 9857679021582344)) (node (lf 25684698795) (lf 13765133242398) (lf 25684698795) (lf 25684698795)) (node (lf 114379) (lf 8882980243169344) (lf 114379) (lf 114379)) (node (lf 32825921) (lf 6203875186985992) (lf 32825921) (lf 32825921))) (node (node (lf 30913938566) (lf 17336668016656) (lf 30913938566) (lf 30913938566)) (node (lf 11428729413) (lf 15420568410152) (lf 11428729413) (lf 11428729413)) (node (lf 64346853) (lf 15349980363784) (lf 64346853) (lf 64346853)) (node (lf 219447) (lf 8174200843947022) (lf 219447) (lf 219447))))) (node (node (node (node (lf 99973) (lf 215373) (lf 22855832596) (lf 99973)) (node (lf 14107828777) (lf 7471613176998928) (lf 14107828777) (lf 14107828777)) (node (lf 54365831) (lf 13766999694380) (lf 54365831) (lf 54365831)) (node (lf 16270021161) (lf 15352397864974) (lf 16270021161) (lf 16270021161))) (node (node (lf 87691) (lf 213919) (lf 60870716) (lf 87691)) (node (lf 90673) (lf 20432572440) (lf 90673) (lf 90673)) (node (lf 107089) (lf 14594320924718) (lf 107089) (lf 107089)) (node (lf 32275027174) (lf 15349989276714) (lf 32275027174) (lf 32275027174))) (node (node (lf 39660179) (lf 33874049064) (lf 12666679619622) (lf 39660179)) (node (lf 7664854567) (lf 14177439076382) (lf 7664854567) (lf 7664854567)) (node (lf 42567) (lf 8458018190561338) (lf 42567) (lf 42567)) (node (lf 31780469) (lf 16797534316612) (lf 31780469) (lf 31780469))) (node (node (lf 49100427) (lf 28505337940) (lf 16242520913976) (lf 49100427)) (node (lf 17071671) (lf 13766999693352) (lf 17071671) (lf 17071671)) (node (lf 24202299093072) (lf 7895482965728332) (lf 24202299093072) (lf 24202299093072)) (node (lf 205077) (lf 8174887233413128) (lf 205077) (lf 205077)))) (node (node (node (lf 70277) (lf 213335) (lf 43022372) (lf 70277)) (node (lf 16105367230114) (lf 8457462797598736) (lf 16105367230114) (lf 16105367230114)) (node (lf 31325523593) (lf 12804939609132) (lf 31325523593) (lf 31325523593)) (node (lf 120427) (lf 55402544) (lf 120427) (lf 120427))) (node (node (lf 88709) (lf 14044983498768) (lf 5992772710976548) (lf 88709)) (node (lf 15183667753) (lf 15413589072920) (lf 15183667753) (lf 15183667753)) (node (lf 15187876369) (lf 17344721098798) (lf 15187876369) (lf 15187876369)) (node (lf 29678185) (lf 15350796159024) (lf 29678185) (lf 29678185))) (node (node (lf 55915157) (lf 32255041582) (lf 7330466860392490) (lf 55915157)) (node (lf 8668436978551958) (lf 8878302755313694) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 102039) (lf 8882979437862970) (lf 102039) (lf 102039)) (node (lf 129661) (lf 6694807132445704) (lf 129661) (lf 129661))) (node (node (lf 20003) (lf 6765864145661968) (lf 16383181627452) (lf 20003)) (node (lf 25684700831) (lf 33855396904) (lf 25684700831) (lf 25684700831)) (node (lf 117443) (lf 8459670142369870) (lf 117443) (lf 117443)) (node (lf 202021) (lf 16785836374024) (lf 202021) (lf 202021)))) (node (node (node (lf 43848327) (lf 197987) (lf 23666909226) (lf 43848327)) (node (lf 46488235) (lf 7473262444452880) (lf 46488235) (lf 46488235)) (node (lf 54368971) (lf 14041890199596) (lf 54368971) (lf 54368971)) (node (lf 16806894125) (lf 14522669618212) (lf 16806894125) (lf 16806894125))) (node (node (lf 27824823947) (lf 14044985595928) (lf 12116655366180) (lf 27824823947)) (node (lf 16518490708112) (lf 7472301445513240) (lf 16518490708112) (lf 16518490708112)) (node (lf 30253882001) (lf 7049680686969910) (lf 30253882001) (lf 30253882001)) (node (lf 32408720049) (lf 16246163167282) (lf 32408720049) (lf 32408720049))) (node (node (lf 41758343) (lf 13769684058147) (lf 16790399776810) (lf 41758343)) (node (lf 50688665) (lf 7894102402167838) (lf 50688665) (lf 50688665)) (node (lf 56994457) (lf 7895481355115584) (lf 56994457) (lf 56994457)) (node (lf 64097) (lf 31979527176) (lf 64097) (lf 64097))) (node (node (lf 85543) (lf 10877036149776) (lf 85543) (lf 85543)) (node (lf 25954185905) (lf 15418957791272) (lf 25954185905) (lf 25954185905)) (node (lf 27576901) (lf 15344343197704) (lf 27576901) (lf 27576901)) (node (lf 220463) (lf 37255182) (lf 220463) (lf 220463)))) (node (node (node (lf 27015844487) (lf 205711) (lf 27963465776) (lf 27015844487)) (node (lf 14911036967) (lf 6062590089247768) (lf 14911036967) (lf 14911036967)) (node (lf 16245767640260) (lf 12806265531438) (lf 16245767640260) (lf 16245767640260)) (node (lf 8882986311862476) (lf 15348377609254) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 18702447682062) (lf 16514593382430) (lf 16789594470436) (lf 18702447682062)) (node (lf 48588453) (lf 7895888303269912) (lf 48588453) (lf 48588453)) (node (lf 108179) (lf 8459666921144374) (lf 108179) (lf 108179)) (node (lf 125557) (lf 28374507580) (lf 125557) (lf 125557))) (node (node (lf 12664958429320) (lf 16519569137736) (lf 16378886649904) (lf 12664958429320)) (node (lf 33737762475) (lf 14040011151390) (lf 33737762475) (lf 33737762475)) (node (lf 128723) (lf 7895344989902920) (lf 128723) (lf 128723)) (node (lf 31769153) (lf 8174200038640648) (lf 31769153) (lf 31769153))) (node (node (lf 7661178405) (lf 7189451003418640) (lf 7661178405) (lf 7661178405)) (node (lf 5840189336398889988) (lf 14596199980072) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342693) (lf 16247762769928) (lf 64342693) (lf 64342693)) (node (lf 203069) (lf 8315213211259918) (lf 203069) (lf 203069))))) (node (node (node (node (lf 99975) (lf 213327) (lf 11427313110036) (lf 99975)) (node (lf 5335924988247821320) (lf 8878988071037968) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 9816541705) (lf 15416273427500) (lf 9816541705) (lf 9816541705)) (node (lf 6489413298765219880) (lf 15347299144724) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 53288587) (lf 215423) (lf 31188373566) (lf 53288587)) (node (lf 8737021481) (lf 7048714587756568) (lf 8737021481) (lf 8737021481)) (node (lf 10892384785) (lf 17343110479918) (lf 10892384785) (lf 10892384785)) (node (lf 32139496654) (lf 16246161070122) (lf 32139496654) (lf 32139496654))) (node (node (lf 7400970914441363) (lf 16518892019756) (lf 13491315439654) (lf 7400970914441363)) (node (lf 25684176551) (lf 17338547064862) (lf 25684176551) (lf 25684176551)) (node (lf 111315) (lf 8458293068470330) (lf 111315) (lf 111315)) (node (lf 16271069753) (lf 16248993536104) (lf 16271069753) (lf 16271069753))) (node (node (lf 19657937923086) (lf 30115950688) (lf 13494536666172) (lf 19657937923086)) (node (lf 8471211551) (lf 16515789248552) (lf 8471211551) (lf 8471211551)) (node (lf 59096272) (lf 7895895282591820) (lf 59096272) (lf 59096272)) (node (lf 214297) (lf 6697281033626632) (lf 214297) (lf 214297)))) (node (node (node (lf 76421) (lf 210267) (lf 31718430756) (lf 76421)) (node (lf 88621) (lf 7261743893483536) (lf 88621) (lf 88621)) (node (lf 31329723081) (lf 7894516598079532) (lf 31329723081) (lf 31329723081)) (node (lf 62773995) (lf 58552376) (lf 62773995) (lf 62773995))) (node (node (lf 73231) (lf 16518884679696) (lf 8174203796737060) (lf 73231)) (node (lf 5480322201191733288) (lf 8456776676568088) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 15192072721) (lf 27680349230) (lf 15192072721) (lf 15192072721)) (node (lf 29678129) (lf 16247773255728) (lf 29678129) (lf 29678129))) (node (node (lf 109205) (lf 33865660462) (lf 8597104265027626) (lf 109205)) (node (lf 8739122713) (lf 14177439079454) (lf 8739122713) (lf 8739122713)) (node (lf 25473621) (lf 7472856570040384) (lf 25473621) (lf 25473621)) (node (lf 16807942717) (lf 22047377416) (lf 16807942717) (lf 16807942717))) (node (node (lf 85667) (lf 7469551592681488) (lf 16798721298492) (lf 85667)) (node (lf 25819966622) (lf 24459111464) (lf 25819966622) (lf 25819966622)) (node (lf 118467) (lf 17344989556814) (lf 118467) (lf 118467)) (node (lf 197927) (lf 8176261622958088) (lf 197927) (lf 197927)))) (node (node (node (lf 52240007) (lf 201065) (lf 25545964586) (lf 52240007)) (node (lf 62216875) (lf 8880637338491920) (lf 62216875) (lf 62216875)) (node (lf 105037) (lf 8458428628376620) (lf 105037) (lf 105037)) (node (lf 6561189211801688108) (lf 15348377084964) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 14175577117830) (lf 16518886776856) (lf 8315628480913444) (lf 14175577117830)) (node (lf 7933290003) (lf 7472851201331224) (lf 7933290003) (lf 7933290003)) (node (lf 32401363601) (lf 8879268049220662) (lf 32401363601) (lf 32401363601)) (node (lf 16593399697584) (lf 29978818616) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 78361) (lf 14182435036224) (lf 8319477576945706) (lf 78361)) (node (lf 8471737899) (lf 7190827272011806) (lf 8471737899) (lf 8471737899)) (node (lf 47691) (lf 7895893671979072) (lf 47691) (lf 47691)) (node (lf 62017) (lf 6203737748031496) (lf 62017) (lf 62017))) (node (node (lf 5298136284355380230) (lf 13213483683856) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50691248) (lf 14045636759592) (lf 50691248) (lf 50691248)) (node (lf 28625445) (lf 15346759126024) (lf 28625445) (lf 28625445)) (node (lf 208177) (lf 31712663566) (lf 208177) (lf 208177)))) (node (node (node (lf 10464723799172) (lf 200053) (lf 32795322416) (lf 10464723799172)) (node (lf 8468059687) (lf 10878109891608) (lf 8468059687) (lf 8468059687)) (node (lf 11759150178276422) (lf 15417615608878) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 8882779749193900) (lf 15349988228134) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 46473871) (lf 51141672) (lf 8601226628356132) (lf 46473871)) (node (lf 64317093) (lf 8459662894612504) (lf 64317093) (lf 64317093)) (node (lf 6128983214411523140) (lf 8882978900992054) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13097123365570644) (lf 31730751548) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 79387) (lf 17344202864712) (lf 8317829114798128) (lf 79387)) (node (lf 17205419660442) (lf 8458839066191902) (lf 17205419660442) (lf 17205419660442)) (node (lf 128667) (lf 7895482428857416) (lf 128667) (lf 128667)) (node (lf 203659) (lf 6204150064894984) (lf 203659) (lf 203659))) (node (node (lf 6587436553) (lf 11839108831248) (lf 6587436553) (lf 6587436553)) (node (lf 8036632798268098) (lf 17344989535272) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27577895) (lf 58530830) (lf 27577895) (lf 27577895)) (node (lf 222127) (lf 12251141530638) (lf 222127) (lf 222127)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ce8b1e5d0a5863ad93b65cf818a2ce8b322ad8b3e5cb810e541899603681c2796465f1978a72198573b9689739979c26e0a8a5e32ab82f1286ce0e286652b2c9a5295cad72a3af9741977cab6976c2a21a9a5d709a82f1971cb1e971658324481c103ccb1e96040eb03c80ea01465d316787c1907c9e29074fe344b8fe1973c9de1f789fd972c06e05e4fcf44d8fcd971cab62ce65c30c6a55e96fc60e0cd65bb09a86ae96de58a08482ed96cc26a96bc31a0cd57275d09726386a5a25ce8b1e2cf8b3a29e8ab22a98ab65cb973654189de0a3868e5cc65ab0369ea55cccb1e5d0a5863ad93b65cf80da26582da5cc8f36969c81641ad13641a8a39968ceba5d04b332c789b62ac8b31967c2420cd659b450904743d9045965c0da0b665933838e89963c6ae0bb658b1ab87c1961d7423ad973e960c9c22cf653f0c3a53d95fc12a014657b3958e8995dca360b3657303682cd3a1ccc63968e8595acb2695a656f2988a7295ac7668ec4f633ff8f61959cafe3a24fd74468fd5427d09e3cfd11a3cf65630988051957ce5e3a2510337d8fee4439101951c28e1cfa55d950c3022cb909644d828a1d1a5413d3e5463d3655f2a58302948e5220d0655b144a2ed955c9e22864a132788a11948d1460b441130a2a521043c10e0078111954c0da216654f17586f1952c5d61be654744d9095950cf4e0d0653f2c9876a0ac8359068c2ae068419b0c8819a0d565172a289de945513344d913194ece5e94dccda3a3653309a833594bc26e0cd652b1db82b28ec425b099825a01465272c78b39948c7260c08341947c862416d05a946d12e406505f446905d945ca060b4a513416912e3ce50a70a682f13d7d0a63d74b372c78b35943ca962cb650b0c883590e5c06a0e565072aa8a15940c7f62854d0304b8d01305cc1a3058a7593fcc9634b64fb2ea8e3630f43e30df8c1a0f864f72e38b7602b83dd3d1d0a63d164f32f38c5993bcbd231664eb2f38cf5939c07e01464e3322812e12f8475439d0e63da4f973038f95937cc1234b64db0508b01935cc8a11b64d336b8bce932cc0e3164f9b0e1864a30383d93dfcc7a144811a1164f6f303a40d2d1c0a2140836a3db83c62d18b520e4a4ba9324f6f0da8f7e3e0912644a8f663e683922d2a4c93bfcefe3db64cf06d80b629d4ff343b8ff1932c11a1408459931c38619283d9930ce7a1c564bf04e847192ee4263d9500f424900d92de4563d9439f0da839d237c8de2c064b312b812e11a64af3028b9d92ac7ae16c64a712b8475922cd4692264a339f8cb942bcd4642b649f2098051926c7ca27e87ed921c4de046a485925c3862dd8b860f9803617a64930e1803201083e62de85e9923c36a2f18391922cc7232e64870da848211464832aa8a750f8c0c60f863eb023a3e9430d10e430432f31f8cf10cac32e0ca80513e5c0ba0f94efb3e58efa1c4cfea1c4647f2e18d2d3bdcef6006647b13d857d91dc35206d64733578c3d91bcc9a2c04fc343f912a42f480f1f388ea20347f31f28bc227e87f13d2d1263f04f133c48f4991acdfe0948f0644250af31c8bfa32e8b5e434912642b64671f3880d918cc0634b4c5f3018c5d917cc06316645b402910743b91053bfcefe3fb871d439d12a3ed4f0b3c290e5915d1263df4f873bf8f85914cc76115644f3208c862c0644b3df91263ec64471e9857d910d12a3e664230dea43e0ea8b622d9a42190fc01e00883de2dd847190ecfc244990f990dcc8a11c643308a85c590bc31a1be642b0de83a93ccc7ce0248bf22014f073c18f31909d1263e54fc744a8fc5228c376102862e228801217364230f7803211c641f2aa8a19401d10e401641b0de80922fc83a9905d0da904d10e3db640f02e83dd902cc9e0518475340cc9611c4b372a98b3533eccfa2d98d01901c37202885020f1550f3c6869744d8f4d071ca3a3d5911a41c41c3070803207146831a586821a6950d7d4ce367d464030278bfe0f163ff5d08c326265f7b607981a37c98017d4cd6e39c9ba57c6ca4228f831679dc1462c05e6f3908e367d45e6379b9e6279d850a7c65e63148850e7985e6f7c29e6e1449f798fecc1231f8d3d31acc6a58996de30b96d9408d0f640863f72c78ab226e8b35068c1a28f54c6b31a963a30a963531acc3230d9715319cc6a2d88c658fcc4020fa9ecd8f5c30e0d55d6f2c8a3d575add6e75a8a758fbcc9a11c4e673998e622e748a32ff83c9225c8a229188958fac7ce2838bea20363e73248c8e2c063e30c4831601463df4268c4b44b9059311cc4a2d18c458f6c8aa232504b22d89293c3cf0e41263d720789258f4cb1e2688b318f3c8ae23b63cb7a49e8218b9e8d34ecc9611e4d3734e8b7634d63c70b691473d391363cd46f73d790a645142fb11a84720c68c9a3278b010bbc2fa29382ed1bcc6f62bf86f18f0cc7632e63bf2dd8b628eec1660588cf58edccce3398b9d8ecc3260d663af0c3835904cc2920d0412b04a81322c063ab0da8395) (ReplayFast.packedGroup 6 0x200671f29c82f19c6c18e0d16403205a4019c5ce3e846671398683359c3e3e20cd63cf262a3cd9c2cf4e2cb67072fca4659c0c96a2cb66ff28d8901982e60a23441331cf830204c66fb2b4833d9bdcc7e33d66f32a9a5259bbce5e3a3651f1f78b129478a019bac74e98966e737b8a059b8c08620166879a191419b7c28a06382ce997cf3e99766db06c987d9b5c12605e66d3264a6799b2c816063a6ca99766cf0ac987d9b2d01e2176577218885e27ea5759b1cab294966c328d82d99adc31a397a6b59afc0a604066bb4118f599adce8e3a28b022f78c8633d66b32398179958cdee95866af32988d59aacb32336a5369918af69a9c8ee02188099a8cbea3a5669f94482c99a6ce221778de99a5c12a05e669328e9022217668f22c8d22246668b42c90bd9a1d04624143670c983659a0cb7a384505b21885db41689fd0aac2aa176665f3d59042997667f01b817a00c81018f9caaa28649178f9891622e667b207891d808c19280866770a3868e0b66673205890144dc2b644d666f2918b4199ae4662f88bea3a466573368dcd23fe59a23f66371f78a02981c8c697cd03241865070688202052815a94165432c487de98d8a01946c27e384650b215a51a231650761fa4e30a98051935e126213a12d92fc3560c98771929d07244f8ea1176c5da08f648b2fa8805914c8ae246643f8ea90e616364370a9823d2d7c01a2d764332ac8b41908cbd6201640f3908861902ce5e1be640322a88fd8fcc5d619763ef34288fd5cec81e22357331a1a65544dc2aa014512f24e8caa44ac8c623f974240942fb0e082f9449ca82981511b387973143fca96950455315497390e5cbca0e550f72e9a48943cc38293550ef0e0a4a543ac3fe8fc43770dda431435c40e90043730dca451433c38290f43bf0db83bd173c37617345cb0dd85c9174c37617445c70dd85c50f1c36e0f143cf0db83cd0f0c36e0f0445b0dc8459114c372114445f0dc845d115c37211547eb1f287e91fbc7ca1fb4a0b2778a090e4c36a0e44a072778a0527fc9de27f439b0da83990e3c36a0e3508b44a908942dd12a43f500344a90013dad12a3da50b344a90d540cd0f640c4f2743d8f253e4d0f63e45073446907141dd12e41d502b44b902941fd13641f4ffb3fe90f1424cffa43350133fe90113c5d0923c54f2f43b8f2d3bdd1263bd508f44990e92d7d0b62d7508b42c8b5d2b6d08e2b650874228ad9420d0862b6507f41f8ad941dd0822b64a3b41d8a3941ed07a28e507341c8a3941bd06e28e43cb0db83c98f5c30e0a683598f4cb2694263b3278a5051fcc0661fc4f970df8f953dfc3723df58870e0a4bd620c37e9034d030e08d01068cb26068587f2c9a3d561ec3828fb504b2c8904934ec38234e47ff1f387fd202c7ce2024deb27a8de908fc9ee08f43e70df83e511ac38211a4b3f2c78b3d0f7c37e0f743db0df83d90f5c37e0f54a1f2788a1d285c9e228548bb1f588b9200c7ce20048071f38805247cb222474b432c78b4111ec38211e446f0e0846d11dc38211d44730e08471248cb22248491b2c88919249cb22249492b2c8892917ac38617a43632c983610d5cb260d558772c9a3b10d6cb260d6435f2c9835d61cc3829384f6f0df8f6d593c38290253e712aa42140ecab28f44b3b198987e2c798866208b3261c80f24f98b3a2cf8a4e24ba5f226589aa90d901661e9876593913620588aa8f5903a05f8901981c96298158836218eb662043672c983658ebcb268eb66672088a75998cb26068814a07e80520a9a3d5997c33e996cad224066570a3909d994e602216509f2a582da427a50d993c06e03f587f61f8eba621664b0a38635098c33609e826298f4a1b278827e28666473348e0a3a566430cd825e09da63f0528051066cb2606665171a1828e945663b205a3da216a51b946902998dd05a21566332b6901644d907d98bc98623b662b1a9a5e5989c28a0d066233cf82d9987ce5a3958b9d986cafe3a4501f446901d984ccd2984661703893e9984ccc62e7510f3af8eca6364fcb4438fc9983ccda3a5660b3298e8d981cc3603787de21866035d09015280c9de28065ff30b8c3662565fb205885d97dd7423c6643724b8b3226589aa97c987261e9876405818e20588aa44da43597ccb3226598725ca987997bcbe63a565eb0de86190eac61a0ea861d3c0cf563f58635006c01a4248f01968c3ea837658703582d9958c9de0908a050eac08a0ea65031d481313ffd0223d04f2b3ff8f297bdc2ca3cf8f217b5df8e7b583f67bd643740e89015d0d13640e573f397a5495cec56e15a93f95cdc0d6037953d0b7c38290d42cb0b78a2a0b257331d597215cbc9e2940572b30d8a9a0378816252885d5c9ce0a3a44faf3ff8fad5c8c3b218d56172649d6d3ead0f63ea42830a0a561541cdee3a553b722b8b01198d72a5c9a53e585973a2c797422ce8a7a2ac8aa62ad8b3e5cb973654189de0a286621ee86763859731198d7265ca97221da9616)) (q (ReplayFast.packedGroup 6 0x1be85d6586875e1d58b26587561b2c997461d69619588d6221d79749588e8e22c99621a38c74a5d25d6b0da8a5e2988a6629083960e3a48e75a806276288ea8fa9c415d2cb265d2874e5865e2b0da847e0e5838e0e4805a0188bb22f18bbea6184ca715dbee7159e5678a8a0ea38698f02883c5a62cb223668d35a61c4ca78f698307f81c1a5fcb1e6b78eae6b3697b30083c5a5dcb223648d35a5ce93e1de696f2c99691501cb222c99676644818e501696b5f297c224d97bda59c12606e69637299c5da57ceba605695b3ae9b9da55ceba50869532c8a937325a935a53cb223258c0634f694b1a8866da51c13a34e57df2c88b1e5fc893e5f7691f2c88b1e4f293d2a47894e33893d5a4fcae62b8a93da50c1c270b676329fa761a4fc5d61c0693b2c88b26586818e5d669373048d3da4cd3d23ab93dda4bc5fe199692b310a9274248f8da48c0a606e691f2c88b1e4f493ca24d93c5a45c4b61309d21729c47e12d84ce1309c6a7279c8671ca91671f879e7299ca271ca91e7219c7e1e7a4a31f0974d729cc761388d5215f8fb23eda42642c84561b09c7617f9ca62eda4a1a47c4de1359bfe718a91b3049881a45dc867279c6a2b98ae217b860a71d87027298e921b08e7e5e6690f2c88b26a4369132c88b2613684f27519c3aa43c13aa42c0ba0726907a419dc6756841a7306907a419d761089cb9a41c41210b9cd5a40dd66748850e760564b1d2875e59268ff016a3a9a3ec0c602e891da3dcc8a12c9885a3ce41632f644b13a858291283c5a3ae8ea6bc89426cc5ae72599ae5a3bc93a2519aed6b9c94e25c9ae5a3ac9362569b01a39cd2620a8919a38c87a2f5807a20267432a0a74142bcba642b4f4f2888a362cb8f4e0d068df3868c3639168db04b8479a35c07a2f5887a2016167859a0fa35da15da34c6ae1ee68cf09b8a15a32e8c6872a17e1019ecda31e8c60fb841e7bb68c77d283f288c68c316787bd9a8cbe29a8680f256a80da26e89a106840210c9eb5a26e89a10983f67b7689ba269ebd89ce2728a8a1e2120a2e589ce272121849a867627386e848e89c68bf7a9a0a20fca0798ffc66297fa3fe63868bb189a8b708c85e9a2cc1fe086891da2bc3f6100a1ad8b6cd9293c626723989d186ce26686c848e8b668ab2f9a4299e9ca7e9e968a72618b41a28e792316689f325846da26c40e85c68972af8b2da24c1b206b8051995c9a699563b78ed8e8da23c8b6014572f2aa972da22cc8622e68872aa889da20c4723258c8a371687f1d588fda1ec07e0218a1523fcd1a20588aa23f8ea128ed04628e42638f88261a1dc12606f6663088815a9986873310a86f4248f79a1ac7661ef680f1f788162c1a80da19e0da838a8631b0a0ada17caf623b685b0c9835d069c82e069891da15ccb684c68531c887bd98fc15a98f684f40487e990dc31e90d684b3b395fda11c30e0cd684333a8e8da0fcec2582683b31080e63c590c9a0dc912274683322a8905a0bcee6583682b3ad95fda09ceb653468233378e8d9efc28e9ef64e30aba4e18fbc95e22a88168fb681f2a18a9a56f681b3469fc1a05cea66c868133a98eb6538680f8f6a73e40ba80b407a80738d88559a4c8169a4680326b8b3d9ffcb8633d4f5f3d78fdd9fee3c604c67f79e1834d9d0cb121f7a7419fcc1d27f166df205a6dd9fbcea63ae9a659faceba645627f89f8e3689c62a7120849e126a2a563bc48e124a2e95a4e7ea63b875e1d2969163bd6721d398ed9fac7561d0875a59d55ef3ad96d92a4ceb669748432a495ed20ec9de20e90564198c4a41a8f1244582d62108e45948c28a94867e7023a465929c9923725123205a4a520ec9de282a7e60b58f363c4906a44888399f9c83e213906a4448e459b7c0da9b767e30a4828e53f48fb0d388fa3a855ef2a18aa257b67df2c48a05219c87e2198a759f6cb0628155c39f6a7d62a48aa22a695c19f6ca7e2a28a8257067d757d8a966e165f32c488d297c8a059f4ceb667b67932f4a7919f3ccda33781799f2cb261e042d30a382d1280c7de28067c73ae94d99f0c6fa61e86f19efc28a5a767bb1f7a73d9edc9962cf67b312f82dd9ebc9aa2cf64433a995f58eccea656647fb9108fb509ec7fa09ea3b19eacd0636f58271d6875e60967a73d3a7619e8ccda23b6617035a6159e7ceba4ff679b45181319e5c02204066372a0a6359e4cbce3a5678f15381f19e2cc9611c67879ae89099e0ceba55565871a7a5859dfceba62b677b3ae98459ddc12e11c67733f38f359dbc0ae99367671f58b01637e766637676b2fb8e11637d8de3a998d99d9ceae3ae98e920ec83a391675b1d7a7599d8cb062cb675f1d4a75b06283499d5c7460d167531d8831a5cf66fb063a6fa241674f063833d9bac3029ba57330359731404d0123de674b2f888059d1c18e99c674327fa5f2235673f2c4a3da97c89fd9ced07e409673741c913d9bfe6fe0cf67332fa87fd9cbc81e246672b22a907d9c9ccda26c8dcd9c8c086) (ReplayFast.packedGroup 6 0x78887962d38d4235d8d827909e3622182162754b4f2c88b2616387ef062819258b47972c987861e7877e18f9dd1004c12e6ed8d3a1ad8c962c88d3e2fd8d36350a952a5381220049c0a74484f22ef9cfe1b79cee1e585ca2d697491e5cb2618a877e1e1a4c1004c6b613a84e670d9c2670c8bbe1b78c4270588321e583ca00485c51e5cb2618a862e1df9c1a1e186ae16381ce04341232c88b2604843c32c88b267829bdaa549cfa13a8122708405711f805607385820949ca1015c47e2c88b1e015857e35082526fc9e4e35d8d827909e3622189d5094cd422c88d35047dd0aa639c31045cd422c89e027828d763258d2a3019df9015c0562c98b22070878611f8b4a3d99c8a915877a1df846618a9ca2a548d3634f8d422fd85820f087ed015c78e7214007586a96211f8b222c99c5600184be015825204581c2047411707381161608d526fb411f11fa9625869c5600184be01582521e581160478b4a3d9a45678a9bfd2d2c36a0e5838e0e4a48e0188bb22ef9745271dc920769bfd045c1ce0858116160411f11f961aa589c5600184be015825204787951fbe93a70247976ea9bee354a93a160411f11fa9625869c5600184be01582521e5857e04785811e5cb222c78d423548d5e04589d62219e3d047c47ea58961a00184be0158252a4e811d1b2c78e1e59dbd047dc221e3811d094c4ee13e825270d9c222ef8c720e48f7a3c2a8e1094cb222c981c2a4381fa6ef405712f9c5611f8b222c9805613b84fa13d811e09481c20738202045858d094c05a0e38f7a3c29c3675c9c21047cb261e1811e7089c0a709879e1df863e706411fa439c61015c4be715847e2c88b26015811616081ce07481dea50411735a8d5278c405711f805a0e38f763c584be715805620c817604581ce08085820398d520269c35045cb222c78b262748d4215f858207487a60709c21015c47e05d8b222c789ca1fb89c5001e9625869c5614b9ca611f84d271280563d98f76915a4264038f1600182522f2806a04786ca2d3884a04588e62d241172c88b2674d8c7a3df845a70b8116003a97aa429d052d3dc4a2c88b261fa88be2d28b4e07381d20779c2e04981ba02580baa5e9d052d3c5820398d6a0039d3631e84592d2cb222c789c62d387ef35081ce16046cb0338b222978b1e2908832224889a2398daa27481ce08080e60269bfd047c47e094806a2f28ca671586ca20c9d4a04746cb712847e1fb87ea3388d6a1b288e605a8b49338c47e1fb9c4a2c88b1e16081ce2d38b4a25289766db8ce26cb4b4f2c88b1e23989c92d2cb222c98b491fbdc4a2c88b1e2c988be1b2858207389ca1fb8b4b74d9be231e8f7e1169c2e045a9211fbcb222c7896a24f89626bf46cb7128b222c78b263508d6a2719d366f88c7a3df845a70b8116048c1faa48411f09488321fb87ea2778b1222f9c4a2c88b4e31e8f7e115845a04581220478b4a35a88d2409907e1b29c226f681fa02981bd2d2c5822d288d24098e5241f4b4f6f09d3a2219d3635a85822d2c96a5f742536fe8c7a74c4007015808623a8be2203880620c82527528005015c38e0158391001dc4a2f8808623a88062d28c7a2038f663dca4263cb845a0018b4e09f9bad094dc4a20c9d4a2d28c7a016825292e838d2d2dd3a70a8b49752cbb23578bfaa1c8391094c832712805a0e38f723dd8f7a3cb8f1642482522ec9c533579c4f2fe8c41712cb222c984e213b84fa7399c0e70fc0ba04981c9094c25274e9c2b21c9d3635a81de160425320c89f2116825200380e6077827e71488727135bfb2c88b2674c84e23df845a70a8116003a97aa429d012d3c08623a880e20189f22d284e20944b4b6f0887a74e4253116801609440572f18bb22f28b4e2d28ba20158006002805a0189c3e138845a3e78fca6fe9dea7129e2e1809d9e1b085d16fec8ea2019bae8fa9e4aa359bf96ebdbae21e9c51715c36a11f8fba3eca41290983960e38392001805a0188ba22d28bb22f18bbe5d184be70f84e21165c3f74c9c3e75288ea283a7e55d1dc5678f561b5d184ae5865e2b028851ea5e561ba58974678a8f7a3c28f66909961a11f8b222c9a97274b9de21329e1e2efa9967888f7ea609c25a65cb2234d8d4239ea3c1a5ce96278a8f7a3c28f669098b222c99d6a1648596070a972a64cd36728697311fa97231e8f7e70884ca70d8bbea38697311f9d2a1329d4275ccbbe31ca8e175acb26a5c877d5d1e962729847e2c88b265d184d27489d6a3d98f7a915a4264249d727608f7e704812607280ba0259cea141a97975ccb222c9a97631f8d368fe8d3e75d8d423659cea2fd8bb23109d722d188527049bc6a61c1fa0705747586a96211f84be75f8bbe0e48f663d29d667588b26a6187861df877a18a9745a61dd7e2ef83923dc8ff204b9d625879d7e2ef83923de8f0a758a8da34e8c6e760a8e3352974b39e8cb95d1c6b61b79d520dd85ca7108dda762860e1e89d59587c6b6930561b2b98ae21c89622))) (q (q (ReplayFast.packedGroup 6 0x11f8ae62b89dce1bf84f27119d667589d22a5b86be0468fc611486ca3be5c470dd9dce13c8ae62b886fe711a96e3f186ca1ed8775711c3760019de27119cfe0fe83ea7709cce1829d95711c3767739d2e778800611fa48e7888f7e3e78fca7119d9739d9e25711e4ba7159cce18385f610684167119d96762822a1b0862a17164bb2988a6618285fe199a485923dde20018b222988a66705a3fa3049e1e0f68e7e789860aa4b44f392384f21379d2d923dd661429d21921dd6677083fa10a842e911dd8a73f5dcf0dd817e00184aa705811e712cb1e3ab8ea66665c432c783cd3f1c6a26fe8fc67599d621e487756fecae62b8a5493f1cfc66fbcea664e4fc71e681690ddc0062c78b266fb877e1de9d6a18a86b61759c4a18f84aa6fea94e7739e2e0dd9cea74587a613e83cd0ddcb1e0dd84ea1e983cf3ab99310ddc0a27549d826f8851e300860e0f39c423e08fc60dd5e2f7329d620fa9cf9773dbee74cc4ae75a5bfb6fe84b270a9e2e0fd9d3277e5c4b6fb9c4a75a84aa773626789984361079cd5899dbe61089bb9773dd6a0019c5612c8b261df877a1758a66298866a78b84221079d9d712cb266fb877e1de85d675a9c4a12d8615712ddbe0019c4a71584ba1849dcd712c4b27125dcf7768e7e7735e571929d8978ccc0e2755d9f6ed9ca67265c57a419c567679d5a0fb841e7955c57a41a26672e5bef0019c5678c9bee14ba906767a26773083fa10a9caa7299bb9767c3ea104841673c9ca66f45bef78c9c5639b80067679bee71f9c5e00183ee1079e561649c62792c64a185861a2f79bb602b80720f79e4a03f5e57a419cea7299bc56fbc0067129e2e6fb859270b9d616fbdc3e39b83ee1079c2a19286166fb80ae01c83de03f8b62792cb7a09c8e116fbdbee6f65e3702b83dd767dc7e71784220fb841e7675c4b7129dbd78cdc5600187ae1a89e1271c5e2f7328e7a7375e1371783ea1068416767dc62762c3da0f58c0e02b9be575cc0ae0f55d4b1c08781715dc567215d370fe9cf9715c4ce39e9c9d12ac00612e84aa7159c2a70f860a73b9c2e712842a10b9bee02b83de3039d3339e9e3d6fbce7a6fb5cef7589dbe10a842e6f69dfa729c0ae724cc0e0f75c3f70f9e1239c9e01715dc567589e020fe8e7276f860a7845c5770b83fa70f860a712ce7a7735c3f39e8e767955c2f39e9d7d6f8dbe27585c2b73e8e7a7445c1770584d2a53a9526fe5c172c8a9768fe9bfb6fe9c1672a841a7425c1710083ea7355bfb72e9d760fd9ce96f8ce767625baf2b8a8215fcd7f23ab8ea660457f3a57982158bd62ea4e57df72a84ee73857475d88eba5da562f2c88b261fb561f5879c0e1489d45587c50e1429c39586c4fea40a3fa73a4f733a9977d1e2e4b678a46cb1b29d621e29d59338cb261b78779047cce204784f60ef411f0479d65338dc3a78884f27604b533fa8e761c64b4f1e887a67564b4b72187a671c4b4772187a271f49d70f7803e2e749c70f486691ddcb26643874e59e457b5ee8eae5eb43cb027a9790efc5221469c12a439ce9047c4fa13b9c26a439cfd045c0ae015cc120f740132c88b2608181c1001dca6a58961a001801211f805a0e38f66915a4263da8fb60158f723fc8b222c984be04b811604781ce15181d20709c3670e9c225878d39047c47e5868006004a962016838e3d9a4563da8fb6729a42601584be0458b222c9811e325a95234d8d3e3508bf616387861cc816a1df862a09487a673e425302783c905ac7a6778411f0019ca1045c11e15e85821e98115047cb222c981ce07481c270e9c22094a445015c52e0da847e13480562758b460efa97605a811e0749c324359c09047cc7ea5d8b221608d4234a8bf604790d6718416ba5d80ce11f8b222978b1e29089c61608d421dd816a080889e7249ae6a3b97f11dde91e1dd49c72c88b260f047772c98b2204981ba0258c7e2c78d2a2fd83c674188e6a0d43bf2c88b1e2c99e0a745809e0ef83c618a8b5211586b61af9e221dd878615e857e07381de35089c52d1cb222c99c3e2c98b467829c3a074a48615e86b61b086be1e19db2788864a1dd4b472c88c7e3048d2a3508d9616081d20779c2d275cb22751a97674e90d68fe9ce5015cb222c989d604981ca02e9c621359c69004c006586852ea589ca62c88b2600484d201589d604987960729bc202e84d66ef49d72c889d68fe8b4670384d67024b4713784ea73949d775184de70e405711f805672849c78999e351e5cb222c9a985015cb222c9a9760159d3a6f98796a619c311e5e9762c88b468fe9d09015cb222ec83923da8fb60159bc21e59baa2d1a3fa6ef47972c887963508d351e5cb222c985820f0c1ce07040572c88b260158796a6183c11e5cb222c788e6365821627443c32ec83923da8fb627185823639d3670b8b4674140572c8a3f9004c4be001961aa58847e2c88b1e04b8b4a3d98f723de8f6a9158f4a3fc8f0a4248fb601583c20049bf2793812270e84ea13c9d16) (ReplayFast.packedGroup 6 0x6b85b9f0ef9c89586dca2586859a0479bae6ea9b9e6f3dc861e49c896eacb2264f8d1a6ae5b9f2c98b22070877e18f9bfe7189a4f14787b563cdc6271783f26ed561b2b8961a1328e8d586d61a04787b63438b1ea5f967f6e78eee6e9561b74c8ae62b89e220ef86cb12b86fd0efc6ca586874a1cb416b2c883be05a8596a64416b0ef816a1a8811e0018b227608d363e89cea6eb84aa0ec87b53e8cc120f647b72c7999e13cceba66a44ab2c79a023ae99f5114cb265a3875a64243bf05a9c722c88b2616485961eb81c26ff84aa1489c8905acb222c7816a0ef9c2275885921658d3678284ae74a851211443bf05a8786047800611f83be13c9c127159d5a1ed9d8259f9d7610d9bc602b83d63e89d2212e9d7e43d90de3fc871d59fc4f21ed9d820019c5605a9c120ef8786047847e30383daa458fa33df8fa23fc87161af86c2759864a75447b713c816a70483be0478b222c98d36a548c1274883daa4f9bae1ed864a75486c2693992206596b513cc3be05a8b221658d3659f84f21309ce113cc16a0ef967e00184ae165859263c8c0e0f6a93e6ea9cb237a851213c940673386c23e69cbd6eacc0e0e98c5963cc16a6ff8006047816a0ef859216584ae59f9baa13198f26efc51271a58f32c88ae263c8d0a3a399816eadcb237a9baa735567f00184ae2c8859634d85920e28dea59c967e6ef84221079d3a7628512a4f84f25019e1a1b09e5676a5bbf7499dc66eac51235598f159fc0062c8859634d96721648c0e0f683dea4f80ae59f841e749851213c940677086c23e69d9159fc5926f0851213c94066f786c23e69bcd59cddd2108841e7909ca66fc4deb7069c06108841e70c9ca66ea43bf05a87c22c8859634d83be1649ca26ff84ab2c88b1e114d8f23428ec265d43bf12b837670e9d161409d450ddc376147850670343777028512739416b2c88b26070859271c411f1149c722c883be0478d3611483760018dea05a967259f9c4a6ef84aa1e598f56efdbbe0fe84ee7745bbf7459cf2138842a7399bbe048c13a0485c2f71883fa71f567f59c80060dd845237a816a70283fa0fa9c1a12a9c0559cc0060dd84520ef8dea05a811e2b98ae23f1967e59c9c0a0fe83eaa5b9c1a70185ee1be567f2c88d3673f967e788567337a80060dd845205a8fc62b98ae2a5b9dce1bf4fc72988a66a524deb0ef811e59c43bf11483760019c227589cee70b9c467788dea0ef8fc573bdd6273b9d3676f5c2f1149d620dd9c2200186a237a84aa78b9be302e83d537ac0062b98ae2778a96e1be86fe11885eea43812263d43bf13984da73ea90e74a411f11483760018ae62b8811e05a83be6f89c0a0fe83ea7069c061a885ee12a9c261bea96d12ac5ee1a88ae62b88b261e084aa1c045e72b88a622c9a69a37a85e61e05be31e583be0018376114811e05a98f66f880060dd845205a8ae62b88a622998b2612a87b639d9c2e17f866a7525c2f77683fa7475be30018376114811e05a83be63d860a1339c3d59fc4ee71243bf0018376114811e05a9cea59f9bc60fc84060ef9cb959fc4520dd8796704478f18287c10efdd5a1829be105adc7205a83be70c8c0e0f683de1a880ae706842a6ea43bf10b84327069baa1a89d7105ac0ba62083d630386a2726842e71f411f114800659f811e71183be789816a70b98823038c12372820a710878e1cb84f6a445c436f78432786416b7929d2e05a84d67105e4b1e384e61cb5c2f2b98ae21bf9ce670b9cfd789c3be0478006a439dcf04e812212a98f5765dd662b98ae274886fe70bc6be586d61a1b2c7321b2561b2c9872e1d796a50efc4520479c467598b2270b879271083be5869d210efc45200184aa0ef9c167605c4711480062c9877a75a8462a43812212a992b63d9cea6f183f272e58f763d83ea0ff9bb963ddbbe1059ca9047c4520dd80060479d6a63d84aa71558f775a8b261df84520dd9c12001863e70284aa0fa9c0559fc3762c88b2659f47773ab9469047dc12709878e63d872e139811ea549c091cbcb261dd9bfa1cb58f77098ae62b89c0e1bf84da1dd44530dd84522c98b22166967f0709bfd114c37639b80062c88b2634d845259c85920709c2270e8e7a70d84c612c9c06703850e1419c2670287ae70684221079e4a762567339b8eaa3aca97d114cb1e59f43772c784520dd9672165967d63ccb222c9941e5a1818e65e567f3ab8eaa66556730dd8eb27104efb64a818e50243770dd8efa77884522c8967e74b85121409e2273fa3fa59c567f59f9de15a5cc7232f567f12c967339e9e1d3bec4520dd8b223be852214294021658d367829d4612c8e7a79354032c987321d2875e1d596a66fe96953bec4520dd8b2659f9bfa3be872f500967a1cb9671500c7361d698f13becb221648efa1d698f606394013becb1e2c98ef959fcb1e2c986ca1dd8592501874e3beceae5a046cb2c9872a1cd967513ccb222c98592165940634d874e59f96863429e0a1af9d45114c376)) (q (ReplayFast.packedGroup 6 0x1988ade2978502749840a74e4adf70481165864a5f2b88e8e2978a42906888e2d39d1270a9d062b79d012d3cb2259b438b00184aa2ce83aa2c89d2e778838a7338b4e14485027889cfe59bcc120f78d3e0079bf12d3cb222c99836590818e4f8859e34d8b4d0e2c00659b9e1e31d811a12a8b3a2c88b260e28bbe6099836590845a0638fa64f88f0a167a9962d3cb4e610582700184aa2ce8b2214485027889cfe34d8c123688d3e198a4f63e886a2586566fa62966e1449e210eac0060ea8c8a9dd566fa629e222c8983623d8d0a7858db261043ab0ea8ae23a3966e2d19826708982a1488516782a95273e58272d1966e0ea982670d984a1488516793a952744584b2b88e8e60adc4a11458272d183aa59b96462b88e8e00184a66098e7a11458276099c064f98d02702851a70e582714885163409ce24f99d15114cb26114968e6fe874e648566f2b88e8e0ea80067789e1e39e966e1298d022d19cce7889c264f99a4e73f566f2c88b2661298c659b8d1a0659e22709964b3259885591c0062c9964659098261d39bfa60a56470018b261d796466fe9649591cb2659087565915c1b2c88b2606296fb06496f92d1cb222c9a9810eac00604ba7b234084aa0ea87ae2ce85a6168821a36e9bde70643ab04ba7b22b88e8e00184722e18b660e0a4b21b78a420ea8e12a1ea42a2d15c476e68eae6e94b470e080062b8812e92ca7b211c86de3a38b662e18616946861912ac4aa2d15c2f04ba7b1706dc8672784a67175bcf0e183821c058f363c9d2a1249e0163cc48e1299d41328cca22e7573f71c9c861269c5d435c0a29124b4b0db90d512adc1a12a8b4a00198f2084973d6eddbda73283f273e58f32d2878600185a15cfdc626ed98f21039bde72644ab7068b4a00187866f385a20849c2e2b99c5e6ed84267268c0e0f6863e5cf84a9710c5d61df472f084a76d05ac16a71c44b31cb84b170ccb7611c5bc72b98ae22c99bc61be5c2f6f380062b98ae202085ee90a87022d9a775706cb1e6e75bcf2c987861de9bcd705de02758849e7325c137049c1673583ee7425c17102842272a5c1373c9dc60fd9cc1703c082a2a5bf32d9a4296f9c12e11a5bdf2f69bd3020a4296f1c63e1df5bbb18f9bab30383d9174cdda1745b9f3af8eca6045b3b0c0a6256beca9aa0358f72f697df01da429586e2667309bd21099dc5338cb7633d472f1cb9be61059cd51cbc41a1cb416b71783ea1069c6205a9c992b7cb222b78b1e24b88c223b9b3a6d589426be4b4f3429e21275c9d62d39cba1079bc52d3c42a1049bb9275dd5a73084166f447172218105179ceba4d144e73ab9ad1136d2de3ab92c912cdcba6f1842675d44ab3ac9bad0e8c3a27569cba0fb9ce90e8c3a272a841273c43a30fe83ea730416b303812302b83e5047cc7611640732ef839d001c0062b98ae201c812205a83a212c85ee04783da0f585e630380ae710a7ca12d8701047c12212c860a0e8816a04780062b88e8a12a83b271844b30e8816a01c852e00184b292184f613984da1799cf27459ce610ba94e74245e713d8fa2a4444b305a8b261df807214b87c10e8c16a048811e2b98ae20e8a7ca12c85fe1c084ba3a387b512cc11e12c43a3001811e01c812205a83a214b8ae62b8a486a5b84521be86fe17f84ba3a443a318284b105ac00601c816a1a883a271f842e10a9d9d12ccae23a287b50e8c00601c816a1a89c2d089cb1e9f194e505ac00601c816a14b84b22d39ced05ac4b205a862a04883a60e8837a01c852e047800611f8b2673b961a1de9d6a33886b61188466a5487163fb8fca08983d22758dd217985ca3819baa76c42270f78b7e303805208985c6764842e76a561b2988a666fe86660ef85de770842e10a9e1a6f7a4f678c44b305a81222b98ae217b863e1be9b9d05ac16a2988a6619b866a3389d6905ac1220478ae22988a6617b860a19c9d6a12e8e926eb412301c852e0019c56705816a78b84b21a881220fa97de1e98b1e5004123001807214b9c5612c86a205a98f678b9c162c79d1604887a6500d9323ae9939048c4fa1389c0a0489ce512cc006784807105ac16a0f683d630380ae12c9cd61cbc4326ee44b31068416762416b14b9c561a8863e6fe83be733841a105940101cc16a5869bf275a807212b9d5901cc16a6fc9d6a12d9c0e05a9bf275a872e2998a625868ce219aa9520e08b261de846611886b618a811e001847e71586161869cbe73884b27379c127068b7e30383d28999cd601c90f601490d20898f4a1715c1b0f789d602b8bd28995c133819bad703d61a05a9bf275a80060e284ae7155bf31cb961a05a80062988a666fe9bf219b83be7709cce108841e500de1a7299bdd1cbd61a05a80062c9877e6fc9c0e7048792500872d704ddbe73283ee108841e7629cf9703ddc273383ee108841e9115bf3130961a05a80067589c5612d9d95586c16a71c811e2c88ae25868d363668e8e6ebcb1e6eb8ebe3b29ba16ebcb1e6b58eba) (ReplayFast.packedGroup 6 0x33b55931c395917e3cd1a064a8317bbc12e05e5ed7312a6e5795c74e1d7991576fe41e76f5e4f2f78e11792de326055e433d58f3e73a5e339e69ce978bcca69d05e271658dc5788cafa0cd5e1f1d19b3966bd9ce036943d50ad9ae0369429786c3120aa5e17062853a07b5e130c3a3ae0d7812608b5de38f984aa2255ddb09aa58d774caba01b87b219b8212773c0ae0415dc7248892a20789d9770d3d603697cd76fcf322875db33a384ca9625dab0de8615767c95a5225d1f2ab9d1d765e3e299046d711186d5764cc2a30b93c1762cd12a0c5d83007802206d5d7f154855e1985d7722a818e0cfa6ba240456315b85621985c132a99c1175acaa62865d6786f98ee89d5d5b8b0a386123a1fd754e0167f5848e7fb415f1f489e629d414f053815e0145d4b93c8bce3385d475ce8aae9229d1d750cb662dd8c6108fc29608f5d3b28f8a5a0bc5d37292a71d74cc3860df866974be0568cf89fa8d45d2b029806e0415d270c4838617a8b928f85d2325b896624e94b1215c9de2c49075176c5da2154de3189861637885e9747c26e9555d179aba711744c336097a4e5742c31a741c27e0cd5d032ac898e2d05cff2668b422918a4e2478afa0d54a032c48a0108bc2ae08b805173cc37e78c5cef1a2a8dd73acaa29615ce72a0a51d738ca829505cdf6b9a8e9735c94ea3b58ef12098ed733c8429f55cc30a4a75d72fcaa299d4a0f2fa8a0d72ecc068b65cb32a8a81d0e5c13a11a436b0da839572ac29a95a4a172a98a15728ce5e9645c9f249892220ba88d722c9e292049172c0813e245512b22a912944bc8aa2c6912d71ac6261858de238450a325a88d6428a761718c3260d55c57036a78d712c7ce704c27e28555c35708b3e08687c1570e5d26fe9c16059924a1f387d62e28b922e687d22df8b6e1f08212086a8b2a2888965709c4a43b932a4bb93367049351712d30e3ae9305492c26a96d523f48c924a4c48cb24d5523348c8caa32d923d48cd30a32b923170ec7ce1f5a62d70dcaa62845c071f58b8a1f48b7e2669c0570ac7ce1f48b7e2db8ab226e8c5a2235a4f6939ed610384268615c2739a8b01705c27e383a711704e80e4c65c0b8e6a2fa354a39d701cd2e2465bff34b89296fecb8a2dba3b96f0c7c236c8b3d6efcafe3a35baf3428d1a49c5a4f7e3a25a0fca1f9591c9be03e50eba26964643aa17e1059eed427c0d64275a172bf833564ac6e62c05913258a74163ce8da13458c71f589e6587584b3978b0160ac74e9c65827262973d4c0d30224d895a4b953034c089424b8573f1f387d69e8573b2aba8cd428d03242840fb1f387d203e8aba22443bf3b283bd59cccde3a55647a269f2e86e83f288750ef3b090ed588e7a60d0561f397831a2c0561b70b8701501c74649a50ef2e78eb64cf4fc74ae87de4b04deb12784928b3a28622dc12e43b419f06788b62474b4f2668b3d298c9925ce4a0f2838809275cc063238b9d12cc4b260d818a4fc44b3065818e4f843a3181833505ac00605a8662004973d05ac01212c838a0e886a205a992912cc01229884b2303838a2758b471a883d9298c0ae0e28a621a883d5298c012715480f007803205e47b770587b612684a675f47b772e84a273744ab0218be2203438b004800612a8b3a0e287b67589cba12384a67489c2e75f47b700184aa2ce838a1ed9cca12184a272c9c2e73747b7004800612a8b3a0e2849a1209c1670b9d2917fd46a6a685df2589a81114d2ca0efceba4b643ab6af8eba6b1438b001808290a8be62b88e8e2fb9c3e6eb43775ed97aa37c97b9089da163ae9a1d004c0060898ae62b883aa1c886fe0efa96e1a88fc6004837e2988a6619985de59196220dd8dea0e29d2672c841e63c84226f09d3a93d8bce78c438b2b98ae21c886fe588850a0e2845202b83de30385fe1af821250145ff76f9dfa1089cc9114d61a114848e6f6841e76f44532c89cca73884961af9cde6448dae34299190ddc2262b98ae20ea87221bf80060efa96e1a88fc60048a6229986662d385fe587808290a8be63a49c3e114401300496220dd98823db8b6290a96190ddcb222c9801e00881c9089c2262d19bfd089c3760ea80061ed82266ef9671089c7b60dd83aa0018b222b88d36a6298f23a3982674a9d2e7508e7a75a9c1a1678225609c502609849673e8b4e7325827a629d122d39cdd59cdd46782848e1259ce27039e4d1edcb1e1ed966f2b79643666927f3ad99952b7ceba3b099a11edc4aa1ed4a5f49f92822e747b72c787b616794011edcb222c78b261ed8eba5a0941a06399751edcb222c9997e5a2818e508438b2b8a98a3a39c4a1ed43770ea84aa0018b222c78b262ce838a1eb837660d964260f818e4f8859e3b098410ddc17e2c88a5e2b785120dd9d2659b9d3a3908d1a630566f303966e0f7866272c80ae1079bc12b7dd461409d162b7966e7389672198566f3038bda90a801e0f74adf7748b222c99e4239098c20659669297cb2234da98a3698da2)))) (q (q (q (ReplayFast.packedGroup 6 0x7a767a7063a6fa9e96a3b7a28d8a7a9669f9a78a01a8dc26e96b6a332088899a8bc04a00b8179a8ac04600a81792facbea9b86a2722c892915bc56e15a857264d456f507856e50269b7a6d8ec63b29b99a88cebe3ae9acda6de9b66b46a1f5c38eb65c26a17a858ee63b4981da86d7163b6971da85d81a3b69821a84ceae5c76a0f3b39a5da82d70a3b39711a81d71e5c38eda5c569ffa7f99f5a80c13a11e69ff3b48ece67b69fb3b99719a7de9cea7cd81a3b09811a73ceba3ad980da52e94aa7369ef1f788c9a7ae59a24250032eb8b4a1fa90023e069e781b848282e660f029810200881bd610ce0e98353e33ad93e261069e309aa845a77c30e74153e39eb93e1a76e77a60f4c9b3268475099e8460a68266a74561b0c696199d9cb260c3a765979c6aa97969d72bf831295f69d30c3a6d60d5452b0ec852920bc91a248882e06d61ab86aa1ca100a175a73e06681a842e81e694f0c3835da52e94a1068412845694b83c84228374637387863573fcc9a11b5c575d086969bf583b25e9c552b5c976a534ac706a9cfd071cad62b181c60d3434b425834960dc84e1fa5833125837160bc6de34e53e32a8983203c93e29498b322a9982e9ed983a1f798362c480da98e4c9f32784719dae76a187693f959a5319f0c31a05581769f04a2b609a9490d2c34a0d18a2aa4f66fb5d086969be67db3b696099e6e79a3d65d270c69d2573bca9a73b649729fa7d9280ca822805d2b07e9d2966ccc9e66c649319286de924a49611e483b2a7883995dca9e95d48ff24c88fda1fce1ea1f42630568261416ca82416663b24ca639a25ceda66a582b3b69a693d3c74e0c0818e254982a3d3a895061ca8e06169c728c8ea1061c976063a9c5060c18206169cb063818a65f69c7205a895a70c952a6453cf4f380da5f169bf4f680da5f469bb6688d0a65f69b73b09ad9a6ccec23ab9adda6bd4de3b694e5a6aceae58469a71a19119a68ceae583699f3ab8ec26e9699b2c38b066e542cf035a999034c0d209282cda66c6860b6699700f804a1f481b624769935d08696063a65b0d2834628da659a63c28a0d2666b021a669a61cc52a61698b020a899a61cc4e2e76767279a765a60c55e07b676b9da86158abe3868ab848a8bc697f33689a623b5dab0e19da93cbcf2e4026977157856a19853b72c893b5a5cc19652f696f0438c6643a696340090bd9bec18e9be695f074a001786c25e78666fb9be8a3624269530629c559d5c3029d5694f03681f1a52ccda22b898a8f3a8e694da6a298768973d686964119096a258901a50c1967f867032c2a701a4fcac22cb66ff063a6fd9d5c18a9d55fef383827e7fb8e95a4ecc4e225657f296829e95f692f20a8a751bdc6f60d3691f2f8a4656f3c31a6f350df3ae97ad283c49282e408f0238a0d3fccff24374ffb3fe8f8d0f2c3fe0f25d970569d95940c3860e086f15c8c81624c88591d4c2921d497213c0c2921d4a5020ec8f013ffc2d63ffa5f99fdc94620581969fd69172e38cf19fdc746344a7f50cfc28a8f1833da44c6a21f05a5b029805168dda366969a45a42d4ce52487de52a5bf3020812e12d9bf211c5d7f54381f1660d9820639425158c54607c45531549d7e15893d5a41c4621c069030c09829a3bc12a22e68eb02e81b59c4c7de9c4a40324ca401a38e8e26bc8c365f868e330b8c2a5ef68df261a66e91463e726ba3e59e8c7da9e867139c4a8a9a33c7dea2a67e722aa7e5a2ed78a30b9a2da2aca862c489fd999ce26999680f06388aaa03689b12d9eeda23c47e9a5681f3828e062e7678f2658b3540dc96e40da78da03c34a9aea7e59ffcc9e22e4ef724fa3d9061c1863bd67e724f89019f5c96222aa745927c7d292767c725881f540dc1ee3ca90359eccf1a07c67a73c681ed9e8c242285679b0628f267155a5b1f79a599e3c96e32c88d19dbc8aa063893e75d833e28b90763d45e7779d82f99d7c8aa2155c6b1898bde71a5c431c09c421bf671f2198c61762c93a0659d899c6c93a065834e9ae9d899c4d046418508741190859c1cc160f966e72db8b7e316625787da3360fba2559abcb7e2e48e2a0575c272e48b8a1f59c2599dcb6e2df8c556ffcb7e1f48b8a1f59bfd990c7821ee662f037896230d9ce596dcb722e08c59964cb629f9658f0078179961c126955c0a606d654b54980de4df4093024a705950c7de851508341c90811ffe6a21ff651f00c831699064e72d98b763165d170908dee74564c32218c6592ee8ba18664b304981b5923cb662da8e697fbca1e9079fee9b8648b2dc8b8e33d64870f583da0308c15920c3322c059b30518479235cb6a9ff48cf2338abe235475b1d3875a66c644b0359ea5908c872908644716587c18fecdde39a63e726688b98eec18e240639f02980fd8e6cb662e18e118b6cbee89dc4c26f462678cda1ce1099f4d896c4ae7bb61ff2fa80869195fd77f59e4d76fc60a76f61fb1328cf9861ca422c05fef2f78be22875fd72da8b86) (ReplayFast.packedGroup 6 0x6054baf2eb983563bd8ee257893265e58ef653893a650583f8a8a246140a011590c3c6a498c3d54dc7360a2a80d533e0ae838848e81954cb337a6ed1fdc7f623b54c3256a76152bceae535452b15085290a7c29e9b647b317587628fc86f218693e61ec546700e804606f53e30a6987d49fd4726b6854e64e51276688546537455b3b59351154c5522ce855a5ec85664ef455b155855a51b511730c948d3f9e8ee2c0413704d830e06e42970a5a57d3e6cf9a60f42d32a782d13e6e5c654d93e26114a0b282a2a663ba261282e1ae879848a86446d30a886ae9769dda2929dd11a2ea9296b40f703d9999197c0d62a2a3c66ce40f703d956e1a28f9a1eb8eb66658596167976260f941a71fa11271e80d67a4aa560bea0b6123a2da81a426f090a84503dc0f6a78968103dc7ae09b976230d994a49a926609a8aba0bb82f20cd80f618cca66a75426f19798fe38682921a28f9a37b87ae1c8926a499826e6618a8639191123f3863216e826a8b6861509bcaae09ba5ae5cea52e0bb82f29f2807aa75465f1a28f9a37b8e161978e462a1a5e6661465f3ad99963a9999e0a887ae197994a2aea5d5197d1163128596282941a3e68dee2a6a62a1b4865e661468b1a2941a282c59e49f468b39086890c8c3220d5468b51997621a7868a55b98fe09a86d31d899163948722385983e07385aa52b8ea234187ae3e6876a5a0a62a6618ea66678e0a28283020a8976249a926618582ee74d82f21928a462ae994a008846a95594c21b48c1e3f9a61e407a5364499961530cdb636b892665d818e2529d5280384a67f454af1eb8f9a37b876a5a08762645a62a6618a863a9999e3828a0a0c08e520a880125d881ce44e913e3f88c4a407865e0bb9d3674e82f21b488662918aba368994a008972a955892665d465f090865e9f799611b4c2a21c886160bb82f216e864a2ae86d21b68022125a25601ba7cd282c6122825467165927d3e6cf9a666946616584c66658e96520cece66754671eb94ae666983e519a11638da11d519d4ae666946652054af3e694ae16584c66658e9653054af6f78f99526c7661da85e93e6d49a3e694ae532983d3e6d49a3e6999a520ce425204f9b1eb861a3e6949a5d896420fb94ce8945643526a1ee533ce3a66654c7107840685e54c33aa999d526c7ae84494c61eb861a532983e39d999e53394c23a58dae49a926652654cf38d9999530e1ca12384a68a294c28cd54c71eb861a87494c6532c59659054c760f848e129a2928ce94c31b790f152bd466666549b9e48e8a987a3be16a5467519949a63f54671d899165198afe94c956e1a79761526c68a5d8548338ea37d519c70e3a2999d416e8f63a54d231f79059282c7c20bb85965f74667348a72d197c24249a9266336a53a94da6463a599163928af63778e5a9878dee18386026668e162a1976219989a6a5fa98636e87da3418c12282905644c8ea21c8874219798fd199ca8637b89de090994a0238c368f388ee65d892e26c881650680de5caa692405901a40882865d08c4a4478a0673b8abe63fa3ba38986661da9681511c4ee347542f0a69c61505c8162a8a69241e8e423c4a5954e8c1a2765537f5329446aa39466aaa937e2a8aaae1c887621d9941650b8e164e8828eaa994ce3ad8eba53194c22cca6aa520949a071a7b652b6aaf532aa8e51994461ee8ea697094cdaaae5b25116a971d987b9aa4ce5e9bba55e1809619511ea96530a526aa39466aa594c2aa994ce53294462ac9482aa493a294f8b3e50b892e3948eb6531a7b69aa94ae526a87e5056a93aa594c22cfaa92aaa9499aa4eaa6aa494cdaaaea965308ab2532a5c6511aaaa52b89963ad94c5aaad37e0a294822a88e161d381c65056aa73a994c9aa8c336aa7c27678446d7393870e1b541c7205819607188fdaa6ce5e0c6aa9daa4ea9aaa494c5aa7c8de9bb6a9b9aa94c2aa5ceba5326a933ad94c99aac9aa9aa6a8f3af94c9a6cc6761f04ca327989ea2ba8aee328645b2f0a459952e9b26b38eaa6b555bf56f93cf4f380e2035948156fe54a56f480b2f58809aa2c8c221287e90dce4260dc6a872ad8b41aa0c47e33d645b27ea49a9168e01a9fc9fa926a45a37e6a7b18e83d9a9dc0c60f76a732d98d2d260cd4e23d8981219cdb62198c6591acdda08aa469a9bca4e190aa6da88ce7237d46cf82fa1221ae86ce82e69b7a6d8eb6a8860bf1ae86c282f6a6f0f883e60308a752d1cc0e2d164f336ba4f192fd76a5d88ed25db478b1e283991dfe4be1df45df1779469a9ac9de9a4402300c80220416a6783883ea8246a635c38ea65c46a5f5818ea658069ab3aea9a9a96ceba3a994d9a95c03200880fd5a5cd525a54f8f3539695093c22a0934bc721f8c65173cdda173445b2f180620e6400f3e38fa60f1800e1166a53970a5d10b4c67e0b465972a7a595943cb0a25aa50da91ea462406a4f3aa9819a92c0a6a1d6a4740fa9ef40aa9eda90c20a0c7c31e0d56a3f22f89f21f7a722)) (q (ReplayFast.packedGroup 6 0x4d894ee597965a0a380e2a9a536304386620a4936255293ce62d9bb29a45363628936255197369b258a327780e29a4aa3e628586754f986662393ea594a3f30a3a3c71d0865d8eee84609da9d1835cb3e24ba52629ea6c6971a6f21988bc697fa0d6261a02e277a0b63868eb655498be0a380e29a460d79b1866297fa6f29c8a02e82da542830ceb662a60b73ad989580bceb66325d1f1f79f7e085810d67ec7de7df573325a973142dc6a242d510f55393f63e6828a790a759442ceba59850b742d8ebe2ce50b742d86a655550b742d86a22ce866219d8a1e6338a8a442966a0a299fa61b8726044865e3d593fe3cf82da038989a8fd910d67ec5d6397961a9bb510b1a88b3a0af924649086624e893fea5d80d6443830e0ac86628eb987e0cda6c6442863e168a60e18199f9442e5269ed8b3e9b18bc68ff810e7a95107063a6fa9ec50b742d86a22ce50fb94482d5432c92e2cf50c7035833f0c0833d42dceb23af98e9402ceba61b50033ae98613f0ceba48d4f073c198da3b098e13c1ceb63ae98d537ed10e2ce4df7036a69d311cb0a2cb4c3b03c93fd2fccc7e3668cf52d5c82e0704b4b64d8eca6654a0f5db974e3b89761228c8e290840232f5a6e1002c02200284962838ca611fa37e906a1251fcca76191a705173cbfe310a926901424f1038bfe213805e2ee90022d28cb2a4a40233298a0e8df80820028496122a0e22ee847e6f7a2da84ba13a008a03201985ce84485ee8408dda093883238daa7d093ce36376806627e8bba1fc8dfa213910a7a58f06084824e0af810d173e13a27e8e3e1fc88322139e9608485cd1fcc0662ee8e02916aa7e4038cae2d590ca30e45cf84e8e3e041810e02b9d1e824840a6014023125848a838a2da84e847e020a42a2d89bde84b860617ea112840802220c884e7a5821209a810d008cdda38f84960089e961738d6e311840a78da091173cdda38f8bba42f90b6a88402338f8bba017843600887ea32d8cb237d8fc23114023402900e44190ca37d8cae311400b283847e818802220c8bf2830800a82da0ba128a0ae1fc860680b400b283a06200888322fca0c22eea3ba835847e82e80826f784a239fa42a832a0ae2d88e3e1fca02e17ea0b23768df643e910a9158f4a40388a282090c61fa800a01785ce7a1862a04850c7283a06200888322fca0c22eea3ba835847e6f7a0ca38fa0ba39f8082128a0ae1fca02e17ea0b23768df644190c622f88c232ca0c6311821a10d817a7a1826aa9547f36f7a0ca01987f18eec47e2fb9bd1380c0669264bf3283a062095c47e9064023283a06211f80226f7a0c9008c0227a18a0e818847e906a0c2329884e0958612835860682ea0b639f84363a597d5095c0227a18a0e818847e906a0c2213805e095a02e1fce41a8308bba8b6a0d627ea49a402910682e8e7e3808dfe38f8dda82d85ee82c4023008825782b84a282e4023283a06211f80765f78bee2fca0d68308212008810e05e82be09a88be80b87f201989fa09545d302a82e203f422b08a85d18dfe06281f849681b48070218806907a465833e0ce283c4a628360cf833848e84c633b36ba4e9590cbfe5906337856884e852629385aa716856611f8a4a11e390a1618a4ce3a38da115895cb8633f54cf7fb8f2f89594ce121a9e5095cf2e095628b20c8101895dfee82ba062874c49a82e614733e8cf639681297fbc47e7039fd37f49fee833848684c5fef128848a82e5fd382ba0f6125a0e1751c9fa019a46973bc1a298f5c63751880167fd03e3d4a65967ee08681983f27a259ef01b8101640d90228059e3036894a07959db9388a75674c81625289093ebcfae41359c77578e7e76159c3395a699287ce0e09f8a1e7fb88ea3a559b709aa5b294ca93e0bb8afe0c48e0a01b8e8e37884ce90a598733aa6ed640d0565d0a4010d1ca9a37ca7b9066c18a1d7834503ac29a066aa4203a577b9d5896a9c2528f4a399c23af99f922ecc9222e557f1f78cb685254370a28692197528f67e928e3ae99ed4a3d57e50da3f667e99c64a399fea00a6f267487fe67887de5de8c6630da14555fd57e08b87824a3868a67f585f14ba9b155fd9fa661957e0738eba67b8b1e2cfa5269b187be28f8a4a29399c6036977a219810e4a4cc367a9528f3a999f908bc22e71899ed08bc30e661957e4a3929267e8e167f499b63949cee674817640e985e671a846059aaa205c815650d872208b80da640987e14e844605fa1d245099766768ea1874d03a6718f263ea81ea149894a676cd06a3799d973bdcee774a3ad73be6c664087224a4928e7f499b639499fa38599c673b88fe50d8ac66765fd30c38766aa85cef0c383366719cee774ca4e9495cef090998655f80da25899fa2a88e164a3929295a987e8eb99b61c88e5264088fe67681ae06c828267887de2809ce641890222168e363908a3620e59876619c633ae99f9661e5c667b59771d28d1a3948ea1645c91234d486f29d886e0bd58373b08eaa) (ReplayFast.packedGroup 6 0x1c8817e14b8e1e5948f9960ec92e2ca8ac626b98c262b8f9aa1fa53e6184c3b1a28b326268c3a1a28b2a43f8b3a3e6a7ae62b896260e8a4e95a986e394a53e9ed9862a1f98c160ee5261a2566b387875623f565334381ea3a891323c6554f2058d0a063a7869d34f071a28f062cc8996622550f3468f9943fc68a59a90fe9bc98cd441ca9e95c50ff1a2950e638a5c655593ea0a28a8a9b1892e62690fe62b89ae26193fe63080da9b28d0a362910543fd50e6388eaa63a868a3b18b3a971a52628fa6c662695562c78b2a09988be9ad87ba61b87220c0954e4ff90fe3e6554f1a2a5c6555828a2ca8b4e630a71a3e6553b2059535543d50e4ff868a971a5265558b329ed8b3e29ea7ae62698c224b98ae03688169f587de994550f03c868953bc18e25288160a2a65e96553f70709fb143fc28a06290fe0d353eb2cf8689400ca9e036a6c93c1c68a6259d0262f4dfb5998b3259445db2a087de24c8816176468b37e98de1a293f6099a58a53b8f06400a5d24fa54ef18a94ed4fdd3f653bd8de1a2826666d53f737e94ee4fd8f06099a5d153bc68a637826607387c23c193eb976a532776801228f8afe01ba5369a5434b828842281741870638186a708349443c28ea69468b637868a37e510b2c1a5151a2c68a099910a553828e3c1a5d24fd86623e698da035a9a63f78f4672f510b3c182661a2862a974866253ba77a1a183b29e780d6402de9275ca08d1a2d53a1a2a53e442468b1a2900943fd50e60e500b6368f0609987c2167910e198468b1a2900a3ae8f0663390fe728986d43fd4ee3aea6ea1a59096099a5d24ffa50e610a77d402cf06099984e2c18a7e53b87c2974a77a6158dee402826697487c22c18a7e43f9e1e24b8f52312a49627f82421f683362bf831694d8e8e9f3a77e36b806e5de895a22593e9615c2663a58cda36ba77e847986e5de93fd613c7621ee468b1a2833a099a6412ebe80a41042bb0178bad057c03e01382ba057584788c841a88556635319ee5552c26a76a553f8869ff6140a2614d8c7de98e5243817841a8285237105a05d446e20288686c288450b718f8fa1416c2ae61f4fc32a582cf0a382cd3d7c5f641647530a3a9a63d7a759099c6624d882666368752598924230b98d65528fc21ef859e1ab910d3f0d36263790b61d48782615a55d1d4c6624d890b6099985a3e692426368c2e6358c366248e325528c2219d87524fd859e26f8dca34187561ef876661a8e523a8913e3f5911a0a386ae553475319882663e68542073936242d985a0ec92426368c2e6358c366248e3648e92365528c22637a84601f9e121eb9856995a2228ee80c20f542674d890b6198867654e8eba387984e4ff98461d4826659a47531d48f5e73042674d898de3ae984e4ff953e3f090b654e8f06198a84601f9e126158e96336a77e0998b0a5cc94ed613d53e4d88fc242d8f06637954aa9493a21e0a8c1552d36237e52434d88dfa4d8924248e953f3ae9245490d84e4d88fc242d953a49086625528f9a54f83b2619a13e1eb9852615a55e3a58e8a61aa7ca1e08cd233690f22bb8e56987989ea2d8dca3e8a24688a86c288358676198daa36d8e9661587bd619dbaa3e698da3859866615a095619e7923a58e8a3a18cda3928af6395a61e629a986a39989223f98b9552d84e4d88fc242d953a4908662552a55e3a58e8a3a18cd23368aee2b88e4a2bd8e56987a77e61987221eb87829de83b26238daaa61a8e63ae8e1e63088fe626588f623989f365a5068ee8a4e29b8a729218c1d623cdca3e8a0a1619ce8a2bf833601f8e96334a61e2bd8cda198a8c21ef9e1205e8db236ba9da4428032049a8e60ec83d612c9fdd552d84e4d890b654e924261587be18383362bfa9da3a387565525857183985396ba8461e0584f4d898dd490d3623c1510b44296693f0cfc24905737264a72d552cdae84f553f1d58f9954ed00261654ef9e0954d4f3cbd23848b7a318536342d8662971a5269b18b3e4f393622f1a3fe53ba802043953e54e95523b3955954fd55654ee6167a954ef9bc953e9b1953a8ff8b3e97186629c894ee5978ece555954a62b565f198955262a954b0389d1d54fd8ce6348ece632553b626989e3b3989553be54262c53632cf892e9498a7a293a6c6971a6f2198a7ae03ca7b6043a3ba4d8953a615984e614a616a8f536319894ee633988e5978e1a4d854ef0438662277954a386973654f936253b573738686620a3a6165cd98663a9989d619ce1a198936330d93615cdd6525968c369a4554b555989a62b80e2a8f53cf42da5c69498a4e2cfa6c69bc866219da5c24f3986255598ce61b828e55280f29eb93fe8eea3c659a554b63389de626866255580e20a38a7a2f1a3fe552a72295098ad552c92e26198c2387a6914f3e5c69bca5c29b190b64f398565528eb64a3554b198984e54e80e203ca7ae043aa3e61453cf2cf892e9498a7a293a6c6971a6f21988676386a0d603ca7ae9eda3ba6198c36))) (q (q (ReplayFast.packedGroup 6 0x4b651e30c0828a75d4907064890508be53e08b51b3848a0be841510b0638e52255910945cc0ea1ef51578bb86c28b24f5f0a68f5d454c616187a2da1f0512f22a830246d91562158f52a4051230a2a76d442cf624528f5a4118d0a1d3a9c62424f5f012803e3d74c4724d8c45429c0da1be50031f387d623b4fff3ff92be3af931d3ffcffe4009322429931641bcb1e6314fff41b8ffe4a1929e1d0931e429931697191b22a8868e00b804a00fa5262cf8a4e43e91e20c0a5223ad82424c6833603ca7ce6ef50fb61f8202a1d4fff3ff9316429ceba4c74fff97186a23ff906f4c890033a9931d3ffe53e47891b200b804a00f95c29b1917206e92e6040925e036818a7964f9b2df803e0f74f5f06f987d3a1e0ce8df4e032e48b9a2db8b8a2df90ed03ec92e03e93012d7caee2b88a752b7cc722ef8cba905a8fd2b1dfea3909fe1284ce8628487ce2e74a3b0a2900113ccbaa2138e0103dc8161f7912d03ac0ea03d84f2170d9963ae99a113ccec23ad999a03ae6c613c80ea03d8eb665344f303aa6c665444b33aa99a109bc8aa41f84b106cc9862cf40eb28e89de03d80ea1da81b24a3941e38799a297195722cf828e036868e24b826e6598986505997909bc0da09b835106cc76a3ad990638784f23948a3a2a089de9bc80f61c8a5c694995762938b3e0a381b2261a9ba448997d06cceb603a957649d927a2a088321da85c20c3987e8ee815206c9d1128ee6f203d998a3ad998d13cc76603d991a3ad991d0d4ca8243e8a0103dc0f69ed830e03d835277483550d4c0f64328a3a03a835205f80f697186769bca7ae2cc876a949a3ba0cd84f229ea5be09096722d78ac611394263a994212b1cac62b798fa65199725d7828e30d8ffd2b7cade1be9ce630d97593c1de867a386c27a54b5f65a8ea665b4adf3a999552b1d952663997e2a086f928ec0f69eb80ea9498a4e911a3b91f1c126963a8751bec8161f788aa5c8a60224044f3557956255a95662c488aa205aa45113c44e54280da5d4444f03580de55743bb7aa8e727ac40f71d984f203d83b70a6987e09a86ae77690a62ae9d2909cc27297840f703d82f70bd999a3a9999d03dc0ea1d9830ea11807e0ed80f6506956e1f0a5be17c976259c8e960358f9a43ca7ce155aa567c89f1e1b09efd0ede84609080ea1daa9de11383b63ae95750ede9560ed8dee3ae998e44297690edce9633683b62c28b0665743b73ae996a5cc976903ac3ba03a876a0ed98fd03ae8028fda6f22b180ea1daa52603c8a7a2cf892e170928e668997a662994e659828e38789de20587de41b906a3129016a01a8cd170ceb6641995265a997e663828e38788168fb89de28e40eb0ee80ea55b80f255d8eb655c43bb0ed83b916fc60a97ba4290edc1620ed43bb1da844d03ac3ba03a44f39fa991d0eecade167a58903ac0ea03da58903ac3ba1ab829a1da8b262ada6ae03a444f3ae99050bdceae13c40eb0a68ab60bd80eaaa1444b7b183fe85e43b70ed93a20eed2763ae8eb649980f249b43b718a81a20f581c62db802e47fa42a1d9924ea78919e0138b92526830ea7792620ed870e4a08336570860e3c18e950edc1664968686012846a49391521f387c61be85be1708f5e85ea19287683ba0ed844e11287e61f88b5d3d7c1661a1804a11a8b8a2db8f5e37a95c233fa32d3d7c7ae2828f0749e9bfa03c86ff3ae92691bee282870a31612087ae8b1435f0c98e5e1d9835e1ee86fa1bf8f5ea1a4dfb9498a4e95a4c3b9e69cc1219c3ee8b447b32c088da9a5468b38199c1198c7de95444b340988d1099c6a21ec41c7099868a2ca8c3a0718ebe3ad8b3a4fa8f0623c866226a80f29498a4e1f0a3ba3698dfa3e681c212ca819198c68a0718c3a9b1a0b5071c1c61a2a5c62cf86629498a4e20c8c3a3a98ebe3ad8b3a21993969eba7b64fc80da8ee965a07084b20439e594e5cc3a3af8b3a3a98eb621981c61a2a5c62cf86629bc88324fea02e62f80da26193fe043aa3d198cc3a1a295463ad899655441c730e868a2ca8266971866207195423a98ebe3858eb65568b3a4fa95521f087ba36c87223e68e8e39288fd198d0ca1a241c71a28c3a2a68b2a09986629498a4e5948b3a3a98e163ad88664fea7ae4fba3ba1ee93961c88f9a0a281c5219c68a9498a4e2928a3e2cfa6f2971883230e8b1e09980f2a00a02e63987c21ff88668ff965d594cebe30e466330e8662543c0da2a6828a9b28e4253b466330e950e410901e5ca8661543c81630e868a2ca950e3ad96669eb96563e68d1a900550f1a2a526293987e05f890a1a28b2a543555738da73d550cc3a1a295565508eb64fa89aa554555797186894fbc68a03ca7ae4fb53ff8308c3b1a2a5c61a2a6f263395562a28c3a3b198e203ca7b69b1a7ae4ff98c262698ae4d8c0da43fcb124d84c3b43f95561a28b3a30e98e24faa526293a6c6626a56a61b8e5260e93fe24b80da43f868a9498a4e95a986e3948b2a099a53e8eb987e1f09862) (ReplayFast.packedGroup 6 0x2c787d62799849061cc3297e40fb3b28eae4b740f703d816606140f703d930e061804e4aa8ffe03e933e2c78ab60a492fa24c81ca47d829a94aa6ad072c1863ff804e4aa927a2508b8a0128b7e00f833a0729fb6270935234c8d110a4d64670a40fb3ff804e4aa818603d927a250930e1f3804a00f80fa0a481ca5ce932e7eca7621f790964be974226a429372a8291250c17e065942e47d42933b292d903dd30e01392aa06182924cf89424be91c63ff8a9631190965d0893601392aa03d89ab47d81863ff804a00f927a07281967629fb626f9351250c942742932d250d30e1f787ce250935a72398c5250d14a0a4d30e1f38b8a2db8b1e63181628fd935a493924633f92fa55f932d061d18e3ff8b8a0128b7e00f927a06f8d3e064a81903dcb2663189ad013cb8a2e48b9a2df8b6e01380f64d490ee3ff804e03d93523428b8a2df8d2a971a5262aca6764bea6f24cb87ce00b803e853a15e1f7884e4c39eaea00810103dc04e3ff89aa03d8f5e0a491c644b933e2a587ce1f5874e9ba86964258c464c381665cfa97e463892e06192f90a4c7ce971933e25082924a586aa5ce924a4cb918e2c18a7e3d34293971933e0c087ce1cf8292588973a4cb4f5f01391f63d7804e26a8ffe471a53e4a5927a0a38e1e65d913e3f5a9a6489514b3ab933d03dc04e03d933e26bceae4d640f7971804e4718ffe013912e4d480f640e92fa2518b1e1ad8b8a2e489e62df8d2a39a9c26342a7660bf91f60a2a15655389ae46340f7013924e4cb935a3ff8b8a2db930e33b935232a87ce9b1a6764be80f61f78d568e5512f0138ffe43e80f22cca7ae4b992f9250c952250918e59192f9284cdf24c946d77e79fa21419fc1013c9aa3ff8b922df8b6e284804e454912e1b591fe493a7ae03c8b3e384892ea8b859691187be19d8c6228b872245291b646a916a197c28a19751b72058c3646d91ce4c491e246551b737ca161452d37e46d818e4314a2f4839216484834648b46d744b8eba4d18e4e01391ba4548a120c089aa1ad8ffe501a6263d48f5a3d88fe241186d64c188aa2158b1a4c991222b69c4a45e8a2e2aa859e4ba8932900927624046d705d81c61b5926944bca124548eba0138ffe45291ba493a7ae03c8e5244b91ad452c9aa454804e1ad802e2e2804a2df8b6e45291fe2cf847a34f91da1658db2071a42a3a151db2df8b6e53381c63188cde36f514b2848eba3ff8e169ba8f62452997649a51534a1804e2e48b6e493a6c699d810a4548e12466a161454e6c6454919b4668c2a30d9221466d2ee30b920d454c9aa013924e284a6c699d810a0ce8ffe012803e858915257081ba7ee818e065915d454e12e1ad85f696fa10a6ef86c261ca0c9042cb3e9b1802e00f8dee38d810a7a991523a588e66fe89cd454d0a63b391ce4bf80e248b50a74ca8df24d5404f26aa5ba4668a120ce89aa3ff8b8a0128b7e00f81ba34a804e97790a60639bae7f0404f1ad804e2e485ea1ab826a45451d30639fc5466e5c6284833a3ff804a00f919a06e90a63ae818e1d38e5297187ce5ce83021ad8b8a0129326474930605d847648e91da477cea64d151db336800a7ef51d306388aa24f885667f519b96e89a9429ceba45e4a1328490a6971915914cc3b214ca201429ca1247c90a603c9159429d0a6456ceba47a50a7456919a1f38b7e2db90a6493a7ae2cf91da47991de03691d23188c3674751fb3a991f9284d1f243e8a12179cea61794a1326a86b63ff802e2e2804a2df8b6e11e8d3e284929ea30816216780ea071844690a8d1a8aaa27a126a1a54c5e29e89b849a866529f5cf802e012a7ce789aa2d284cb7e2e289aa34f86b6012847aa1190fa3ff87ce00b87d64a7987ea538a4e03a8a129f39316a5faa2e16587c218184d14c5c02e012a7ce3a58b8a1ad847aa1190fa272817618493033a181c5284cb8a1ad804a11ea7662df8b6e05989be058821a07184463188b922e68b7e2db8dbe3a08a1289f853248692124859afa483529f012803e08081bd43ec03e43e51f300f928647c90fb9498b3e29390f947cceb647c4d133449fc14a1cb8a2e48b9a2df8b6e43b92833ae93353d7c9aa96e8f5d26ad28226a51ff8fd90a71f3802e1f4803e2ac89b64a14fc73ba935526acfc69b190a626a91fe3af935147fcec626a50a726a91fe4a780f29eb90a69718ebe47150a73ff90a63af92e7205930e46391f624c91e1429ca9e3ffa5262cfa6f2293892e61f817e3af930e46390a64cb52bf33781c54a7d2fa4a0cebe26a52772e2804a11e926a14484fa82b51ff26a8ebe3f1c3be4cf49ab3ff87ce00b8b7e2db803e4b6920a49d91664a092b60418c622528c360379f867df91fe11489aa9bc8fc54a1c0fe224528347f83be2cc92c9431caa21a790c549dc3be4b2920a4b687ce00b8b7e2db803e971a3f6a00a6f246992b6318810a3f18c3649bc0e27df52670389ea5498cdf24b0525f285861270d525b0c0a7f5493caa671251ff4b48eb6)) (q (ReplayFast.packedGroup 4 0x114c4526118412108a21d114e17685c842e85f433b0fa83f6219429b24d94b50a4cbbea3f426785981ca3548d5e85641cb83d8d4683c415fa739819042c76606aa85903dca124d1404f11480f63ae804e0a691de03d404f971829a2e480f62db924e384804e2c781ca0ce8b7e0998e2a0578ab204280f205881666fea67648f919a856410b072833a03d804e2e48b7e0a68b6e4938e120998e2a2c7815e2aca5ae3ff802e012803e040810a22f829205e8b3e2738c620f98a2e165a44618190e9042c03e072833a01281ba03d804e2e48b7e0a68b6e4938e120998e2a2c7815e2ac8a7a96b82423ff89aa9eba676a04810a47449ab45b91ae4b8894a9b744530a680f626a89ad0a6c04e0a68452250d4ca071445325089aa0a6804e114847e00b804a94e8179114ea52114429b25080f60a69281250d06e013c0f601389423ae92a1250c94203c89422cc81ca03d804e3ffa5c64a69162252950e468494301392a60a6ceb603d41cb0a6804e25081ca43e92a1072c9420a68b2603d81ca63191dd072ddd207243273b392d1072c29a0c981ca03d89aa95a89af3a992dd26acebe03d49433ae80f50a6c0f64568b1e01391d603d98c647e429324f893245a41cb) (ReplayFast.packedGroup 3 0x5cc519b2eeaa89011c04a011411f122811d45bc6ae55248b307ea585199c8b21994f5f1f58f5d45adbfe0135163701804d456c4c26f751531339c0d051c1469ff4c9f0518c9d44bdc3a01350fb609804d2cec54614e8b39428d8822dd988540dc56640d4deb1298de941bcb0a42840d32a280d1011c0469474fff2c4a6353d7e9960134f4f09f9dbd34ce59a6744d131e6a4790e3cbb2018a8720e34cbf2f2a84e0da4a2f258897a32f4a131dc80ea1e049af02184aa23aa8869d249ab2efa3a9047c4de046811d219e1ca103a175114d836603433b114833a86a83fa102a1b9))))) (q (ReplayFast.packedGroup 2 0x495916245791c646780da00f802e04092722db927a3158c2a7a951c79718e0338092713bfcefe4b4925215391653bfcefe49c854645f4eff1528576457439f3bf839d46dcdae87e51af2e98bfa43da68a31051ab369a83529cca72a9b4cbf01a8cbd2f0cbc275145db2c485d9468cb0a) (ReplayFast.packedGroup 1 0x263d982062a9711bfd27a26386fd457cdf2a33498f013a7b62634e030369f7d263c04e38087d21f58b8a2df8d2e246898e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,114349),(2,44620333),(3,3746602165178009931815),(4,114353),(6,7298155903778819076),(8,31326310597),(17,74379),(19,105667),(21,62738054),(28,20080728492548),(35,32935873173),(36,28507736741),(52,9857475144854533),(58,25954172462),(60,63292049),(61,4547524318470662752),(62,33874083937),(66,14250884808337),(67,26883465353),(68,19662509981209),(69,62738057),(71,20493046666767),(72,30917873289),(74,33612735627),(76,38401764895),(77,14177053777542),(81,27702433451),(83,6837678436328070),(87,32271032360),(90,114340),(96,3589081871039508782596),(97,3027304756852862243336),(102,19660086719505),(103,14321486209675),(104,41755271),(105,14321487258247),(108,59088589),(112,27690344591),(113,88108),(114,8319478383566384),(137,15418981384250),(138,21043878585877),(139,16518620176438),(143,12252776573075),(147,1967268544432590345),(148,10351222039006729),(149,51726893),(150,6836921314907270),(152,14663329325702),(153,16386971754609),(155,1127200186143294134810),(156,28636689046),(158,55939717),(160,7507624615810182),(164,10281332988987913),(165,4511423911336160900),(166,2217325329197302061584),(167,27824829063),(170,24602290323),(174,22279223282185),(178,19248976242696),(179,9857678891561489),(180,9856649445257748),(183,31854777994),(187,24736245896),(189,66175022),(190,15283954734730),(199,21380015758),(200,21380013195),(201,8457675401916992),(202,6838640511356036),(203,8882986581084332),(206,8175442374248489),(207,1587346799245663240),(209,2256062974621686345),(210,8174203784417830),(212,785376304128700459016),(213,21381065870),(214,25543128214),(215,34007774879),(216,25543126158),(217,13081841052814),(218,20075359784997),(220,13694218962229291),(221,8881056095961128),(226,114368),(227,1034912773730901969429),(228,20079520534565),(229,25009673871),(230,20079519484420),(231,2237308258629995012),(232,48581274),(234,15421667321920),(237,50675353),(238,16799263422984),(239,51216481),(240,27690343953),(241,10351220965264902),(242,10351839844781577),(243,15418965393454),(245,47795846),(246,60386471),(247,60378758),(248,52260007),(249,30917873286),(274,2996169743511343652),(275,13764308509193),(276,17349579161640),(277,10492234943715371),(278,20081801185813),(279,10492234943190538),(282,25009673866),(283,31455795371),(284,31452124810),(285,16105367230090),(286,31455794826),(298,62236869),(300,32245084206),(310,17347424124992),(313,15418965422144),(316,11407790846519817),(330,2787442124183145030158),(332,1626381770624710497321),(340,16518489382961),(342,16518879699009),(344,4902735617424890888),(347,8457462781074473),(350,17347423273000),(367,17410903067268),(368,32271032366),(369,21035958691346),(370,21043475934259),(371,1034912703362023575055),(372,12733407892100),(374,4088545417140809),(375,2069644981265318058560),(377,33881687673),(378,16655125669522),(383,2069717323639313965632),(396,6836921584397956),(397,10911423485725718),(407,785105595571998831121),(408,1549749397164411139404305),(409,16592989691593),(416,12527377613369),(418,66447031),(421,211743),(434,8809174867991194),(435,25545963059),(436,25953922713),(437,8385585185578510),(444,25550480554),(445,13479879285156878),(446,813190783305485917192),(447,99886),(452,26671762928684),(453,8212340430670980),(459,23800393865),(468,1938375791358481),(470,7894105623395871),(477,7894512847585296),(479,13219822906510),(482,2003119425784651268),(483,32934027429),(485,58531465),(492,2309849608786434138244),(493,16247773284397),(497,14183637786767),(506,11406618723912196),(507,7258844646351375),(508,2051487104609277521030),(509,8318177032639689),(510,156459),(511,17414535352517),(512,14595962014340),(513,16798207543956),(514,16040144767620),(515,27425579143),(523,4294759446736347274),(526,572496794993498706422804),(528,15421656855129),(533,14680278365934618),(537,2143142813759340562441),(539,1163855207281271477711510),(549,15970888681608),(552,31327619716),(556,41492105),(557,31455797931),(558,16451657373322),(563,22829382801988),(565,16731107334316),(567,8812409389685402),(574,924971050379549381215663126),(575,2201913813255879727),(577,6020684891277516305),(581,4512023976262841487),(582,16383207118022),(583,14321487285390),(584,16383207117966),(585,16383207115918),(586,16383071587470),(592,34020357676),(608,3101056443290811899919),(611,8880637338467855),(618,10281332988987908),(619,8354667072948872),(625,4439682292277390471),(629,4530145099213014178),(639,11970670340647492),(640,23376050819604),(641,11970670340647444),(642,8315629300906029),(643,17347423263784),(644,25684438062),(645,30254925972),(646,66433237),(647,129749),(650,17418428455586),(651,3359274727278951815185),(654,1876317633397928465),(663,4548159153722423342),(664,8495405637407428),(668,8107689538571927),(676,8459667460374586),(689,4185826080065868814),(693,4903334301642531342),(694,15208044888101914),(695,1145719658164695091721),(716,63292105),(717,59091664),(718,13217237851665),(719,115408),(720,59093200),(721,31323419303),(722,16522789576750),(723,59088529),(724,26678876468268),(725,4294759097229713034),(727,17281662946454),(747,3092013497195602152516),(752,8536936703509),(753,32273445585),(762,32936923333),(764,8425382100427436),(773,8142874722520726),(782,1043684764290398302737),(785,24202298039885),(786,213845),(791,16524813650120),(793,63034056),(794,16519559434782),(806,17273598334602),(807,53303467),(808,4295746193206367394),(815,2678969353654309),(824,8460566881474732),(830,17349582624940),(832,62740651),(836,5480325432886974504),(840,1071787896534285455880),(844,13483184274809358),(845,63037134),(846,32126883466),(888,6556962062936210),(890,4221926203455461925),(893,1533938094001367057),(894,30249678495),(896,2143357926889411850769),(921,8847113526539938),(929,31720032301),(957,11687544348772369),(958,3717731396601003535),(959,16518897279025),(960,2127673134846066202),(961,12254919554568),(962,208749),(963,219983),(964,221977),(965,207625),(969,217873),(970,221969),(971,23666968621),(972,27432946341),(975,215833),(977,219929),(978,199475),(979,28641948325),(983,27968486544),(984,221983),(986,201509),(987,61165199),(988,24460422184),(991,20493313791503),(993,203559),(995,6561154026619312172),(996,217897),(997,31320526479),(998,100007),(1000,62745767),(1002,217903),(1003,171823),(1008,9858297366852113),(1009,8882980645827137),(1010,203571),(1011,211767),(1013,215863),(1016,213819),(1017,4511848054402947226),(1020,187197),(1022,188199),(1023,1948551218563944980),(1024,31730014915),(1025,203589),(1026,12668826045448),(1027,207685),(1028,166693),(1031,215881),(1032,217929),(1034,213837),(1036,217933),(1037,2038869295147262478),(1038,59087561),(1041,217935),(1042,16383070510219),(1046,41753735),(1047,215893),(1050,14539266403634198),(1051,3806589403564049),(1052,14820741380344854),(1053,14680279306769434),(1054,15207769473322006),(1055,14539541818414106),(1056,577218729236978143343638),(1057,11795160795485210),(1058,7083676930625537058),(1059,199535),(1060,208745),(1063,896327230841352891409),(1064,23130361487),(1065,4548087268424084080),(1067,1145755686969908156450),(1068,201581),(1069,32128201383),(1072,203625),(1073,2181820919266419214),(1074,115281),(1075,23130361477),(1077,1034856863838970322959),(1079,15418964344872),(1081,156453),(1082,8174891275718697),(1083,4367733418503521393),(1084,31858448555),(1085,12815647582245420),(1086,34020367043),(1087,3102076522762760),(1088,11161983304131684),(1089,9856644067895313),(1090,10105690709048849),(1091,21310432104985),(1093,3607954513008546320),(1094,3212767088782106662),(1096,1126911498020117295633),(1097,8454161041490481),(1098,1016519721563463126084),(1099,31734471363),(1100,211839),(1101,6838365632402564),(1105,147225),(1106,30115953272),(1108,121509),(1109,4293701772895871019),(1110,61170341),(1111,11971292707461705),(1114,63014542),(1115,50677401),(1116,25950240302),(1126,11407237869474308),(1128,3418182885061137),(1130,4313336932911620239),(1131,1145719658172890765352),(1132,13080635931707),(1133,17349178923185),(1164,8458294292183661),(1165,5851882348366857),(1168,8174203782320678),(1171,59091651),(1174,2038411621419466262),(1175,30254925989),(1176,3825926647516031552),(1177,8172134151246361),(1179,2143357926889411858969),(1183,8457462799695921),(1184,16522790367856),(1187,32260022326),(1188,8172136432947720),(1199,34020383276),(1216,31720559780),(1221,3753199043803634218),(1240,1588263179654541841),(1247,28491950096),(1256,26080788113),(1261,17208109275802),(1267,17350252669128),(1272,41759374),(1273,23801450149),(1277,7261470911924238),(1280,30115135534),(1290,1848031498952842424841),(1293,785159744526801973777),(1297,3377775690885187002919),(1305,27691655311),(1312,8881871199191086),(1318,8527906587098770),(1323,15412522971152),(1328,24202297252425),(1329,5851883828957705),(1331,46224429),(1339,2784589441151505),(1345,66443381),(1347,2182562408059122193),(1357,1425851497995579921),(1358,1425851704154010129),(1359,3176526907431739439),(1365,1117922630379580987972),(1375,4258302786530480685),(1380,2069391371005626440216),(1391,7472851217065993),(1403,8458014434824222),(1413,16593392079502),(1414,33616656050),(1415,17415879103675),(1419,29941047823),(1424,1108825958292836601350),(1426,32123213455),(1427,27295045803),(1432,2996169743513440806),(1434,4297932587429423),(1435,63029294),(1436,34021171885),(1439,8882984538136641),(1444,25012288575),(1445,6561154026617987628),(1470,2328006287038678049295),(1480,5911824375046506504),(1481,34022742245),(1483,28642218644),(1485,16593392080073),(1486,55937177),(1488,211791),(1489,58743848),(1490,6561189211801680428),(1502,896327513761860304401),(1527,30646815369),(1532,66175016),(1546,8457047932715578),(1547,16449637537418),(1548,10492441507945515),(1551,4185333223974271023),(1556,50162836),(1559,50623025),(1564,62223531),(1565,25550470806),(1566,33733826186),(1567,41757838),(1568,60378767),(1595,8458432378346030),(1596,8319617181244068),(1597,31317904009),(1600,3876132708717076),(1604,4088820294521361),(1605,32275014287),(1610,4511425016226477739),(1629,26266698544687),(1633,34010920621),(1643,2327899046457281884681),(1644,53310635),(1649,8599510254410288),(1652,11759150042456590),(1654,595841864647958121852769412),(1656,9575587851280910),(1659,13764334260870),(1662,2143357926891024847368),(1669,128660),(1677,2328115997152212191802),(1683,4295601049061874729),(1686,3500503231390880388),(1721,7262026296771153),(1742,19662107328025),(1767,58753576),(1770,61172903),(1773,7857544456337449),(1774,31322895015),(1775,66443419),(1776,16593262576312),(1777,7859334262645927),(1779,65631907),(1780,59857061),(1783,61167781),(1784,47795855),(1785,48847019),(1787,25802604590),(1788,87717),(1794,2199422119911302156368),(1796,59091652),(1797,66443477),(1798,8881802865025551),(1802,16522926196369),(1803,121515),(1804,31049471626),(1807,32811105917),(1808,8809312305101978),(1809,17349579174000),(1811,6489131755068493864),(1812,6489096157701104168),(1813,7442766772962079761),(1816,14045668520580),(1818,8882776784849044),(1826,8670639898856598),(1828,61165190),(1831,2198916836179791387780),(1832,66431675),(1833,61165193),(1834,25953123993),(1836,14595412521561),(1838,62773993),(1840,19661164658193),(1843,15421656838740),(1845,7895344994361935),(1847,8458432946422353),(1848,1876493624525753364),(1849,1876493624525727752),(1850,9859944751049745),(1851,13353363514513),(1852,16661581514919),(1855,33737496747),(1856,59088585),(1857,109210),(1858,109243),(1860,13353362199686),(1861,3066721281963168401429),(1864,7895474917122637),(1865,12531010440324),(1866,52502153),(1867,4402422449830132796),(1868,16929735394966),(1869,33200091796),(1870,28368253588),(1872,61723336),(1874,16524545202348),(1876,4257390680574286350),(1878,4403828452479785005),(1881,4257602202076471341),(1882,66437845),(1883,16383207117454),(1884,47795849),(1887,10103418794548232),(1888,21244223109),(1892,7046786292437520),(1893,26080780934),(1895,2217217242806245169680),(1898,48318100),(1900,17419632728729),(1904,4330502427340976649),(1905,2217904611242115932302),(1907,13766347526788),(1908,115351),(1910,50672264),(1912,8917963847602824),(1925,9575653086346769),(1926,93843),(1928,104084),(1930,20218434833935),(1931,8346679073872457),(1932,1117092803933618056209),(1933,60378761),(1936,10106235355671569),(1938,312503075358306537358884088849),(1939,17350255041236),(1941,15418152484383),(1944,4294123577359228424),(1947,8597649458778632),(1949,8811376976942746),(1973,14688731803986452),(1979,14041903603844),(1981,18767939905544),(1990,33611404939),(2004,17349551118953),(2014,8882982925688872),(2019,11757088459218449),(2036,31721608237),(2037,8883330312677580),(2043,23666969133),(2056,2198914543412146101777),(2119,32810037369),(2129,2217886738612692801675),(2145,17209049584794),(2156,3428939870628241453),(2164,11688899531813),(2175,32939022533),(2197,8883192468707500),(2198,14042574692484),(2201,2180901626364667392041),(2204,8174891812573229),(2205,59859621),(2207,4403688128114876458),(2210,5357938585176137),(2212,8601235772994156),(2217,16240626391589),(2219,4403828865601927213),(2230,64316069),(2253,8319481066590729),(2254,8354807868908204),(2278,33887213268),(2279,10464725373572),(2282,10280714513697284),(2283,49888918),(2284,12802256565272),(2285,4566455576955542178),(2286,14041900461200),(2287,32274501265),(2288,6561611630827821099),(2290,6486178847026696),(2291,16593123646148),(2292,25543126155),(2293,49888921),(2294,11687544483519044),(2295,181077),(2296,13353362459780),(2297,8248633055847050),(2298,32936921749),(2299,22967492581961),(2300,785051446754634641937),(2301,59085457),(2302,17351061132474),(2304,22967089928777),(2306,17411578094746),(2307,3027448872040131490312),(2308,203557),(2310,51730597),(2312,16039743163012),(2313,199467),(2314,30646815364),(2315,33604335282),(2316,59089097),(2317,23932512403),(2318,191283),(2319,529828537933653616107524),(2320,14588962973720),(2321,32397160621),(2322,8172134142849553),(2323,16318115456154),(2324,16383207119558),(2325,199463),(2327,32275026660),(2328,32275027177),(2329,15696548432516),(2330,2237908869945502212),(2331,8283611403474586),(2332,3322579573783420494376),(2333,6730611074864262),(2335,32677945062),(2336,17209720673429),(2338,16524537583779),(2339,33888783034),(2340,25682597543),(2343,7085755747341444),(2344,12668022840360),(2345,8495820101751472),(2346,16518358590096),(2347,4458087161577702562),(2348,21244223110),(2349,151333),(2350,8601641915870372),(2351,33881611304),(2352,32273441417),(2353,30920238759),(2354,32273451175),(2355,1163753641890538370178698),(2356,31870771879),(2357,15969244444681),(2358,8811376984807051),(2359,32275027111),(2360,6836922120737924),(2361,63035113),(2363,32946377446),(2364,31870799025),(2365,61689481),(2366,12674429190720552),(2367,32275025067),(2368,49903267),(2370,261619953289292855430646852),(2371,24202295128593),(2374,17350255036565),(2377,115416),(2378,49114783),(2380,79001),(2381,34022744781),(2382,34020367035),(2383,50687647),(2385,1749476389053805076),(2386,17349579210816),(2387,25550483114),(2389,10877042234505),(2390,4293623424367744527),(2391,66447547),(2392,11979542804607061),(2393,66447515),(2394,25953123990),(2395,33202468511),(2397,1551520861901215186039304),(2398,66447603),(2400,16452047937679),(2402,50684057),(2404,15902706862741),(2405,9856648229432337),(2407,78869),(2408,6486026619211301),(2409,7444104398663094806),(2410,8172134151238161),(2411,95892),(2412,95897),(2413,63034019),(2414,50672273),(2415,64320154),(2416,66418361),(2417,115353),(2418,14041896522889),(2419,6128983214411520585),(2420,32397160593),(2421,29039342230),(2422,56716953),(2425,28639063705),(2426,32797451427),(2428,1071859813390835029012),(2429,171793),(2433,6146716136868451396),(2434,5989699143524719178),(2436,4566174034208326818),(2438,34021169307),(2439,8918925657080994),(2440,14818675486108680),(2441,19662099985433),(2443,2182738192483231761),(2444,11584054562952218),(2448,13287871835294),(2449,66446053),(2450,5588619561984085017),(2451,20438913670),(2456,3753832774570418830),(2457,4169151857939541654),(2458,17419637725381),(2459,59089095),(2460,11757088458445326),(2462,14321487286926),(2463,7191378926837897),(2464,17350252153044),(2465,13483184410629134),(2467,16592989691590),(2468,558200063828146558086152),(2469,4511425016489910404),(2472,66439877),(2473,4259434681574200520),(2476,8353081678959748),(2477,4566102356163393196),(2478,171807),(2479,7047339143139972),(2480,9857681042977288),(2481,115401),(2483,48053902),(2484,16589230019214),(2485,14041896525444),(2486,27824827527),(2488,30655221957),(2489,63034051),(2490,38401752601),(2491,66443451),(2492,115413),(2493,8460705125734572),(2494,14538715573272081),(2495,3085761198471752987665),(2496,24202298038801),(2497,4006810749037784198),(2499,13353360624772),(2500,2183831177381321289),(2503,2273154984022456771222),(2504,28507738309),(2505,8918238724710545),(2506,7444245411029359130),(2507,16383207118025),(2508,16864779538629),(2509,13483735240969238),(2510,11724792051307546),(2511,2092772303757417028),(2512,4088820295309897),(2513,6019629290724015633),(2516,34007774903),(2518,19660086717457),(2519,14680278366460442),(2520,47270111824),(2522,8883120382239892),(2524,159513),(2525,61429931),(2530,32123213450),(2531,32405564111),(2532,66441957),(2533,7047339142091398),(2536,30254860821),(2537,3875789103709713),(2538,16593130184815),(2539,63292109),(2541,63292111),(2542,2092772303757417033),(2543,12528182637079),(2544,27564537522),(2545,9575450418356744),(2547,8918239379788932),(2548,8459666923503670),(2549,11757019470249489),(2550,8454711470506520),(2551,11970669802986004),(2552,10878109904407),(2553,11757019469455886),(2555,17347421729338),(2556,8594760537481737),(2558,812721562863855217672),(2560,59087505),(2563,1425851497592925201),(2564,17349558202896),(2565,8882981316124744),(2567,8918513877615778),(2568,34022744749),(2569,8459661823229968),(2570,8459662896971800),(2571,4548083135726010904),(2572,11759150178277902),(2574,271296174662301883736263684),(2575,16513107018264),(2576,34022726317),(2577,81556),(2578,4331347403793023000),(2580,50683967),(2581,16234593941549),(2583,17280318675652),(2584,6204140001453616),(2585,12255733773872),(2586,25953132703),(2587,185125),(2589,27686674054),(2590,56732293),(2592,8493750992066186),(2594,16314218419850),(2595,4511425016482564141),(2596,3735817413582200452),(2597,17333443936814),(2598,14041767813252),(2599,32126884011),(2600,34020119270),(2601,30255718093),(2602,11971017158466116),(2603,6203733590430247),(2604,14252095660689),(2606,4330505314784022586),(2607,8174203805159465),(2608,32397163665),(2609,4185825804378198565),(2610,4185825808144715817),(2612,50691225),(2613,31326309001),(2614,61437099),(2615,32002907853),(2616,8458294949892684),(2617,16592452820682),(2618,11497396838026),(2620,5282166917628467244),(2622,14321487269511),(2623,10280714513697289),(2624,19664389029393),(2625,8808967500543115),(2626,2328115997146575047184),(2627,29975465615),(2628,50687664),(2629,8882986310260899),(2630,62738063),(2631,16315023723140),(2632,7258857692533897),(2635,4439684908055109270),(2636,17347410677776),(2637,32132126375),(2638,8495335842613384),(2640,1700167904145094497311),(2641,32126883471),(2642,15967660886057),(2643,49888910),(2644,2510795640828675764753),(2645,19352804368),(2646,8882984538141296),(2647,3319649637278949897),(2648,185157),(2649,14177456430726),(2650,4042487292412334120),(2651,2217218372426014990377),(2654,10351839440555526),(2655,8918235100058308),(2656,9575655502258702),(2657,4367979984651125922),(2658,27425327760),(2659,19662099984910),(2660,14536653850295825),(2662,17345793802845),(2663,33885843553),(2664,8882974871306776),(2666,33862763032),(2667,8882973799662096),(2669,63029440),(2671,7046786139042313),(2674,14172326470159),(2675,32271036968),(2679,109215),(2680,81561),(2682,13483184410627086),(2683,7515246992599323721),(2684,32271036456),(2685,63029288),(2686,4548083548042871326),(2687,4548088091312963638),(2688,31455794831),(2689,8882984547053598),(2690,4548088088091738142),(2691,4331349740255232058),(2692,17338546045470),(2693,33885831720),(2694,8882975678710302),(2695,16522780655646),(2697,16386830994574),(2698,27425588880),(2699,27431622800),(2700,8178677567555720),(2701,55932569),(2702,15966576632328),(2703,7046231695331848),(2706,27686674057),(2707,32245084200),(2708,17418424776337),(2709,20438914697),(2710,17347410719248),(2711,17347412803608),(2712,17347414376478),(2713,12116923798053),(2716,32275025125),(2717,60395175),(2718,30918665895),(2720,8460567284127789),(2725,25953136799),(2726,17415879105211),(2727,13357122403989)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31066,get4 s31066 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31066 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28e4d3365d8d1a0648d31355cd5625e88166749042413901e3ca885e36281f1574c92a013557757495766cf565b13285a9574d5d26d28ea66d155d35749b45543c94a54355d397195d259796e65969a965999b42173937e2cc9aea9ed8b3e6ca892e54356673ad9b45597db465978ebe6a5565f3ad9b422cc9aea03c937e3858dfa2cfa7b668e892e6ca881665799763468192a7a565b3af9b4550bd42e60856230fd9ee155ac146401555f3469f69061ca9e038818515ec57a3ac8eca605551b3b28ebe66653173b28ebe4ce50df43797b5173c59e96285cd334d56a0fa83f25ab46374c58636123965d18dd66687745cf05885ce020a64690a45cf18d85ce167a06518dc63658885ce818463707185ce121a06d173d62207185ce120a1d1173d65a167962255781c689c8bb22828cd2329a72635081ce5ca85ce5ab805a5cf892e27089be267a6e21f087be19d8722546884e5cc8635546e2de123a26918dd7ca5f0951a5ef977622a8b0a0a388d24098fce18d573f1679622557965a07185ce5ab805a89c972a2ec8a0a334a72635081ce372973e5cc8fa255a573f20c8852213a6e28bd57330278bfea0e45cf5579622167a2725ca8a0a334a726350821607e87c21ef8dca42d956a82b8bb21239ff659785ce20c88469b8a2dd5cac59e0fd842655a9d725abdf221239efd5a6e2aa13e9fe55a0ce5e1c0554b1f59549596dbde59656674c5848686d565f8a784828b8565b16796220719656071965e1679622596565f1679622123849a82b565b8198486818565781ba0ba120a0e1594c7d21f5891a01356470718a0b28296465948486128a1a1594e1be125a189591ca0a8a984a67594c9b61c8c9a3a352e71d6969a4b996ad588c162a94956d570c91a5928c9e247407b01e888d55dceba6d151d72c491d555bd0f273f8e8d1e2cbca1e2556b55aa206120a21955ac49a123a201552c7d2552804d550d542795874a5a055672bda8e698755633738dbe2d88b662678d3d557c59ea44554f13aa205552c99e2475547002a119550de565ab550b25787de233549b47aa5254fcc5567a2510b11a839605083553ffc8aa3ff500b856a14a211a15130ecb629a0434b30e834a8234c3b30ea1160fba07930ec3f6102a069103e8be0fd840e79f423b0358686402419b55393f21ee823a1da8592165819a97194ea5509639066cc3a4fc87ba08e8762066896f3ad9795066cc3a165950a0c093fe3ad819a3d6910a3c9949a3ad97fa5f9a5c6740896e54ba9525f4549b2cf89865fe4c3b16585924fc8c3a6038eba552423b4fc8592165954e08e8c3b971952a550981908ed54e55193f21ee8592165950a3ad823a971a6c62cf892e58e952e5f48c3a5df423b3ad8d0e971a5269b18b3e0438a4e54b97d25df80da7ab8b7a3e899168f2835608e9499556c0da58955534f58ec24f4554f165a9ce552c596a7c554716593fd550ceb69b1810e3199dc27a48e427a9550b1648596532d3d63ad93d950bd81e30a97d5505ceb64f554071858de20cd803674952ab06b90492decb7a91f46cb0c68e5e1b24cab4f593c632a93dd46cd1b24f589664f151b325f896a5f846cf46c86ce4aa86be82c53eb4fa981e3ad98214ffd7663ad97694feddc254a44531148eae60753f316485964fc981aa7385961eb85924fc97661ab952a1a8928e1d5a5262ac93ee7709e994fcc7ae3ad86a25df86ae54b93da5da8d0e1d58ec2850981234d9d024fb97d20369e994fbc6ae04353eb3a9aa4d4e5c91a2478d0605f86f63a853570c3a4e29b69d114cbe81e9878e894c9ca9e4078f3e9b088594c8c13a06f531f4c781da0779e594c7de8a0759fa51a0d31e545868254b531f4c797721a397b54c7c67e1a0977d4c6cbb2109a3a9338cb62338530707fa8754bfc0b691d47fb12281d2137811e1fe8581210dcce2108a7e2a296014bae7da58052e71ce96814b8e13239ca1394b4df6e39c9f654aac6ce84052a7109a06d4a8e9fa5c7529f00981054a6c59a0715297140851289352871348a0a071527b7c8840e8b9527726188ae9a952736b78ea66b6526b2dd9881495c4fa16051d33af91d138fde3a7948e3e77244bb12e81c5494ce7232e524b731841a77d524739f9e453f2c63e6f84f9f3e78fca08a523f39f9bd548ee962310521739d8bc118bc3fa18b977101ec07aa4752132ec83f62ff8c41483caf20cd51ff20c810d0f2c4ee0f251fb28fa525458c63e75c44e745884e547dc09a07480e5279c06e27989ee0499a5947cd1f2736849672b51f3129848e74f51eb28fa185260c1d62308981479cc0278a8ffa34751e32d8aa71477c97625f9af1476c9e22c051c700f804a06d51634588eba47151d72a0a5cd474ceb23b19ba5139d1621399ae1471cea66b5519f467896e2599485467d47a25f9aed458ceca3af8eb26e84c7b6a1896251b445731e850611550530da89aa8d750071ba9929260d19a21290064148981388ce2292b41cb072a30a35ba30d) (ReplayFast.packedGroup 6 0x2681d6039478b0e692861e281c62e890a226f8d6637180ce08893d53e5c0860889eed1e2cd660e68dc61e289be05893d526fc1de074a00d1e2c78a3dba24d1e2c39a371928611f8d66058878a85ea24a890805a2ef8ade0778eb290f478b594812e0e08c0e02e8f9606da53e2cf91f6628439b838839a22889be414878958be382127a1e9414cd6622889be4a1905265181c65f8a85660750534a1820204b8d4241488f21f1478b58ba0168e0a1e68d7805a1e2562f071849e81b505307192863d9a3823fe8c6e11c4f67127a1ea31c8ff926fc47e3d98d7e11f89be3d9e38287983ca016a4b641449bf11f89be876a1ea2ee8c720f284ee3e0a45642c8fb2354ccba2d7ceb215f49bf11f805a4148f6691583ca84d439b4a189be2d781c60e6a2ea8bb8d4a5f88cb6651981d0e6cd662d781c62e889be4a197e20e699468798cb66074ba32e8a1792d7c9be11f99862d7847e3038d5286ba2ea8bb8d4a2b78e7293ba2f1354cd66303847e05893d60749fce93b99812d7e21a892a24e3548b5d494c8323154d6735f8d668e051f79e4a61e3a3454b3a9854926fd28626f81c647da1ae879a1ea85e90a27f384fa5d58cb6651976d47dc9be0718d422e8a0e20e6c1c64a190a247d88a20e6812e61e9baa6ee9be618ea42d0e6c05a07181d2127a32e8e0a35e1ea84fa2f2858a3eea4120e651f77fd849e8054ba3886849e89249bf350847e66189be2d7e21a85ea24a8939fda0a490e649549bf26fa1ae87a9fce07484fa05893b926fc47e350805a47d9bba26f8ba22f4a8fe6608f7a3da8f0a3ed995e49449bf6ea864630383de03080c665c962e31889b621f89bea4c8b5e3a3562f074962e757a71d65cdc22707a71d47dc8a265c8bca0da8f7a3c291f62f4998265f92538baa2ee8bc8c724945983805998239ca01d47dcc0e22899720da8f6a3ed998a47d99b320c8c6147dc36a3dd8f1601691f6838598b30383de0309baa7089c1e7fda01a344a006196c65a9c759873dba09165fc1d265f59838068ade8055973016a35e8c8a2de8028bbe1ea997165fc36a3da8fb62f2805a495a43e1eaa33165cc1d290f595f49581d28d3879a90f523b01b821217450bf32590b90aed23a0ae50bb12ba775404c0ae1c54a7736b8bce58644f32ec8bfe48490ba42fa4563da83c6000a3a9116c45a40484f121ac64629d421f36d888608747f3174810621a88821fc471701b82161c54cbf2308cbd259c966477c96a47759479bb956d0a6c29a528592b0de80ba3e5944778680513fec3ca3fe9445495c1d2495591f3519c4d25ccbe613197dd259c9722599d9d087c21e2764973528897251e4cab2f8a6e115dd91e32a854615d9765647c78614f856d646cc4a47558ff6a69abe1f79a8163ec47e05e58eb01ba39d16dc47e16d58e77359afe2579b2d53dc95e52754eb4db95a203795154e6d39a53d80de53a58e350380e24ee555b062844d4e6c0d65564efb4e68efa0628196518539b4e696c20649679449d6ee4499701637e53296e9dda2bf806e9a5507722a9075636d8da5b3872a5ac58db1cd874e68658d713498f2634d9b291b58cf002a039632da126878df2688507741d8f5240fa6fd631c00a84c58c32daa25562fc8e66ef58bb62e8cae32c9aa562edade32d9a9d62dda861f79a9d62cc54e150980d5d6cd0a5d658af30c9ea54efd8ae4ef80e251658af03680d65e7554b84d850682e504b341904906ac04e06a954a45a453714d855e5064baf9c48bae90058ab319a2e5629c5465d9577b37b9e2d46bcd4646b527f2c29779152c54a49f5447300944546ad65272749830178981083c20e46a4a732968a71628d67e952531b0169319466c05e46648a302188a1627cb12a7b561b054a14521bcaba21b4a6720caa3d0a5ca660a5543739796190d1c9320d147271c99435626cc2e50b489f927889d479c8f614791e55bdcec6582568ba72968a06496f5178c5e290d58973b19b75624d86a97d99e1623ceb258457733469771622cb22389a92d61ac8aa61a572f6c9972e6d855d31f487d657458878cca286144a00161bc0d67a4586b24ca671619c0d61a482d914acd1a14a58574a399960ec980d1beca8224c86f9271cca66ef46672648666a39a81d119d856186446311984622e7805238989c5618c52e9ea585ba8989cd615e562185584f29d8c16a9d432b0ad91360caa90559fcec63ac967d449c7de5b7454b1529125612c81624c9ce13b8cee25355847611854615a9769611d42214f93d9152c54a15d9421311d09a311567359c81c5610e03284989fa84e44eb13aa09160edff6956a26114ac19214a440f103a09160dd8368445647134964560dc7aa8384947a369285061c94606141f3036894a07c58273b595f95f2c94a6aa57777bd81e50eac3aa3af8eca6e1577306499d15d6c93aa0c573f9f5a6baa40572b3ad9b115b9cf2607d56af77189d1599caf63a2565f0b3a7724434d5766181c528ec97a2a780da0638d56)) (q (ReplayFast.packedGroup 6 0x39c41610480cf7d09bba3a79f55025c002018928604b8202a3a9be202e83de0ac8b7611e876e61d406311284160fa9ee5000c002838405b20c89cd000d28600080627318059018c0ce000405b1ed802311f81c9000c09a000805a81b400381ba13600880e62fa81c605880963598282000a36a892a01630081da43540032798c722ef8062077a8d61f1858a26a800213d85823ee8fb23e1908ea5e8d1e23d9fd9077cc721e281de88f91e680240632ef89e6890a00e028858a0da89aa8d58062a3583990a0c0963718d664a182828daa01613e84f10a0c06e04b96520e08bbe0a0a8d60e3854a13ea0120e48bfa31c8f7a3da8f0a4248fb643d991e91c8ed628b858d152c38204b965201b84f20e344f70769fad13cd966507893e258997a75b994d0e3cbbe02ba00e13e858a26a8062816825a03f428372982825d984fa804887680242832efa356803836a13e8589025d2860e0854a84d806e07e8dc635980960e3a8d613d82828dda24a13c883224344f713ba0910a0cbbea3581fa16289aa00080620e68282659439b8d9a24281696428fa8e368dc438f84c878a077a23e8d584ee0a0cb3e2d741df2ef836a230839a890409707e8dc65948d663db8b3e5d984f6077857e2f2836a0258f7a8daa376424884671441df4a1812e07ea8ea2cf806e0e080a601481de0a08ade8d041df4a1812e07ea8ea2cf838201b8f6e02980528f8879607187c284b8bfa0e3a49290da3ea6358e96077967e6b7438f01ba3d6aa7810281588320e3457f2b7a355025cbbe31c836a3de8f0a424809632e88c215fa3652fac0227a5428302e8382924863e90d83e60a0a5912d7d41e25a99952b7d1b24f598b25d948772118cbd039d28604b80e611f87b60339cc60be40cf1ed847e03347eb2f2806a1faa96248440e702680e51e2c09643490da915a4120da89aa88f800213ba979039e13600880e60859e95039c0224a180e60719eee01b82937b1849e7d940e781b847e3598022039829236f878a84c89e62ef858a21d49e713b84fa7f648770da9e9684988769c8a6f227647c72fe8c02891478b4a1847e0a4a13204b83822ef847e1e2836a26a80625d984fa79aa00a7e580ae21d87ce0a0a7211e2cc723de8f0a4248cba5d984fa804857f2fe8ea691c42932288292824857e805a35e78aa4b60da457f13b88a22ef858a0daa1250a4c8a24049f5a79a836a13e8f6a3ed8d1215f9f561ea9bba7d040e700892860e0854a0399e027d98292029812e1e2a5550a4c0227d980a61c58dbd039c02203982910e6c4ee16242934a18d660e0854a1f1816e0a4839a88f9ee621d890f718a6bd0a4cbbe31c92860e0854a11f812e0da8f7a3da8f0a3ed8cba0a49cfa7b9a5560c381de63547c704ba90ea3a80ba1e2c1be243830e0e098d60cda86a4018efeaa7454b2799bd5077e86a15240e7359802236f80e6077458b31c8f7a3da8f0a3ed8d51077c8a205b928604b83820779f5a88fa55622180a613ba6be1bf825aa1141df2ef8c7211f836a3de8f6a3c28fb632e81de0a4c4ee2d741df7b9888674a40e73db8dbd026c1760714023008809a22fa1ae8baa2ee31c8d4a039847e7579d6207740e72efa8f20a4409b02680e673181c61ed81df4a181cb04b82f9039c1c61ed80cf4a1812e1279dfe0be409b05d8021025cbbe5a54023008a0e281b81c6016c49e84c4023008847e0728d6602680ce8e0a36e8dea1ea2ef829207788520168f763dea43e5cc8f16424879a1eaa24e0398c428d3a3320258bf618f83e5033cd6611f858a879a1e28778ba62149c5246b90923ef80cd162cd6611f858a8daa3762148bb24c6a86e714458b11f8ade0a48f6a3ed80cf11f80ce15dc1de84a409b008847e0728dbe026a136359839b13b9765072e1ae8baa2ee8b981ca2ef8ade0a48e723dea2f2424991e20c884e2faa2dd026c47e008809a84d8d660e6a1e6805a37649590e64c6439b359839a8789fce2e98bfa4958fba3ed90c242c8c3e3a990f50e6cd662ef82923de8f6a4248fb6495a012660991e20c884e2faa009026e136359847e0088dbe81b809a8dd8bb22fe931a3de9092714a4fa20c884e8e18bea8d7409b824847e2b78e6e080928604b80ba02681b5033ceb2163409b15d83d694f97b1008e0e20e6809a03381c60278dc6359962e0f28f8a3c580221278c723d9a1de47988f21629fcd008e36a87981de01680e620c884a008a35d162c3ca9158fb213b81c61ed92861279cc687781de6f9996663b87c6162a6b68fd967d033c09e371847e033a2e286ba2ea8bb8d4e01682922ef8ade3dd8f7a39c900e3c58f0a8bc919a3e38bd28b78086008a46620c8b36039896a3a99b99033c09e35980ce8e0a36e87a81de01682923dd900e3c5919a039a36220c8021033c3ca13b8f829158f6a3ec8582077a1de0a4a369026c39a03392861e2a2e286ba2ea8bba21a026847e4289ff63e589828b7409b016a2e20a48f764038f16466a2de00888323db9ff6) (ReplayFast.packedGroup 6 0x35287c22d2429344d8669094db5a3ae9b4d027c00236f858a0008dbe37180068ba809e0948f328b780671818066813409f1f08dbe000858a0008dc6001809e181a04e0e484e603c89b69718f32043a2de285860a7c895be27ea2f1094c60681388728b780672ee806618285ee8bc82928b1409f36f8bda371a2ea8bb8c72352a2ce0d180f226da5c63cca2de2ee8c620438bf63039f2288684061a0862a0948f8242c9bde027847e39b8cb9027e2ee8868c020db809e3cca2de2ee87ca31c8082a26a26214183c63e0908a37484524978e128bc8e3a66a44533ac8ea66a2947203695b50d1cdbe2f68dc68baa2ee31c8d4a0de84e639b8e8e6f788a23958e5a11f816212da2de0d189ca8988bba31888f28f08bf630390d2886908e1418d1d0efc3be4b28ebe4cf4007000800616385520598d66114a6f20208176055860a07185be90a8b6611ca2ae7de8556a0494dd114cd66020817607185be0f2855611445531f08006163816605d855108dc23617a458f001800236f858b05d9bdd161c1c60da853a0bd4583474927115fd3da3ae93d115bd3ca4de80e251f454729189290daea5a52b94e502cca8a4d84007000800602c8546085965207e8dbe0208d660de8162052a6622cfa42a2d98bee3a584720da454702c80060008dbe3598546112854b971a6c6043436b22c80e666899963b499a502cc00600098f605880060008d6602c8dc60da85476ef8e9613ec6120cd436b319a6c611240b31c5888602c80a6043a5c609a8369001c002001805f020816290a8b6605881c60528472631400f60797b23b59819001c006000800e01784f27d884027b944f310c83fe891405f00080060038082359805e024a4222878dc62cd8449017c05e7b99f5a0fe9f42182860617b92d27db9e7a2f09f39017c3fe10aa24a88fa22e0178bba182860617ba25280fa2260a4c9fa39ca469003c082a268d6600380e65d993ba5d58dc636f88a25d189b69719c125d4844e0a4975d0e4c60a3a5400f359800e0e48dbe1828e964b8981d13bd4d23ae94dd112dc463a9a9590f2d4e25348ed253743930038bda18286063d388060e3ce964b89842602436379e92d27db9f5a27e9809003cd660038dbe4f5839235987aa1519f428cba22e8ca8ba60278ebe590400f04987c20034347264804ea61400f020a89a05e847e0038c22359837a48297b25e88dc622883465ee8e963a38e563838dee39690dea6197aa265979e17697a50d1d7b63b497ae26589b670497a65e783465ea400f35987aa7d0a3328cba22e8a18c7213b8c020f2800e3ac8ffa9158f0a32e8fb23308bba160893e8c8a4228c940070e38002020a89a359844a03980061828e960d88dbe13c941e0398d6607492d266944f379a8432804436300080820e38006182844aa268bda18188063d385ee0478b463a5836215a879a4df9d2e18f86b297184f25398eee53644f33b58ee10d8ce960d8863e1aca5c60ad84e30749e950adc77651d411f805a00a7e5a01e7ff8e722f04007020a89a11280e6359839a6f7800611f8786047a4263ec82b6161411f047842a8cca2863dfa0010adc4e27a5400760d8082112a89a039856e020a89a1128362371837a0209bdea268bda3038ca200182b5138c42aa5742b73039baa0f782b619643cf0f3993d0d8cc0e0399baa0f7940a0ada54e0d8990e59e874e80181d27d5444b35984e21828fca3a58f6e36f844a1ef84f1112c56a1e6844a53844f33598f6e36f946e150856d138cf6e0e6c39a7d8842a8ca439b10c842e7d0438f0008082a268d660e38dbe0e680e65d9439b0e6860a3f28e96607844a1e687be5ec444b8d48e728d2439b4f587c262997b10e3c0823599bde054838e5948dc664a93d6076c9be79a81da7a8438f6f780820018bdaa26837a3038ca20e39baa3038a72191a71d0e3c082a268d660e38f6e0a0438f020a89a3db80e60e343931f097b10e3c7aa928411f7c19f660479e690a4c7de7d642837d0a0028cb87fa8a140e75a684e2137a019025e2a27d8a3761fea011000e0e20008096039a06e0fa82827298ba10a0c41a127a375039c0960008292105a06d025c1c605d81c6025a06e35980024a1841a10483ea03982827f6a24688ba24aa35a23e0e38dc689081da2308162528438f085871622180b2043a5c60b9836b2729e2224a42834a1800235980e6104841a01b80ae7298dbe8dea0124929dfa8ca81ca8d988f607681620419d6e52d41cb02b806e08587f1039c412106806e04b81fa02980fea998f6e6f8a8ea8ca863e8f54097000809687a84167da409700080620338c0e3db809637180e6879a1de7b19fce260a1da2f58c59033c0ce7b1843287840cf10684167d840970008062359809607280ce8799ec67f38c7210c842a07484fa878a1c62288c0e6eea1da8758bba1e685863ed90b232e8e7293ba1ed033c002018841a10584120339f61072c0020188dbe0729ec610aa1c66ee81df3a7a1d5072cdbe0008062))) (q (q (ReplayFast.packedGroup 6 0x166ce8e3238af6369865a03e816e1668da21fc879610388b2a78a39d1fcd0be9bb9bbe36887f121de00688e85028a547f31e58346103983e1e687f248e83f68819fda142a23a0d587791fce19285e85027f3479b1e6838d03ed0be03e465b3048d3ea3e83dd017c0020178e968b6805e3a3a6ee000865a16587f207147fb203812692c817a01fa8451fcdcfe6314553154a369196c05e00087fa36e87f21668e8e396a6ee22d816e054865921cc8728789ec610da1c521cc8f210784227d848075d38eca5d8465b0ef87960d188060df8876196887123ce32a1099f4121cc34621c877622ee37a8a8851280448772b88aee1cb9d7278d80ae04182a2220a66521cc37e0ef80661de4807103858e16247fb000805e1fc8e8e3958e5a2bda6ee3a59bbe9e49cf236d859a22d81520d1858a06d87724bf833618087fa96f86691fed65229a8e2224694651fcce8e3958e5a9bb956e168821a07f8dba9e49cf216283451f2e1c637aa32d1f1e29687584928d2479b10283f687147976e790dd1e3c3da0f58b62007a429017c05e000915a130808236e821a896880e05e812690a8b620f7878b16282f51ddc7761099f6a79a85227d5477787a9fce148a1d51bbc3d60f6803270c44f713da24904ee1e2124a2a1017c13a01780f91a4c98e5a34673805866f7f384927f9405f000813a017859602fa0ba7eb851284d43cf7c19f6a1449e6902fc3ce3ac8eca667405f02f8dba086858e054816e165805e19b86721a0d54a82446731038a0d06dc67206da24e13fa2a919ce2968d3850688e466f0df865b6f880ba511458f74a8992a92438f891a17a108a22d06dc51a143a20504ec00212b9be642e812e61e8c9e02f8dba086a25a4338002086831a896821a021806e01f81b6272827a04e41b72c891da04ee39a103838d02fc58e16784e502dcc9e0e5813a06d80b602f891a95a81c1163c58e139859603e458f36d812e12ba25a203806e16390ce6f98c9e06d836a0bd866e14d865a80681d67da466f8909ee60759fd9196c51e7eb41b74c881b62468a6e95a458f12b85a1162c58a893a2061449fd9162c58a4a58506806458b8aa851e7f945876569412254996115de1da124a299154e29e124a1dd14de36e147a00d13de17a124a20513ace3639c9b25138c6fa6df44df06293990f1c3f27c84003000a0e1001c1d67fd400300083c600144db3af9819114c4520fa8402878445385e841a89143c73a58e8e323a6ee2519bbe13e43475469401003c1620714007001800247883c6020800e917a42a1148162160844a1f087be2cf860642d86a20d1a5ae0a08a110f1d286340a4fe0588c060f1854a03393e9114cd7e362a3750f1c44a0bd854e0da439b90aa41a0e4cb622d9a3ce34f436f0db82b62ce83cd0dbc1c63b285350d8cb2667640fb63181c5019e4e261f405f03e93463ac84d9003c4b63404007001a7ae05d81661614007001805e01980060038001025e12e100a091003c00e3738346a62809615282f60458281025c0820de809694989962918a4e1f087be01390b6032a3e20e84097a62836a0bd80960749fad0d1e5820c383a21f0400f3018d9e003a6c60da82f615083460769e36a6282830a09fe61359fd90d1cbda36780821f086ae8e7860a1818f4e20185760d84283137954d047dc3e7069c21025de6a1379f05019c4e600080062cc800e373899603c8d42000800e139a5c60438f32a6280660a080961ac860a18185ee047a6ce1de8efa1e698468d18e368d44283020804e0dea91a049a5820c3a5269388336292a3ae18185fa19a8771019c31a01981c20e880970e6828202587aa39097b5019c4e6971a52a1ac839a60d97ba3a997b5003cc062f68c61001c0024a1812e00380063258b1e9498a3e9ed87be22e847240198f1001d2860038c9601987c20d18dce0dba86a0bda5821ef90b6001436f04b8d390d1d28604b8d3a3678c064a18c9600380660da87c20e0a86a0c6836e0d18c523d7a98639989ea05a891613da1290dbcd9e15da5ae0b99e950d1c36a04385767a5406704b816211c400f139a5c600386b22cca6f24a18c9601993ce30e8dce2658d3d027c4e27eb40677868b3297180f20438b1e04b83822cf8996013a936019862209d9136014a52628f8a4629280ca19c956aa5140671758d39003c4e69bc928604b8c960038dce26588baa4d809e04b86261868332097982e9498a4a29391ea19b8065027cc3a34f40671bb8de617a400f3678b3d001c4ea7eb40030d18002001809e019836e40ea2ea8bb8d4a00398a90d1c066027800600083460dbce962fb808205da4290d1c3468ba406702780068baa2ee3528002019a2e60f1a5c600383928b387c23908452606400f9719f528bc878e003836e114ce426b6869258243c78baa9b60d183921f0436f182a2cd0d1e2ee3528449019c09e019a6c63194067001809e0008bda8bb8c5a303a21a8ba9bde12da2621418346181806618288068b743478baa2ee) (ReplayFast.packedGroup 6 0x1c1da0019f2115dc87218f877514dc6aa75c444b1129e95075dfae075a129112d2a684b43c75088eba506439b0369e95001c0068b8409f027a0e10a0c28254f439349e84020ff9f610a5c0620f1a1ad087cec264c420f1a080bd077da9a3ae9aa103ed4723ae9469030d7663b09761017c05e112408f582960e3b495fd017ceb6a678eaa6e84003000808e059817601785a902de5ae501408f0178002023915a130a2da16a8e9608680b6112408f03e808e0778c12017821e0458c123e891e24fa8c5a1a88871023c20e000808e086805e2748b2227681de03e85aa054816e15d96ae5748aea2bd8e8e0a580c214d42970df872e75c9e36220829662240c34fa80c221ca4aa1dd40c33039c926ea887e93b80c261386461958619083c05e03e820e304821e0e4420f000808e086805e07780fa16a815215d95d2170408f03e805e02386ee000805e03e81de02386723e6821207f8399023c08e02d8f6e083467301780fa19c86ef304821e112467359480fa07785c30df805e00085aa054816e15d839a1cb80ae75c81062ae825a1aa91360bc439b017839a11245776f8a53ea3a439b0178002170839a05785231dd87ae21c439b0df8c0e47d438f084806e773421f3a38c8e34b420f3018d3634b91e2324a67a31741b78a1a32e124a1c503ec1de017800206d852215d8536086838e16a821e12b80fa083839a13f40fb03e819915dc52202380b601791e291745531548ee63b394d9154e9ae535453714da89666645373b994810e6c7ae0e6452306d839301784490e3c5aa12b852106dc00201781de3a38e5a06d85363a59bbe9bb88b62bd8ae22bb83924ff855296f838d154c05e000821e9e4a45e03e4537023a46202d41b7000a6ee3a38e5a22d8af62b88aee3a581de01781b6170839308689d2276881e16a8522054816e21fa79296da4ee9b9a45e30283925ab41b7000a6ee3a38e5a22d81b6058930106dc0029bb8e8e39688b6077805e17081b6148c5aa054816e148a9f613f840e02980fe8f5a555148c7ae0e3819906dcaf69e485aa319a45e9cb81b616287aea92839b0478199077c05e07780010e4c36293342bb25e919d077c5a605885b1047c11e598a22d047c11e0fc94c6871411f7b183ee7d040fb03e8d4a879a24a0fc9f6503ee24e87a83f27da40b702da36a35ba36502dcd7a361a375023c08e8db8d4a8da408f3588d7a8e0405f017817602389a602d80fa0ae9bde9068dba045889503ec0b6017808e2698916055816605d8d0265184723279be61bb90a22d98b861fd876238482f60da811e0be9e06707852277740b7017808e269817605c80b66f7a41a90a839236e40b7017808e269891605d81c605581660aea78a651847232780b636e8b662e187f623b8e1221e82f60da811e25185360759c1e0be408f00089160178156059817205d808e77381de6f7878e4f9a2da906a42a94fa3ce2d88b66776a8ea34f8e960da82f60f384de802a01280780fa80541df0178002245808e05d839a0779be61bb8762175a7c1077c17605581c605c8166773894604e81de3698c123e8a91a15483de94f867221481d615d940e51f81964e7457722ba8f9077c13a36e898a238887615d867221384f621c84261eb81de87a44f75d497c206493c10e6c05e05d8156071817205980020239dce251837e36d8c0e3db900247d839a75084710e6c55219c81d60da408f017817205d808e0e6800202390be0aec05e028c1764c0408f0008916017816605c817602380a26f7a41a90a8dba0bda3ce2d98b6a00488da42e858a06d81c21d9830e39a8b0273d9c661419e05028c0020178916023817607181560598d420288dba23882ba0439d2a1e2a5b26f942bb22f89460ae879a0be9cfa7329dea13d9df91e6dcf67319de677d84f721387e9028c176071816605c8d4236d80a20438e863279be623baa3620240a305d81c6055816605c8e8611c8c9e6f9987a02d8c6e23b831a20291da73e9bb67829df24799c21023c17607181560598d426518e966efa2da0238dba23882ba0439d2a0cd82e60e380a10aec8be10382ba251408f3a5a5362bd9bbe36d88ee0238335028c17607199461e6867202884f51e6c1760718d4294da53a6518e5a1f2813a13d858a39087f259042bb04e84f615d87f22ff884e0ae438f0e3879a8ca83ee87849476f69bd60be8659245c05e000817605985a1243e1c60fca22d23dd3c65ef80da547453714da2411ddc7768dea012148a34523cc44e638936521dc0ba4c1457715da35d13ac4ea8d688527d644ff13f8875142e96a13ac8462129f6103ec84e13a405f000805e142859603e450b000850a01747f32e98bb2879413b04ea375166e36687784267d7451781ba0920fda12d142c4e63a5a2da16644ff1429fda13f9fe5142c516142a205166ce8e2b88aee9bb859a16785962038056165859e071a89e369855236881c61fe867220387f201b98de03f47f3103857e075865b7b19f661249f05)) (q (ReplayFast.packedGroup 6 0x3a98eb66d745b328da59516bc0da9f1450b16b850a3aa961116bc50a58243cf0f39715166d4fe3b59501163cebe62345873ad9a890dbcd423aa836d07cc18e15d8f1a07c457b6b89aba54396d515de6fa3a7a991061d01e06145373aa9715144ceb6565450b3a98eb658344eb5398eaa537444b5c58eaa5c7440f3a98eb66de43cf3a997190e3ce1634c436f6b88eb66b741172c581150d4c17a9a58126296987d007c01e00f99ed007d9ee13c801e00e80a601942b70c091210acc74e1d296790a5c0e20d4420b7a2a0f2109a065081ce1a99241d725e80da16b9f2906fc2b21dc413f7a2a0ea213a0f1045cb1a55d40e70029ea9018c06203580de572406352380e24e24007a6f952d000c00200181d6039820601885a20db85b1018c06207580e60019e363069d72000811608181be36c813d06fc06200181d6039820678d8c1a75c811606f813f94f81c2a3a813e24641bf018800607580e6081805e00085aa33aa9f602e9d720829e3625c8f6e27489da220988a1a881bd082c2b20a89d8203f41bf77d9cc61089db9039c0e6001800210381d5039c00600081d601880ba039820a1678d9a36c85966209be22d88b763068cfe91481c206f82b21daa3d1082c05e039c00600081d6082859e33680e5082c2b600180623db844aa7d41d701880060a580ba724a91a0758dca082858d075c06200181d6a6d4297018800602e9c920a5800245487c90a5c06200181d71f08fca1ef40e733787f901ec4ea0a5400701e84e600180620399d7293d800225c807a02b83ce01782f65fc8596075857a43386d203f41d702b9c92045851222e8536108988501ec06200180ae0f380020399e3675c9c9230681d63368cde36c85a21cb838e9798aba01e41d703980020f39659039c06200183ce0009e3630480e614d87c1039c6ee0d140070f3800203980060da805e36c81d5001c00203980061bb82f50f1cb621e2400703983ce018800230480063669659001cc7e34b836a3658005039c3ce018800218d8cda33780e636b8d9a1688db270b915220383de0f5a53e306892626b88960f1858615d87761fb850a803458736b8db2225974616684ea1e685850f1c57e15d83c51f2c0ce1e540e700086363378cda0f3806270b91522039c920f780ce30480e65d146370f38002596800201885c218da9f51bbdc2e0394643190886918dd15203345230a694d10f3c062000915218d821270ba4d21488d9a167834614488ba0f384261e54523000806218d821293484ca45485a61bba9f6148966d18dc00245486361fa9c2e03987ca37282160338806173a4bd1f2c06218d800236a8c0e1f247f31e585ce5fc47eb0008636365806230487cb78d822118dc00270b806245a8636039966d1e6d94a24d99411e2cb7633f451387a9fce144a1911dde36280285128a646ef31fa4dd19cceba6a246370df8c7e30491e22de8b9d154ccda9a5451724f896a6ab40c305980c10e4c4be154431f7379b166d389326db42978d99f5e213a3550a0dae66394063000806272e8282a7d831e45482950c7e9b631f831e1648d3634b882a33888aea2c431fa7d9cba16a84c61454283000828233780623648d9a5fc8096838428300082821bb80020188d9a0719c2e59542830ad80620008d9236683925fc831e173800233680623648d9a0e481c636587fa70b828218d97625d5896a4ee431f000831e0dbccde139431f0c780020188d963648d9a59286720db86ef2f997dd0dbc1c6350a27218d812607e806e9f3817a0db88be23aa21a86ba2de21187e919cc06219c80011a0da163a246733668d920e487950c7c00245486710a9c2a60c746730009c2e00080623648d9a0a58282201458b3b49225077c1de3af8eca6d444f300ca79503ec0fa3af84f115ec76211b455304ba5c9018c00270b806113cceca535445313381269ac43930e4a21a0e484510f2c5520f2445313c9ee5076c1da7c842b74548001057e82a5804063000915201840c30588cf902fc2b6087406302f867203080be01885ce16240c315e80be1a080c211480c2554854e057468302f857a00086820718cde5fc46835d1857e14e845115ec0be018857a16786731a080c115ec0be018857a06685a915ec06202f800215e858b1a0a4bd15ec59633687fa162974502fc0be1a0966d13bcebaa0f42b73b084ed087e826535420f055825a9c340bf19caa6681b4063a6d879608380620ad821e02f81fa0a042b7083821e02f845214f85420ad4453886a262141a2ed087c002083821e0a083450a5c452886a8ae8b940630a58062886421f3368cde071812608781fa972421f0a58cd285e420f0838682087420f00086ee083877615e440f132840d1ddccde103c1fe168420f0008dae1bb840e08185a2337820d1bbc58a1bb821f2d28ec608746ef20186730008dae14541d70759e95195cbda932464712d9be5170cc0ea2840e7039983914dc0ae14da64d033c0ce86b9f22109a2e5076e2de213a2e5) (ReplayFast.packedGroup 6 0x2d2c0629fe8b49251c9464df4b4b62b9a3129bd59a1cf8a6d2c8d4de606960a69aa3f26e34947529948e25199f92b7da322999a4129bd52e4e285724fb80623198ade57247f753596026e19812698a3f25c3473b05883ca1ab873a29b928e9498b3e9b1854a3b38bc662699ce5e09266561473b0f286ae03d8b221fd97125ad93b258f971a540a5262cf854a035857230b8bc67cb87ae1ce9f751fdcece4ea96fe5c2963653e80d637c8b3e9b1892e31a96da1fd81765ba4b2319d80f61ab850a2d28ba205d8b212e8d4e26e49a6e8fc981d2c8c6ae0f2850a2c898164f7a5262cfa6c61528bc6626a5aa5f54b231ab83ca14280f619d8c2e2e88b226e24ba39498b3e9b1854a2f1a722912a90a49b94912c8cb228fc94d92d2cece1ab83ca05d8b4a60398025f8a6c61528b7b4fe8a665f34b4b3b386ae0f2850a2d29b824dfa5262cfa6c615280d62f192926c34b4b3b386ae0f2850a03d867637c8b4a2cfa6c6152892e2d780d67ac9e967f582ad2d7d4a25228c3603887f52d2cb228fc94d12d1c0de1fd43cb1ab80f62d18162a668b2a210aa1620183d60f2808e04caa19023cb2a3d586963cf90960b38b2e25f808d2d1c6ae03d86760588b2aa858ed220183d63b9808e0f292a28fc9b912ceceb66984b232c89a61207e75e2074b273a997952c8ea0e6994b174dc937a17693752b8cc326544adf30c9f761eb9f2d29ccd2624a473b1ce968d29acea65604a2f3a9945127ae22239da219276e6ea0a29e411d4e7ee69846ff3a99a61082c20a27a9e7e10ca07903dc0f61bf8a2e1d898529bb860250d46ff95780f50a5c2964e2415f13b815d174e02a100a0350b2d52e3ad95290a5ceb64e140f703d8dfa03d867605885d20a582ca58f93de4faa6c6971a7b65f5953253b97fd0b2c31a0cd824219d86fe0b28ea658e42cb0a28ea64f6976a9d68f563cf82ca3aaa9be2cc98191bfe5c63a9952d174c31a0cd87ae12b84d317c86f10a5c0f61348296174a6f25c145d329c829603d816213486ae05d831a0cd82421749d0a4df99921d499e90a5c0f605884d21ab81760c6833609085d219d8a722a282964ec96a25a380d60a3910e9dc82d50a5c28a1bfa6c60a59492655875267346ff67594aa1d4996d174d38e57796129b1a6f2573a62e57e44d313485d229c8162742937e3a99702663875267945d3134a5b2742a441134ca721748a8a0af8b1603d831a0cd824205d81622c786761818ea69ef86fe2cca7b6949854a2cf87be0188a3e0b5956a3ce84d23128daa2818e7603346ff0f38eaa4a394de1d499a1174c0f605d816296c81aa1428b329ed8ea601895da572968a1be95e50d8df2239d9f35042c10a4ea42af39e9ea906ac9da4e3410b3ad93ad03dca6a94f87660aba56a72a81aaa77836205b8b6e2e4804e486928a46e933e1bf80f6384810a0ec917a17480d67be4a731d887bd29ac16206a8a2e1d897f22b7aa6229a8a720bd4adf1abaa5d29cc36a3a9875267c4a6f27999f128be5ae17c8a2e1bc4a6b66799f61d494d928bc4ae1ef458b4689b5d0a1c28a29c41ab19d8a2e05da56a0a1858a29a836206a91964c48a7248b4a6b72a91ce0d8458b29a8a2e95a828605d86760d881aa1628a6e29c8ed21124a6f3a9918d29aca2e72a8adea1a436305ba56a29b8a5a293a56e1d9a502054836128bca2e1d8805e16587bd28bc6763ab8a6a28b96a25e0828a05d99d629c816250f4a732c28a7128bca6a3ab8a2e5a3963e4438fde3d18fc205893b128bc1620da82f628b97f12b7c5963b6a9a129cc96a4274a6b1aba9a9290c5960174a2f2a58a0f73091460b349eb082841a1059ea5279c3d6a7f444b3ab9b610f3c3ce3ad8449276cea64e249cb471916926fcc36a2e403700d929d26aceba3b09715262cebaa844983530a3de47549770e1a5e9201c9763b4880525dd82a69c43d74a38eda0f549733ae943924ecb2a9fb8eae69c472b3ab872909cc2720bb893a00d8de25f78b6a17aa769251dd92445493b0bc8aba041802601d8de124dcd468c0491b0e18b720de8b963848619245cec24a343673b08365242ceba6df48e32648895231d10e4a343a72d983a633598f122ed4264f7910e50f487b4689a451feca421fe47f72c48d211fbc9321fb47f324e87f51ddc93e1dd46d31fca9f50c7c9321b442071a382050a0c2820c742bb07382b9114c20211441fb07e98e921dc8ea32a44630e0846108ec62a08e4757055961914ac75614a43d73b99a010d9ceba69a42af6f883d60ab836521cc95a51645271498fae242486b2299395207d13a65d472b3ae9a010acc72a0ac41bf61f81bea53480b25d896a69d48073b99a6d1feca3e0be9cfe7c647f7159818e22a81ee40d8f1a2b09c5515eda8e51d857a56e47ef1f78a822058bad1b4c7de2c486d11faced657647cb9cd99751e6c8aa205893241a9026231478b2a090fd1ddc18ea648f1aa60476b3aa9b1d1cbc9329ca90268f646ef5bd95b51b4c81644a4637)))) (q (q (q (ReplayFast.packedGroup 6 0x10e8e950d8c21e02383669718a1e2cfa6c6066817624ba722319810e0a5869e61b83624df436708780be112808e06687ba1c8966e062836605784eb94c8afe76c436713a90c60d9439f2cfa6c627342cf319894653742970438c660a5839e3ad82cd13ac3ca0c08a91131c4ca3a544b324599f1112c21e9bb808e13287c110fceb64ea443b13182b90f5e61e8ed42bb95ea4b90a1d1de0ae421f0238286911821e06aa5c69b1819a152850a319986e035869e7a99ba60b5cc326c9421f02382d60a1a44694f83ce08781aa9718b3e1f0819a1ee818a142892e14b80d61c8833f75fa98d0aec2ba6c589626d342b76979b6e0ad9b4d0b5c08e0a1a4460b5928e0cf82be9b1819a1528c660f599ca01898ad0f5cece1a78c2e66b9f490b5c08e0a182d60cf819a152868661b43a706397590e7d60a01883a50cfc08e0a1a44697185090b5c08e91181a90b2c08e911428729080f5094d8d211e421f3a984b1081c90e7d041aba0484e9066c19a03d410b21b8c6503dc7c2023c162023810a0c380f6337a5be3a540f7023810aa11824205b815205da53e03d867606a86aea77860e17c86063a584ca61c87be1c880ea081a5262cfa6c61528a4e2f189ce61f89126f890ea0b2821e09482864f6a9be1539e890a1d416153a27e4468506455425348792224d5421f48092064d54207210815e08798b2a7d820669899f24cf933a0ec80666f89119081c0d69f4828e0ec82d69dc820506ac10a023a84603d8b2a18385f23a584ca61c87be03a8252000828606a83650a1c542a7d42532ca80bd042c10a023a8223378e96396859603d860a63c424b26aaa1d042c6ae023817609282529bca5262cf8ab22f1854a1ff8c6a042939a7df91263ad95ee5ba87de5bf4253092aa1e26a824b05d86ae03d824a094a6f29498b3e29e8ab22f1854a0a1833e066839e3ad8ba254b439f6008b7a5f8433f02387fe19d839e018833e6d69b8e2999b1d0cfc3a60cf9ea60628ae10e9d5da57d95ca30c99f90e7ceb627682cf57595f257180de30d99f90a1c28625b97910a1c2863ad82cd0a1d5966949a3e68b80d62994253a7d86ae09280f604c825202386760a196021d3828a9ba80d61978f566e18f3e0b68a7a28642871ab824a03d8132094830214d815d094c17619da9f60948ec258282866d642533b984ee0a18251092c6ae02380be9bca5262cf81764df8ab22f1892e15287fe532824a0d8d4ca3ad93865288b5e5228e3603899f9092d4de018894506ae86283641330d98b3a697408f058808e112817694f80f606a8132608979a5e097ea394976e3ae98169ed8b325ff966a5f5413306a844a94f80f6023859605d86ae05ba9de11f83a691981320929b625849a0266a94e6468910e6e88fde9ed8b323c39b7e5dc9b25092e53e385824a675990a394874a1ca99f69ed8b3267788fe673424b94f8e161aba9de3ae8e520d883d6035824a949854a1ef8a4e03a987e0ec85421d1424b0358aa20a386761e1999e6e283b2150910e0008fde3f68f463e482d610f843a0928c260e743d7536942622ea7b63f594be44f99750d8d57aa9795de9ed8b3257a966a573413394f9456567992204c80d61509a662cc854a68d9f2506ac44a94f80f6023859605d86fe06a8f723938ea65da97e63ab98129ed8b325fe966a5f441ab0238596112817694f86ae0c383d606a852a45c8ea667c943a15280d6150836114ac0f6023859611281761ab86fe0f581aa393a9de0c38676a1487be03a83b23a9875203585421d69b526e18002387910e39d8fd23f68fd63128f923ea913e475843e14a8ea26c68c226dc8d06929475b152836396f83611d4c36a529a7b62cc94ba59a948d1d1dbe27b741ab94f81aa29aa53e0c3aa5e94987be96f8a4e03a987e0ec85426f889e90f5e53e2ca836a3b483d51bfe53e1ab830e8ec86fe152a5be1ef8a122c98a2e03585420d846ff24e86fd1cec93a1d4458b0a2893ea64a80e3cd8a220b645371a8875a0f2444b02385961ef86a203d87810f5e9aa1ca91a211243cb0a29cea45183410b3da560188add04cd9be567887a515408f023830e017833605886064faa5c694fa5269b18a4e8eb987e1eb9be2a5b408f1a8816214d83ca02383d69bc99f1023c3ca9bc8536a8180f61ab8536162a7e20f286760239ba269c94e695181320908f561a58f3e425a596943972d023c0f61ab853616286761ce830204c8f563cf808e53598120b38a263c09999023c1322a58b0ea85808ea6b473b2019a61162d2ea584453705883ca9bc89e60f2a6f2162aa0a16285360a380f61ce8ece534980e78c9a5d1cec28e5369e4a699458b14d8176a858ed23b9858a53845371ab8536a12960514dced2a0b43cb058873a1ab80f619d85360f298225c79a725399b968fc961114dc0f619d943a56099e666e977e5a7865e1d199050f2c73a0f286ae03d86769f887f614d80f619d8b222cfa5262f18a7a152a6c603d867629b8b4a0668ba3a6faa39) (ReplayFast.packedGroup 6 0x6c820203c8b1e96e806a112a5262cf8a3e266a6b63ad95da6cd96ee690828a4969969112e80206181b23aa8449061c1b23ad81b212c818601a81c632c84c640f901a1f78a82257a5ba8fb8b4e57997fa30c80e221844c740a9509061c1b212c84c696ea6f257d8b4e6daa3ee601818641044b306ca3f69bc972a06c8eb603c84b28fd84cb1da9b2512cc1b2080a3f6a0080f22c7806a071a5262cf8a3e24b899a9ad84c66c19af668c96de32c8e520c084b1131ceb606c44b32c489de09b41b3080a3f6a0080f29bc8b1e96e806a13181b25b69b0e5719b1e6bc828a2778a8a3858b1222a8ea69499b2228fa6b668b874e39483022b688564208f6244e88f906cc4c6080a6f28fda8029c880f22c7a5ba01a84ca5829b5a5c59b8e2a78b1222a87de27781b29498a3e606a6b60389a6a5c88e520c0a63106cdb5a24c9b8e01a81c633e9ba612c8cb606ca59e3ff44cb13290ca14844cb9bc80f2a0084ca13a84c66d787ee34699a5148c06a071a6f203ca80213284ea131811637c8636141c8aa47587de32da60513acea66e444cb03c806aa008b1e9498a3e9ada3f63198b3e24ba6f2071815a086956e1f085be282a2723298c36a388e369d09801080e5262cf8a4e080987d131c0f2a0084c62d39b329bc9b661f79b7696e95e28fda7222cf8c665fd80e230d82167df44c78fd8b4e6c044b36e99b5a6e387de32da35d112ceb66d8432fa3791e20cb92750b5c2d66e98c366c842d730b82d510fcb72a45443b7aea16e101a18d0f4c4a60f49f4e0fb9ef10f4c41e0fca2350efdec27d0848e1299f0270ba2650ecc3b287d848e8af43b31298496867436726f9a3230c9a690d8c6de186433f01aa7750c9c15605c82f300ba4e28eb42cf56496050a6c2ce0a682f224f89526d342f314882cf74882ce253895652742cf748949625f9b2d0a6db6e0a6896a6cc42cb94985460e741b36e9870e0c69a69054ce5e6f340b705481c5013c28aa63833e3d587aa988404b3979cfd00fc6ae01aa532776826a2bf806e02da42a454972500bc03e012802e4d6404b01285e600bca1e00b403f39b803e179804b493802d00fc02e2e28b922e68b7e2db803e4d4924e43b403f012914900bc02e0b3803e3b7855900fc2ce00b803e3f1935900bc1b20138b4e00f802e4b7806a06c82ca9ebaa2d0b2c02e00f92de01a81b22e28b6e33c912ea8b402f00b82f20b382ca3b3806a07182ca32b8b8a2db803e33c81b201387ce2df83262669c2a315900a4be432706c912e01aaa2d0bcc02e49892d90b3c1b2012e7b6013402f00b81b20bc803e2e28b6e0b3804a01a8cf244b42f39eb804b3a9930d00bc1b22e48b6e00f8e12013802e1f58b8a1f488be01289960b3806a0718cfe5708cb690a9d590b3cea64b6404b01283264b6404b2db803e22f8b8a33b8b92384804e00b87d61f4804a01a81c648ca38611ca2c2121a312a2c81790b2c03e429935106cc03e06c8eae179935906cc03e179933d040c6a217a403f00f804e9ed83be00f90fa00b804a01a85ce05e403f00f81024d4930a4a081b201341032df8b9a2e48b6e2e290ee013810206c930e3ba92b9040c04e2d3802e012806a2cf898605e403f013802e2e28b922e6804a2df8b6e22f82ca43b9d023158b4e9718ec600f806a05e403f00b803e04087ce4b692c24ad91a64598c2a1f78e010b2c2ca01393364ca9d024bb87de2db8b7e31593522a1804e1f3802e00f8b4e971917e04091be25880da7df8e36390a8aa41890664088f1216c86610b2cb8a2e48b9a2df8b6e2ca90ee3ae93510a5c8467dd42871e9800109ec27a59d8736643427b1d787325a9424b09f8aae5ce86ae45ba87a1f382f218c9d0508ec696a63421f09ea49e722419b14b819a07840c70318641081c2068bea306353a309081c20635c8d5a8c3420724da2fd078dc0a35a8d828e9419b3578d8e8e841771259fc9057c15e12684a683d415f81984a281f40f783784327a4406b01a859203d408f556939901cc286259948653d94d101ac08e911821e057a5c601a808e28787c22cfa5269b1852e06687ba05d892e293a7220438c66018839e0b3807294f80ea61f8296130817e6f8891207a9a4e3c68d0e3f388c501cc21e057808e1f084c63828e069b18c66971810e9498a4e2928a4605b81522cf844a01c89ca7869d3201483d60f480ca9608c1d057c08e911806a02380be078a53e59b819a08184b20ec823a05741e309280be02387c206687ba14b872259b818a081815ea6380d63d68f26078420713a821d01cc08e990406b0b2821e39b808e11f87860d88a1e01aa5c62cfa5269b187c206687ba05d8a4e9c88c6604382961a7807294f80ea61f84ca1309be2645a2666938206352871e4a38ff60ec8f0a43da23101cc69e61b843d01ac21e28783621128e6e023847e1e1800202f824a1c7a53e05da8463fb87c2066816e0d984ca130a1fe09aa412057869e035806a03fa39e416406b7b09f467d3806a01c4367)) (q (ReplayFast.packedGroup 6 0x60c33a6e9876a6dd94ee61781f105ee526293a5c6142a6f22cfa6c606c806a071801e8eb987e95aa3ba03a99160cb817a6e99b226de838e69b417b3a99a6a1da9b761c380da55740d30428b1e01aa52628f82fe2cf892e9b1a5c6071822e0d380d25719a2e9ba8f5a3c99e1665340d3042834e08b8b1e01aa52628f82fe9bca5c603495f26e39a522769801034c10a0d3822e2c7806a9498a3e0bf8b3e24ba5c639b878605e960a3bc934a4d3828a036914e69aa6ea3d58f5a3cf8f2644180d2091818207942ffaa6a6b505ec34e08b8b3e24ba52628f81b201a8b1e0d4869605e828a54383420bf8ad20c0833609d82421ec91063978f3a692989e2619a3d05ec1b208b834e0d4855a44ca52629e8b3e971840e385906240c854e2cf892e9498a4628fa5c601a8b1e22f87de0e7a6b60d788ca14483362b3874e01f8ea205ea6d6412455b5d086962cf892e9718ac22af8b120d095d6261a74657843432cf892e0a280da0d087221ee87be19d852e96596e63d043530d3822e2cf892e9498a7a4058f360d48b12153828a036910696589f6903454f0d3a52628f8b3e9718b1e5758986aa695e2144838e55c4353415a52629e8b3e9718352103c40e37b8e969598336239824228095d5103d1d628195d609098be0cd43534158f363c690162cf892e9498a7a0a280da965867638e8e421f089fe217852e1d6434f08b8b3e24ba52629e8a3e9b1a6f297181b201a8b1e4e194de4df948a385828a27783529ad94a25138b121f78e520c0874e0d390264158a0274591d50d3c69644c907e0d38ea2229817e34182c90d4c9de0a28e162c78986aa694b6513881641c8f569ba422f9498a4e9b18b3e9bca5c606c806a0d49386537937e52293aa385a84608ba3ba090828e1a388e654188390d4cb3e24ba526293a6c69bca5c606c806a07183528eea7225ba94fa47b97165bf96da1f780da0d78336083a67e0909f0e7d69ce61258e369d0435f6ef977a95943539498a4e28fa6c62cfa5c62c78986aa6835e582851257194fa57883528eb435f2c7a52628faa9a2cf898629e8a4e9b1a6f20d797166e39b1e6dd9a6a08ba3ae27788160a38e1e1f280e90d7cb1e9498a3eaa68b3e261892e29e8a4e2928a469b181b201a81c60d7822e8eb830e61f8e161a388e623680ea47a817e6458e96a1d946614e8e5a37b8e0a02e85e63078c22391911244791323c981ea0369b0265d9a2d0d7cb1e9498a3eaa68b3e261a6c65b696f25ac838e5a143530e380e90cec40e543a815069d60e0369b21042c05e1d2810a01a81c64cc820e6e6833a69781a6a3495fe1ee87be1a88062603928e1d082b65c289da53482126659856111a20a8659f0a17084268ad42b7153a845069c2b63968afe2bd87226e6874a042806a0ce9a5e2879b822a19b4e2c48e523858336090807e069a6d61d49dc634191e23a88cf644e9ed63a541a71d2810a01a833a69782b62bfa53257f8af66e693320838592156970a0d783521d2806a071821a1eb81a6665980e6db84461a7a9410adc74a042806a071833a6979b9a4cc820e3a38e8a33885b232182b6164855a5c2835e18c821a1eb81a66659d4a6db84460658ac518cd3321d2833a0ad85920d4435f07f8353a4487810adc74a0428e8e01a833a6978e8a4cc8ce216c8c862f7a6f66d38a1e6e08b1239494d22038352a1183365c2852201b9dda57f82b67609dc50d4d4d21d2806a01f826a184a6d657f816a77183520ad97090ced3321d2806a042820e0c6a55e5a0860296b420f55ba6ee9578ce22358c8a2f784b1042c74a0d786ae1d7933209a9dda94c820e74d9d3a02b80aa2b9810a018833a603435f1d7874a01a81c64cc835e697873e16481720558326534859618c80ea4428d366db844614e8d1a89e473f5c2835e69795fe1d28a1e6e087aa19d86a2603928e1cf865e05994d11eac75e1f087490d7d5fe1d7874a01a81c6397835e0c6a7520599b9a5c2928e534a5c21a3999614e818a7559ff24ed81c11d7c74a01a816616a475b20f883607d47536659b6e34d8d1a5349b6e274829a808474b6b38786a6d420f05c820d0c8c3220144483719874a1218482731474b757848e72d46d318186d1093e23a7d5a33e8d1824e8d241030c68312040474701f8332237a695018c06a01886121b447334da9512037958d018d1523a540070188005144c512566472b1848bee5f782ed1c7c216a9581791b4c3364549bd22fba61915fc6d215f415f057a13281b849e83846ffa6aaa5d112c166112402f00b9ced0f5c02e0f5466700ba891083c02e083429300b8291019c02e019446300b8461190c02e199432b00b832918dc02e559463300b9355179c02e4cb45bf00ba61116cc02ea07459700ba4e1164c02e4e8455b00b9d95153c02eaa7414f00b814d151c02e744453700b89d5098c02e098452b00ba61d096c02e096452300ba3e113ac02e39944b300b8b9d014c02e014444b0618ea63ae9b55061c4b2a008186) (ReplayFast.packedGroup 6 0x16bc2da16387363af8eb22cc80f29eb94e66c99b622a780da258953a013835a6df458f971858e0b687363afa5c603ca7ae4e295da16b87769ed95e516bcebe03ca5c64e28b32572a7ae57691c20b685aa25092be2bd8e5a5668e965cf95e6265a8e616c44b74df93761f793710b6cebe03c801a97194fe12d8a1e0b68ebe03c801a5c044b73af8eb203c801a5c742db3af8eb203c801a5c789f216f8ebe2cc80f2006a5c69eb87fe0b693ae036855e1a689621f785ae3c893261e884b67d6469b9eb96ed0b6cebe03c801a4eb92be3a58dee2cca7ae27c87fe16f8a9e3af80f2006a5c603696ee25887de475906241990223c4885a28d82da1e8810e7d645bf3af8b3203c801a5b7439b16f852a3a3435b05f818a05e43075a294ba4eb8196508417b265a7ae03c8b362d08a4624788062bd96663a38dee329817a3af996905ecebe6549422644998d02cc0da1a69775006c01a07a8ebe02c401b9eba84601fa526293987e1f4817e2cca5c60078b3e24b8a7a9eda6f207a80b209083063ac801a0d694a64e294ba460918a1f7817a6128ffe640a73e37590ad0d6c35a57680da0e681e61e89ef5006e7ae2cc81ea02ca7b63aca6f2971a526293987e05f8306277a84601f87d22cf892e29e82423509af652392f24bd9b066c98b1222a92be25085aa3a5801a68c435b28090565d0986a579830b0368a650c1d37e57d9b1255d98926da41eb9eb806a774874902ccb3206981ea6a2a7ae6a8a5c69eda6f256d9ab602c9ac507acea60c18e160c281a6a11807e2cc830e9eba526971a7b69bc8a4e29e886e56b95766aa9a7e61f835a036881622a817e1f4872224092be16a90424139046392901e3ca914221781ea3a88c22618430b9bc9ac90c1ca8627781a6a11807e0908b329eb8d4221e9a766a392b24ab8b12949a7b62cf8a4e69e892e61f88aa05f87d24af894216a8e96681801b3928dee9f7a73e97c90561f987e25d0a72a9f9a8320c1830a2068d1600690e232e487b069a84601f82429eba5269ed8a4e61f87d221e9a9298b97a521ecb3e24ba846090a7ae21e9aa62509a0a0e3992521eca861f7955661241a72cca7ae51794725168a9a971a7b69bc936e51881a64df48733a99a89218da7a03695a91fec7fa799451b719851a121849675e451b757848a77f450f693850e7b29f760fd9ee9143c51a1439ed91a4c1ce218869121bd7ca69f486326396f9032c0ca0144847608883f54c963e54397fd20ed3be53a41b706d883a86384a68a3483b1238496873449f1279cb673684a2731449f127849a1299d79127ddfe1279d5d124d1f27199dfe1249cc520ddd0e7468e7e73d41f72bb8aea07d924677d480f4c7a0ee7ed81d27a8403775b803646a48073af8eb266a47fb1269e5d1fcc27609780511b5c7f21fe86d67af47fb12784a27b147f37cc9ed21269f651b5c4a67c845eb7a09e8a0fa9e7d172c5ea18845c799b8925005e4263d285c617280162d6845d147c12602e805107dde3e78e8b01075c1ce0a282be6b685661479a8a28e9ab607d9aa222ba8a62618a46075891e05ca6bd07dc97a036856632c81f63c78f2240a8f3e54288ce441a7a26b1451f740903a6ad87f26a845031b58502147a0d1177c5de25a8871178e4020c7903e39c99190aaca7e9d78c45081c9523468905078c5e20aa8771066c2060668d7607847f72398b3d13bc4ee56c8ebe58247ef1d9832513bc4ee034447f971a9b696e806a0d0a5890bfc47e0bf420f11f820d1b4c47e1b4474711f87451f5c47e326472b11f872911bc47e11b471f11f871d012c47e01246cb11f98c110fc47e10f41c71b281c509cc47e09c406b01a81c50f1c47e0f147d311fa6d51f3c47e1fe41d711f81d51f2c47e203455311f85511ecc47e6f4478f11f878d118c462071432b0ca81c50b7c47e0b747aba1081c51e2c47e55b478711f8ce11e0c47e6f9476b11fa3391d7c47e9bd475b11f8bf11d4c47e5f7474b11fa3b91cfc47e73f439711f839518cc47e32745c311faa2916ae82207145a711f9e75168c47e43c455b11f88d5153c47e922451311f9eed053c14e07144cf11f98f5130c47e6f744bf11fa88112dc47e99f44af11f964d11dc47e61e447333381c511ac4ce071440f12d81c50f5c4c207143cf12f81c505bc16e071439f12b81c50d7c47e90a435311f85a10d3c47e169434311f85a90cec47e11a432f11f8cf90bec47e33f42c311f8475091c47e11c422f33981c507cc47e0be41b30f581c5060c8a62bda609042c0d2042818251b8ebe5374183971a526a00a3f69bc8b4e29e8b3e0609ada56c9a9e6a19ab26b081a73858179060c92e9c885823af9b5a6c79b8e6dd835e058c7de849892e0cd8242058821a3ff81c6128a0e905ec9321f78b12277878a8f6902640ba5a641782c228040d304281b203481aa034810a06c806a071a5c69b18b3e9bc850a24b817a0f381822618cfa9c881f26c881a66e49b5e99f8a6507ccea66d6876a55f9b8d))) (q (q (ReplayFast.packedGroup 6 0x70b8bde01a875a084821a07f815a0618062248812a3318b760938aaa12aa4e6225424f93c889d087c0120239c2e2f7806a1d68e8201f8332184a3ea0878c86331a44e52691ea2948002719848e0938212086a8b22248282734424f1f480725ab9cd1087c06a184807e004808e70b8e822f7aa821738db2a238b3e04dc24e000412b0a084b5023cbde01a86ca9468bde01a82fa8e68c7e3208c863228b8e454824aa7789e201a832e1b283c605a8616476812a0c4831a1f0a6f21ee8de246d859e36c84fe931864e20b87ca04da64e087800202397f2a31842210983bd023c10e01a834a1a69f9a023a931141e44e0be44ff1948e2906ec1ba84b44f71a4898e4ec443b7e29f621259f110a6e2920c19fbd01cc92e0a69d6e01c4273846a0a609c843a0fb84ce81f44df2f987b112de0c684a848e81d449b09a9c6909cc272846443b846a0a61019ea909ce0a6102a15908dc61e08d8271032ca5a29489ee03243d31ca87c505ddd5219b84a605d411f06d811e0f4844e10e8406125a181113deba1259ed105dc17675443b3002a1590b6e48ea23426f3a18069093dc661239c5907acbe6022835d06ee0ca123915281e41430618142061806a533806a1e0831a14441470cb8c865998bdeaa0414301a80420d0413b478875d045c6324018339010c06a9eb80421ee87c2167a5262cf8db636c811605081b639083b204e414314486e61f3411701087c22cf8db68b6a11d038cb3e36c8e95010c0429bc8b329eb80f207aa7b69718b3e15280e2050811636d8db205181c23a5883e1a480de30d9e71045c06a04581ba15580de30d9f2e36a84c21b541bb01a883e1b48e969598ca636a851206e411724b806a045824e0ee80de03695be23d952237c8505093cdaa01a8e6e0f186a232983da70b915243a81bb89c8e3606e414303880f29bc854a2cfa5c69ed81ea01086762cca7ae01a814239b81461ef872209b83ba36a83c60b6870e093876207083da45487fa43a84f50b6df6238d9f6d09bc06a56f8df2070844e023853a7fe414736c81c20ee844e13795be37ca01e39ea025050c0e22cf892e9ed80f207a80422cc814214b8db23a59b0a5b89956346a7a5050c0e203ca6f2152a5c62cc806a05097c656f93f1050e7ae2cc86769bc80f207aa7b697180e21ef87220109cb209b824e0508ca63a581465f5426f957876265597d657396e228399cd050c7be1c880e2971a7b603c81ea19d8b329eb8142093d6aa5639a265e29a2a0358589050c0e22cfa7b603c81ea2cca7ae01a824e155814236aa0f5093c9de5ef96265f08b1239483020b641431ef8722038a5c603c81ea19d8b320508147573865e5b8414303c854a01a86d208240e32cf892e9bc8b329719cb203c854a9ed81ea010a7ae01a937e05081463298db236a80e24e78ea6524a5c2510830209340e34df9cb230d80e27e48df209b40e34df80e215b937612d88aa2058b12942426f9c89f7e7d89f2ea42849a1b49ecd051c06a9eb8b329bc804203c81ea9eda5c672c8b3e24b937e050854a9c88e96051826e13f938ea4280e27e044ff30d8df20ee80e22c5426f2cc804203c8e963a99491051ce96051949232d9479051ce96051937652a80e20ee414730d89de32d938e52f93b203885da0a28e2e9a44143277935e4f093ca4f193921f78b120a281423298cb63a593dd050c81622aa50a38c8799010c06a2cf8142010814636c94cd093c9de510947e51e8e522c4826d06ec1ba644951e5f6950e58a41bb549963254397ed051dbbe96f414303ca6f2152a7b607a8b329eba732182806a30ea39a4f3814296f86a2183a5ae0c582c21f2964606e83e61eb96921ca84fe09341431b29e4d010e5269eda7ae05185c60108e8205091e90cec6321cfa4da0ce40433228551009c04200998f91cdc49a865472b1ca8496123a1f11cae196129a2b90bbc06e01f82ed1a6de861239e7d171c06a16fe6ee1e2439b2dd839916bc5220cd439b2e18399144c33601f8511140c7ca99343af0eb85010b5c2d650b458f1828729147c37e14744530208451154c24601a42db24f907508ec5524af417b0558a75044d06240c87de2c48ef5013e7ae03c8b323af82da1cd858e0a285ae013948e5298a9e05e94ba08e811298994522b08aca9bb8a1e329937e0c787de0d6ce9a1e6423b3af82da1cd858e16b804e05e80f22cc948e9eb94a652e88162a7828a3d68f62411a4023a6907a2778a1e4df417b03c91869eb94a62cc948e265a78e2d0937e291a68e99186361798e8a3498dee17191d605f823a415404f0b6858e0a287363af8b3201385be265835a2d0a98e29e8f563cf817916fcebe2cc804e9eb9af60b6858e0a287366c1893ea6495363cd8a2205ed8665f4404f0b6858e1cd8ebe9eb8a9e036817a16f9b36063894a01345bf9eb8ebe05e858e2a782da0a287360d6a98e3d58f3e61997e50d6c2da2cc835905ec58e0368a9e0b687363af8b3203c801a258804e05f818a05e9689) (ReplayFast.packedGroup 6 0x51c40433ad8042034403f00f806a024836a06aa6c6949a7ae006a7b60108a7a2a994a64eb94ba4e2948e539937e2c68cb61f7828a17889de0d6409302480be2ca810a3ad80be2cf8b2a04280ea2c7806a9498a3e0bf88e601a8e966ef83361e280ef1848e8503ae6c65238b3e24ba6f24df806a01c94a63a58cb237ba741024c0ca024a6c69eba6f2006a7b6010948e529937e4eb94ba51487de2c489de0c08e521cb4093032803e01a80924e094d645d944a05094321a381364e982b6a1180ea03b81721e28156097844615f8062336806614785321eb81b504dc09200f93820509432032944a1d0814652c828e5358e1604d9419051d17628a80ed050c06a032809251291765358e1600f938294f86a24e9878a50695420a2813652c8a2a01c857e018869e06d41370c0997606586f5024c0ca00f806a3ae938a5148a963948a1e4df8b06024897294f86a24eba9561d3830298984463d48fe231286da16e806211940933ae806a032803e4e280ee94d8cda2bf8e961e2809103bc0726ef8e9601a8512024e5be15f80621a181b500fe5c60da809200f40cb9bba53a01c4093971836a02f86aa018806a024a53205a82ee2bfa536a2340932bca531022c08a2f9a275022c08a17e920d022c08a2bc8aee6fc8701022c3d60249c6603286120228496720408b022915a2bb8e920249c6676b8e3e77f9e521b08e7669c40cb022a2da18740930f580820de93e604b88b60e58b661d480c9022caf20e840170058256278809a02440172bc8aee483860618485fa022806a03b814605081ba04d9d5e75399c61039c661c086c2688979a1c6867a0058fe904dd20e181861217e808a03b814605081ba3298af204d814e10b842a0fe81f620d8c0e78d923e6fd414f051808a01a920e17e86122bc8aee278814e1039c661c083765e19e0e1b09db5053d20e181861217e808a03b814605081ea06e413704d920e181861217e808a03b814605081ba01a840e719814e07a97b9053c06a10b842a07a9aa6053817a7669da66f288c22219da1053dde60539bd6230888677b41eb1e79c8106eddba7559dd67638e7e05e840e719417b01a8af22bb84421b08702688979a1c6853e0dc8fe9051c08a48386122bb846a3a4414303b808a01a920e17e861218189e22958a5a050866a0519c6612e9dfe7949d7a772879e0dd842e10a9e3a7299be9051d20e18185fa050862a03b808a184817a0519c7905edd867579d4e1b080162d4414748385fa050808a0519c81053de0e278814e77d414718a814611a9dad053c42e0dd41471e786c20058711050c0ee022806a48385fa18486062bc8aee2788142719870211a9dfe7949d7a7729dae1e786c2632414303b808a01a920e17e860612e9dfe75e9dca76b879e050862e74341432948a3e6ea9d7222640ef0f5808b04d8a5228f8142022851aa6280ee08584c2226408b483808a04d8a5228f915a226888e09a871d050c1ea483413b02d805103bc37a27b8a5228f889222384ce03b814d04dc136239809a26889a604e9bf2146413b2bba2da3a4805d04dcaea2948a3e23b889222384ce11a412b2e382f9038c35e01a407301a915204a82ca01c859e08681fe0cb854e1e18146083818604e892212d828293c889612a89ae209826101cd15201a80e201c8a3e2bca5261448135038c01204a407301a807204a87ae087807e0cc8746896a44e03886ca1348e69038c12a01a821e01f98fa05ea25a1d180721eb8e5e3a085f209f81429b180e206e427f01c821e01a874639785f204a87ae01f98fa05ea25a0b29152000836636c86a209f86ae77883150d9c07217c807204a87ae01fa25a04c421f04a806a01c833696b98721eb821e1568786040a4f20eb81429b181bb1b381ba0d997950ebc07204a806a0cd855a040a5ae61c834b1eb81331b38131087c06a1f285c201c812a087833614880861a0a5ae61c87ae0b2915236b8db22cf8002225806a1a886ae17d8e0e0c5c8421a686ce06e84b61cc88f2214942a510965e5e2421f96b807204a806a0cb8db22cf9c2e1b280261eb915208785f61b387390b2c07204a806a08486ae14042bb70b94cd04adc2e04a424f605870e5e3421f1a885c904ac06a023d1523cb40731f09c2e023806a087832e1e189760518e8a14a8be62f38be201c821208681fe061813a225892204a407301a821e0cb808e959833601f87d225d87863a2852a2f9814670b813a01c421f9749c2e6f0915201a821e0f187ca1f091b60f7834a5fc421f01a87ca023a55e45486260ae861a01f826a1f087ba03f8dae36c864a0009de212da11e06e869a0d288525f4408f1f08bde01a875a0238e821ee9c2e004821ea1183362bc824e1daaa821738db21f2a88e018a4b22cf98520bb806e0218002225869a23c86160eb864a820848e817424f023821e0cd8afa2bca8460049c2e2f7806a1d68e82331824e1f2a88e92c808201cc2ca5ab807212d424f0238cc608783360c483162be9daa)) (q (ReplayFast.packedGroup 6 0x9eb8072144835a0c6a39a0b0402b001806a00a821e07a403700d82fe00d807200180a20178036004800601a803a1eb8f2d00ec0729eb800a134a5ad00dc00609b401300d803a002a6ee00d8006004803a002806aaa5836a0c282f65fc818a05d88b2075811d004c7ba00e800a1ba831a010838201a8012144404300e800a00da6ed00ec036001826e1ee8b1e01a91fa04540370bf800a01c800670b80a21ee831a741891a00d86e200440371c0861a3989e4d004c00a1fb8156001806a01787c296b803605a801100dc00a001806a27880360cfa39a0c74037000849271988e6366830a0da82f612383320629c01004c31a16988de1c086020d6400701a87b22d9833e001a5c601a915200186ae00487b9001c03601a915201087ba001801300287621e3806a09c80c9001c03601087ba01a801202287b22fb84c245482560188006497803a140a6c610e83ba07d80be79b9b621d9a7b66e583061389b25010c06a1ec8bee130808245480620de87ae18185ee1bc800a00180d200ed03a9eb810e02f40377fb806900ac1aa00a80da142402b2ca8042132400b002802a137806900ac06a00a8f2e01a85a2002402b002806a16880020028072040806a02480e600a803a059805e1bf97f20da8db236680d612d869a05c895207e8036242403b1ab80ed00ac06a00e8b722e0837e00a8b8e2e5916e10f91ca48a8d9a1678dae03f919229780ea03587ae14340e7024800201a870e00280720408939024c0020028072040806a024870e1ce409301a800a01c8102000824e03987ae02480ef0928499024c00a01c8102000806a09380e61eb9a660b3934201c88be01a9ba2017869e112aa5a36b80d6276815605c83be024aa61039d3426998002002807222f806aa3487ba0c982ce1a897126e892e60c0844a0f2aa59002c2ca01a82be03985ee1828606095800200298ce852a16a485a10d039c1ba0af915a02082ca03b806a0d2859e095a2da0399dda0ed823622ca5da2ae81061f2a3ce0a640e78b6806a095859e45680820de80e6140aa5607ea3ce0198299039d15a01a80ca55183b210d80e509cc00a09c434b03b805d0afc2ca09b426b09aa132811848a813428f0a382be7cc428f12584a27bf426b09a828d06ec06a7f4806a06e815d0b2c78201a40ef6ef85c63a5806a03b833506ec2ca11b413304c8496121a2d504ce25e128a28d040c062028c102059844202687c20288cda0d041030598442026810215280060bf81b9040c09a3cb81020d2844297087ae0cd85f204c41030d284420268cda96f81010d2c09a3cb84426ef82fe95985f62bfa5369708349110c44e110a9b5113c7f60269646110a9b6a0085b5110c09a33696460598351109cff21c64423096823d0f5da925179aa25af9a7654395a50f1e5c613b43af130840d0e9c9c2000435f03c8001048c0760488b620d743a300785810ddc61270b8f2d0dce1b21218735086c31a70b9c41058c472332808e01c8cc616d8c8a5338471023cc8a11c8162086808d0dbca5231f84520059859058cb3e3328cc601ca9b5032e9f601a97f201880ca058878a3a140072ca8042001436704987f10d6c35a057436392086de188435b04083510cedbee64f42d73be84f63b58305040ce8604b82d63a1812e1e084760c787ae040a42d0cccb5622b81c10c7c3621ee43172bc831a0ce40eb03aa8ca0c596227b043171098865084c2120d4430b262aa610b0c2c28fe84ae93642ff1fd80710a6c00a0a642fb4a68dcd0bbe7e622a90850a5c2967a8a38a213a3910a5c2967dc88528e3429721282950b6e0a6128a0850b5c7b612781f10b2cb661ec426b128849681042371ec826a1638b6a08d42bf1219f150a3e04a121a051075c0ba92c410317c806a96b833611b8b8604040eba32842203a41633368071007cd42a6d8eb6007a5c61bb401f350a9b63ad82be0588ec60db9aa240ea802161803e036801e5b481d6026401fa00903a2c7a8462cfa526007809a05588e628f82fe1f5828e3a541633b18d42a6d8eb60af816200f82ca5b4a6f29b19ac6161801e0c24163350a9b63ad836e22fa3f62d3a6f22cfa7221619ab66b18d0a05889c60c742cb350a9b63ad836e0b29ab674085860b68ca60bb9ac60b58dee9579a1e9ba84c63d442db350a9b63ad836e0b29ab674085863a5a6ee37b9a1e9ba8f5231291d60b642ef350a9b675a836d0b6dd6a6b142d79bc99126b142cb0a283a64138f629d699390a3c61206e428339d8e7a85a427f8ac9f0a213a2b5098c37a0e09645087c8e60cb420f013883907dc7b202082d9065e2da3a540fb077819603e41eb79f9e961299ea906ec65a11384a61239f1506dc5e60be41a769d893e69e419724f896a1458ebe6dc417b03e896a25885de053cebe6c6414719c9a81050e6ee1f5413720285fd03ac40a10d9eb5034c06a1f285ad001e5c69b1800502fc3ba0b58439024c1fa019403f00f80fa2ca803e024810a01381a5024c03e3b18eb6) (ReplayFast.packedGroup 6 0x37b80d63a38e4a396809a07780ba0a99c160da800e00f951a0ca931603980e201886423b28b12277828600087923af9b7234681920598a320bb86c614940e326080de2a091d61f78b46415906230d97424088f265dc885a1589b72204817e29c40bb05280e202e416722a8d1a65d81929a140e33ae82cd02ec10200492be3a580e20cd860202d82263a38e56396816606c847a02e81ea1b340bb0cd86020ad81d6389833601f859602ea5be0a44167040a646004414b0528163003803d052c01204092be705836a0bd81463a5809a0778dee035a7622609096018974219082c622a82060d440f32ae806102ec3560cd80ba0d940e716c9671033c12e0c281f1001c00603c8101001c02e0018e5e0c6812a001a6ee4a680460b7400700b929a07a878a030800606583d1001c02e030929a07a8dae36c80062879de212a829601840c30ac8279023ccda03b89b2a178e8d020e0e27a5843284b403b0738341008c03a002802100ede960398001008c02200e8be223a836e0e0802200e837a21d407b226806100ec0020088082033808e2f3803a2f980c2058a3be05281ce2ca8b1e8fda3e626680620428d2a0c881da01e961e357987289c40cf0d78081023c16602380c1020c38200f802202083860c581da8b780620de80220e1a2e686b9f2203388e60cb8162aa08bde8bc83a663e807e116a04d0e9c03e049809d0e1c8e62f38daa0dbea82058832d020c02223980822f998fa0c2838636aaa820db87550e1c0220c288e602098fa2f9803e0c581da75780621d5837b26d8001008c30a008837a00f831675740230089fd10dec37a0e0cb3e000437b0e980022ca81ce0ec43236f59de62139df50c5c56614e855e06b81ce000a7ae9ed801a1f2a96602742f39359e95039c0f22cc80e50a9c01204092be9bb81ff3af8eca69841e37a59e863c19ea67ac9eaa31d8d76084410f9718b32270810d06fc03204982a5023c00e023aa81068e06e106a12d056c3362b9831501edf6a8d8884e8de403b225807a018402f052815a068803a0bc81e200b403b059800e0de838200e830e0e0837a0e1800e5a08f2e07f81bd078c30e1fc81e10a9c2a60c843b300781090eacab201843a390c8061084cbb639f842632e40e797180e5001c00608442d700182d504dc00604d438b00183d50ddc0060e8421b001821903ec00603e417b00181790dac0060ea436300188610d6c00615e41e300181e10acc0060ac427b001827906fc00606f41df00181dd0d4c006500434f00198d90d2c0063be434700183450cfc00663f433b00198b50ccc00662e422700182250cac0061e543270018c790c7c0061df430b00183890c1c0066f142ff00192cd0bdc0064b542cf00192c50b2c0066a742c70019ab50b0c0066aa42bf0019ab10a7c00656a429b0019a0d0a3c0065b042730019aad09bc00656b42630019ac5096c0066ae424f0019add092c0066b242470019ae108dc0066a9421f00195a5083c00656d420300195b907ec00654541f70019a1d07bc00656241eb0018779075c0061dc41bb001993d06bc00664d41ab00196d1069c0065b2418b00196cd061c0065b1417700196a505cc0065b5416b00194f1055c0061ac414f0019ad9051c0066b4413b0019ac104cc006686412b0019c41047c006013833903bc16603b41170988dde373853637140ef09580ed040c00613940ef23a815e03ac0060d440e7001820d038c0124af9bbd035caf63a3408b00f808a0018e9637b8a8e260992e5b1927e9bb9a11022c00605f8e9637b803e2e0895a2c28a8e2608b2e64b90aa0228f2a56b8ad615097a9034de5a7ec884e7ee407303c8019018c0623b180720188ebe6c740bf0ca846101cc0620138071024c04e0f14063001814600180d269d80e2018a5c656880be5ae809251680e66a380d63928e5e68183024488b1275a9a7d035c00602f96ba0349a760388062024945a06988aa06380e66a385764098f1a0359a863a38e8a16a8ca623381ee23487da14b8b120dd8a1669f40e70018871024c00603c8091038c00603888726a340e3001a5c656880be5ae80e26818302394a6ea1d38f5202480060349a7697195a202f96ba0a289969e39a8a2d09a7e3858a4621a8855038c00602f8e5e0868e8d035c006161401f001801d034c0069eb8091032c70e84c40bf001820200680930079a85022d3e20a7a84606b825901cceca001814e6a0406b05b8139018c00669e80626bf804e3b19b01018c0063b29a79017cbde141404311b964500ece862dc812900dc28a9654013001a9b5002c34e001c0360048006002816601ca6ee01740370018012002816601ca6ee01a859ea30814a00d964612787b600e863211d836100dc006056859e059807201a80e2130956100ac1320b1828d004c186001c03600180121e28069004c0069708011001c02a0028036001806a70b835a00ec12e0c6806a0919d068e6402b00da6f22cfa5269b1a5c61528a3e00a8b1e001806a))))) (q (q (ReplayFast.packedGroup 6 0x40671b386f2006405b016926aa80405b0df805a02b806e191987204b8052057810203f8161016dfaa8369e8e074864661c815e058404f84fa072106a0e500ec3067219c761ae801b000803a07d801a007800d006c01a01ca7b600981760a6950e00b403b000801e013800d00bc10a2cf402701083a1006c01a000802602481ed009cec607b400f00083c6009802e003830ea11a5262cfa6f20908a4e0ea892e8eb8356036817e07980b23c78f226e38c4a3cf8a020b49b5a4a3809a239876e0e5803a7f4402700091fa033802600382fe00b8002a11816e02d806609786669498b3e01683a9009c02604c800603580ee032824d033c0ce026802604c8006093870e00b81ae00e853a111a261009c02e003a52a00940cf033809900bc02e003402700380e20b28002971a526a11a6f213b80260ea824237d8139038c0e20dd4117073a28902ec1ce02e405b073805903fc1ce03f411307398f9043c1ce47f40eb07380e900fc22200f410b270803d041c21600f402f00b803d040c31210840fb00181c503bc0060cc40e702f8e95038c00635540d7001832d02fc0064af40bb20c8105028c832200407f20c8c65018c88a018404b21f806100dc88601840132208061003c3760038006058400f00680060268012397834e07380ba13b800e04c9b3a392814e3d4830200d800241590160a2804a0b28a1e04ea75e0af9d020188326036a5964758e4295d401302e800e13b803600090560a281ae9d68f5a411807e0048a1e04e407f00187a9004c00e05382ca00482be3a29d0237b833aa2a403713b828a1a58035012c00e02e8f361a5847e13b828a00de75a06b400f003804a02e800297184ee2ca810a28780361c984d9012cebe69a40373af9b8d003c00297184ee3979bce0c680069bb822e003867619f928e05b85d6786868a02f8129003c0029718006003803e13b8d5602e8ebe0a280026689b5a9d68f563d68f3e411803600480627409895011c06226e803d010c9b6018402b00185a9004c93e7e3400700180126ef8e8e3a58e5a39784fa01040274a384ee19f868e053401370b801245480a1006e5c6000401301180121f28002971a64d004c02a00180123a3804a5914013000802a00680220118006035878a02887ca009854e004a846949807e29381be01440d7000801a3978e8a2f780d500ac02a04b82de050402b4548029035c7f60db402b00680220018e96184860a007826a11f802a13b401b000801a011c0060119fd216f804701182de45480063cb40bb5c58ebe062400b9eb8001001c0ea0018009006c04e03880d69eb8b329498aa61ff8a7a2cf892e018801a00fa5c69ed80ee039836202e82c1039c03e03e80e609b40fb9f590424078816543866209840ef018803e05a81860a380da0d286f9038cb32006a5c69eda7ae03840d79bc80d5038c04e0e240d70358b329eba722018801a971a7b6038859a03b80fa03987ea57740fb57a8ed657940e700f818e03940ef60995f5039c7de4fd40e3018803e087835a09b829e083811245740d79ed801a0708b32018803e0368b3e04382d679640bb29987de13ca9220d29fb1023e31a7cf884e8c7408b8199e7e0749f99005deb29fca0fd004c0c207a8371000c102004800294e8e5e077a55e054a6ee0c6894237b8bde3298cc672881b60da808a00f99120188c4e0c28cc699a808e2648fe628f8016a8c839236c8481023cc4e208a93a223806e28f8239022e6ee0548e5e1648219000c0ba040801203982269918a1e00082ce0e685e60228006164808e0699e560358d262678dca1e2834607a8c4e111a7220cfa2b1035c10202e80e60898012287836a022808e07780020b38592069830205180e20d1408b0398002022827200f80ba089814638580fa040801233680ee035a97e018838e0d140fb0d181de03e8165022c10202e80e60898012287836a2778002394a6460b3839a1798d2620a8a2a0778b1202281a60c081161f4801204080e6089a64600082ce0e68a1e0da89de39485e6349882a28a81de2c4808a069830276081170408012585892a05e88a69ce8181022c10200480ba039a64600082ce0e685e620a8d2628a92aa0c387ca15140033ae810202e80e60898012287836a00082c6022803e254a762425974204581de33680ee035a97e01897720d1411722a82060d1408b39480120bd8102287836a164808e06a81de0c082a9000c10200480ba00080e699182f60e685e6287836a28a882a077808a0018592267819e07a80c212f87b20dc408b20a8d2629f8b0600f896a9c0909a40a81825cd892a018808a1f78ca641b40e702e80021c181fd02ec10200492be3a580d602e892e03993169918e06003809a0e684b2a3980f9039c0ba24b810200492be03580e62d88b669e4a6a20be8dba00f809a34f81369b488e229880a62aea64d039c92e04080124af8e963a3809a04581de001803e03e896a0b38635038c2723858e5220740bb04080124af8e96) (ReplayFast.packedGroup 6 0x9498a3e01c8b1e0f0801a39d80167938dde920800d004c022001800202da52628f802601c803a2c7803e004802a0209a16184804a5914013000a5c60048846004810e39e82ae83d80da1e981f9008c002009a6f200180522cfa5c601c803a00f807a01d839e043802200b802a01680560179a1609f86c2180808d00bc002971810e0068e7a8cd82ad008c00200e807200f80260208282006c3c21a480d1003c002009a5c600f810e00e80720f0804e01880467988085001c002009a5c600f800e00880ea001400f0028035001c00a00080269bc8b3e24ba52629e8006006800e28fa5c600f8e761c380660cd827604480320498116005802e184815d003c00a000803a00f800e08d824a091825a38ea7b9006c00a000a52628f803a2c7803e157a0e21c187921e8804e839a0de181801a3cb403f000808a010400b0078009003c03e0034027009800d022c10a0034087047800d020c0e6003407301c800d01fc0be003402b00a800d006d56a006407b36d800d01dcdb2003406f365800d01acdaa00340670c68019018c6b607a404703680de011405f9bb8019016e6ee07a40571c880fa0304053021809a028404b9bb9bbe094404754c870a07e403f9ed825a971807208094ee05c403b9ed800d00dc06e0458032044402f001830a017401300e802e533803600f8046004804a0ffa092820a09e454860a82985ee82a8d82035a089012c03600f80461818049004c03600f80461818012012c04a013e5ae006404b00b804600d803e17ba865004c03600f803a0ff8012454a0a5004c03a004803600f8046181a02a00ba082824860a17b88a282aa08a8268bb639f89fa1b08dda37fa43a08a404700d803a01183fe10aa08d011c03600ea086101a0dd00dc036004807e00d800e012857201181060138011012c0460048036930a0ee012804f0188b42000404b00d800e00b94ce25e8161011de8a00d800e15c802e533816100dc036010cb3e0004037350802e0048d9e36a9646228804600d871604180a602a810e0128042975404b17b86a60c78065011c02e533964600e9e867a59e8a7a09eae7aa9e9e0ab83fa2eea3c27a490d217ba4263c1845500bc03a004802e0eb85ea00fc03e0fc83fe819403f00e9236821402f00e801200f80460128062013a08e0ba807e043802d013c012012806200f804e0ba810e004807e00bc02e000404f011a5a281a404b9498001011c03a011a086104a05d011c3fa0fba065010c012018807e37180020428ab6043403f0eb801100ec01272980123039882004803e0118bda00e8c0e012800266c8041012cbda1ec800e15c816100ec0120118bda303803a0139fa600f91521ec83ae228a0f682ba0ea0468bba0f6a0ae31da0e2012845e3e986563c28d425d2404b838a0aea1986be192a0e5011c0123038046819804a837841e78d9e89012c04671b9c720048c0e3db9baa78d83de7a2803e031804a2f180de02440470048c0e011804e78d803d013cf6e0044047004804e5918bce3038daa003925215c8046000400b002800d00fc80e00f404f01382ba057404f01380123db8c0e0589e3602284161049e91013c012303aa7a00e80126ee8f6e303837e013831a90ba40a13a8bd22f3815e058808a15a854206e84160ee404f00e80126ee8f6e61c815e058808a02784160169e9900edca6004c01201d80820828096490806a458804e01e806e02b837e591812e01489ee00e805602c406b01d80820259242082801270b94ce02e841a7179c5a01b80ae0df816201a852203f82e608f82ea0b8863a9c140bb02094ce0828076025924202b837e06880128329162019804e1af806a006823296b409710083ea81e405b00686ba01640834548096032801202e808209990b61038065020c0ba02580ca00480821039162019408302e80ca01d8012020840e18281e210ca15a858a10a035a0c902ec012181815a533409701d809645480ba12882da100a15902ec01201d80ca454860a02e809618185d20338402822a0a635d80d6103a081035c6c231d8211033e15a828a10a103a0ca13586c23e79831032c5ee00440bb82a84028584077004a0f201da0860fda06645483f68199bf282b94ce182a0fe2eaa0e283d8c7639f85ee836a86637682121c68c2e440407771b9c72004807a01d863e0199bf208280ae0159c2e02cc1ca02c407701ea0e20049d723e8820a83e80764549bf2182a0f6099a86683f8c72084407b004863a17b9d7208240770f88122095813e01e80f20554013a529152004a0f283784367a2840a82180ae0158266004a0f283784367a2840a82180ae0158dbe0034013004842e10080f682380ae01d805604180b101de94a004842e03d8076100a08e02b9c7a71f80fe02e80f2032801210ba94a03d840282380ae01d80fe02e80f20f982a29754013a52a11610a83fa7a9a0a202b83de01d8c1202c810630480b202b9c9672680fe02e8012032cc160a89d7102cc19a370800d024c10a)) (ReplayFast.packedGroup 2 0x1e0008026971803e2cfa6f20018052002800e01e810e0bc400f0028002009a5c601c803a00f83c2043809d002c00a000800602d803a004a88a0f38b3e01b806a01f8026971803e04380229bc8052)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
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
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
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
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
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
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3577:=zb 26 3 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  intro h16 h63 h64 h70 h78 h80 h84 h87 h90 h94 h110 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31066 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 1 (by decide)),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z996,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z996,Z996⟩,⟨Z1779,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z189,(zb 57 2 (by decide)),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z189⟩,⟨Z1160,(zp true [11,14,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z2018 u47 47),(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2786,(zp false [18,33] [46] 0 1 (by decide)),Z2786,Z2786⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(zp false [18,20,23] [] 0 0 (by decide)),(R u70 Z383 70)⟩,⟨(R u90 Z1343 90),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),Z2177,Z2177⟩,⟨(R Z2972 u26 26),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [37,38] [32] 0 1 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨(R Z1517 u94 94),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp true [35,38,55] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3325,(zp false [3,20,27] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 2 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1042,(zp true [7,28,35] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1847,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1847,Z1847⟩,⟨Z2651,(zp false [9,23] [46] 0 1 (by decide)),Z2651,Z2651⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 3 (by decide)),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.2.2.2.2⟩,⟨Z1207,(zp true [11,21,37] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2054,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z2054,Z2054⟩,⟨Z2840,(zp false [20,53] [46] 0 1 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z459,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z459⟩,⟨Z1394,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1394,Z1394⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3070 64),(zp false [51,54] [46] 0 1 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(zp true [47,61] [16] 1 0 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1585 63),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u124 124),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R Z2486 u80 80) u128 128),(zp true [37,41,55] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3436,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 44 1 (by decide)),(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1096,(zp true [7,35,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1881,(zp true [21,31,55] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.2,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z302,(R (zp true [7,59] [16] 0 0 (by decide)) u124 124),(zp false [17,18,53] [] 0 0 (by decide)),Z302⟩,⟨Z1224,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1224,Z1224⟩,⟨Z2072,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z2072,Z2072⟩,⟨Z2856,(zp false [23,54] [46] 0 1 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u90 Z505 90)⟩,⟨Z1420,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1420,Z1420⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3189,(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z3189,Z3189⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,11,47] [] 0 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk113.1.1.2.1.1,(zp true [41,47,55] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3500,(zp false [3,33,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 2 (by decide)),(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.1.1.2.1⟩,⟨(R u70 Z1133 70),(zp true [7,41,47] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨Z2758,(zp false [17,27] [46] 0 1 (by decide)),Z2758,Z2758⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R Z350 u87 87)⟩,⟨Z1267,(zp true [11,35,47] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2095,(zp true [26,31,55] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨Z2889,(zp false [27,30] [46] 0 1 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z567,(zp true [31,41] [32] 0 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z567⟩,⟨Z1471,(zp true [14,31,38] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.1.2.2.1.2.2,(zp true [31,41,55] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 (R u63 Z3272 63) 64),(zp false [3,17,27] [] 0 0 (by decide)),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z958,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z958,Z958⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,20] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3553,(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 5 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1000,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z1000,Z1000⟩,⟨Z1784,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u124 124),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,23] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z193 u84 84),(zb 59 0 (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z193 u84 84)⟩,⟨Z1164,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1164,Z1164⟩,⟨Z2032,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z2032,Z2032⟩,⟨Z2797,(zp false [18,53] [46] 0 1 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u70 Z391 70),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(zp false [18,23,24] [] 0 0 (by decide)),(R u70 Z391 70)⟩,⟨(R u90 Z1353 90),(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2202 u110 110),(zp true [28,31,41] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2993 u124 124),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [37,61] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [14,47,61] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.2.1.2.2.1,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3339,(zp false [3,20,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 39 2 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1063,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1063,Z1063⟩,⟨Z1856,(zp true [21,26,37] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2666,(zp false [9,51] [46] 0 1 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (zp true [22] [16,32] 0 1 (by decide)) u87 87),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1212,(zp true [11,21,55] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2058,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u87 87) u124 124),Z2058,Z2058⟩,⟨Z2844,(zp false [23,24] [46] 0 1 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1399,(zp true [14,21,35] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk107.1.2.2.1.2.1,(zp true [28,41,55] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(zp false [53,57] [40] 1 0 (by decide)),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨Z767,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z767⟩,⟨Z1589,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),Z1589,Z1589⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3462,(zp false [3,27,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 4 (by decide)),(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z1102,(zp true [7,35,61] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1885,(zp true [21,35,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z310,(zp true [7,61] [16] 1 0 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z310⟩,⟨Z1241,(zp true [11,28,47] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2081,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Z2081,Z2081⟩,⟨Z2867,(zp false [24,27] [46] 0 1 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,55] [32] 0 1 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1430,(zp true [14,26,28] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.2.1.2.2.2.2,(zp true [31,37,38] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(zp false [30,39,51] [] 0 0 (by decide)),(R Z905 u26 26)⟩,⟨(R u64 Z1629 64),(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.1.1.2.2,(zp true [41,55,61] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3512,(zp false [3,51,57] [] 0 0 (by decide)),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z156,(zb 53 0 (by decide)),(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z156⟩,⟨(R Z1143 u94 94),(zp true [7,47,55] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1967 u6 6),(zp true [21,41,61] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2771,(zp false [17,39] [40] 1 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z359,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(zp false [17,27,57] [] 0 0 (by decide)),Z359⟩,⟨(R Z1279 u26 26),(zp true [11,37,41] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2099,(zp true [26,37,55] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨Z2893,(zp false [27,54] [46] 0 1 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),(zp true [31,55] [32] 0 1 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),(R Z588 u16 16)⟩,⟨Z1489,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1489,Z1489⟩,⟨bk45.1.2.1.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3276 64),(zp false [3,17,53] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z982,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z982,Z982⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,27] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3574,(zp false [6,17,39] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 3 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1004,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1004,Z1004⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2628,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 59 5 (by decide)),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk1.2.2.1.1.1⟩,⟨Z1168,(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),Z1168,Z1168⟩,⟨Z2046,(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),Z2046,Z2046⟩,⟨Z2816,(zp false [20,23] [46] 0 1 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(zp false [18,23,57] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,31,61] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,61] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk109.1.1.1.1.2⟩,⟨Z1572,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u87 87),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [35,55,61] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3394,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 3 (by decide)),(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.1.2.2⟩,⟨Z1076,(zp true [7,31,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1863,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zp true [7,28] [32] 0 1 (by decide)),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1216,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z1216,Z1216⟩,⟨Z2062,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z2062,Z2062⟩,⟨(R u64 Z2848 64),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u78 Z492 78)⟩,⟨Z1408,(zp true [14,21,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,11,21] [] 0 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z775 u80 80)⟩,⟨Z1599,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1599,Z1599⟩,⟨bk113.1.1.1.2.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3467,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 3 (by decide)),(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.1.1.2.1.2⟩,⟨Z1110,(zp true [7,37,55] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1889,(zp true [21,37,38] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2731,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z331,(zp true [11,28] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z331⟩,⟨(R (R Z1248 u84 84) u87 87),(zp true [11,31,35] [] 0 0 (by decide)),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2086,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u87 87) u124 124),Z2086,Z2086⟩,⟨Z2873,(zp false [24,39] [40] 1 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,47] [32] 0 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1440 90),(zp true [14,26,61] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.2.1.1.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u90 Z926 90),(zp true [7,14,41] [] 0 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R u90 Z926 90)⟩,⟨(R u64 Z1638 64),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),Z2522,Z2522⟩,⟨Z3522,(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z161,(zb 53 4 (by decide)),(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z161⟩,⟨Z1152,(zp true [7,55,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u70 Z1982 70),(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2776,(zp false [17,54] [46] 0 1 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R (R Z374 u6 6) u16 16)⟩,⟨(R u90 Z1286 90),(zp true [11,38,55] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [26,41,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z599,(zp true [35,37] [32] 0 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z599⟩,⟨Z1505,(zp true [14,35,61] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u64 Z3280 64),(zp false [3,18,27] [] 0 0 (by decide)),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1748,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1748,Z1748⟩,⟨bk113.1.2.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3591,(zp false [6,20,27] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 3 (by decide)),(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1008,(zp true [7,26,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1837,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨Z2647,(zp false [6,51] [46] 0 1 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 62 0 (by decide)),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1202,(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),Z1202,Z1202⟩,⟨Z2050,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z2050,Z2050⟩,⟨(R Z2836 u87 87),(zp false [20,33] [46] 0 1 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,37] [32] 0 1 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1383,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1383,Z1383⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u64 Z3057 64),(zp false [39,53] [46] 0 1 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [47,55] [16] 1 0 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u63 Z1581 63),(R (zp true [19,21,38] [] 0 0 (by decide)) u84 84),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R Z2482 u110 110) u128 128),(zp true [37,38,55] [] 0 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3418,(zp false [3,23,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 2 (by decide)),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.1⟩,⟨(R Z1091 u87 87),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,(zp true [21,31,35] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [7,38] [32] 0 1 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1220,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z1220,Z1220⟩,⟨Z2066,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z2066,Z2066⟩,⟨Z2852,(zp false [23,39] [46] 0 1 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(zp false [20,23,51] [] 0 0 (by decide)),(R u90 Z501 90)⟩,⟨Z1412,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1412,Z1412⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3169 64),(zp false [3,6,51] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,11,35] [] 0 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3493,(zp false [3,30,33] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 1 (by decide)),(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.2.1.2.1⟩,⟨Z1125,(zp true [7,38,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,37,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2750,(zp false [17,20] [46] 0 1 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z344,(zp true [11,38] [32] 0 1 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),Z344⟩,⟨(R (R Z1252 u84 84) u87 87),(zp true [11,31,55] [] 0 0 (by decide)),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2091,(zp true [26,28,47] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2882,(zp false [24,54] [46] 0 1 (by decide)),Z2882,Z2882⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,35] [32] 0 0 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R (R Z1464 u84 84) u124 124),(zp true [14,28,55] [] 0 0 (by decide)),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨bk107.2.1.2.2.2.1,(zp true [31,38,55] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u64 (R u63 Z3268 63) 64),(R (R (zp false [3,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z941,(zp true [7,14,61] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [3,15] [40] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3545,(R (R (zp false [6,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z178,(zb 54 5 (by decide)),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),Z178⟩,⟨Z1156,(zp true [11,14,31] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1996,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1996,Z1996⟩,⟨Z2782,(zp false [18,27] [46] 0 1 (by decide)),Z2782,Z2782⟩⟩,⟨⟨(R Z378 u16 16),(zp true [14,55] [32] 0 1 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨(R u90 Z1336 90),(zp true [11,41,55] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2155,Z2155⟩,⟨Z2958,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [35,59] [16] 0 0 (by decide)) u124 124),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z614 u80 80)⟩,⟨(R Z1513 u94 94),(zp true [14,38,55] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(zp true [35,37,55] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3290 64),(zp false [3,18,53] [] 0 0 (by decide)),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨Z992,(zp true [7,21,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1756,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1756,Z1756⟩,⟨bk113.1.2.1.2.1,(zp false [3,54] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3602,(zp false [6,23,27] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 2 (by decide)),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z997,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z997,Z997⟩,⟨Z1780,(R (R (zp true [19,41,59] [] 0 0 (by decide)) u84 84) u124 124),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z190 u84 84),(zb 57 3 (by decide)),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1161,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1161,Z1161⟩,⟨(R Z2020 u47 47),(R (R (zp true [22,26,59] [] 0 0 (by decide)) u87 87) u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,(zp false [18,39] [46] 0 1 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z385,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z385⟩,⟨(R u90 Z1347 90),(zp true [11,47,61] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2178,(zp true [28,31,35] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u90 Z2979 90),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [37,47] [32] 0 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk45.1.1.2.1.2.2⟩,⟨Z1521,(zp true [14,41,61] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3326,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 3 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1044,(zp true [7,28,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1849,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1849,Z1849⟩,⟨Z2653,(zp false [9,30] [46] 0 1 (by decide)),Z2653,Z2653⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 4 (by decide)),(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.1.1.1⟩,⟨Z1209,(zp true [11,21,38] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2055,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),Z2055,Z2055⟩,⟨Z2841,(zp false [20,54] [46] 0 1 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z463,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z463⟩,⟨Z1395,(zp true [14,21,26] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.2.1.2,(zp true [28,37,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3076,(zp false [51,57] [40] 1 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(zp true [47,61] [32] 0 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R (R Z748 u16 16) u47 47)⟩,⟨Z1586,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1586,Z1586⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3437,(zp false [3,27,33] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 44 2 (by decide)),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1097,(zp true [7,35,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1882,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨bk113.2.2.1.1.2.1,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z305,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),(zp false [17,18,54] [] 0 0 (by decide)),Z305⟩,⟨Z1225,(zp true [11,26,61] [] 0 0 (by decide)),Z1225,Z1225⟩,⟨Z2077,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z2077,Z2077⟩,⟨(R u64 Z2857 64),(zp false [23,57] [40] 1 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z512,(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z512⟩,⟨Z1421,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1421,Z1421⟩,⟨bk43.2.1.2.2.1.1,(zp true [31,35,55] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,11,55] [] 0 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1625,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨bk113.1.2.1.1.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3501,(zp false [3,39,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 3 (by decide)),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.1.1.2.2⟩,⟨Z1134,(zp true [7,41,55] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1964,(zp true [21,38,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2762,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R Z351 u87 87)⟩,⟨(R Z1275 u26 26),(zp true [11,35,55] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2096,(zp true [26,35,55] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨(R Z2890 u128 128),(zp false [27,51] [46] 0 1 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z579,(zp true [31,47] [16] 1 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z579⟩,⟨Z1474,(zp true [14,31,41] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u64 (R u63 Z3273 63) 64),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z959,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z959,Z959⟩,⟨Z1678,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1678,Z1678⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,23] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3555,(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 35 0 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z1001,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1001,Z1001⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,24] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 59 1 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Z194⟩,⟨Z1165,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z1165,Z1165⟩,⟨Z2038,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z2038,Z2038⟩,⟨(R u63 Z2801 63),(zp false [18,54] [46] 0 1 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u70 Z392 70),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(zp false [18,23,27] [] 0 0 (by decide)),(R u70 Z392 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2203 u110 110),(zp true [28,31,47] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(zp false [30,39] [46] 0 1 (by decide)),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [38,47] [32] 0 1 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1541 u26 26),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk45.2.1.2.2.2.1,(zp true [35,47,55] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3357,(zp false [3,20,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,(zb 41 0 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1064,(zp true [7,28,61] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1858,(zp true [21,26,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2675 u124 124),(zp false [9,53] [46] 0 1 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1213,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1213,Z1213⟩,⟨Z2059,(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),Z2059,Z2059⟩,⟨(R u64 Z2845 64),(zp false [23,27] [40] 1 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(zp false [18,51,53] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26)⟩,⟨Z1401,(zp true [14,21,37] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u80 80),(zp true [55,61] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z772 u80 80)⟩,⟨(R u63 Z1590 63),(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk49.1.1.2.1.2.2,(zp true [37,47,61] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3463,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,(zb 47 0 (by decide)),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),Z88⟩,⟨Z1104,(zp true [7,37,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1886,(zp true [21,35,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,51] [40] 1 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z320,(zp true [7,61] [32] 0 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z320⟩,⟨Z1242,(zp true [11,28,55] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z2083,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z2083,Z2083⟩,⟨Z2869,(zp false [24,30] [46] 0 1 (by decide)),Z2869,Z2869⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.1⟩,⟨Z1431,(zp true [14,26,31] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.2.1.2.2.1.2,(zp true [31,37,41] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z906,(zp true [7,14,21] [] 0 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Z906⟩,⟨Z1630,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u124 124),Z1630,Z1630⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3517,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,(zb 53 1 (by decide)),(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z158⟩,⟨Z1149,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨(R Z1969 u6 6),(zp true [21,47,55] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2773,(zp false [17,51] [46] 0 1 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z360,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z360⟩,⟨(R u90 Z1281 90),(zp true [11,37,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2100,(zp true [26,37,61] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨bk49.2.2.2.1.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨Z589,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(zp false [23,27,53] [] 0 0 (by decide)),Z589⟩,⟨Z1490,(zp true [14,31,61] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.1.1.2.2.2,(zp true [31,47,61] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 Z3277 64),(zp false [3,17,54] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3575,(zp false [6,17,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 0 (by decide)),(zp false [6,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1005,(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),Z1005,Z1005⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2643,(zp false [6,30] [46] 0 1 (by decide)),Z2643,Z2643⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 0 (by decide)),(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1172,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1172,Z1172⟩,⟨Z2047,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),Z2047,Z2047⟩,⟨Z2819,(zp false [20,27] [46] 0 1 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z406,(R (R (zp true [19,59] [32] 0 1 (by decide)) u84 84) u124 124),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z406⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk43.2.1.1.1.1,(zp true [28,35,37] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [41,47] [32] 0 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk109.1.1.1.1.1⟩,⟨Z1575,(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),Z1575,Z1575⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3395,(zp false [3,23,33] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 5 (by decide)),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.2.1.1⟩,⟨Z1077,(zp true [7,31,41] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1869,(zp true [21,28,35] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zp true [7,31] [32] 0 1 (by decide)),(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1217,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z1217,Z1217⟩,⟨Z2063,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z2063,Z2063⟩,⟨(R u64 Z2849 64),(zp false [23,30] [46] 0 1 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(zp false [20,23,30] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1409,(zp true [14,21,55] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.1.1.2.1,(zp true [28,47,61] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z776,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z776⟩,⟨Z1601,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),Z1601,Z1601⟩,⟨bk113.1.1.1.2.2.1,(zp true [38,41,55] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3488,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 10 (by decide)),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.2.1.2.2⟩,⟨Z1113,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨Z1890,(zp true [21,37,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2734,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z333,(zp true [11,31] [32] 0 1 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z333⟩,⟨(R (R Z1249 u84 84) u87 87),(zp true [11,31,37] [] 0 0 (by decide)),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2087,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),Z2087,Z2087⟩,⟨Z2876,(zp false [24,51] [40] 1 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [28,55] [32] 0 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.1⟩,⟨(R u90 Z1442 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.2.1.2.1.2.2,(zp true [31,37,61] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 (R u63 Z3265 63) 64),(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [7,14,47] [] 0 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R u90 Z927 90)⟩,⟨(R u64 Z1640 64),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3525,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,(zb 53 5 (by decide)),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),Z164⟩,⟨Z1153,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨(R u70 Z1985 70),(zp true [21,55,61] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2778,(zp false [18,20] [46] 0 1 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R (R Z375 u6 6) u16 16)⟩,⟨(R u90 Z1287 90),(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z605,(zp true [35,38] [32] 0 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z605⟩,⟨Z1506,(zp true [14,37,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.2.1.1.1.2,(zp true [35,37,38] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u64 Z3281 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z988 u87 87),(zp true [7,21,31] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1749,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u124 124),Z1749,Z1749⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3593,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 5 (by decide)),(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.1.2.2⟩,⟨Z1009,(zp true [7,26,55] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1838,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1838,Z1838⟩,⟨Z2648,(zp false [6,53] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 6 (by decide)),(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1203,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1203,Z1203⟩,⟨Z2051,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z2051,Z2051⟩,⟨(R (R Z2837 u87 87) u127 127),(zp false [20,39] [46] 0 1 (by decide)),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [21,47] [16] 1 0 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1385,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1385,Z1385⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,35,61] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3063 64),(zp false [39,54] [46] 0 1 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(zp true [47,55] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1582 63),(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3432,(zp false [3,23,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 3 (by decide)),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.2.2⟩,⟨Z1093,(zp true [7,31,61] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1876,(zp true [21,31,37] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,24] [46] 0 1 (by decide)) u16 16) u80 80),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zp true [7,47] [16] 1 0 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1221,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1221,Z1221⟩,⟨Z2067,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z2067,Z2067⟩,⟨Z2853,(zp false [23,51] [46] 0 1 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [22,59] [16] 1 0 (by decide)) u87 87) u124 124),(zp false [20,23,53] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1413,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1413,Z1413⟩,⟨(R u107 Z2241 107),(zp true [31,35,37] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3171 64),(zp false [3,6,54] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,11,37] [] 0 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1621 u127 127),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3495,(zp false [3,30,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 4 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.1.2.1.1⟩,⟨(R u70 Z1127 70),(zp true [7,38,55] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,38,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2754,(zp false [17,23] [40] 1 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R Z347 u87 87),(zp true [11,41] [32] 0 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨(R Z1253 u84 84),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2092,(zp true [26,28,55] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2885,(zp false [24,57] [40] 1 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1466,(zp true [14,28,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 (R u63 Z3269 63) 64),(zp false [3,17,18] [] 0 0 (by decide)),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z944,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),Z944,Z944⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3546,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z182,(m.conC 9 (by decide)),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),Z182⟩,⟨Z1157,(zp true [11,14,35] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2006,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Z2006,Z2006⟩,⟨Z2783,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(zp false [17,51,53] [] 0 0 (by decide)),(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1337 90),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2173,(zp true [26,47,61] [] 0 0 (by decide)),Z2173,Z2173⟩,⟨(R Z2968 u26 26),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [35,59] [32] 0 0 (by decide)) u124 124),(zp false [23,33,39] [] 0 0 (by decide)),(R Z616 u80 80)⟩,⟨(R Z1514 u94 94),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.1.2.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3317,(zp false [3,18,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z993,(zp true [7,21,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1768,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨Z2575,(zp false [3,57] [40] 1 0 (by decide)),Z2575,Z2575⟩,⟨Z3604,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 33 3 (by decide)),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z998,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z998,Z998⟩,⟨Z1781,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk113.2.1.2.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 57 4 (by decide)),(R (R (zp false [15,24,51] [] 0 0 (by decide)) u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1162,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1162,Z1162⟩,⟨(R Z2021 u47 47),(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2795 63),(zp false [18,51] [46] 0 1 (by decide)),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z386,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(zp false [18,20,30] [] 0 0 (by decide)),Z386⟩,⟨(R u90 Z1348 90),(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2179,(zp true [28,31,37] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨(R u90 Z2990 90),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [37,55] [32] 0 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk45.1.1.2.1.2.1⟩,⟨Z1523,(zp true [14,47,55] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk45.2.2.1.1.1,(zp true [35,38,61] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3328,(zp false [3,20,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 4 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1050,(zp true [7,28,47] [] 0 0 (by decide)),Z1050,Z1050⟩,⟨Z1850,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1850,Z1850⟩,⟨Z2654,(zp false [9,33] [46] 0 1 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 62 5 (by decide)),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1210,(zp true [11,21,41] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2056,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z2056,Z2056⟩,⟨(R u64 Z2842 64),(zp false [20,57] [46] 0 1 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z474,(zp true [21,61] [32] 0 1 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z474⟩,⟨Z1397,(zp true [14,21,28] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.1.1,(zp true [28,38,55] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3105,(zp false [51,57] [46] 0 1 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [55,59] [16] 0 0 (by decide)) u124 124),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1587 63),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk49.1.1.1.2.1,(zp true [37,41,61] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3439,(zp false [3,27,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 44 3 (by decide)),(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.1.2.2⟩,⟨Z1099,(zp true [7,35,55] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1883,(zp true [21,35,38] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z308,(R (zp true [7,59] [32] 0 0 (by decide)) u124 124),(zp false [17,20,23] [] 0 0 (by decide)),Z308⟩,⟨Z1226,(zp true [11,28,31] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨Z2078,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z2078,Z2078⟩,⟨(R u64 Z2858 64),(zp false [23,57] [46] 0 1 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,47] [32] 0 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1422,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1422,Z1422⟩,⟨bk43.2.1.2.1.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z883,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(zp false [30,33,39] [] 0 0 (by decide)),Z883⟩,⟨Z1626,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨bk113.1.1.2.2.2.2,(zp true [41,47,61] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3505,(zp false [3,51,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,(zb 51 4 (by decide)),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z139⟩,⟨(R u70 Z1137 70),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1965 u6 6),(zp true [21,41,55] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2768,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z352 u87 87),(zp true [11,61] [16] 1 0 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨(R Z1276 u26 26),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2097,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z2097,Z2097⟩,⟨(R Z2891 u128 128),(zp false [27,53] [40] 1 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [31,47] [32] 0 1 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨Z1475,(zp true [14,31,47] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk45.1.2.1.2.2.2,(zp true [31,41,61] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u64 (R u63 Z3274 63) 64),(zp false [3,17,30] [] 0 0 (by decide)),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z960,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z960,Z960⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,24] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3557,(zp false [6,17,20] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 35 1 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z1002,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1002,Z1002⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u124 124),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,27] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 8 (by decide)),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.2.1.2.2.2⟩,⟨Z1166,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1166,Z1166⟩,⟨Z2043,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z2043,Z2043⟩,⟨(R u63 Z2807 63),(zp false [18,57] [40] 1 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u70 Z395 70),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u70 Z395 70)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2204 u110 110),(zp true [28,31,55] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk43.2.2.2.1.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [38,55] [32] 0 1 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [14,55,61] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3392,(zp false [3,20,54] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 1 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1065,(zp true [7,31,35] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1859,(zp true [21,26,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zp true [7,14] [32] 0 1 (by decide)),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1214,(zp true [11,21,61] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2060,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z2060,Z2060⟩,⟨Z2846,(zp false [23,27] [46] 0 1 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(zp false [18,51,54] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1404,(zp true [14,21,38] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.1.2.2.1.1,(zp true [28,41,61] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z773 u80 80)⟩,⟨(R u63 Z1591 63),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3464,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 1 (by decide)),(R (R (zp false [15,18,33] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.1.2.1.2.2⟩,⟨Z1106,(zp true [7,37,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1887,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z328,(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z328⟩,⟨Z1243,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1243,Z1243⟩,⟨Z2084,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u124 124),Z2084,Z2084⟩,⟨Z2870,(zp false [24,33] [40] 1 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨Z1432,(zp true [14,26,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.1.2.2.2,(zp true [31,37,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [7,14,31] [] 0 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R Z907 u26 26)⟩,⟨(R u64 Z1634 64),(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.1.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3519,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,(zb 53 2 (by decide)),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Z159⟩,⟨Z1150,(zp true [7,47,61] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u70 Z1973 70),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2774,(zp false [17,53] [40] 1 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨Z363,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z363⟩,⟨(R u90 Z1283 90),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2101,(zp true [26,38,55] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨bk49.2.2.2.1.1,(zp false [27,57] [46] 0 1 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z590 u16 16)⟩,⟨Z1492,(zp true [14,35,55] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨(R (R u45 Z2312 45) u47 47),(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u64 Z3278 64),(zp false [3,18,20] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1731,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3577,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 1 (by decide)),(R (R (zp false [9,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.1.1⟩,⟨Z1006,(zp true [7,26,28] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2645,(zp false [6,33] [46] 0 1 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 1 (by decide)),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1173,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1173,Z1173⟩,⟨Z2048,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z2048,Z2048⟩,⟨(R Z2834 u127 127),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(zp false [18,24,51] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1360,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.1,(zp true [28,35,38] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3047 u124 124) u127 127),(zp false [33,53] [46] 0 1 (by decide)),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [41,55] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.2⟩,⟨(R u63 Z1576 63),(R (zp true [19,21,31] [] 0 0 (by decide)) u84 84),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2435,(zp true [37,38,41] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3399,(zp false [3,23,39] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 0 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.1.2.1⟩,⟨(R Z1089 u87 87),(zp true [7,31,47] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,(zp true [21,28,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z289 70),(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),(R u70 Z289 70)⟩,⟨Z1218,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1218,Z1218⟩,⟨Z2064,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u124 124),Z2064,Z2064⟩,⟨Z2850,(zp false [23,33] [40] 1 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(zp false [20,23,33] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1410,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1410,Z1410⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3153 u127 127),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,11,28] [] 0 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1604,(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87) u124 124),Z1604,Z1604⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3489,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 5 (by decide)),(R (R (zp false [15,18,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.1.2.2.2⟩,⟨Z1122,(zp true [7,37,61] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨bk45.1.1.2.2.1,(zp true [21,37,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2748,(zp false [17,18] [46] 0 1 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z335,(zp true [11,35] [32] 0 1 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),Z335⟩,⟨(R (R Z1250 u84 84) u87 87),(zp true [11,31,38] [] 0 0 (by decide)),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2089,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u124 124),Z2089,Z2089⟩,⟨Z2878,(zp false [24,51] [46] 0 1 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.1⟩,⟨Z1445,(zp true [14,28,35] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.2.1.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3266 63) 64),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R Z932 u84 84),(zp true [7,14,55] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u64 Z1643 64),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.2.1.1,(zp false [3,6] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3540,(R (R (zp false [6,15,24] [] 0 0 (by decide)) u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,(zb 54 0 (by decide)),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),Z172⟩,⟨Z1154,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1154,Z1154⟩,⟨(R u70 Z1988 70),(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2780,(zp false [18,23] [46] 0 1 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R Z376 u6 6),(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z376 u6 6)⟩,⟨Z1306,(zp true [11,38,61] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [26,41,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2942,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z611,(zp true [35,47] [32] 0 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z611⟩,⟨Z1507,(zp true [14,37,55] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.2,(zp true [35,37,41] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3282 64),(zp false [3,18,30] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z990,(zp true [7,21,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1754,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1754,Z1754⟩,⟨bk113.2.1.1.1.1,(zp false [3,53] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3598,(zp false [6,20,51] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 0 (by decide)),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.2.2.2⟩,⟨Z1010,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1010,Z1010⟩,⟨Z1840,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1840,Z1840⟩,⟨Z2649,(zp false [6,54] [46] 0 1 (by decide)),Z2649,Z2649⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 1 (by decide)),(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1204,(zp true [11,21,26] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2052,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u124 124),Z2052,Z2052⟩,⟨(R (R Z2838 u87 87) u127 127),(zp false [20,51] [46] 0 1 (by decide)),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [21,47] [32] 0 1 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.1⟩,⟨Z1388,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1388,Z1388⟩,⟨(R (R u43 Z2225 43) u47 47),(zp true [28,37,41] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u64 Z3065 64),(zp false [51,53] [40] 1 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z724,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(zp false [27,53,57] [] 0 0 (by decide)),Z724⟩,⟨Z1583,(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(zp true [37,38,61] [] 0 0 (by decide)),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,⟨Z3433,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 5 (by decide)),(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.1⟩,⟨(R Z1094 u87 87),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(zp true [21,31,38] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u80 80),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zp true [7,47] [32] 0 1 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u70 Z296 70)⟩,⟨Z1222,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z1222,Z1222⟩,⟨Z2068,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z2068,Z2068⟩,⟨(R u64 Z2854 64),(zp false [23,53] [40] 1 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [22,59] [32] 0 1 (by decide)) u87 87) u124 124),(zp false [20,23,54] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1418,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1418,Z1418⟩,⟨Z2242,(zp true [31,35,38] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3173 64),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,11,38] [] 0 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨bk113.1.1.2.2.1,(zp true [38,55,61] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3496,(zp false [3,30,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 0 (by decide)),(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1128,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1128,Z1128⟩,⟨Z1939,(zp true [21,38,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2756,(zp false [17,23] [46] 0 1 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z348,(zp true [11,47] [32] 0 1 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z348⟩,⟨Z1254,(zp true [11,31,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2093,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z2093,Z2093⟩,⟨(R Z2887 u128 128),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z559,(zp true [31,37] [32] 0 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z559⟩,⟨Z1467,(zp true [14,31,35] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.1,(zp true [31,38,61] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3270 63) 64),(zp false [3,17,20] [] 0 0 (by decide)),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z945,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z945,Z945⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3547,(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z185,(zb 57 0 (by decide)),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),Z185⟩,⟨Z1158,(zp true [11,14,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2015,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z2015,Z2015⟩,⟨Z2784,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u70 Z380 70),(zp true [14,61] [32] 0 1 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),(R u70 Z380 70)⟩,⟨(R u90 Z1341 90),(zp true [11,41,61] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z2175,Z2175⟩,⟨(R Z2970 u26 26),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(zp false [23,39,51] [] 0 0 (by decide)),(R Z617 u80 80)⟩,⟨(R Z1515 u94 94),(zp true [14,38,61] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.1.1.2,(zp true [35,37,61] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3318,(zp false [3,18,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z994,(zp true [7,21,55] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1772,(R (R (zp true [19,38,59] [] 0 0 (by decide)) u84 84) u124 124),Z1772,Z1772⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,57] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3613,(zp false [6,23,57] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 4 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z999,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z999,Z999⟩,⟨Z1782,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk113.2.1.2.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z192 u84 84),(m.conC 2 (by decide)),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1163,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1163,Z1163⟩,⟨Z2026,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z2026,Z2026⟩,⟨(R u63 Z2796 63),(zp false [18,53] [40] 1 0 (by decide)),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z389,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(zp false [18,20,51] [] 0 0 (by decide)),Z389⟩,⟨(R u90 Z1349 90),(zp true [11,55,61] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2201,(zp true [28,31,38] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u90 Z2991 90),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(zp false [23,53,54] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1528,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.2,(zp true [35,41,55] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3337,(zp false [3,20,33] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 5 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z1051,(zp true [7,28,55] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1853,(zp true [21,26,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2660,(zp false [9,39] [46] 0 1 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R u70 Z276 70),(zb 63 0 (by decide)),(R (R (zp false [15,33,54] [] 0 0 (by decide)) u16 16) u80 80),(R u70 Z276 70)⟩,⟨Z1211,(zp true [11,21,47] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2057,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Z2057,Z2057⟩,⟨Z2843,(zp false [23,24] [40] 1 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z483 u26 26)⟩,⟨Z1398,(zp true [14,21,31] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.1.2.2.2.1.1,(zp true [28,38,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [55,59] [32] 0 0 (by decide)) u124 124),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R Z750 u47 47)⟩,⟨(R u63 Z1588 63),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk49.1.1.1.2.2.1,(zp true [37,47,55] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3460,(zp false [3,27,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 5 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.2.1.1⟩,⟨Z1100,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1100,Z1100⟩,⟨Z1884,(zp true [21,35,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [15,33] [46] 0 1 (by decide)) u16 16) u80 80),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z309,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(zp false [17,20,27] [] 0 0 (by decide)),Z309⟩,⟨Z1227,(zp true [11,28,35] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z2080,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u87 87) u124 124),Z2080,Z2080⟩,⟨Z2859,(zp false [24,27] [40] 1 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,55] [16] 1 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1423,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1423,Z1423⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,35,61] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (zp false [3,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [7,11,61] [] 0 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),(R Z904 u26 26)⟩,⟨Z1627,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1627,Z1627⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3506,(zp false [3,51,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,(zb 51 5 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Z141⟩,⟨(R u70 Z1140 70),(zp true [7,41,61] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1966 u6 6),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2769,(zp false [17,30] [46] 0 1 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z353,(zp true [11,61] [32] 0 1 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),Z353⟩,⟨(R Z1278 u26 26),(zp true [11,35,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2098,(zp true [26,35,61] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨(R Z2892 u128 128),(zp false [27,53] [46] 0 1 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [31,55] [16] 1 0 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z587 u16 16)⟩,⟨Z1477,(zp true [14,31,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.1,(zp true [31,47,55] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u64 Z3275 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z962,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z962,Z962⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.1,(zp false [3,24] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3572,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 2 (by decide)),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1003,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),Z1003,Z1003⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2626,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 59 3 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.1.2.2.2.2⟩,⟨Z1167,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1167,Z1167⟩,⟨Z2044,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u124 124),Z2044,Z2044⟩,⟨Z2810,(zp false [18,57] [46] 0 1 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z398,(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(zp false [18,23,51] [] 0 0 (by decide)),Z398⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2206 u110 110),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(zp false [30,53] [46] 0 1 (by decide)),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(zp false [24,30,51] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨(R (R Z1545 u14 14) u26 26),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3393,(zp false [3,23,24] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 2 (by decide)),(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.2.1.1⟩,⟨Z1067,(zp true [7,31,37] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1862,(zp true [21,26,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2677 u84 84),(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u70 Z285 70),(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),(R u70 Z285 70)⟩,⟨Z1215,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1215,Z1215⟩,⟨Z2061,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z2061,Z2061⟩,⟨Z2847,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(zp false [20,23,27] [] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1407,(zp true [14,21,41] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.1.1.1.2.2,(zp true [28,47,55] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z774 u80 80)⟩,⟨(R u63 Z1592 63),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2505 49),(zp true [37,55,61] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 2 (by decide)),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u80 80),bk1.2.1.2.1.1⟩,⟨Z1108,(zp true [7,37,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1888,(zp true [21,35,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z330,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [17,20,51] [] 0 0 (by decide)),Z330⟩,⟨Z1247,(zp true [11,28,61] [] 0 0 (by decide)),Z1247,Z1247⟩,⟨Z2085,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z2085,Z2085⟩,⟨Z2872,(zp false [24,33] [46] 0 1 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.1⟩,⟨Z1433,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1433,Z1433⟩,⟨bk43.2.1.1.2.2.1,(zp true [31,37,55] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [7,14,35] [] 0 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R Z908 u26 26)⟩,⟨Z1636,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(zp true [47,55,61] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,(zb 53 3 (by decide)),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),Z160⟩,⟨Z1151,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨(R u70 Z1979 70),(zp true [21,47,61] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2775,(zp false [17,53] [46] 0 1 (by decide)),Z2775,Z2775⟩⟩,⟨⟨Z372,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z372⟩,⟨(R u90 Z1284 90),(zp true [11,37,61] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,38,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [31,61] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z591 u16 16)⟩,⟨Z1503,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1503,Z1503⟩,⟨bk109.2.1.1.2.1,(zp true [31,55,61] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u64 Z3279 64),(zp false [3,18,23] [] 0 0 (by decide)),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1742,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3578,(zp false [6,18,51] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 2 (by decide)),(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.1.2.2⟩,⟨Z1007,(zp true [7,26,41] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2646,(zp false [6,39] [46] 0 1 (by decide)),Z2646,Z2646⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(m.conC 7 (by decide)),(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1201,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1201,Z1201⟩,⟨Z2049,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z2049,Z2049⟩,⟨(R (R Z2835 u87 87) u127 127),(zp false [20,30] [46] 0 1 (by decide)),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨Z1362,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨bk43.1.2.2.1.2.1,(zp true [28,35,55] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 Z3053 64),(zp false [33,57] [46] 0 1 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.1⟩,⟨(R u63 Z1579 63),(R (zp true [19,21,35] [] 0 0 (by decide)) u84 84),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2457 u16 16) u47 47),(zp true [37,38,47] [] 0 0 (by decide)),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3417,(zp false [3,23,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 42 1 (by decide)),(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R Z1090 u87 87),(zp true [7,31,55] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1873,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1873,Z1873⟩,⟨Z2681,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [7,37] [32] 0 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1219,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1219,Z1219⟩,⟨Z2065,(R (zp true [22,37,61] [] 0 0 (by decide)) u87 87),Z2065,Z2065⟩,⟨(R u64 Z2851 64),(zp false [23,33] [46] 0 1 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),(zp false [20,23,39] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1411,(zp true [14,21,61] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.1.2.2.1,(zp true [28,55,61] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3158,(zp false [3,6,30] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,11,31] [] 0 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1610,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.2,(zp true [38,47,55] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3491,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 0 (by decide)),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.2.1.1⟩,⟨(R u70 Z1124 70),(zp true [7,38,41] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2749,(zp false [17,20] [40] 1 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z341,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z341⟩,⟨(R Z1251 u87 87),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2090,(zp true [26,28,35] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2879,(zp false [24,53] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,35] [16] 0 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1451 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.2.1.1,(zp true [31,38,47] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R (zp false [3,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z936,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z936,Z936⟩,⟨Z1656,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1656,Z1656⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,9] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3543,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z174,(m.conC 3 (by decide)),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),Z174⟩,⟨Z1155,(zp true [11,14,21] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R Z1990 u110 110),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2781,(zp false [18,24] [46] 0 1 (by decide)),Z2781,Z2781⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zp true [14,55] [16] 1 0 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1335 90),(zp true [11,41,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [26,47,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2946,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z612 u80 80)⟩,⟨Z1510,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1510,Z1510⟩,⟨bk109.1.2.2.1.1,(zp true [35,37,47] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3283 64),(zp false [3,18,51] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z991,(zp true [7,21,37] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1755,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,53] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3601,(zp false [6,20,53] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 1 (by decide)),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z1014,(zp true [7,26,61] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1841,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1841,Z1841⟩,⟨Z2650,(zp false [9,20] [46] 0 1 (by decide)),Z2650,Z2650⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 2 (by decide)),(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.2.2.1.1⟩,⟨Z1206,(zp true [11,21,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2053,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z2053,Z2053⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [20,53] [40] 1 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z455,(zp true [21,55] [32] 0 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z455⟩,⟨Z1391,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨bk107.1.2.2.2.2.1,(zp true [28,37,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3067,(zp false [51,53] [46] 0 1 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R (R Z746 u16 16) u47 47)⟩,⟨Z1584,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(zp true [37,41,47] [] 0 0 (by decide)),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3434,(zp false [3,24,30] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 44 0 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1095,(zp true [7,35,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1880,(zp true [21,31,47] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z300,(zp true [7,55] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z300⟩,⟨Z1223,(zp true [11,26,55] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2069,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u87 87) u124 124),Z2069,Z2069⟩,⟨(R u64 Z2855 64),(zp false [23,53] [46] 0 1 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(zp false [20,23,57] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1419,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3176,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z3176,Z3176⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,41] [] 0 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3498,(zp false [3,33,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 1 (by decide)),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),bk65.2.1.1.2.2.1⟩,⟨(R u70 Z1131 70),(zp true [7,38,61] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1943,(zp true [21,38,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2757,(zp false [17,24] [46] 0 1 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R Z349 u87 87),(zp true [11,55] [32] 0 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1266,(zp true [11,35,41] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2094,(zp true [26,28,61] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨(R Z2888 u128 128),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z565,(zp true [31,38] [32] 0 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z565⟩,⟨Z1468,(zp true [14,31,37] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.1.2.2.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 (R u63 Z3271 63) 64),(zp false [3,17,23] [] 0 0 (by decide)),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z957,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z957,Z957⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3551,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(zb 57 1 (by decide)),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1159,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨(R Z2017 u47 47),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2785,(zp false [18,30] [46] 0 1 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u70 Z382 70),(R (R (zp true [19,22] [32] 0 1 (by decide)) u84 84) u87 87),(zp false [17,53,57] [] 0 0 (by decide)),(R u70 Z382 70)⟩,⟨(R u90 Z1342 90),(zp true [11,47,55] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,(zp true [26,55,61] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R Z2971 u26 26),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,(zp true [35,61] [32] 0 1 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z618⟩,⟨(R Z1516 u94 94),(zp true [14,41,55] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.2.1.1,(zp true [35,38,47] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3322,(zp false [3,20,23] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z995,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z995,Z995⟩,⟨Z1778,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3620,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
