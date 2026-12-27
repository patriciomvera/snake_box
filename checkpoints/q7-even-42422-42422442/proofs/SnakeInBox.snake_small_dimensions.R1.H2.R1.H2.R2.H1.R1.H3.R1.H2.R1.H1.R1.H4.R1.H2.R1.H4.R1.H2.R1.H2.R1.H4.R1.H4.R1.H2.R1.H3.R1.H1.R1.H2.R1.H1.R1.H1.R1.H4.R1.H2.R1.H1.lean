import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 1044936280431722552) (lf 57349)) (node (lf 127005875314855) (lf 102265521143866) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 819747499614322728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 792724803009429512) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3473749) (lf 1153052362329145452) (lf 92919001325703)) (node (lf 130304812884139) (lf 756683910691487760) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893197963) (lf 113262583201856) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040712) (lf 8781505941087655018510) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 927828394321764486) (lf 107212048400400) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015777091735) (lf 6715389545532692463640) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 1008908579568877626) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438291535) (lf 104465953177656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 828746454143238280) (lf 107213927448620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 2023575) (lf 14966669354) (lf 2023575) (lf 2023575)) (node (lf 2023655) (lf 8781496945983028166692) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3391789) (lf 1044942877501489220) (lf 1597587)) (node (lf 57727112224777) (lf 1080973874818842696) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 113261241024556) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 140749300629512) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3195235) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449600043) (lf 131951059927056) (lf 7449600043) (lf 7449600043)) (node (lf 15906513101) (lf 131955086458956) (lf 15906513101) (lf 15906513101)) (node (lf 15638241449) (lf 97867541135396) (lf 15638241449) (lf 15638241449))) (node (node (lf 14027202705) (lf 89620399226904) (lf 14027202705) (lf 14027202705)) (node (lf 35737953443865) (lf 10201579544) (lf 35737953443865) (lf 35737953443865)) (node (lf 8855446076609906966672) (lf 1080969472007602240) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695761) (lf 134153170223166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671579283) (lf 13422362691) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705567) (lf 7084387480700872769566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777865) (lf 1004417077522071594) (lf 1777865) (lf 1777865)) (node (lf 15638143161) (lf 855780697364217894) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 8781505964177399201848) (lf 13221666949)) (node (lf 128105521160357) (lf 123153624596547) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 900814491930394668) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 8781695088973470040072) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758734475) (lf 3178869) (lf 13758734475) (lf 13758734475)) (node (lf 132503030800529) (lf 864770301614358544) (lf 132503030800529) (lf 132503030800529)) (node (lf 8781650092566125297862) (lf 16107159664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 129753513033766) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876947) (lf 1008913529518686238) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399019) (lf 7600923333064909127704) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771141) (lf 8855446073854818779212) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347153) (lf 17181802604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777367054) (lf 16107462768) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260921) (lf 900806795214782494) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810587) (lf 1062965523287736382) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 8781695105466144456742) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122313) (lf 3424585) (lf 7674728344649111994430) (lf 1122313)) (node (lf 837764100167843978) (lf 8855121781696298680336) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311039013001) (lf 116560447045686) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 6936723447322287325198) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301739535) (lf 3408255) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 6346391613663047041048) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750395977) (lf 100064014860342) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 11946819634) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159251) (lf 11544059948) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 1008889887736987672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 581655) (lf 9127485448) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 801737501701455908) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 954870335600754742) (lf 1466531) (lf 1466531)) (node (lf 141300197695665) (lf 86869875327006) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389369941) (lf 101164197019656) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 8707691958588081111082) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 882808892869345340) (lf 1138821)) (node (lf 1035920284480454790) (lf 900827140743299136) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840344261) (lf 864783495888109608) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 1153012773199069192) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3473751) (lf 92918464454789) (lf 92918464454789)) (node (lf 12685025453) (lf 7527046280379342618640) (lf 12685025453) (lf 12685025453)) (node (lf 59928820162629) (lf 12885917760) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960348811304) (lf 93468420816916) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 149534722342920) (lf 878296495538143256) (lf 149534722342920) (lf 149534722342920)) (node (lf 135801968418983) (lf 7600833261072361553944) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178595473) (lf 900825486912454720) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 130854232637496) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972878684850667656) (lf 12214362166) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823350956091) (lf 112160789856286) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385289) (lf 14966816828) (lf 5973385289) (lf 5973385289)) (node (lf 17249001717) (lf 1153025969217847332) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 1071971072335528016) (lf 4630585349)) (node (lf 92919941079177) (lf 1008918479804039244) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 11543740460) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 1153022668803866632) (lf 1925351) (lf 1925351))) (node (node (lf 1171595) (lf 3309929) (lf 1171595) (lf 1171595)) (node (lf 7449403407) (lf 7084369458605781860368) (lf 7449403407) (lf 7449403407)) (node (lf 8707854109071898132676) (lf 123159127523406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 107763145932836) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82814444134824463330082835) (lf 774708756708950046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719513) (lf 8264961083723387158552) (lf 106115288719513) (lf 106115288719513)) (node (lf 942163) (lf 8855355999663247949896) (lf 942163) (lf 942163)) (node (lf 1657386792662138960) (lf 129755526299716) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12684845205) (lf 13691805772) (lf 12684845205) (lf 12684845205)) (node (lf 8523341855) (lf 8264979101420431556638) (lf 8523341855) (lf 8523341855)) (node (lf 1007709) (lf 116011631509572) (lf 1007709) (lf 1007709)) (node (lf 1108019664322756792) (lf 140749300875302) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 8781713129760258621496) (lf 2617319431)) (node (lf 128104984289417) (lf 131954482577520) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 8855364991469339918380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 91268994875406) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734481) (lf 3309941) (lf 13758734481) (lf 13758734481)) (node (lf 1080961228892078224) (lf 8855337954478412857360) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781650092016033906830) (lf 7527109351664846848054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 11812552746) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14295441557) (lf 107212987940894) (lf 14295441557) (lf 14295441557)) (node (lf 105016045559987) (lf 864774699660869656) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406036) (lf 112158642765900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506789224625) (lf 792724804888477732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 999886538786652302) (lf 1597564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926223028284) (lf 918821193724297246) (lf 175926223028284) (lf 175926223028284)) (node (lf 1728715) (lf 1044951125986181200) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 801737502104109098) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 40133852274697) (lf 3457357) (lf 8781713133058793504830) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 6715326490739862650896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 12214845494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 7010528438015769264142) (lf 1892455) (lf 1892455))) (node (node (lf 5301854223) (lf 3539327) (lf 5301854223) (lf 5301854223)) (node (lf 1499191) (lf 7084261376612771282968) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 8855301948771138011194) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218402152652) (lf 13154779204) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1253401) (lf 878301994438541356) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 83571340443672) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827033) (lf 950363984107126792) (lf 1827033) (lf 1827033)) (node (lf 1675403390463279188) (lf 882802294994272292) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10773348923200854310916) (lf 100066497888310) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 105564391079976) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843421) (lf 127552476479496) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 8781496949281563050026) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1071960077219250236) (lf 1138823)) (node (lf 31338833174565) (lf 1080971125838446656) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 1008898683830009896) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 1153014972222357512) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884133) (lf 100065222246416) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802504266) (lf 116561655005256) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789404841) (lf 129752305074196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 149538950225928) (lf 878301993096364056) (lf 149538950225928) (lf 149538950225928)) (node (lf 9076653869361651925142) (lf 105563317338136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556881) (lf 7822347334334842257472) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080995317913796814) (lf 114361826410556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080595979) (lf 12482797626) (lf 2080595979) (lf 2080595979)) (node (lf 4362592287) (lf 131951999451166) (lf 4362592287) (lf 4362592287)) (node (lf 5973286937) (lf 15839518828) (lf 5973286937) (lf 5973286937)) (node (lf 16577798329) (lf 1153035864822644772) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1122437) (lf 3522871) (lf 140753059053672) (lf 1122437)) (node (lf 128104984289447) (lf 1008919579315667022) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165191) (lf 7527091331768779194412) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766697) (lf 819734305340571664) (lf 106114751766697) (lf 106114751766697)) (node (lf 100948774286038799349235726) (lf 123159530176596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 130852890460196) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 10603749406) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 7379535382582227583000) (lf 12416639129) (lf 12416639129)) (node (lf 1990867) (lf 927851482723237960) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 129756331606096) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14832607381) (lf 14228414548) (lf 14832607381) (lf 14832607381)) (node (lf 105015911309471) (lf 7600923336363444011038) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007691) (lf 127558315540584) (lf 1007691) (lf 1007691)) (node (lf 8523849851) (lf 8781478932684030279718) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 7674728343549600366652) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 5829855753602429288464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 1008900882987483180) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 114358739402766) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648376964) (lf 3219847) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 1466419) (lf 918813497142902800) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 8265006136212335362102) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 104465013653546) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080579607) (lf 864783498371137576) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393259) (lf 8265060162915189489688) (lf 138001394393259) (lf 138001394393259)) (node (lf 729159) (lf 1008919574685155406) (lf 729159) (lf 729159)) (node (lf 9445818464107209818288) (lf 8781397866791225835556) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8191210140077751713934) (lf 1597566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 927828393113272350) (lf 106115691421873) (lf 106115691421873)) (node (lf 1663131) (lf 140753059438696) (lf 1663131) (lf 1663131)) (node (lf 17248952545) (lf 882802295396925482) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 1153035866970128452) (lf 79791760533807327459983364)) (node (lf 59927477723179) (lf 8264852992934283558928) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 113262180548666) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 855780695753605134) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 10939924496) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855654) (lf 8855148807692109463576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843385361) (lf 8855337977568157040698) (lf 62127843385361) (lf 62127843385361)) (node (lf 1067481769849749676) (lf 15973351534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573011789929414664) (lf 918828892922937388) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1423172670715281452) (lf 756691607138664478) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728711) (lf 116010289053710) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 1071953479344177188) (lf 16443547861) (lf 16443547861))) (node (node (lf 1026915284316102818) (lf 878307492936286266) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 581699) (lf 123156577386536) (lf 581699) (lf 581699)) (node (lf 794719) (lf 17180983304) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 1153025969620500522) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1062953977476120638) (lf 1204363)) (node (lf 57728185999399) (lf 918844288233209928) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 102266124582956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 882802293115224072) (lf 843877) (lf 843877))) (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228210727) (lf 112159850332176) (lf 4228210727) (lf 4228210727)) (node (lf 13758980293) (lf 13422805064) (lf 13758980293) (lf 13758980293)) (node (lf 16175145189) (lf 1062946279015677972) (lf 16175145189) (lf 16175145189))) (node (node (lf 97316511015049) (lf 900827138058944536) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515577) (lf 116558433779736) (lf 1515577) (lf 1515577)) (node (lf 132505178546321) (lf 927847084810944576) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 17181409340) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 12885450816) (lf 1302683) (lf 1302683)) (node (lf 34638576148511) (lf 7084369466302363254814) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368537) (lf 116010289233956) (lf 14564368537) (lf 14564368537)) (node (lf 16443449529) (lf 1153051257985663012) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1220741) (lf 3391803) (lf 8707718984583891894322) (lf 1220741)) (node (lf 101716705222821) (lf 116559172304980) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453641) (lf 7527172396562072010796) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1153025967338799112) (lf 1990819) (lf 1990819))) (node (node (lf 1187979) (lf 3457393) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 837748703850086416) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858300559) (lf 131956428636256) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 11812519974) (lf 15906726059) (lf 15906726059))) (node (node (lf 46730922074117) (lf 864780749256523806) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416524441) (lf 837753101896597528) (lf 12416524441) (lf 12416524441)) (node (lf 64327135043605) (lf 109959619510344) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 134155988795496) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 34636696870935) (lf 15033720928) (lf 34636696870935) (lf 34636696870935)) (node (lf 105565935583390) (lf 864777998195752990) (lf 105565935583390) (lf 105565935583390)) (node (lf 1827037) (lf 134154580000884) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 8707718977986822127654) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8781587031169715273788) (lf 13355835527)) (node (lf 3959791659) (lf 7084234350616960499728) (lf 3959791659) (lf 3959791659)) (node (lf 114912455598217) (lf 105565330604086) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 6125057700878335901710) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204103) (lf 3473789) (lf 17043571204103) (lf 17043571204103)) (node (lf 11289920815357025861650) (lf 8855446040869469945872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523123217) (lf 927841587118587958) (lf 44535523123217) (lf 44535523123217)) (node (lf 59930162339885) (lf 129753781469226) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10671562903) (lf 1008913530189774888) (lf 10671562903) (lf 10671562903)) (node (lf 105015911211163) (lf 927825094444171288) (lf 105015911211163) (lf 105015911211163)) (node (lf 974931) (lf 116556689277012) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 6936741473815424745508) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 8855446048566051340318) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321749) (lf 90169080578056) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 1071953479746830378) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014209028) (lf 3539279) (lf 8781713142954398154832) (lf 79791760605869320014209028)) (node (lf 11879686315) (lf 92368640737296) (lf 11879686315) (lf 11879686315)) (node (lf 13893214411) (lf 12483264570) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 7010591488410552565774) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 878301992559493136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957927) (lf 7084306412609045069848) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 927843786276061242) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523751535) (lf 104465550524466) (lf 8523751535) (lf 8523751535))) (node (node (lf 84122774184073) (lf 1008900885470511148) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559227) (lf 6862963501421172195358) (lf 12953559227) (lf 12953559227)) (node (lf 2023647) (lf 14161313828) (lf 2023647) (lf 2023647)) (node (lf 7986896951) (lf 8707691955289546227748) (lf 7986896951) (lf 7986896951))) (node (node (lf 1368103) (lf 954865386523361338) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 6863008542915004121128) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 6936714436824497684488) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 1153051258388316202) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3473689) (lf 1062950678941237304) (lf 155655)) (node (lf 127005875298439) (lf 107214866972730) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 837761898123837480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 6936723444023752441864) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3490133) (lf 1153055660864077932) (lf 110511187370119)) (node (lf 15906218155) (lf 94567664025616) (lf 15906218155) (lf 15906218155)) (node (lf 8634004080183119200394) (lf 116561118134336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960349040680) (lf 8781587005880947834894) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 927828394254614662) (lf 107212048416784) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505339063) (lf 6862963498122637312024) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858284177) (lf 1080966173472718906) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523735143) (lf 107764488110136) (lf 8523735143) (lf 8523735143))) (node (node (lf 972861642219094152) (lf 107213927465004) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244535) (lf 102265185058846) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002143725928598) (lf 1728688) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023607) (lf 1153024869706203172) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1062957276011003972) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 109964250021960) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912860231) (lf 116559775957036) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 6936804508817045258248) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 3309923) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7449436175) (lf 9664692240) (lf 7449436175) (lf 7449436175)) (node (lf 14832738501) (lf 13691224140) (lf 14832738501) (lf 14832738501)) (node (lf 128108474212521) (lf 101166076067876) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 936845489248256136) (lf 107212585271320) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11511056563710617518104) (lf 6863008534118911098904) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8855446076609906933904) (lf 105561572999232) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 17181425726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579275) (lf 13423370312) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 7379535385880762466334) (lf 4228309023) (lf 4228309023)) (node (lf 14564270233) (lf 116011094638652) (lf 14564270233) (lf 14564270233)) (node (lf 1153056760913527000) (lf 936845490657034278) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 1153025970560024632) (lf 13221798021)) (node (lf 128104447385737) (lf 123158389555296) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 7600977387255553949740) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 1153049057083326472) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187973) (lf 3195253) (lf 1187973) (lf 1187973)) (node (lf 132504104607889) (lf 864770301748576272) (lf 132504104607889) (lf 132504104607889)) (node (lf 8191291231262545068174) (lf 1032316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 130853024677926) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 1080971123556745246) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064487979) (lf 7822284261949826400280) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 1008918475039309900) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 17181818990) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 86441664369572064459407374) (lf 16107044931) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 7600977379558972555294) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 1098994320306765886) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 1153049059096592422) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 40133852209159) (lf 3375437) (lf 1153029269497610302) (lf 40133852209159)) (node (lf 1053944578930204834) (lf 684626316519211024) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035209) (lf 123157516910646) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 7010510423617259749390) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 3441023) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089971177395601554) (lf 86871619387416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 7527136375461634375738) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 12349472824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546503) (lf 11543273516) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150619963546) (lf 1008889887871205400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974871) (lf 9127583752) (lf 974871) (lf 974871)) (node (lf 68727329415253) (lf 828759099465728036) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351717) (lf 1008913531129298998) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 94569274638376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8389369933) (lf 103363220307976) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 7010609518202224869418) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 936852088397889596) (lf 1204357)) (node (lf 8486322021408760414342) (lf 918841539252813888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 7527172394363048755240) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345474257) (lf 792727002032717832) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812916909) (lf 7600833256674315042832) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 12885934144) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960214593576) (lf 11812372500) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1225023080250851336) (lf 10200834072) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802505322663) (lf 8855211858086892765208) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556937) (lf 8855355995265201438784) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 17181376568) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972878684850651272) (lf 13087719478) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 113260301500446) (lf 4362592311) (lf 4362592311)) (node (lf 5973385241) (lf 14161526846) (lf 5973385241) (lf 5973385241)) (node (lf 16577896633) (lf 8560226089090658467876) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 140751448440912) (lf 2483200005)) (node (lf 128104447402149) (lf 1080976073842098252) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 11543756844) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 7231970428395444469768) (lf 1990887) (lf 1990887))) (node (node (lf 1269899) (lf 3342697) (lf 1269899) (lf 1269899)) (node (lf 1360121175145234446) (lf 7379517363785671557136) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 15638012073) (lf 114360215797796) (lf 15638012073) (lf 15638012073))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 819738703387082776) (lf 12953526455) (lf 12953526455)) (node (lf 679955) (lf 918844283468480584) (lf 679955) (lf 679955)) (node (lf 1657386792527921232) (lf 130855037943876) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1548443) (lf 13825761358) (lf 1548443) (lf 1548443)) (node (lf 106115691405495) (lf 837756400431480862) (lf 106115691405495) (lf 106115691405495)) (node (lf 761883) (lf 116012436815952) (lf 761883) (lf 761883)) (node (lf 1153056760108089528) (lf 6936804525309719674918) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 8707718990081450033212) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 131954482593904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485861384) (lf 927836089560449068) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 11812323342) (lf 7315693605) (lf 7315693605))) (node (node (lf 1417349) (lf 3252619) (lf 1417349) (lf 1417349)) (node (lf 1080969475564863632) (lf 7600977371862391160848) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1712209) (lf 7822257256844736544822) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 97867943788586) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408773) (lf 11275624488) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 864774699795087384) (lf 105016045559979) (lf 105016045559979)) (node (lf 9002984002601856041108) (lf 954876379022393422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419117745) (lf 6936723459416915230756) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 999903581552459926) (lf 1032227) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223028280) (lf 918821193858514974) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056403) (lf 1071979320820219984) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 828759099868381226) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 40134926016521) (lf 3490125) (lf 1153051259730493502) (lf 40134926016521)) (node (lf 1417261) (lf 6862900443329807499280) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 105565599039546) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 8781415869095107444750) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 878285499884830736) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638441930803) (lf 7379409281792660979736) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843418129) (lf 864793391358541882) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152620) (lf 13960085584) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 31337759301653) (lf 837764099630121004) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723839311931) (lf 92369580261406) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777863) (lf 140751649439752) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798484) (lf 936845490522816548) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95119098552453) (lf 107214598537270) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231119024) (lf 109962437656616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832804045) (lf 129751499767816) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 1153024870108856362) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 140750106263612) (lf 1204359)) (node (lf 22542605918217) (lf 105564056027200) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 1008898683964227624) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942040) (lf 828759097586679816) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92919001391241) (lf 3408225) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218149) (lf 102264245534736) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504260) (lf 123158724870216) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15638257865) (lf 17181081620) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956873) (lf 878304192119652376) (lf 9731956873) (lf 9731956873)) (node (lf 9076626847213796245654) (lf 109961363914776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579089) (lf 8265069192104676802624) (lf 132505178579089) (lf 132505178579089)) (node (lf 131957436268750) (lf 127555966140476) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 3959676955) (lf 13087752250) (lf 3959676955) (lf 3959676955)) (node (lf 8523358271) (lf 10604216350) (lf 8523358271) (lf 8523358271)) (node (lf 15101272277) (lf 15973638254) (lf 15101272277) (lf 15101272277)) (node (lf 17248985273) (lf 8781695104366632828964) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 1071986465498316908) (lf 10000343173)) (node (lf 101716168335497) (lf 113260637421646) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486430125394151096454) (lf 7600878308063751618604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 8781496930589865377800) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 97318390276241) (lf 819734305474789392) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644900102929465358) (lf 131955623329876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 134151425392676) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288604825) (lf 7527109335172172431384) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728659) (lf 8855446071655795523656) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 130855843250256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1810621) (lf 14227767363) (lf 1810621) (lf 1810621)) (node (lf 864796144299327646) (lf 7822284265248361283614) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 614427) (lf 129756533489772) (lf 614427) (lf 614427)) (node (lf 8389615675) (lf 7010609516003201613862) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 8560172059089269456956) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 6346364587667236257808) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 1080958477025542188) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 127552879132686) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 63225610002451) (lf 8265069165716397735952) (lf 63225610002451) (lf 63225610002451)) (node (lf 44535523155985) (lf 864791192335286326) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930605) (lf 107763548586026) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691192343) (lf 878307491728326696) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276715) (lf 8855355973274968883224) (lf 105015911276715) (lf 105015911276715)) (node (lf 974937) (lf 1080977168588996686) (lf 974937) (lf 974937)) (node (lf 9445818463007429755056) (lf 1153012775078117412) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 303139) (lf 837769597188259894) (lf 303139) (lf 303139)) (node (lf 141300197744829) (lf 8855392005370522796062) (lf 141300197744829) (lf 141300197744829)) (node (lf 2056347) (lf 78074452492296) (lf 2056347) (lf 2056347)) (node (lf 17248952513) (lf 936845490925469738) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 8707908145663846449220) (lf 79791760605864921497911300)) (node (lf 59927477723173) (lf 8855148803294062952464) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 116560715481146) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 936845489046421518) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 9664225296) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 711652312329994264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192721) (lf 8855355991966666555450) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994217999302828) (lf 16376004724) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10330573028832560988180) (lf 918841537910636588) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1423205656064114732) (lf 756691607272882206) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2023635) (lf 1004417075643023374) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 140749300858916) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8412490009117514285188) (lf 900822190994817082) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 131952670539816) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 6272631650169745866760) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 8707800044979138199594) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1071961176730878014) (lf 1335435)) (node (lf 57727112241161) (lf 927851487487967304) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 105564659515436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 936845488643768328) (lf 942183) (lf 942183))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2886000655) (lf 113259361976336) (lf 2886000655) (lf 2886000655)) (node (lf 15906480331) (lf 113263388508236) (lf 15906480331) (lf 15906480331)) (node (lf 132506789388489) (lf 91270471270436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059465) (lf 918841536568459288) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558569) (lf 123155503644696) (lf 35737953558569) (lf 35737953558569)) (node (lf 132506252353681) (lf 954868682440998976) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946281) (lf 107764890763326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (node (lf 69823216705591) (lf 7527091324072197799966) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 122607359000612) (lf 15101272265) (lf 15101272265)) (node (lf 17248887001) (lf 792727004045983782) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1351813) (lf 3178813) (lf 1153025970157371442) (lf 1351813)) (node (lf 97318121808009) (lf 116561319788628) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 7600959372857044434988) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11611021451) (lf 3482023) (lf 11611021451) (lf 11611021451)) (node (lf 132503030833297) (lf 837748703984304144) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858267791) (lf 15033401440) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846282987) (lf 101166210285606) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243006692703223812) (lf 878307491057238046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 864792845495894168) (lf 837753102030815256) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 102762974726248130400632900) (lf 8265069198701746569292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 17181769832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960965571011592206) (lf 15033172035) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565935550622) (lf 864777998329970718) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810643) (lf 950363986925699122) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 1153025969352065062) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1153035866433257532) (lf 11208417415)) (node (lf 3020251147) (lf 7379382255796850196496) (lf 3020251147) (lf 3020251147)) (node (lf 119310502109321) (lf 109963377180726) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 8707601871202370748430) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140973575) (lf 3506557) (lf 1140973575) (lf 1140973575)) (node (lf 102816619585683) (lf 1080943083728535568) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192783) (lf 954863184882860086) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 130853293113386) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268893319) (lf 92369916493864) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610987) (lf 927825094578389016) (lf 138001528610987) (lf 138001528610987)) (node (lf 679959) (lf 1080987064193646688) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 7010528450110397169700) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 106115557171377) (lf 1008893186271871006) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321741) (lf 91268592222216) (lf 6510321741) (lf 6510321741)) (node (lf 3285391) (lf 140749300908074) (lf 3285391) (lf 3285391)))) (node (node (node (lf 84122371432583) (lf 3244369) (lf 1153051260938453072) (lf 84122371432583)) (node (lf 11611234469) (lf 6715371526736136437776) (lf 11611234469) (lf 11611234469)) (node (lf 15772262603) (lf 12483280954) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 8707691943194918322190) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 878307490117713936) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957911) (lf 756688308603781144) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 954865383906115642) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211023) (lf 130853829984306) (lf 7584211023) (lf 7584211023))) (node (node (lf 101715094462601) (lf 1008913530458210348) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 7379472335485979164702) (lf 12685107373) (lf 12685107373)) (node (lf 1826967) (lf 11006631972) (lf 1826967) (lf 1826967)) (node (lf 8523800679) (lf 1153022670682914852) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691323431) (lf 954870335869190202) (lf 3691323431) (lf 3691323431)) (node (lf 46734412161093) (lf 7084369471799921393704) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 8707601867903835865096) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 1062947380406353970) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 140749837828152) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 102265521160250) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681115943859833552900) (lf 8265006128515753967656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 8707610875103090622472) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3359063) (lf 1153055660998295662) (lf 110512261111943)) (node (lf 103915728511141) (lf 6715389541134645952528) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 90169885884436) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187857) (lf 878288798956634136) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 7379472332187444281368) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353743) (lf 1080966173606936634) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735119) (lf 127555697705016) (lf 8523735119) (lf 8523735119))) (node (node (lf 972878684850667668) (lf 12214255651) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592315) (lf 105563719991326) (lf 4362592315) (lf 4362592315)) (node (lf 1777753) (lf 1826992) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 8707718976887310499876) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1044949474571255888) (lf 1409359877)) (node (lf 97318121824421) (lf 109964250038344) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302181895) (lf 123156845821996) (lf 5302181895) (lf 5302181895)) (node (lf 1876163) (lf 8560117987306438590472) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 3178857) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228177935) (lf 9664708624) (lf 4228177935) (lf 4228177935)) (node (lf 15906480325) (lf 13691240524) (lf 15906480325) (lf 15906480325)) (node (lf 16175145161) (lf 103365099356196) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 107212585287704) (lf 1204243) (lf 1204243)) (node (lf 11511056563710617518104) (lf 7084369463003828371480) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8855446076609772716176) (lf 7600977402648716738632) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792662171752) (lf 114362363281476) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12550660251) (lf 13690830883) (lf 12550660251) (lf 12550660251)) (node (lf 8523341879) (lf 7527109338470707314718) (lf 8523341879) (lf 8523341879)) (node (lf 1777817) (lf 122608164405308) (lf 1777817) (lf 1777817)) (node (lf 1153056760913526968) (lf 1044931881714122790) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1153035866164822072) (lf 1006706695)) (node (lf 101716705222793) (lf 123158389571680) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877828) (lf 8265060173910305767468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 1153052355618258952) (lf 7047258149) (lf 7047258149))) (node (node (lf 1417361) (lf 3228021) (lf 1417361) (lf 1417361)) (node (lf 864788446778294416) (lf 7527172381168909221904) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8781650092566125297806) (lf 7084387493895012302902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 134151559610406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408787) (lf 89620801880094) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115755) (lf 8265006119719660945432) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 1080976069077368908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 17181868148) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014032031887) (lf 16107724912) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047702584) (lf 8265060166213724373022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056415) (lf 140751649882174) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 8781713119864653971494) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 40133852209157) (lf 3391821) (lf 8707800055974254477374) (lf 40133852209157)) (node (lf 1053936882281627786) (lf 684626316653428752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668906121) (lf 131953610063926) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 8707610878401625505806) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080497671) (lf 3473791) (lf 2080497671) (lf 2080497671)) (node (lf 1089973376418857106) (lf 6715326495137909162008) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535388905489) (lf 7600923351756606799930) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 12617908284) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282224791) (lf 13087637548) (lf 12282224791) (lf 12282224791)) (node (lf 9224218816401005428890) (lf 1080947481775046680) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103367511432038938879508502) (lf 116010289004552) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329300565) (lf 846773497975242788) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88255274378863047984037892) (lf 1080963977066709046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595545776) (lf 100066832859176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305045) (lf 107761266884616) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 7231970447087142141994) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1044938479454978108) (lf 1335429)) (node (lf 1035927981061849222) (lf 954870336271843392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 8855355982071061905448) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441489) (lf 6936741458422261956616) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906250925) (lf 8855211853688846254096) (lf 15906250925) (lf 15906250925)) (node (lf 12249052440094493458500) (lf 112163608428616) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175145191) (lf 107762072190996) (lf 16175145191) (lf 16175145191))) (node (node (lf 149538950225934) (lf 10939990040) (lf 149538950225934) (lf 149538950225934)) (node (lf 7010591510958326464662) (lf 100065759117336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 918839885421969472) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 104466221613116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269787) (lf 12482723875) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 116558836432926) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288969) (lf 14161576004) (lf 6510288969) (lf 6510288969)) (node (lf 17249001705) (lf 8707800041680603316260) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1062977067220303976) (lf 4630683653)) (node (lf 101716705222823) (lf 112163273277516) (lf 101716705222823) (lf 101716705222823)) (node (lf 13490512007) (lf 6863008545114027376684) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 7674692286165279014920) (lf 1892547) (lf 1892547))) (node (node (lf 1400971) (lf 3178861) (lf 1400971) (lf 1400971)) (node (lf 1360147564766511118) (lf 7527091316375616405520) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 61028331806735) (lf 13825441870) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855486620552901755048) (lf 127554355527716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403094675) (lf 10603487262) (lf 10403094675) (lf 10403094675)) (node (lf 101717107875993) (lf 819738703521300504) (lf 101717107875993) (lf 101717107875993)) (node (lf 1745107) (lf 8265069196502723313736) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 17181474884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1548437) (lf 13826023502) (lf 1548437) (lf 1548437)) (node (lf 106115691405471) (lf 837756400565698590) (lf 106115691405471) (lf 106115691405471)) (node (lf 778267) (lf 122609506582608) (lf 778267) (lf 778267)) (node (lf 1153055660596461752) (lf 7674674288259443916838) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 8781505966376422457404) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 10939777148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 927836089694666796) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 103363622961166) (lf 7852564549) (lf 7852564549))) (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 1080969475564830864) (lf 8265060158517142978576) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 44535523156041) (lf 837769594571014198) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930661) (lf 101166478721066) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954846693886673028) (lf 13087604776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528627387) (lf 7527172385566955733016) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003002017000365523092) (lf 8855446074954330406990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014896) (lf 7674593222366639472676) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 999903581552459918) (lf 1335422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223011896) (lf 8265069173412979130398) (lf 175926223011896) (lf 175926223011896)) (node (lf 1728667) (lf 140751650029648) (lf 1728667) (lf 1728667)) (node (lf 14093884494345342271550) (lf 846773498377895978) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 40134926082057) (lf 3539277) (lf 1153052359242137662) (lf 40134926082057)) (node (lf 33538124898341) (lf 7084261372214724771856) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 109963645616186) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 801737500225060878) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 878296495001272336) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772796967) (lf 7526983234382605828120) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192777) (lf 864793391492759610) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 15570698344) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 31337759285257) (lf 900814494413422636) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 6715371534432717832222) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023641) (lf 140752454746120) (lf 2023641) (lf 2023641)) (node (lf 1675407238955302996) (lf 1044931881579905060) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 125905692598437) (lf 107214598553654) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620096901296) (lf 112161460944936) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1810645) (lf 130851011411976) (lf 1810645) (lf 1810645)) (node (lf 3440913) (lf 8707718980185845383210) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 936853187909517374) (lf 1335431)) (node (lf 57727112241189) (lf 107215269625920) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 1080956278002286632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942032) (lf 846773496096194568) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3440993) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906349229) (lf 105562780467216) (lf 15906349229) (lf 15906349229)) (node (lf 14027432139) (lf 131954818023496) (lf 14027432139) (lf 14027432139)) (node (lf 15638257833) (lf 792723704303091732) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456911) (lf 864780748853870616) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 112160387203096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353737) (lf 8855365002464456196160) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436235982) (lf 129754989428796) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3959644179) (lf 12885426211) (lf 3959644179) (lf 3959644179)) (node (lf 69823350956063) (lf 10604232734) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 2097363) (lf 14564368585) (lf 14564368585)) (node (lf 16443580633) (lf 1153049058962374692) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 140753327489132) (lf 11074084997)) (node (lf 128105521160359) (lf 1008922877850550356) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 7600896322462261133356) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 7231979435594699227144) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833321) (lf 7379535378184181071888) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929432590) (lf 14228095060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 17181212708) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 7822257240352062128152) (lf 12953526441) (lf 12953526441)) (node (lf 1744981) (lf 1008916276016054344) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 17181573200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120958896783508) (lf 14228676692) (lf 120958896783508) (lf 120958896783508)) (node (lf 105565935583414) (lf 8265006123018195828766) (lf 105565935583414) (lf 105565935583414)) (node (lf 1007643) (lf 129757338796140) (lf 1007643) (lf 1007643)) (node (lf 8523833459) (lf 7231970444888118886438) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 8560226102284798001212) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 83572547584016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013061) (lf 94566456721452) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 129751902421006) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204107) (lf 3391869) (lf 17043571204107) (lf 17043571204107)) (node (lf 11289668611578869858322) (lf 8855364976076177129488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412361) (lf 900819989354315830) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 114360618450986) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691241495) (lf 900827139132686376) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 918817895189413912) (lf 105015911276699) (lf 105015911276699)) (node (lf 729111) (lf 113258154393678) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 792727003911766052) (lf 7852679219) (lf 7852679219))) (node (node (lf 319523) (lf 878304194132918326) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 954849990743326750) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956932425629850) (lf 6936615357632695353352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248821441) (lf 1044931881982558250) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 8781713136357328388164) (lf 79791760605869319544422404)) (node (lf 1351139265865949226) (lf 711647914283483152) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 5302231115) (lf 123157785346106) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1062946278613024782) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 13087408144) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407757334) (lf 711652312464211992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 101553901283135817486237712) (lf 918836586887086138) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 2097328) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988168) (lf 927836092177694764) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1423205656265465900) (lf 94568603549726) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1728663) (lf 950363984912433172) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 6936804524210208047140) (lf 2023543) (lf 2023543))) (node (node (lf 1026913085091496068) (lf 900827140340645946) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 11275305000) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 792723703497785352) (lf 1040479) (lf 1040479)) (node (lf 3358995) (lf 8781587021274110623786) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 140750240481342) (lf 1597579)) (node (lf 31338833158153) (lf 954873085252239432) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 109962706092076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 1044931879700856840) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449436199) (lf 116557896908816) (lf 7449436199) (lf 7449436199)) (node (lf 130306155323589) (lf 116561923440716) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 93469494558756) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456905) (lf 1008913529116033048) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558553) (lf 131951596797976) (lf 35737953558553) (lf 35737953558553)) (node (lf 8855446076609906966728) (lf 954868682575216704) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 129755123646526) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 13422362659) (lf 1269899) (lf 1269899)) (node (lf 4228341791) (lf 819742001921966110) (lf 4228341791) (lf 4228341791)) (node (lf 1843417) (lf 140751649669156) (lf 1843417) (lf 1843417)) (node (lf 17248886969) (lf 6936741474914936373286) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1613957) (lf 3195197) (lf 8707709980683172020280) (lf 1613957)) (node (lf 128104984289445) (lf 116561319805012) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 8855337969871575646252) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 8560226073697495678984) (lf 1876069) (lf 1876069))) (node (node (lf 1417355) (lf 3506545) (lf 1417355) (lf 1417355)) (node (lf 106114751733905) (lf 7527136352371890192400) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405666967695) (lf 15033417824) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 103365233573926) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039678052057092) (lf 900827138461597726) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1531963) (lf 7379562404179991855128) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 8855365009061525962828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 130857722298476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015844192414) (lf 7527172388865490616350) (lf 105015844192414) (lf 105015844192414)) (node (lf 1810635) (lf 1071972722139840568) (lf 1810635) (lf 1810635)) (node (lf 138004951548090) (lf 8560226090190170095654) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 8781713131959281877052) (lf 13356032135)) (node (lf 102815948431499) (lf 7526956208386795044880) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 112162400469046) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 8781388847497343172622) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080514063) (lf 3359103) (lf 2080514063) (lf 2080514063)) (node (lf 133603213631667) (lf 1080943083862753296) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 1008906380411404342) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623630630956) (lf 134151828045866) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12282175639) (lf 107213659029544) (lf 12282175639) (lf 12282175639)) (node (lf 7010609527555859234970) (lf 8855392002071987912728) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778263) (lf 123153759043680) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 7674611236765148987428) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368227) (lf 918841538581725238) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 1008893186406088734) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389402717) (lf 93467615510536) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 1153019372550635562) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454791) (lf 3375445) (lf 1153052360450097232) (lf 92918464454791)) (node (lf 130303739125925) (lf 7527028265980833103888) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 7010609502809062080526) (lf 1908841) (lf 1908841))) (node (node (lf 927820697673220230) (lf 918841536031588368) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135802102669491) (lf 756688308737998872) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858316945) (lf 954865384040333370) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 17181327410) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715094446217) (lf 1080958479508570156) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 7527046288075924013086) (lf 12953559213) (lf 12953559213)) (node (lf 2023623) (lf 14966620196) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 7010609514903689986084) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120682653817520134) (lf 1008913531397734458) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 8264961092519480180776) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826975) (lf 8781388844198808289288) (lf 1826975) (lf 1826975)) (node (lf 3375385) (lf 855785096081817656) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 855787295105073212) (lf 1106053)) (node (lf 1035927981128999074) (lf 107214866989114) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111747322053) (lf 864783495753891880) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 8781397851398063046664) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686309) (lf 7379472327789397770256) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 131954281152576) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282128667113555558440) (lf 91269397528596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 774708756306296856) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669479) (lf 7527046284777389129752) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573265) (lf 102263038115898) (lf 123709085573265) (lf 123709085573265)) (node (lf 110621361578709332567834702) (lf 129754720993336) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7969822186296669536392) (lf 12215148598) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244511) (lf 109961766567966) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288981) (lf 14161510460) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 8781505953182282924068) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 1062963873080770640) (lf 2483101701)) (node (lf 101716168335525) (lf 927853686511222860) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217785703672605851654) (lf 131952938975276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 8707691939896383438856) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 7449600039) (lf 6863008529720864587792) (lf 7449600039) (lf 7449600039)) (node (lf 15906611405) (lf 116562057658446) (lf 15906611405) (lf 15906611405)) (node (lf 16175145129) (lf 104464611000356) (lf 16175145129) (lf 16175145129))) (node (node (lf 3422724115) (lf 878294296917508126) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719529) (lf 7527091320773662916632) (lf 106115288719529) (lf 106115288719529)) (node (lf 696403) (lf 8265060189303468556360) (lf 696403) (lf 696403)) (node (lf 1657386792662171728) (lf 127556503011396) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269909) (lf 13691543628) (lf 1269909) (lf 1269909)) (node (lf 69823216672799) (lf 7822257243650597011486) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 116011228856382) (lf 761931) (lf 761931)) (node (lf 1153056760913395896) (lf 1071953479478394918) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1153049060304551992) (lf 1543577607)) (node (lf 128105521225897) (lf 131952335093872) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135164195684672269221896) (lf 8855355984270085161004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 90169483231246) (lf 7852630117) (lf 7852630117))) (node (node (lf 1679505) (lf 3277173) (lf 1679505) (lf 1679505)) (node (lf 1080969475564863656) (lf 8265042144118633463824) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125265038) (lf 7379535399074901999670) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 17181229094) (lf 1941613) (lf 1941613))) (node (node (lf 10268876933) (lf 107212987924510) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 8855301930079440338968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8117540287063797563540) (lf 1080976069211586636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314353) (lf 6272640672762163413028) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 105014031999119) (lf 1335420) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 8855355976573503766558) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826971) (lf 140752455188542) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 1153052357631524902) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 22541666230281) (lf 3440973) (lf 1153049060707205182) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 86871082516496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 12214829110) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 6936741461720796839950) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789794823) (lf 3506559) (lf 43432789794823) (lf 43432789794823)) (node (lf 8929061901273685835922) (lf 6862900447727854010392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 7822284280641524072506) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 12752126014) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 1080947481909264408) (lf 1548349) (lf 1548349)) (node (lf 1777875) (lf 122607358771208) (lf 1777875) (lf 1777875)) (node (lf 1675407238955417700) (lf 855780697230000164) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10773348921001831055364) (lf 1080971125167358006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1153027620231151800) (lf 102265856147496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305037) (lf 114358336749576) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 7674692304856976687146) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1062952877964492860) (lf 1597573)) (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 125907571875973) (lf 918826691282436136) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191888) (lf 8707628889501600137224) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 774698309201002512) (lf 12684992677) (lf 12684992677)) (node (lf 12249124497688531386436) (lf 113263120072776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 127553281785876) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225023080250851336) (lf 13087473688) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925158) (lf 102264782405656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 918839885556187200) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436268774) (lf 107764756545596) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2080595987) (lf 12483584058) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956087) (lf 123155906297886) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 15839420524) (lf 6510288921) (lf 6510288921)) (node (lf 17249001657) (lf 8781587017975575740452) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 1071984266475061352) (lf 4630814725)) (node (lf 97318121824393) (lf 112163273293900) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503843527) (lf 7379517379178834346028) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 8560136001704948105224) (lf 1892515) (lf 1892515))) (node (node (lf 1663115) (lf 3260781) (lf 1663115) (lf 1663115)) (node (lf 1360147564766478350) (lf 7600878292670588829712) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 100949364644900102929465414) (lf 13825458254) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 129753378816036) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 7084387477402337886232) (lf 12416639145) (lf 12416639145)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 127557308317776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1810581) (lf 14227767331) (lf 1810581) (lf 1810581)) (node (lf 106115691372703) (lf 7527136360068471586846) (lf 106115691372703) (lf 106115691372703)) (node (lf 680011) (lf 127557510234216) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 8707691956389057855526) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 1153025970828460092) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 13087260796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 8855446056262632734764) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 104463134605326) (lf 7852564517) (lf 7852564517))) (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 8855301943827363070096) (lf 8855355968876922372112) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53331750412365) (lf 837769594705231926) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722662989) (lf 103365502009386) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1237015) (lf 878301994170105896) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 900803496814116888) (lf 138001394393267) (lf 138001394393267)) (node (lf 729171) (lf 1008919574550937678) (lf 729171) (lf 729171)) (node (lf 8892402629997261095088) (lf 8707610890496253411364) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999903581552427150) (lf 1032259) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691421881) (lf 927828392979054622) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056395) (lf 140753059340392) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 855780697632653354) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 1153055657777070142) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 7526983229984559317008) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 112162668904506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 828759097989333006) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 9663963152) (lf 87420906365063) (lf 87420906365063)) (node (lf 93694038668630720082395158) (lf 8264852997332330070040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750363153) (lf 7527172404258653405242) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218401956012) (lf 15839133804) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10330428896601853558792) (lf 900827139401121836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311917) (lf 7084306415907579953182) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777815) (lf 14966439950) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 1062946280089419812) (lf 16443662549) (lf 16443662549))) (node (node (lf 774711505958748292) (lf 864793393975787578) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565315) (lf 116559507521576) (lf 565315) (lf 565315)) (node (lf 1810637) (lf 134149546344456) (lf 1810637) (lf 1810637)) (node (lf 3457297) (lf 8781505956480817807402) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1044939578966605886) (lf 1597575)) (node (lf 31338833174537) (lf 107215269642304) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 100067101294636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564909264) (lf 855780695350951944) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261177481) (lf 3473761) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709976289488486564) (lf 109960827043856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 13422788680) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 846773496901500948) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940559) (lf 878307490654584856) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 113259898847256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085524113) (lf 927847084676726848) (lf 123709085524113) (lf 123709085524113)) (node (lf 131407344877774) (lf 130854501072956) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3959644171) (lf 12886237248) (lf 3959644171) (lf 3959644171)) (node (lf 4228341815) (lf 6863008537417445982238) (lf 4228341815) (lf 4228341815)) (node (lf 1777877) (lf 2097375) (lf 1777877) (lf 1777877)) (node (lf 16443580601) (lf 8781713118765142343716) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 140753461706862) (lf 13221568645)) (node (lf 128104447402121) (lf 1080980471888609364) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 837764097147093036) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 7674701293364533772296) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 106114751766673) (lf 8264979093723850162192) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644899552838074382) (lf 14228111444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 93469628776486) (lf 15906726091) (lf 15906726091))) (node (node (lf 46730922074131) (lf 878301993499017246) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526425) (lf 8855274908481676066840) (lf 12953526425) (lf 12953526425)) (node (lf 48933972254741) (lf 1080973870054113352) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363537) (lf 129757942218856) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 8855301933377975222302) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 104576584825608356753915930) (lf 130856045117550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833403) (lf 7231979452087373643814) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 8707800054874742849596) (lf 11208351879)) (node (lf 1400875) (lf 6715299469142098378768) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 102266795671606) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 130851414065166) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973579) (lf 3416479) (lf 1140973579) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 927820696531877904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434569) (lf 918834387863830582) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792429645) (lf 127554758180906) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268893331) (lf 1008898686447255592) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610995) (lf 918817895323631640) (lf 138001528610995) (lf 138001528610995)) (node (lf 680007) (lf 1080980467123880020) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 6789167521225479897124) (lf 16846332147) (lf 16846332147))) (node (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 954849990877544478) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810525) (lf 81372987424776) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 1062946280492073002) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 79791760605869320014209030) (lf 3490127) (lf 1153049061915164752) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 711647914417700880) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181295691) (lf 131953878499386) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 140749300678670) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955783) (lf 819744752043212816) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091763) (lf 92369177608216) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 927843786141843514) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 103366038880306) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028832560971784) (lf 927848737165393964) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115557187757) (lf 6715389548831227346974) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827015) (lf 11006533668) (lf 1827015) (lf 1827015)) (node (lf 8523800691) (lf 7674674287159932289060) (lf 8523800691) (lf 8523800691))) (node (node (lf 1026915284114751620) (lf 918841538850160698) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 11275321384) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 6789140484234552836104) (lf 778271) (lf 778271)) (node (lf 3178773) (lf 8781713122063677227050) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 936856486444400708) (lf 1335443)) (node (lf 57728185999397) (lf 1008916280780783688) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 112161729380396) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1062946278210371592) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228210703) (lf 123154966773776) (lf 4228210703) (lf 4228210703)) (node (lf 14027432133) (lf 123158993305676) (lf 14027432133) (lf 14027432133)) (node (lf 15638241481) (lf 11812503588) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940553) (lf 1080971123154092056) (lf 14026940553) (lf 14026940553)) (node (lf 31339772715033) (lf 10201563160) (lf 31339772715033) (lf 31339772715033)) (node (lf 8855378520966094717072) (lf 1008911877969543232) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856913489) (lf 130854635290686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1532059) (lf 13423108168) (lf 1532059) (lf 1532059)) (node (lf 8523341883) (lf 819742002056183838) (lf 8523341883) (lf 8523341883)) (node (lf 15101272217) (lf 140752454975524) (lf 15101272217) (lf 15101272217)) (node (lf 17248755897) (lf 828759099599945766) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 11074183301) (lf 3244349) (lf 8707718987882426777656) (lf 11074183301)) (node (lf 101716168319113) (lf 1080987068958376032) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 900814491796176940) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 1153035862943596552) (lf 7315726437) (lf 7315726437))) (node (node (lf 1679499) (lf 3539313) (lf 1679499) (lf 1679499)) (node (lf 132504104607913) (lf 7600923328666862616592) (lf 132504104607913) (lf 132504104607913)) (node (lf 113813078204559) (lf 16107143280) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 104464745218086) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243039678253408260) (lf 918841536971112478) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638710399027) (lf 7527136356769936703512) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632852) (lf 927853681746493516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 134156257230956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777399822) (lf 16107044899) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 8855337962174994251806) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 950367286265937982) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 1153035864956862502) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 1153051259596275772) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 8264825971336519286800) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 113261912113206) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 6272640660667535507470) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 837769598262853778) (lf 79173293932560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434513) (lf 1008906380545622070) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016382146554406048989228) (lf 17181261866) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546515) (lf 11543085091) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029098) (lf 8855446045267516456984) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974919) (lf 131949852065904) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 1153014974101405732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 954863187500105782) (lf 1400995) (lf 1400995)) (node (lf 141300197728433) (lf 1080950780309930014) (lf 141300197728433) (lf 141300197728433)) (node (lf 6241820749) (lf 11812274184) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 6936804527508742930474) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 1153055660595642472) (lf 110510650499207)) (node (lf 12684992683) (lf 8855193839290336739344) (lf 12684992683) (lf 12684992683)) (node (lf 15772278987) (lf 112163071557696) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 7231970431693979353102) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764490) (lf 1080971122617221136) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015777091751) (lf 94568200896536) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 1008908579434659898) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735147) (lf 103366441533496) (lf 8523735147) (lf 8523735147))) (node (node (lf 119309428007061) (lf 1080971124496269356) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565801365676) (lf 7600833264370896437278) (lf 105565801365676) (lf 105565801365676)) (node (lf 1630359) (lf 14161362986) (lf 1630359) (lf 1630359)) (node (lf 2023667) (lf 7674692301558441803812) (lf 2023667) (lf 2023667))) (node (node (lf 100616656707719) (lf 1080971125435793466) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412128261) (lf 819747499480105000) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 1153011673687425032) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 936849889374634040) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p34176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477e03d80b922e547760348ddea3b7142426351d98f061e9a8ebc7b12305143e2f3850f0c1d47562b08170a3a701a40b8509b8bfa426a8e3c7b1238e42428dcc58d09de180a84dc3ad21352026422884d11be226c4048899237206f28bed17d02a222740de881390a2204a8e8c5e70a2218428e7c0950d590bce179882d919a20b28e6c8951003233440051cb8f021dfc31d51c98bd215228adc8df22b5471e1af9182a337466c1e348d591ae23543e25151908a213446f889b101222640de85ab0c09232e1c79179231d23168a888dc907f0dcc3b3883f119623128d5d1ab1011152e296854a902320448cd83c88a9314b42a451c5908a0f228e1c84d22aa06fa8e0c6530dd515162968544a37f226c44c50a3a14605ca8dec15122d1029621685828147028c00380a4a3770c741e551b98aaa18128dbc3190f5546d64538686a36701a422351b18f660dac3e151af8b4a06128d6c6f90f95469e2fa91a6a357237c448515b8bea456a8d4c5fd075e05940e551a78c0a224446f915b901223748ad51578b4a455a8aec5f522b9433e0b190cea34b068c07581c8a34717a40da483190a220c28d0d095233f0f1c8cec8992337226c42651998b421a943d551678bf216748b351978f6242548c191959122464e46f88dca3231a943a9518f8bea1df41c787c8a31b06942fe909b06c2057c0b282e2a317224484a518981d6030c011518787d21e4c1f15185829206d28c1c5f50efa0e9c3e451818762059484d517f86761eaa8bec58f0c0945ee3e4917991ba237c42283c6a2ef0e542fb915d8bba453c8ae88d50aa6235c4498604a2eb1df41c7915ca2e7051c0a08022a2e317e42f48612a2df10a4237516da1661f0a8b5c8d711a945a62fb8387032606f28b3c5e90faa184a42fc8d710bd45968599094a2c7169419b9158a2c3149c2c3853f22bf1a2c84a515d8bea1ec48a787c910ff235446b88e08fff21fc46b87fea2b706f42b187c8a2b305640c250b3a16623528abc15d0309455644d8810a2a720248a8c8df1089453e3d887c2a29b056484d50d78bf2435a8a5c5970f4d079601781e4a29316542f68546a28f17ac2038546a28b02b486c51178d7e1c3a33cc1dd0cf2445a899c1dd228a0c1c2c18679226545160ee820721731e0485c41318c6218d409882e4900b226c402514383be02b413f8266a2831ae4056828304cd443e05a85d4902f443c40b513f8b42160a89ec747058d44ee35c8262a1ef078487b51398cea08c487e513780aa160a420c8b3108119be337870ea26b1e0c2d086ab0f5144ce02e8208a26302c4132512f83c21d64171512d83c21d741714859911e21620f4c1d303d144ae24d84a70ba944a624c85d4a24f31ac892c3a11709448e1ea82cc915b1c6c4565121885a008a88fc3ef0a72100a88ec1e100260b8a88dc7190dd144662ca8582a22f017410550b98cf2160a3d6c04121711e963d2856d0f59445635986eaa22718c438747d98fb20012888c65f0dd5443e465883ea1131b042ea48c391862344453441d87e6129420e48c987de193429c8404904f076c8444807919e209a3f1c1750fc6201a3b5c76b027a1f7c46448ad8d5e19ac45641f583b607d2456c6dd0c3a22b4467889e83eb19640fa510d8cbe442e0ed81f4a21301642c1510787e61072882c05d0b05440e33786aca203215c463c8b3118d43fe3aa87db90ae1f6c463876883df076c01d828f03dd43f602b8208a1f7081410380110c5209a287cc66303e3076c0f850db83b6436a87bc12f21c9207e467881ea1eb076c021866503e91b7e45686dea1e71ba4878c6b50d6e17520d8c1b10ba9080e31d8023040618ec011878721df059c18a50ed8d72099216ac12705a907de0ed81f68ff70fcc02186650831152e2cb854a8fbf1f7c3fd50eb83b619640f850e98b2a439e2f6854890ab232c42a50e58eb20b92871c23921c3076c0f750df83b6010c33281f2a1bb1b0c05b8266a1b7198c3ac82e5001607da86cc6bf04c9435e2f285930c211bce14a86ef8dde188437950d585161baa842c7e90203237c40440ff81fe0044080508383c2066c0cf82e4a0ff41fc841871b2109434e05b85d4a1a317e42cd85170c21433e07790c4a19b1d2c16650cb8bf214b42c98582a19317e42ce87d10c25431e2fc84f908f2130a862c1990391429e2fd90a6a18707540e981d71e8d43063608264a17f0d9485ec7bb0f7218ea85dd09d03a211c60d1802288d711c42b5846aa1730fcc2a1866108391af60ed866503ed1aee35e86bb0ba942de23f85d50d7613220cec19b033a008a85ac5a303111a2e449868991ae21fa30cc68b0c321a22859c8d7112542c623a848ca15f120426450ad9d5208e4774487783b6077412847e18fc221da2aec5630aba1f22855c5fb085211e427b84c2a15317e427f90a78852131a852c47909511c567008e1304323872389c7150c521c4a851c80911be1ff2850c331213f16940c445d38f920d7e408889b11cd062e1308265033e1b0436185d48303062c2b7818086bb0d7c2e9835ca13b057c0d081d08ddb031c06286eca13706940e55099813211b284bc38d212142562f885870bb21812849c199039542460aa81bca11f176c274848ca11b17c4279858f0c1102be2c78600815702ac05785d4a11718d43109089807e07da843c12f05c5) (ReplayFast.packedGroup 6 0x122a096c12d03914a76862929b82be008a94cc7b10f914a5e0e481a507694a563688726a527163c30452918b421aac914846ca51f0fec794528d8cfa1ea2945c66108314a2623c84c0a50f1bec25a52858b3a4a0e2f48610a5031edc1cc85d2a4ff11d4258527d8b6612c293dc15f026500160028888a4f3195c20c50ef83fe43ba932c17510022254304525f88ea12ba914c57d0f51484623c84c2a3b71be41d287cca3731bdc25751618d5611aa8a8c7b1235944ee32b8414a1f71e0c3d450d58852119a85dc31f24bd42de3b087c091bf00cc01b854691af059c468c0530b05233e208854482c3058401148cd89a21b4424584af117721bc43148b38be649920a1c599028517c62f89150901317c440448b18bfa42ea0c5c1df031522ae3be9228914717648b048a18bf642da35ec03b0d79227e2fd91da913717c48dc41e58ca20792447c1df21f522360ef913a85ab1ad486a41d983b20b520dfc5f7037d18262f8860885af076416b42d983b20b62200c3ef0801100e1f78402880b0fbc20244b18be612c229fc5270a7d14ee293853a8c0f17c430347c98bea1f220e1c5f7038506ee2fb81ba838317dc0e047cb8bea1f2a3e3c5f50f8d1f3e2fa87ce896f17cc25b44b58be612d2257c5f3095d12ce2f984b283cf074c0f347f591361fd23f8c89b0fe1221e468888690a72344429483d91a220f2434c8bb10d11fbe45d87ee90bb233442e45b791ae16da432c8d710c9208646b88208253237c094483791be20da411c8df1045210e42188aa90b7210c42d4427911e109a3f2c88f0fc91fe645987f88c3b233c30e47d9919e1f62445c8cf1161187644f861c9113228c30e4887914218722dbc88d0b6d1596444856490bb221c2b247f591161592213c85d084d04a63fa812883fb1edc0c9921083ab07540fe46018be2180293bc155037b17dc0de52758b1e180e2f88602a4e70d4c131863104c200641725271833249be0ac81ca8f9b17d43e650978bee425a8e8c5f923a148d62d29234a2af0cc48ab514d8bfa45328a4c52d2291232601688c8a263077c8985135865e44d287ec1dd21f945160ef9144a19f17f486750c58bfa4312872c1e121c943060ef90c0a15f17ec857441587e6105220dc3f308351d7e298875e826714cc09941f383b607ca105c1dd041508360ee820c84c3077c13046158bf21852309c5f90c2518462fc86108c1f17e4307420983ba0822103c1dd040d08160ee82048a9b14b42a645478a5a151a241c3f70905105e1f9841688330fcc20c44c38bf6130a30bc5f90c2d10ce1fa843284d3077c134426383be098a133c1df04cd09960ef8264898b17ec26244c18bf61302263c5fb098d13262fd84c885cb078417242e783c20b9a171c1e105c50b7e0f082de85c30784170508783c2421a850c15d2141073e2fe81ce839317f40e441cb8bfa072a0e6c5fd039949362cd924ca41f0ec4907514183be450289cc1dd227143760ef90dca13b17f484e526d818602e4935c02322e6055c0c152698b421a943d441d18bfa0742849c5fd212510ae2158582a4cf139c368907aa4cb06ec2d984b0a4c710a4281846ea4c3004c0a6525f82a602be2c785f102ea4734057525d8b1e42543f1c7e31139496e018809aa4b317b40da814b028a495e05c8022a4ab17ec2148582a4a71ec43eb87c30d4a1d843d452519072202a0a1c1850312050c8fe51a58bfa4692927c3b102ca0c42926c5f90bce142c308524b91b621ae44d886a90a3214446d52498ec21e92287c5f90a1d217e42f886481df03ac07780228c0b17c430252478bce13e425452458bf24532921c5f702a206f2920c80102e948fe46283ca90c32334430523da39a05ba91dc59102e92a1e0368a8691bb237c2fa88dd0f9148e63db85f507361df43e451a7a34e48de2aa85530ba548d63c183310f5548ce29985828a7b149c29e52058bee4812918c5c90b0548be45a8728a45b0c6c1e547dd87f61112002c005111e1f728bec5f722f943660ef90d8a45705440b950918bee0e9c8484883844637fa428c89b11051fce42887f29c0f0c8457f4dfd9c8237f410a8e0690df237c43750ed80ce01ac582417783be43b20b7c1770aaa05ba914c3a52431489e8c988b4a44b15542a982f4a28f14b48a35223913a213c1e648b9917622e2910c56f243f16043d3521d87260f2a90dc84507951c567d282230e2948660fd82f4a42f1404853521591ca209645d8824a2a70e1c0a883c722a645a28e1c5f701ba470c1e45213a2d6211a908c3a10ba717d42e9517b8bea45ea907c5fd02ca06940e851e988f21752187c5f10bba1ec48f4430d861a160418745d38ba606f2906c149241705742cc8184a41316fc2e08360a30317f48c0520786d60f1a902c1bd2407454c1e55201918a0f228ffc095216947f6043807b004547ee2fe81990392433c075811b22e6060a874c52d21d147e62d181849073235c41c51f78a4e0fec29d51f580620342415c8df105546162f69184a3e702a4011488591be22142b251f1a33a0f2a873c52d21cd47be2da9182a33717e428a859b0c1d213e428884e913322641b5919aa3db239443ac8bb10e947ae0348174a38f17dc1d391c6a3d31f248ca8604a35b17d41d491aca3cf0eac1bc83e2a3cb06648d446018b1a13b430051e38a6217528f0c0ab0045)) (q (ReplayFast.packedGroup 6 0x12cca1ec5a70c054e8e35493a2a877176c30154398bb6139c301543781ee03d4011543591521a12a19c1dd03b6093aa18c03f0086151aa17c5ed0a894e069c08604a85b17b40da542b8bba176c65154299dde4d56a1486d326a950a665194278daa30a242ec5dd0c0520360f081df06ba263a2d7c80f10ea20342fb80df084221742d784b0a3e74fbc84981990296058c8f981cca84b16c4257534588ea1bdc24893450f8d44c689881cca84716fc2e08362a8431464354846ea83f42e4106541d8afe058c261941b8902008a8a3c595228d506635b8482a82f17b49ed5415874a4aa2a09c039007a151a954c705084211d495487ce81df4fbc07752f786c64bdc1ae5259833a4962077c0ef08e34fbc0e781cd02c611c2a08c08900fa008a9dcc03b2771503e3d987c2a81b02a407e538989d64e228c4c199219e4fbc8c481cca78b13bc9e2540b8b1e1812a04c37907d1501e04b8122a80b06642f781b4a807136c46e5401875a0fa29ffc7b711b94ff67708ee527f70d0c76453f9834a07329b7c56f0afe11b293bd36f24ed4fde21880f109854fd68d59274a7e71df418752578186495a9a7d34f080149ee0d0927aa7e3057c84d53ef82be424a9f6c19903694fae25e8520a7d3133c9f3c47509654a6e0b1929aa373138c23a842123714f8e2f393e2a7cb166c28b8616a7c7144430a53e18da21ecc3e253df8336120c2ea53dda2aa20ba9c3d38703854f6e0cf837903694d1e2ef83fb268d4f661cb82591fe14f5e36d87c4a7ab15bc30953d387360e9c5c1500f84da09bc8075261800e49829e8c03f279f198c0fb53cba7964f369e483a9073e2e5a9e5cc6927930e8c1cb83a517594f1e00480190299428e0a890a324854f1603480aea78716a430246738f9a4654301445188be11442c146718ce619c42c153c18bb214fa9dfd29f1949205e2ec858727750dd640b8374a77b139c46e53bb8efa237646e8602a773197c14981f682e7054c0b953b7a39a18129dac3fb0a794ece15890c0a76346fc301475b8eb6421a1b0c36121820d729d7c00904c94eb61418176a757097c31d53a980720532418c83111d14e9e2cd861285e71df417988e2a74b0d9c0da53a38852140423753a189e6181a9cfc38d02aa17c41e35149881a052c8a4539d86561e0c9ba48dd91ba2242543cbe300ce2a1a9cdc5a10d4a119a9ccd16b10154e5e004809ca3b30cac8ec52a78b124a9a9cac067021d4e4e37c87cca7231be4394538f8162008a9c6c3ab07c94e2e2768c40a7131b4424851118d7244429c3d2dd09694e163db839f0f914e0e0568264a70347bc448482b90561ff29bfc4fb0989496e028925aa6fb00dc883537b87ee17529bcc06b021d4dde44e87f3021d4dd63e99198a6e70ea49b153718bb2180a9b7d1ab21294db61af87cca6d70374087536985b6008a9b3c39f25b54d961d1936381ba07029b0c6c3016e09929afc39d037d4246417882d22aa238c848535d83260e843db91a68d4700ec0fb46978d2e1a8c31d535b91122164200530381be4c0c25953598b6612429abc0df03754bee0c992faa6ab1b4460f535380ce497285dc06721754d4620081e9269f216c40e534d8d4e1e929a5c1a301ea07229a4c4330b054a060aa9280a68f14ec9528492917722ec248534590d6239a9a1c15523ae1df442e88e2a6174c2c0dd5341a37e181299fc15b013d4cf66cb85829ca3037c728533b82ba062299cc42909814cde2d88490a5d31b44974848aa66b46fc3035333812a0602998c03d082d4cbe2c08184a65b00f4330841aa657108492f53298b4a1a9c19c87aaa53f17642c384e107f64a7a993c0f100454c9635383390f494c8e2f7819d0369429627d90a48dbf187436f5321914a1a0a98fc339263b024c0c0531b82b2469486791728ebf0b743af53198efa4a6298bc6a10c754c563329106a6270fe495553118b020622987c875112d4c360ac8188a61715842585309899e497a983c399032649da982c15b24d54c0e2d981baa60310a429052ffa32621bc3d886f70f8e157c25a51fb82b247ea97ec87511ca1f3297dc3a124854be601e8418a5ef1d7484348518a7621443e052f590ca124a967d2cf11c921ce4008872a5e703dc86252f181520342962c50125894bbe28a85e90b361842976c1652189475643084468893112c224853923a94bae24892e98b621f02973c56102e919ee10087870cf54b963c187aaa5c716543b8840b0a894a060c99280a5c3013404e52df91c6054c42e52dd90ea203a052c05501494b6e37c87caa5b31ec43e352d78b621f1a96ac5b50f914b4e05580d0a3df04048c99091a3de4242968c63b08fe1c24260513186c20d743dd9130a59f21d425952cd81ba0ea40e0835f0f9107460d281d0a59702c486c4873901a21cc4595183874e4ad48c152c98ac2111a963c03101a2004404e52c58852130a961c0e11d054b0605f8022a57f1a0c44388a6a57b00dc20b52bb8cb61ea295cc47b0ba94ade2ce87d10c2d05860b38160a56b239c959d1550381183e2ce87d10c1d4ac608088910c091a2e345853aa55f04040dd52ada32a1812955c53d0d12224c30252a9a3da12ba953c3fb0a7a122c952c86911014a8e2af8446a53b433c08b80b901864a72950c4b523da1f2a94fc53d0d12224c30147e18fc222f242fc44510be) (q (ReplayFast.packedGroup 6 0x221aa9fc36b06d230a2a9ec4eb0daa124c395886b11794ea69d481b4aa773dbc8078fd6aa730fd42978582a7bf006429993deaa6f1b543935535a48e16649459514a60b15bc982553382ae04caa98c5670aea0612997c56d265d54be0f081dd062554b62b985312a570b941895529872a0e245c14b9f870e2e7aa93c46f08d2195c88355198bda1664a8c5525809a548e018809e80f313ac27384d115a501de29385df0b6d000603b800100f1548637b87cd23da4f9a49ac935126e008aa8fc945128e008aa8ec15b0106060aa8dd2270e4d546692395150cc2504c20c55178b3e17a408f8610aa2b052487353d5839a073c2e093d4aa27166c27f8610aa2315ac308550f8dee134439354078a32501aa71c5070c2215ac2b784c328f317440e453b58bbe4ed2095c1630256008a5cfc38307122e7a9f0c5e327c1460e0aa9182a3870e448e1546f866a538a697cd251a5d4d9626d946ea3b7087ca3c452b8efa476a213c15526c904a6295812887e30fc421354c78cc2531aa86c7b1231d496e117925a9f9300d47e441e5816209820e9c1d303c9542e0ac909aaa1317a486854c98b265322a12c6f7284a1f2aa83c7b1072a469aa82c811037d506e26384c50862506aa81c60109da225c45c872aa23314b488c550189aa108425748cd88ea178c466486989d2124c4349370a9ff06940e454fd80d2043aa7bc159031246948fe533388ea51ca98ec36b27c1473e77383c11dc539061f992470c6e18b431287730b4a53dc8e79333263a39040c286ad0b021ea2a7bc37929ee53ee16194f98fa60fb2a7bc0c707e6491c8b380c512ca26d44e489a9138a27444de942b0b0e139c301889728af22e437c94c49303515c4c08a2d0daa2922720c5a50fa639028e7d4f704d60fcc9238993136a27241b687b3239e27242f087d322ce27144de80c726aa161c4d487c509ce4ec69d888daa39f0cdc2d287a50f4e16040c491cf035a0fb2a7bc0c512c953c62cb942ea8af515c36886db12fd515e51586d312e54d162689344a48f17b4a2b521f87e60fdc9234f518b2617942a2498387ee18cc1fa862d0a0e53c24bbc97713061bdc4bf4e41a43e46ba6fece411bfa086c1108f50a9eb1ef42ea54f38f6e1ec4501507387f641caa78c70f098153be38784c88ddb18cc31286ec9f830bfc7004f938df61c145254e419c823f041098f92a9db0fcc1fa85a308d953ae9b790b4a39f092431686250586473aa74c3a129cf1f24a72c5630379538e15f86a704a5538603380aea1330afc1f6435986b21752801c26f2005289e2d183f307ea1aa484c4a1b944e133c2708a1a944f289c26a8a18a8af1664a2b486990d2225aa6fc3f307ea02542d184689c03380470e8f6d04263e929cdc3f307ea4e6aa6ec23d21d5536e2cb94d98bda151aa6bc5970a8d53562d2852f07ea1e0c0ae8582a9a70cdc8d754d194160fec50654cf945e28941fd8a3ca99b03b424084c2a52b13ac94a54cb8a024352a64c5e50a8d531e2a1841aa62f1a5498b54c58da61c9aa3dc5e928f536d62d485b522f93696003801101a1366e6d28d9b04e636d220ec03d0cba1072a61c63304c9530655d8399156552162fe948529824f241ce8ccea98317f49e49485173d52fe0708bce9b2336246c882731af952f60f081df06c94eb605693aca4b7047492d54bb83be099c3198022a973176c9ae54b78c4207caa5ac0ad04c152ce9119094a96319d4103495792b2255c8fe54af8326490aa56c6a70fad52ae32c8243006a07caa52c237294952a659a8ae7232e2ceaa31c4750f62518a6b3cd9b1ace08846d854a781be35baa52c6752947014410546778cee081aa50c0570409527e0288208a93b0144102549b80a219d41045499808a01ca5b6cb6d16e60e8c6004b6d87520e945b652818efa4a0228ec4350a39525e2ee935ca92b193c3aa8766a9270e541c78389172d52462ec935ca91f0ee4188548d8cee0822a45c39307220e145d641d580920752a44c10501fd521e0288022a90b17f49e6546d8e3251b2a3fc6bf28fd520e39b8712a903181c30485a70aa212c29b8c58726e151fe33b871698171224605547d8e321c4aa3dc59f0c250bc62d287aa85df0bc42b182eea8f3088470954778b3e4742a3ac7050f9551ce21084d5096151c637d84db096534be6978d2909aa34f2692c4e71a4951be26884d71a4d349626d84ed1a4934be26784e11a5d51b635986e8a8d71c2c21784c0882317ac23c84fb0dca1044254546988ba195c01b841aa68f16249a354678b1a1354301485d8b1a2172a32c58d0c1122b631f88aca6cf1edc9b3546389b61bdca3087c70aa6157c301930f095d518647288e710ea46fc25785510c05517e37b91b90efa4bf2a2ec1490bda16642a385490cc2030c06380b9083202549828182a8b7163427688dc8d431a843d45459806e195c22e8418a8af05242a354559172225a7fdc2c307d138067fd8221042a38027fdcffb1be9514e8068f6d04da3f52a28c1150242130a7f8c3431fe128c651f8a1f09ae28c2a27c7f31139513601d90e0a89709647aa5449868a3b7aa23c6bf04c551161378e909ff7086c7a44fc9847643827b0cfc91ff609bc7b048278cbe209aa21c65f03e12d4e2f285930c25297652e84e909e62d4a52eca6109ce2972898c1a5226151061d288dca87f) (ReplayFast.packedGroup 6 0x4ac62ed92b126bd1a3e347863aa5d31d84974567586d20f229bdc52f26f5235e2e688d6ace703a4656567189e61822b37d60b191159b62ee914eacd711e426256698f661774b0590b30f89599e3fc8856accb176429d562d88f2585c264546b8f661b4cb16537f86de0f328f4c47926fd104629685fb08f213eca358410a3c717ec8f444138826151a370c5fb08f213eca3590a50dca1b848f1526589de01a493256638942126c26052e987f24ba2b30c853114d4c0e06f9302acbf09647ed565d8f821b4454c5303a606158425a535f83264d7ab2dc47909ee4ce2a1ec80f020221d4448943d096157be2fd946b23c54c2e26e85db0c062244080886f2615104620895eea3c718ec85e91e2acb316ac301530b88ea037c98541bb83764c0c2d5886f2caf224493a560d901e040443a8891287d4d7e06e935eaa0310bc44f4fbd8b625402099c2db02653e2e26a960d28cd38f671e8f8b04263ef28f0c57502b64782b2ac42f0b05594e37b92fd24bd562e2ed958aaca305240c053118ada4c42b27c26f1d9d5936013864b03cd592e2d384aea98f0104a63564983fe017a851cca5115f4a7c65b4841a14648ac2d5955086e70dcc42088aea6131084a32889110de4c22b23d3411099591601f90e0ac8737c475a82131d8d429e06990a6ac83213c90e563f82aa0e340e0563da8aa1ca21e0c3c11dc9501e1609406ac77473c786563983c2077c1ae5637807e560ab1ac421099a111a90cc15507464862908c65d0cb6151227ec4fd242158ce1cc917cac6318a4375562f8c6a1baa943c421250d58b61b687c4a26f016489b517d8bba45f2b15c7430ddd554e2ee9552a5d3178c9745629804e079ab13c5bf06c958961c681552409230630e88c0a96f00ec056827b296e0992842d085021d3cbe79781beac471894011562189de0442b0fc84f07911fde3fb813aac3b0dbc1e4561b8ca207a2aeac05701f1204624595d50f8106f640881bca65713349955619880e491ab0bc5710ba9571e8a380bf2b8d46c62f091b0ac2b20241e4561386d61eccaa587c2aa23179c27c95112511541606f9504ac234674b05560f89f21842b06d1d51129571e8a495c70d9d582e2ee8604ac131b6c99b93d6ac0f22e446c527f899e49fab02c387071a315ab01c3fb18f95806a998022abff02649d1442b8f0e10aaaf6c0df08ea57b2afec0df195157ee13d9326abf3491c1f9945cabef015c12753d78bc60dbc9eb55f58bc646c2af9c36b22e90ab690a82acabdb070496e95ec89071b0c24155f189a642c2af7d0bd0ba9036606c87d8abdb134c25855eb86f606d217dc2fb0b0547262c991c8abd3157c92f512187ea4482af3c8010702576aaf2c4e50221578e1b78c2aa5d721948b592eaabc31fa408755df8b26504c94555dd85963bbaaedc849079557663658004abaf1fbc0875545817a058289dc4eb0daa1242797d085021917de792913b1e5d155e2fb847501be134caa281bb0aae16dc40555d587f21d847a855d38f621ecc67650d3a1a6062aae8c47500ed55c62f1957091ab211c2da88d481e303c401155cf8172030c0b055cd90de12da853c503214d572e42c8402ab93134407493e681e305840ff807d01e210c402f55c782c24462ae2d0b90415568e30f95a2a9eb18dc31983f729e9570e1fb848122e553be31683f50c660fdca7755c1877a0f9aadfd49f03111cde2648737098556f605495b8ab770e8c66f55b9809a03e2adbc315061a1e1417243338292491c1998181013200dca9a531580864c52adac0a901f156ce31086230f7956c609782e4ab5f0814103805b21714a2e2c991c925165322ad6c45911be1062ad5c3d51e4556a605b8268a23310b488c449386fa1bba247c48f0b4e124aad3d5a50cba17543dd86e8a4f3115c93c55a58cba1adc37455a38c521ba2ad0c6b904d10216216808508d9567e06f84b0a98353041d083a7154d5676026809aab373c1c748ce9102da37aaaccc24d2aba0952acbd42327b5565613c9326ab27198401e9106a6af05449ab5591851a1bbaac7c5690ba9563631186310dd1562e23a84cf0e0a51843e65589899e50eaac3c65f03ed4c9e05680d081db03b499355858c3e442aac1c663221556061d4839d1a012b4e0748ad28ff717b487487faaaff0404213557d88621322abdc5ed0ba950d62fd842922310fc61f89434aaf313842748a96aaef33540348ab0aae31eccab855758dc618eaab9d56f157555c61b693d6aadf0e74a57556d81ba04329acd359248555ae36d8490a6c705449b155698f6e13a446e412b833204ac849556781e64312095c1cd015204aa4f3d1e518c927964f289e700454c06236930108d555963d888dcaac710a4a6655618db6409a345c4e107f61a2c301555f898a13242148524aabb014410647fb8ff61532aadc4e1159154562cc9514aab310b4a93434784b20d1aaabcdb50f9155562ed940a864f0c9c15e91e6aaa748acaa8d1cd2815553e2da81bea92705440fe4b9fa9262e7c5d651c383260dac8e1515386d6454a3f0c6fb27ce1f84393554d89d61bec9f387e125294f9e37d93e6aa97484c1e45549800e002407c55478b3613fc8b7520381ba0e4490181c0aa8b11d406f81bb25ba12c2aa1c36922a5550645a88b7232621943e493378b524cda367c1450296008a364c6cf0d92)))) (q (q (ReplayFast.packedGroup 6 0x17742c79647240d5d9e1c283c8a787167c94152d5908a4f0c40491930aa64b52bb2c3b524e15d8e0b29092aec3056c04190b491970c74465505f918a48e27c1d05f1f0609bc7f55237a46e53a4448563b872a5ad48e2535ba2d65a927c5c58d08423e2a8e7c6530f493bfe1f7935a878358ec8e783c11dfd1f6e32687daaebf195c20d575d891210f4200533d8ca6440613586ea8fb714e488f91010ed91e4629c87db223d12b638e84ac846b08d43c8933d2eb913d67238ea7053e3a72256c4ad09e944f689e8edea67b1e843ce8675040e0824182805d1b2a4cf21a2c3431e1a0cfc1a28ecea2670c14899575d8f3a3b1a1a1c33f06863b42badcc7b2a5231aabacc3dd1de9572e40d85392b9508d612382351d714a5e94b83baaeaf3bc472582a91d715d560088009013d5d4e008800901355d46327802b03cd191632281e685af0bb416b574f8422079aba6cf192e973c8cba4c3d11de9481e18e920682e70c740b951eb8b2247aaba3c5a32242008c0418468ae8b0e9ca2f57439122464c9b35741809a5032246c86509195cfe0ac818929ee046c0d0c1a103915cf6242853507f64cc46f2573b91d24b5aa71c50729c54cfe0c2933f030156b6a8a92470cc205242f68599030256b486b5739872a036490d57378292505aa90c4d12a41512679194491df9012e0258074ae6b5cb49808524ae67007400780d0ae63006c00680d0ae5f198497c572d8b421674292572b88fe1322b94c013003203f2b29c4d12ca55c9e37b9712ae4b43d4885865908d95c8e27496fb2e43513c0865701ae023a7a16bc81f100e075430d82d6ae3f07ec7dd562383b6588c885571d98c607ec5f85719aaf25c6454c448d87f61232b8dc19302aa0e640e1571989d213bc646571789ba5a02adcc1130152026c01195b9034254ca360c6c104cd5c562fe819926f55c4e437919325ad4836194920cae2349c49f683cf22b15c3e0fd82aeabd3464c43787052bd21f1ab86c59d0c2d5c2e26084c5086203e2b84c5a50f4d5c1ea6b8772ae0b00d40fa570383320732b80ceed043e3b8ab7fc53919393ace7598e850a723aa29a4d0b926915bf63be82f4ab671b0413150d58eae56cc3b944f789ee4352b7dc5db09d2181ab7cc8b5117a21bc8df86070c12169c2a884aeadeb14b4b7a56f7a4aa50d4b7ac5310ee55bce1c99392ade313bca7e56ef87160f2a8f9c199075a4fc41bc93db23e64ea296bc4b50966157c96b54e381e6538c2de85c109865bb62bf81c8add70ca48ff56e9838206fc2b085630b6616d425b91ed0f9d5b9e4489658adcb1104200417f80aa01642c1817f0b2e4982b71d3350a55426619a909885e30cdc17856e1866e16940ae90a122ae1e0c91a91d921ee0924a4d8312adbf0e3c900950ca40f0e0c90356dd8a364adab6dd22327415b6637b8ef0adaf06241f196d580a208bc10456d3833e02fc0678360ad7f0e54b5f56d182ba5b3e3c183312a5d48de0c987b7246e1822b5fd19302025afa674cced0dee33a2b2cc1c1037e1554b2c530390de0404981560d901e583443a855109695a062ee8606accb0e54b02c4dd25bb5a0444892dcab531774a3548cf8ee2165c46753e789a24f9a5cfd605173d4f062c393c0ab4b161cb32475f8f0a1d7a24bc4972b494ed62c493b4aa4b044ca92551d8b465472361c6c32b514bd62ef92f48893164422455078bba541a4abc09312ad16be26c85aea553133495454158efa505292cc0c324b150760af941ca68717d49a1518dac72463298ec5e3263950f62c684ef01be50f2aa7c7590ee503661d4954e81ab035406c56bb81be32baa74c193232604043db94e8ad630e5437b96b4ad1f0c641e5559f82aa5a3aaa7c1012a9e5ac296ec0df09ba5aec30485ab0b4e15440df92dd2b3d553e06e954ead9b107c25b56cba3de224484a8cb4ad93587c44e56c7a3de5abaa1ec42128795b1634c87a8ad870d9c1e4515b872a456ab60c4dd2d015afe0df81c10b6a1572b5ec4ef28c95aee26e86072d022242b5cc38d07925a0442248b389ba037c2c6889b08422244a1e886f11655ade35387aaad6b04048c987cb0f9a16d4a7256b38cc61dca9e1c395108a21342f89193237e4f0c2ae55038cfe540ab58d19302020ea42ae9372ad5f224430356ad884e46ac30356aba62e0952b54d1cd02e15a9e32d8772ad4b1ec43e2569f87525a7ab51c5330a620b8ab50c7cd0abe5092b3bc0e92ced5a7e3d894752566239c2aa9693a37e582a959d2b328e94e7e2c7831d273d4ace47380e925651ff63fe880102022254b49569da32a51d2258d30f09615a6e18f88aaaafb11e4abe52af8fd216ac957568b80ce5a2ab4cc4f321755a5e1d486f91b6a1f2c4739695a37e4554b49d40b0b56490ab48c58f02a20e9c3be93811b6a16ac2e9568f8efa174a929d1990b42494ab46c6a508d5554e2c79552a66b4cd4473406580ca04e40b8568b863e05d2444c7630eca2222b44c0df23055a1e1d49474ac2f1eec3849616ad0b005c00e83f501f2130ab41c6990f495a06437810101be49f60e081bf0ac249f2b3fc151038159f62c7960aac2f17ec23c84fb2c2e4a22b3dc4f32cf557a626795e8acf7467430456798bb23272ab1c0e30e02001234dc5032ac51a3e34d868eabf700ecafd5359820221949ac567787220702662c39d1989) (ReplayFast.packedGroup 6 0x22744279193230256b466193bb18cd56b61688149026a49c41c094751916428c06795e3079152b6168814702fe05648629271076a5b3c98d85a506621e0c85087a70f520134a56809eaa67031c4d353df8a7e1f0cbd68c82a44b133c26e8c8d018e2a5a177c5d92fe10b4612b8159218a16940c1804d281a056486285a50226060a155c2e10c621d749ef425782fe49c41c08159218a066497980f52b5a5fb412b89bd1372318c8b9877d19761ec494c88e111c645ac41682ab076a3214b008c9f27ae309406580232a660b448d7831906725c7417742ab82b205fc12b90c501ea4bcc4de89b922e6534a12bd7ed2b5a056486280f301a649c41c081992f7e46bc18c833706720ed4b20960104ae1df462c8a9118ba48748ce96fa84af50ac12b8c59152a2fa46448c7f03f61ec494c84e911c62374416922484af5fcc5488a7915462a640fd87b12532238447188e511d245ac4168825109e4f5c17782ab078a2a0c168825706ce589caf557f3879621144269193237e4a64b7d8ca2ac83261c4cb89c70efa590494c52498d4a4922bdfc5a52f7e5fb4ad68159218a03d497985fd0eea1df4a9c898722e55efe0a495ad02b2431407a92f324e20e04bdf91731362161c18789c6af7f26d42c3830f139158060ac90c501ea4bcc93881990bfa17bc23c94052f7e5a8c0669600afe3177465a57118bda05242cc9710afdb0564b678159218a03d497985fd22ae53548b955adab5a10a42d18159218a274407a92f324e206642fe89cd22e645640c1808f0132008c29995330b0644cc17b878f17ee31a4b08c1fb1d8d56b64e889cd02b2431407a92f322e60d22a91c36b2c220f221a4c159218a16948d78183067254920bfc17f0692330aa90d0c5002e007407e434982fe4f0c265947b0bd2056486280d324e20e043e889c7139232fc1a48c972a4232b437b8421096a21d447287cb0f9a1edc3be8c792302319aa90d3c30b3e47ec0ac90c525e603d48b991af03060ce4a914349a49a544c6518cad08ea1bdca9084b30efa21d463388e523021f2c3db8c7882ff17a4864947b02fe2734bf689b12a2a1e4cad6417f82b243142fe817f22ae4284a6a804d2fe105fe2cf8159218a05fc8ac8189009a0d244c597f1815245ca1a4c17f06915a8e0cc85fd0a5e5c541a694f486930564862859f031201349e1811b00c2456426580d324e20e04054917313a223d498c95d711c905fe8b393c328f6167c0ac90c524e206642fe87930f1e1e7419c953923f65d9489197cb29420d240a3817d2fe202a48b9817f0b965a8c1b293ad1b7336cc6d187bf1b715fc61bd90e11c022fdc5f995b98df23bc21a4d2710b3e056486281992346060c1a4804d006256e2bf6d1672786056486280d324e20e040cc899713825b3c4c393192fda23a409a884f235e468c18c836707895fbe3c18312afdb132c3be931911c2239434488752fda26aca9086f7134e12d49268421133d5fb627c84ff134e4ed44cf55ada48e4f0c24f95aca497492c3e246178b3a1f5430b57eb8faa167430957e981ba5f9aa7bc3370b4a53dabf3c3a9037d5f96b908606ac6b0fecb1a57e38726562ab10c0692c415f8606c87e92ad95906b2088e8abcf579c0b755db9002576abefd5150f2656b2beec7f110995f6e2aa960aa4a349441a357d9832645f2bebc5a124a95de62ed84cf2ef15f567e683d91fd55f4e1e983d11fb547f62d280b901865f4403d91fd22e6055c8d757d1a60a0622be7c39f0e0a1edc3e757cd8b4211babe5c4bd0e255b960f081dd0619190e32196e49c7b5f2c7a6821b1c795f2e0f182211c7957b61ca81512bd95f267648ee504da3a7abe3c6530dd158b62fd85ef2c595f161b59766af87452ca5687a8af831e0c19885a5246a1e9c32a954eaf7f49c48c083572d461752bdec09921695eee37d82aea5e7056c9795675870a59d291ed23d0c095ee61bd82caaf6f005400d80fcaf6b2e4c1b58b8288fb11f407e57b3970e0fec5c657b1830609140c257af8a620b92bd6c36b18e55eae0ac90c4af5305640e445af8b5e070aaf5c19f2bd502ce05980fcaad7178cab557a7a02e406c38d901880e3216c3f380709273066449d893903395e960ad88d0ac63187cb1856298c9e58a2bd1c15d02b20eca379c4a10de547860ab91e0af431d2c165579f8df21c14624513f8bd24322807c7d128f53d963568783227d04b67b2900f1f9904660ac818929ee04640964f4b843a085c7a55351805e4d42bcec70926714e1e21084d901be4e1a981c4df26055e6e0128641088214e42019799acc21a1abcac17d2f29434e0cf835121a55e5e1428fc8af2b00cc12281192b3944ce89995aeaf270564a7f52cf8e0a038496787c6af231bdc26f87b1252a22d4bc7c86f2326497c2af87c6af1b0cac3c18310825700e4095578b8b1e0c3abc4c15d0621583e2f3960eaf0f0ca48f35785875a0f9abc1c61f0cea5e063b987a8ad275a4c46d577f91c220e41a3577d8b1a1384ab88fbba16650ea6e2cdc52b5e3eea1a3c7b306da0d1a7fecffd2efa0f441e79004aefb3ff482183db20393ff61ee83d307be3ff2bbdc7b125b55de6382847528c251d2bbbd647079123062a993408ed323043b457758abe12dabb9c7b111955dc695c863aaedf13e4b35576d8fa245c2bb5c05d04115da62ce9170a40f)) (q (ReplayFast.packedGroup 6 0x3b5ab20c03d0c3210d42218417093e3b529ddcedf1daa0484bd0400384de1b1ca56947304de192c363800288370d3c1bf4003807a009c00181e6846b088410e82131dae08d476640039032206c3fc87e5000610d409f85352ebe105c79b849f277501be0f19601043a593440d87e510321fe409a8061030205b4015841b000609bc3638ec9005605b410e964d10321fe440d8f3f2c8254cc01e8af70fca231c09a84352c9e127c76a84431dae08c4baf8eb72392012458d84ef00dd593e3258b1526621b6c29a876cac8314e409f441bac0205b410e813500c2060457b964d10361f9442c88190ff200ac1378ec90c961b1cb208ed70caa08c475b804900ea01bc20d96272eba3b543a48541963a1b4c58f441b886a5cbc01e841b0946127c2a086111daa13bc58d56418056000c21a8441088654cc76a849f2e5d000e03a80030275589ea998ea8ac033a8c1378eccabc709acae5c6630d4556b642d87e700e93abe74e8eaf04e23a9279fcedd04de3cfaa9acd7f04de363aa99cf2904de3b4aa22d4451d11193e3278441044258a440c881d118e210c3b3861b0d0d3cde76b826f1e6d43a601e841921d2441aa56d4ad04e6593aa56ced904da3c52a39c1ad1d114f7e2be87a2a777110c76a53798f461e0c3bf82e2a6270f6c16252fdacc218623b5c6d904d61dac6c28d832f9206cc0d592fd21e21bc297ec1ad1d161974774865b0ca618f4135802d1de63a7c77692d71bbe0884b1484412b954b5e29c802d0062034400892d72ea2083cbaa9753086a05a488f9667027d4b5e29c802d1032206c3fc8859027e447c0b487fb886a02723b5d3b90db309ac7648eef1b0a360c13782711d3e3b9401d81ad0366034474592d300321fec96b86d900761a8c9e786230cca3bcc7748539005a1dac770834f05c91dae09387550ed51fee0d6826b0db61fea96bc1ad0ff73a2c01d86a3279e199477987fb2dfe3ba2950c09308ed49f686792568ba70e54b5a455baa6a105a2acc55b0ab2174a912c81311d2203c43a80df0dee4b5a8b4d7e906be46b285ac8e110161edc2ae916890e321c4405927c9dff154c0ba49b18062027243cd29b0b05208e1ca94e906d647122d7c19306d606f22ccc0d90fd24daa25ac1490b32061a23bc5a526f10b4636d848e84af05543be83a70b5d05fe21084d90969042e40b817f05a226f44dc931b153e05648628141028e095c65488791926042c26584df197202a423b453f8f8a21fc3e544778b4626e407e9121009a1a94237410b902e05fc65d817f04ae205c65488230846157c2a8887905a226f44dc931b153e05648628149196226dc09a80d30bc232f438287b12e264b3c3f4887d08ea11dc29e853f0c9a1d8c77f80290215208e40b817f02b2431412b8ca901a649c41c0882290f3205c0bf82d1137a26e498d8a9f02b2431412b8ca901a649c41c0842109b2208e4118c7519761ecc65e88378e0a4a82411d181197a318c382877d25fa12d240bc823102e4c4c41b82d10292056486280d324e20e0465b8c99191621e42c385d909ba51cc3014823902e4c4c41b82d1029204d40ac90c501a649c41c091e518d232dc64c88790b0e176426e86031122224c411868927821d8419b90b501322fdc0fd97bb19821f4c35287a490f30b444e889cd26362a9240bd31305a205240ac90c501a621e44d884dd102e4eec6414817a62626c426e883705a20524938838123ca542c91293df1922205c62d53dfa4e2542c8f2931313620b440a4838102b2431419b90b50132489417793dea44b16c43db8c570efa48929efc4dd01a64f7c2a9969d0c054f7e26e88dd0f92161c4728c6117de2094382970ea44b137438292cf0f9a16a4a3049b190f220dc0ac89b111e2265c4cf833723fd26c641b82d11362268c98d8a96936321e44d882d102b247fc98d8337133526c643c89b10bb2161c989927107022a548f2950b15222a4c3be87b72b16237426593de90f34c4c41b88790996133c26e92251362161c2ec94ad27bf4f7ca6f88f4a95b54cc47853df93620b4409a8159218a034c938838126362a6438295ad07f214f443e886f23261f2c3e689b58b625dd243cd31302b243140698879277626c61688149136a26c498d8a9c90f34c4c41b82d10292056486280d324e20e04a568c910e0a4f7c43c973aa95b4c4c0ac90c501a64eee9b888910e0a5c4a989c83705a2052412b8159218a034c9388381135a26ac6478ca726362a6c98993bb295a32029ddd31304ae32bc1688149194e17642c3927107024eea989c25705a226b44d5931b1536052465385d90b0e20dc6478135099613a464d93132b5b05040a380bf2e8d52b69b89473913a4f7e42787f3021e0184b4790b4a6f30ce40c4483784ae20dc16889ad13564c6c54d8159218a052465385d901a64de29ddd1e52a16317c638877d27fd4de627797e4a147513c9bc483785a20524177813502b2431406992710702519c448883710de464ca3985b30b624eeca8590a328ea330a851d475214631ec067834718554eee168814905de519c448919324e20e042fe93bb13a2272498c94d513154eee2c682d102920bbca3388930d1245ac0ac90c501a6224443794730b6210d409a93bb295a1d8429f93df19694eee0ac90c524e20e04168858d09aa052417780d328ce224443794730b62) (q (ReplayFast.packedGroup 6 0x302a039c00304d6126400080c7058a01be1ef8eb4809702a408a95d5058a4794a504047807e1ac40eb80030cda011c0258dd904360a6c12d829d00e5012e001803f00021264135811d00964c4c751404b806219f41fc826b06320a6c72380a92a4a0134ace80d10b4606b48ac84f701f5011e0018499005a156a000c49900060004014802d0ab6011c11d8128808f0b4c6ef4001800609ac000861b0cda012c74f8eb90076089c11493cf1dc6011c6ef404b800219b430d800304d60fc4037800309320004025866d07e20114069866b041e19241358e9b1d6208b4b0080752eba3aac39d812105960f4427a407590b61f9c03a816d0ab5012e335866d041e192402583f1027e391c74d8eb1022a015ca0684bd1d561c8497e975c827f19b430d826b00df08e41128ebb00764f3c09f8ec4809719b430d826b1d3e0b4c75c803b0252089c9e78ee3008f04fc7794001841e1264001826b00023a7c169803b02524f3c779979b035a3a2a000c48703aa083c324826b000208947248687007602a408a88a701a2214c03740018006121c0ea83f1041e1264324803f0d62075c1358e471d36045402b822d2c025034000840110b222a434287191d6a0f7c16540018956391c6bb8d7b0c920fbc24486d5035a3aac3428e85097a229445388a902da3ac4445861d10a61f94000804b0e0e100c03a810d0eee14dc02388850fd1121e10784990c920fbc01f81d70006029c14d8487114a229c45488530fca100c200848509660fc402280750fb204dc29482250ab706b47424529835a3a1a259c20f00063a7c75c876b04520414a4c8dde890f083c2ad445d87be5e821f8c3f11bb608946ec43f1845e08ec74d42d384d63a7c01a93cf035a3bcc22e8e8a83ab083c24c8649007e1ac40eb800304d6096c14d829d053201cc09482d30d0a229c4298401090a12240ea876b023e3baa169c7190e420b4c11d8ea71d563ad408e83d12f410b4e7258ef12f963baa0eac23b1c8e00c408e92f0825309ac6ec803b279e06b46f7845d1bad01ce32483ef0092156c45288a71152207c30e87d910a61f940ea85292eba190c201807500e6054c16987790daa121c2c58137021a1fa43f7886f025212cc2d683f10ac9156e32486868933192401f827100061b1c1358eaf1dca00ec24c820f047608f41128de31e263af401484410cda0a6c72680a9022a034424297990c851266363800308363aba232c26b21c11176016864908ca1f6c3c888590da6186c4548680827f19240148223027e100436d86d50ece230c30c413f90ae216446388a90ece1b4c30c403f800609ac74e803f1d9a00ec8718ec8807f117409f80031d3a09ac18c849921c207c401f80350cb23a246ee94eb1dae088c0b68af68933000c74e95e300063a74764845d047604fc18c929088cb00b488f445d80063a74202c26b0d7904fe0018e9d04d604fc35e8ed2827f000c74e813f1d92117411c823d1dae10147678ddd0882578c76e87bf192d10166ee8441035a101222ec0031d3a106e135944c880b3a246ee8ecd03020c8e0b68b1283cf1964351413f827e3b220f1c26b006a438209fc0031d3a00ae1358fc880071b1c13594ad04de3b240018ddd023a00ac1ed813d848a0b12055c04f02f6026a037c485080100ae0f1960104de3b240018ddd023a00c432586c72a6a52b41358323288a00ac0378ed5027e02acb138489027a206c42c8401086a10ec76b879504924cfc051413d823a00c40f3974f041e087c75b8ed7294a014492d815d013e11940c240ab805602ac0f3974f043e3adc76b94a524b6482ca3440ab90321fe4330802b023a00c46c081b3035602ac06884990baa1d5c3b98535027a04940938ecb069e439209fc26f0d8e192c76480031bba078cb00832300de3b54a22802b023a04fc20d8f37043e1c840f3881d10861a0c334866d2daa3ada09fc26f0d8e52b479f81b30c963b240018ddd064601bc76a94450056078cb13854d0a721224202885710b23b7c3fc881b07be04fcba883211905106ea34824908ba5454051406fa88a04740378f3f005600c4a9a94ad03c609ac20d80d125ae0044a9984590ab6027220dc1ab03663604242849f092a589c2ea85391192215c87f87f91d9604f41a7875d024a0b92037d445023a00c46c09535295a09ac0d981ab0156034424f84950baa1d5cb83865500de3cda055c1b31b0202fc055875700de3b5ca2c86552e0d01be015821f03ce2054403806f08360dfc765833d069a07641758ed086471b1c0d694ac80df0f7c76f400384de1b1ca56800300de51ca11ac2ed06460efc165400384de3b2436394ad07b609ac00182472279000e36381e30006589c79b82351e7e525436d864ea92b110411080270c96100442c881b2c514eee09082ca846b09bca4a400384de1b1ca568235000606b4a22816d1d9a4eec76e94958f263b7a9ddc26f1d921b1ca56826b2a6a08d400181ad288a05b476683db035606cc6c094951d9659045fa82472c9e3cdc39093baac9f1b1ca56826f046a06b4a229751103a210c001816d1d9a3b243258247045a3cdc75b964d8cda1a0ab20c03d04d61b6c369837f069e02ac2ea849901a22fb41608ca0a92b1b1ca56826f046a06b4a229751103a210c40c88c70ff2000c0b68ecd004e049c09e8535292a1b4c76f96410f3a) (ReplayFast.packedGroup 6 0x1f54615881f82b247fc3be83a50f6220a44bd897f103e25ba414c15923fe1df498d87b112f225f44b6881f8bba516a178c33702b247fca6982f10f4a1dfca6392470ee5206e0ac92a090330c74b7748158dee5e3a3fcc3a52b151f9e472887526551f960a980690b220c743edd5db02e91f661c7865524351e560a892028ef3084480046698f060cbc334476daf963d0a3b3d3770c111d6603093008eaf0e3c916470786524cea36cd64317c51ac63be97e28d0f174c8c5468582aa4244b7e468387f646ca336c0910cd716849d146698b3a1f44b5b4657a9d2471230ec4df0c3919568c9886f0dee137cb50464f8b2e439a325c09908ed190e8b38c1a8c3b0e542a5461b89a21b443d885adad4a1bdc2add78f11a5152e37b922501be5ba22a0c5410a9644fc61e454ba2ce15042d6854b1872179c38c859d0c26184427c855b187518663d8836b071215322d6c5410a9630e42b2c59d23a1152e2a08c3f0da2152c2b28b7b29c630ec26886fb0e4e22d4437919324be157c96c8c408acb152c2a08c3f0da2178c8b38c1b18824a142658507187611d4b5888630921152e2a08c3f0da21c6424286ef22ce57722a0c54122ce152a2add483059612ac778454b8e324934377859b0bd2544c9d39509183e152c2f4861118961c6462a948305965b622a6d2010f95152e36895dc8a834bbc61345398da24202255c4ab2f3e1bec62945378efa0e94954425781be095a24cc59d2336145435291990bca1e942be84988a5316448e944f7884257b227ac0df09b210840a8887323d512cea1893ce8933119cbe6866126f9121e882934888bb1e0c2c1443f862610de11b949a8823057418983ab21ed100e0ae95be8803037ca1e96c12dcd0fc63c0868d0f550c8e7ff8f6b04223e8a172c2bf26524d34353878127a2566216bc1532d350b4e3158787058b0b94188425ba716314a123c3ab07cd08d62cb87aa845b3d2c70141e780da48ea0ecc5330a5a17349d441d7806605320eac58f02d7054cb45413d8bd61042094d21927ba109a03ac20729420814316800708e101be27490ba8097163c03384dd01c2043c3f487ef10de225ca1f4047aa7e3062022c13502e500fe8e681728007194c39686ea800309ac36380030002011c0258d791afa3abc74f96011d5206cc0d581ad1d0a01bc1bf803f069a011408e80c71bb206040b68071962a1b6c58f403f8d8e000c0258eaf04d601bc1bf8e9f00023aa40d581b31afa35e401f834f008a045427a403f8006012c75386c71d5e09ac037837f067a00fc0238e9f2c02000475481ad1d0a06cc01e8ea105d613d40ec80a9022a20a40688843093e3aac75a80730fae1c643a380710c7e3ab2039c59d0c2101c608a8e8504d61f5c3a387391d5a3ac4039807500e101be001804b0d8e3abc0378e9e824f127c93c40a78cae4be2038c26b0cd60b14107807080e7186434184430cd219b46ec83f100e63a6a025c0470002012c2028ee9014e3c94781826b00764f3c0d68e8d29ba5e5c6f2818102da1e943a58540814f06b40f78f0304d63a342658ee929ba3c9c11d8de5030211ac221832280e304a4990404b800200fc138826b0d7a3c3a023c001007e09c400186c704d6011c7578f0f1dca08e486f4047808e1a8c0f786652159011e0238e9e8093160c18395c4808f01c41ed80491c8e012c74d829d1d62011c165404b845a012a03ac20f0436012c74d404981a60122038c1151c8e012602482a31d610126723829b1d3608b41ed82c7008f1ce475a4045807a44a49694001800609ac24c8001008a011c02481e71dd9012611c81ee808f3a7c75683db048e011c163404580ea01840008499007e000c13581d51d3e580475681d71d0a06040b680491d3608c489c8e47008a3aac3a481210279011602280290c9210f4bae810700e10126742816d1d3e00a432483f907de012410b80a71d5610f4ad6975c814f3a140b687490242029c75081271d6605aa093c6550eb206ccb8340a7842e05b409380a7106609ac11a40a7814e391c89c8e9b042e0b5a0ebc1ad0931029e0eb80a7008a1f620eac0750002126409f81ad04d600ec9e78f391e0a01841fc8e8f030205b429c816b83aa2c6209fc26b03cd01d6000849904d601d409f8ddf29ba37a209fc26b29565e5c77640758006376400180011d5a09ac24c8e9f0492047403a813d80de0b3a03ac00100063ab474f80478e8e3ad2000c499000609ac0008441087606b403a804703de08e411f8dde808f3a7c6ec83db008e04f203ac0010882126400180751d0a375cbcb8e8a8253201c1f882ed04b2076203ac00300ea000424c843b08823aac1358e9f008e117475a4075800210dc21f843b0882126432483f90d8e09acaf180750a7204a46ef8eeb03de047c10782290db23ae4242866d1192215c42c88c711521db43698682825319f4bcb81811bc2358c6b08de703de011c351812902d6075454e813f02221a843f48775110907560d9854c827f1e942cb859d0e962a746588cb30222513cb3841298a962c6203acef32f2e37ba023c11d0242379a000c4990006000402381ef1d3d011e000849903de011a039c11d00a2496c105809f02ba47e2023c0010cfa12641fc803f000609ac0238e9b0096391c03982a309ea3ac41e88677058a0bfc08e81212c023764755846b0446))))) (q (q (q (ReplayFast.packedGroup 6 0x9a476d8e5704b203a449582b71de10a46382839f05ca0a44173c15313150b961d78f1e85231c1419e8637004218b400b82e7041a0a441728f091df60bb476142e593c60e7c3db9779018e2772148c33513161df4be788e3105a5a6c4a6411b823620cc40589ad05220b160ac952085230a444de88f52c0a24ca148c399073625220d8c3f70a5e06a40d8420b8ee61e920c3d3352471046e41985a50ab226b400e8017023623ec4ec94d5115224ec07d94a6823720cc2d2880b067a26b4319801d0c5a005c08d820b052253543c188a9030e03ec134871705ca148c1628a3109aa137426d8ac885cb026435594ec858b372c6b982a31b410a461c08337135a003c3198021003a18b400b89e311f213741488c6525ba24d40ac870d2f7a03f437d8c38852326b426e8381066e003c3198021003a18b400b87d30d4e289c15f89db080224d48b190992b321c5c17282910e99082e08d883310160cf44d6800f0042007400b820b13c623e426e82c5144e10444f689db126a0e8420042c5935a202c19e88330236082c4f188f909ba0cdc007863300420074316801718ca278449a815913da1c34bde86f70a463cca105c3370c6e008410541878fa64ca208dc33710660cf431b8021023610440c3820b82ba1e0c16241878c5a005c4a7820b030d104600e801702b225e20c3c8f91016278c4d6800f0042007400b80fb126a0e7406f84dd1cf2398cb6082172bc1046e45287d3066e20cc40589ad001e008400e80170702061c4f188f909ba046c2c08159233224d420089da823720cc452818711f2202c4f18381066e16944d6800f0042007400b89ed0f6e104404f939b0a1a27742a789350332046a2a7c5db08ea13742f9819301be21c4985854f0b6d104619b909e830f1f4c19b85a5001e18b400b815d0f064e748ec809f041210440c348a590660cf44524a378dee5c4caf049e1a5ba0e844f648a5935a18cc00e862d002e229463288f90e1a03f437d80e11cad229619b8637004218b400b815d0f060824a9548338ab222944cd44038fa60cdc2d2878322ae100c20891d88237007400b8159261a072408d80fc901715648b3899a8b5f1bdc419455782a2155a2acc559121e202c2d78c3b0bf253544f5480b8b5e313461f9281149d16be61d8c4d187e064c2ac880b0b5e24448e389248b5f0e1c464814f0b5d202e61d8c4d187e26b4405836b03260e1c2fc94d507e651ec92387d113c231944f685e12a0a186c47c947713b9202e61d8c4d187e26b4405836b03260e1ca8288f528ee26a2405c7b3032617cc23a8a3700ee202c84b4a3786d60fcca3d87d1248e178c51e861b146d30ee61d89bc989b30ec2ac833d189a2474628c5fd0a5e17a40cc94f4989b17f4a6a83bf067a5d9261fc9ad187625042ac8905201e250c00b801d001e00842fc94d5126a0e0c1df833d0c6618b44a4870d076e1bdc78f4c3b987e30ec4994c4b871230da61dc9d1070e26b461f8c4b246e136c524cc3b1491312e3d985dd12660e1c0c991a713a1247ea3386071232132c26d939b123d30fe2ac833d135a18cc31b8c3f0f661ef440b892507125c542f79779123530fe2fe8559067a18cc31b8a4f12461ef4a6a89eb2472239c8df8c3f0bae5c5261fc9ad28ce288c30384cb09ba136c61d94df15b530ee4d684d509964e6c51146198a2a4e6a2acc9ad139230fc4e883890f66156430c8151256518663d983891282163c61d45598a5e272419e85f9135a17a4a7a818d187e27441b587b30be6186423a85e30c36156486489428ab30e2485a85590b6d18664e489ad187e18644e84c418eea524a30cc619104624fa30cc6190a1f16743e8850e8c33208c4a186f70c3130fe31b833d0c6627243de836b135a5c542eb85e90bda17bc61f8a45147a28bc90389ed115216841c28a25299e468494f816d1f1530fe4e489ad0e0a186261ec519273530eeb4e960a9873148c9614c378f6e1bdc3e54c0b8b3a5db45244b7b948a27b40b288c892ff064c93b497d8bf217a40cf937a91931e0c464497b87f61efc245497981fa073a4b7c38f27e525b62fe81a526f52336b6b8314919317e42ce95388487090cb8248c7a95a3aba461c3a527e522a63c185fd02ca54e2452c3371c8117162e585c50b05222eb90860290e7513cb78485b86f20d7242cc6fb1a310a1614290f890af1b9caba4853a1e24702419c42107f62332414c23f2b05207e06386ee8c2f1df4ab244abac16154c94c432387024fca17ac58f27e5096e0ac956682870d84132863105c504664b08be305d207ec0a180751d7e2f8c08c814305d2258403a82f503f63aec12d83e1074a0e5c5f1814305d2258403a81fb186e4fe407987d3189a12ac3898fa684b72f8c0a182e912c201d4b08414397c604641c083ad04b6050c17ac31f15fd0bc606990c484b72c0c61b81532d3620b447193191851050e615838117c607ec08c877d2472238c41682f502a62bfa08ccbe305d2056408c82c3066e16943e98189293a07ec7d4411982b246942fe83370b4a046430f862b0c5a18bc3c094f7028614cc3b986710f5104660ac82e9066e16940c4949d23fe534c6148be304b652ac08c86ac84b7056417483370b4a0624a4e808723fe534c6148be321c20bc408cc6250c4e5cfc08c86170646207c12d8c5085e3056419b94d305e2) (ReplayFast.packedGroup 6 0x287c61e8a3f0dd21f5c29c41bb8376031c51441bb8b3a5b748e888a9145628b448988e5117217a437b91d10c22132ca6280c512e506e602281b9148a159451741b9890a011408d89ad0c6618b43128017148a281c5bd96dd05d2292c386820d09a2293c37486fb0da20e2c84090790fc23f14834860b053625b41ad8ff6808b26b4319862d037601140dc82c51066253c40d8717230218b400b820d0bb6133c61e8a250b1a18cc00e93090c062244437933301a60a8c15497571d6e0aec132481b858a22144a789ad0c6618b4525870d0df618b42fe8017230227b41068943124a16940ac881b2a72257418d81fb1f621e3c7e349438b1e20648ce9438910b253c0d289ad08ea22145258a172a160eb40e6892501a6163ca38930f2871221650b83ad05861f4ca044833837601140dc82c5106626b4267870529e60a42419c1bb008a06e416289ad099e176c38285232b160e049fc80d30d175c4cb574523899e176c2a9855f0c064c3c92f42c5858a26b426d8a1b187a28aa162ca2f023627dc4d686330c5a148c5158c3d14321a2c50587170e0a0b12345d465112221bc8c9870507263ef4a3a4523823627dc4d686330c5a1c6437b870d058a282c37b83930a465b8c30389dd1122483c06997128a4717fc2d485dd0d150b161d691811e3e0e944ee41b9837606e41628523135a28ac26d88328a4706ec0dc89ad099e0b1429188851495148e4d684cf0bb60b14303889110de5722162c93f058a26b20dcc045037626b461e8a1b0372148c382894891671ec49eb4523935a06ec0228c3d1436148a452c21f1be9148e61e8885145e2894a32889110de03a499941b98372148c9848833910a28ba291cc3d110a28920dccc3d127e4c2449e40fba8ca174c4484045837626b447a804501f613740dc8947110a293a0dcc5231292177426e8a2f10664b741d189ed273a28942c688b303724c2a419c4dd142e0e4496e452389ba22143d884dd127e1c14148c5db08ea5184bc787c71122154c30140fb8bfe148400b801d01f626b447a86330c5a1c3414880df127e0b164a1894906a2251a148c4dd1f263a0a022c1bb008a148c14840458376011450a81bb052201144d68a4f145a20cc35889ea8523011408d8a02808b046c4d68045052227dc4ff8351140d0a4602285ff0a4226b447a84dd0a461f5c79a4045852226b447a85dd09ba181c4488045141625dc50b4045935a046c47a8291008a177426e8607112220cc44a880123260fcc1fa8913058a22942c7897913da054c18e806f23d605d44ae8a2500c21a9c4bfc5a108d925e626e85dd0c0e22444bbc7b12bd1244e517950d13b901162fe89f713e225fc448889523262184400804513f6161c4bb89d5115253542d0891313ea01a4b1a4977aa1a281a022c3f30b2e491c2f688a91226535c4ea858f00890a46291811b23ca0b144ea8913140e1df4bc583810521148e00e80170a452216074870507525834b7443518bb6518a0ddc1bb06a1202e8d5968086a3031c47a41bb86a206ea200c58d27e50d464d6835101c2005c063801d01f618b46b794d5041a392431987171cae1bec26e8705054e2524525840112f228921a8c94f018e0b9e00e801702b203f4a7f41bb921e26b426e894f07e600842c781bb06a217bcb8a87af1016165c2a28935115244bc09a88850c1222441739193144a276c8c78a08910b0de41d680cf22610b9e44a880105ce14a2405c1bb129e031c00b801d1346202c4d68421129e06ec2f996bd113a213c2f7858f0042033c4bb888513d627b44b489d9141b0e4cb0e4885912a2004448815323d6221418e8527141922160a9831d110a1df450b4977834a0de49d4435192f2253c4d6800f0c6600743168625019e1c343758351035a07dc513897704ca231a513c625001e07dc78b8f3d1d6209cc4b24523875a03f49fc43518bde17fc9ed87d71f263d0a0ddc017018e007407d89ad09ba17fc00781bb013a033c1a885231ca2289a1a8c4dd06a2037c6e9806914465a7c5124351927a01a46f38df10e96377a0ddc633129e25e42f7819f002e031c00e80fb135a003c1fb852f0c4a033c51380df0376529c4bb85d50dd6395400083511c9a09cc0fb8e46944f13744a4894312561bdcb7c94c5128d27861c0927093171bdc3be87c692ff5c5c50149798a1a4e6a4a7c11b132525361c79424927303a4bf349358bd6535a48fc33707d52296491891f1222249444891932a190bd61d282f490e31c141d28e808377054406f84dd2c1a06ea419c01d002e202e07e920e8d17290c5169779149d16de1c1897e8ab34f8c5a994ce8a9f031c48d44d590fe5a92148c017003a0a421a1c5870d15061e78683431df1046e4d685591016046c4e889c9137a13742ee935d030e24cc4cd91e513150b960c99356852303f4b81411b93a2046c4058559067a26b43db8291141e245c47d858f05ca24ec26a89d90efa0e6c49d8a0f135a003c00b89390b6e282c2ed9403142230f450d854e8b6f17f429785ef29e9135650787b702ca22a42d08a090842135484990c50702034c41b42e582361564148891710160b94507454f8bb62372208c5e314850b961d081930b1e45f492181011026224447489ad186e29243044291823623d4487862d0c661c5c00e89ad1016005c14881030e0a0a44319833d003a)) (q (ReplayFast.packedGroup 6 0x72c1be83e6854f4fbc0b281cf0fb20b4c87e41cb856e0ae415883db07c20f546f482a706565fac5b68c030b82072c0b193d527de16fc2ce970d284648248c68da1225e4de4311862b09fe1ab2153cde905620a9c5fb83a916d50a9e6f483d507c20f6c15b82b9056237d4b1c93f9230201d45fe83a5182a304c54084f31d8e3cd4153876c97fb319453d8bfd180213cc37c876d1e6937d66f482b10656300e601839f072e3002601cbf9074a300a30bc4e70c2d37be37c852b1bdb489c94a4de987c256aa6f2d001043a3db26f1c0e1106d1b7e32386de9bc30e6c9f94ddd82b2060a6edc8912df537661e48845109a375e8c991bf0955374e5cf8cc5998a0e5c1d18ba0998b33145cc4dcb8b22218440092e7088d368605880fc9b030454a064d7dadea1e8a6bdc5970b0535de3d8918286030c042c144918b6616d492584909ae70e5c1ce8b809adf0bb475f4d63868a3bda6b0c4e71f764f82694c2010629349e0c9963298ab0574b754c53aa961f12628c3850716315a626c38518ed310e02b941e987f14ccbd74c3b8da2310a61cd4e5253123063db8389078e45ec460884c85030a044464c0b88b24af25bdc4bd29052b56114949e958f15d42b3818895131d0437441d782fa075a256c2ed130d12262b3958e820f041c24484ac94971be494a4a498c3e18843874a3f89de13cc6944a3d8a5a55ea518c017003a03e2516c58923ed28aeb5f8890944f03644484a218b4602648b74a1b943613ac2738ac694372b142798d26897f17ec2b884bf0ba9286605880f893ef0f2c46287ca90f7004c00c80f890ab32d41fd8c9686b71e0c1dd435986b60d62256c9f7087a215443d84ac94230114282c505256d0dd606996f083d30dd40f44a0798522a343688a8894070e5496a49ff8b2249920e9c02f03a501be2ed806e89331f4424c49fd875a50224fdc3792f0927de324975c93eb1f4c84c43438bb60d0a4bcc53312f109f613e91108823176c20840038d66000a4f8c28b2c55279608995bc93bb11fcbce496987ee25a24edd4ef0089260e4c18044905300d441449d5850e5372241c293288502de05b8482919f17ac46749d1a43e01124d6c6fd2ac526069ba925284075b94101497d81c25532434c5db10d101962c580649083163c420452f8a5e53d24bcc5752a5925de2ef92a692d35a14022494f8b1e48aa4a6c097284117962f295de92671f1c8f6817e846b187c31587810d2a08d43b949138fa64642488c19326be23fe1ce925091db1fa43f78101112e5962464d0a3113522160de83c90aaa59ea438c1930bba0dacb0a485f996e16241fd92a710be04d433f931f17ed1d7e3dc875e906717bc2f6910683a719449a781d2882717ac20947918c9a1e4238ac8330e2a3e7c419c8331c26086c80048338432085c70e477990661de47b182191ed920ce7a48f9f043e3e923bcc2150ef11f862678ad488e3297452f8b5f09d62d42004c1df001200740588470834707940d1427f84fe07943f0481b9de23bbc38d8eec8fc31f8413f81a3839a068c13047e184fe0f440f294472ead1f660b295b68c333c7476c82991d81182e7a18f350e3a3d0229cc3ad01e64fe2173c3932ef50b7e9f782df1df106fe0748391037d0b161d492b282371c141c987cc808b011408d89328207581cb5240458206266c8b380448207274402282c51816011408189ad0f620e54464814f25650b161ca8045020623240a789ad0c3a0b1448087b125650b16319862d0e321c344d686f7008a167437691d1018a0b12081c0450b3a26b40078021003a005c08182e713ca27b41ca86f713d61ec43e588e122d6187429c88f88a97137c2a54539818a47444b493d713b90b9e4f6850f13ba18644ed87d12dba23e421095ed28f62442081c0170c5a083400e811b02060e341df89ad0c6603a417383b304d2398c734829d0e2e3a02173c9ad01d20e341df80170c5a083400e811b020601144d686330e2e0eec4388e811cc61bec14e81fb12fa292c7388e6912ba0ad48604045808a26f20ddc421129906e60008eee823701144de811b0372274462881bb0b3a22a44d686330c5a0b9c29c87190e1a182c4f585591245182e00780172f22182c926809d0dee137c1f98f2b1bda1f644888919071e110432a922e8fb301a42ac89da8c17246c4ee8559863a1f6229cc5e9219227120ddc59d115226b447c8901120606ec89f88fe8377543447288b90dee06ec47e85e9019e184447684cb298906ee36885e30efa1ec49a2411b837206ec8b3811a858b260479e411ba27e1674454811b135a18cc316862511f627c44ec8a1109be28544be87af142e1c344c586f711ca22e4a628c1b019e282c37486d11e7906ee0228a0f008a046c4fe83ad034a06e400e801701fa07320dcc045037226f42ce91d1037628bc50b86250c6616748e896dd0dd226b41f9862d0faa1c345258a4f27ca156437d86d120e906ee2ce88a923a25b7408d89ad0c6618b438681bb141628ac4fb89dd075a1f5437b83a520d906ee2ce88a922ce31444be9509250627643d78a09099650520dcc045135a06e40dd8485058a1674b6e88a918a225f4062950925061ebc4c084cb0e0a5e3c45a950f18ca505451042c5935a046c02281b9037618cc31689fd2302278c38b877d071e1c1424283bf0c66189452187b12552) (q (ReplayFast.packedGroup 6 0x44ca303d30f0c0d303e66b81fb181d420626180449e671b447995079a1e21baa83ac7b71ed941b60d080a0a0d30e44bbb45a38b4657fa346c3312da21e0c2d28ed10ebe1ea434c868d0e8e1cf431d825f1ea9401604a85192f99195e1ca86568fbb13843ee50039b4e160a800c39307913ffe900811a9fa31a94a654fc98ade16043d14fc7864248727e2c6a50b42532a7ded29f193126d61c98705023626d4a3a4f279e4e483a7ddc7832f113cde29588c51e6d3ec6bd98b889d770c7475d44498cfa11221a2c4df0dee19541a24fa78b0642e4bb54fa5a51a1caa7d1d19325b13e7e0ee81db04953e4e37c83930f6215327b6c6f9072615324fbc705072627da767d5d710953a2605a8ece8d3b187c34e959889af135c7444f6b9d723bb410d8dde9ecf0384b874f5584b60a5a7a4c15327890ff61fe80049e7f45b4b054e6d895a39b218dc31b07853ce61c68155037913f607984fc9e6f0e2c1e44f3389ce1c9a629c6d118a51c9636887249e5f4d2c07b80228fcb0e3c3f2417f8df603840bf4f2b9b26160a793c0b30b053c1623f86c49e070a347a04efb82b6062243fc87f26cd3be6aa087268e2318bc31a87108ff31df43fc4ef782d620ac16b47738f4a1dfc3b949338dee24ca76ecf1907b23b9276dc4f32d5907f6a7488912ce215542a981fc9daf0e241b587689da7064c1d0917c9da30cc43c197089d9b5b249d04e7984b239e2201d2350d4e0cdc2d283f108053b2e8ca96809c4338843bc4e8981d24a1a201c4031d113b1632c86630f513b0e26480449d7f0cdca7d4ebd80d2044275dc38f0b1e0f1c75888ca9d6f5d0c8464eb387521be4b5a4eb18b52591a3b4c7b10bba163c8ae960b061e224444987770ef6464c8b587cb2d4a191c35787689d1b036444884ab2c16239c2aa915526e535568c7831d247d30de1908067079245ec42485630aa649024efc0b706b120de1d480e9106d204637b87b10bc61b4423a978f10c6234c4084913874230da3a9c6f90df6355236cd1f306f20eb4b1c44bf8b3e3772059c0590ae2175425f80b288fb179ca88847d0ba9174638595008a8f1de438a803522190bd66458b11190a322417a8c5884b700ec0fa412389c25192050c54701e61424759870b0142001c00689df0e620aec397873921b2082401d8031118e1b62050c50901e6151cab3857f1d1a173c7478eb10ba252f40b28eb3039a0ed416184790c4e0054384825b0142244c06286f081430b0c4fa80a10245151e07990c502b203cc3a985091d1e151c75889df218a05942c0856f1d661ce439a873122fd277e01881228e633a3c1609411024516f62c7923c8a8f1d4c07985091d66151c09182c10e6a1ce4862856f0b0205940ac917e8a8f3acc3a980f329c6559c2b7857f02ca056474685bd08e6174423c81cd137204740ed81dd0a8e501c19d87310ef2252a398c1db0e6238844a545478dea27341c0862725f206b42a389a7133e16342ed84e1287619cc449877d091a277a3a9c0f31d1e1424161812300623ac43a98eb381e61424262889f0ba25bb2758c0f300465074a3c93f68ea706b431c86270e12142407982c302460df40d980c72ace5c0c378856f0b020f4c1e7875328b25c1c3d34eaf808a17ec9bd4ead9fa63dac136900a9d53030c04a85a324da57e4aac4ea784da3f4270ace1504da382a747c3f71d1d38867b98e21294a40141088fa89d473dcc710ce21043a4012750c26d1d9113061fa83f709820112096c12d1d423dbc1388f549d4304b4139953a9d370fd41fb80450a123a6c2604e9d8ad64f7a74dd2cb26c2130a516c5df14593a3e1fa8e8d00892d8e1d48b629d0f3a1cac0839f17b917ce2f995d09d1b14242614e898b4a47640ae915721ee5e32743d581175139067208f629d0b138c741c3fb091d39e60008ed89c8f5a445fb40b584c2079405a81c88e5b30ac60c928116e9151601a94ab279e1e92259c4b30a890c3673c8e47061a436c3964e798f061e943d590db0ade5e32396c78324420c52337c6b30e5a19ba738c39f074a315a728ce511ecd39a604c86ab04a9398e36085d49ca340641378fce9c9315d42b983109c8f08ac8754e41a0063f2a4bbc47512ed384e7a08df587be3bba6f4c07507c536860cf83629adf13cc4054d6389e64ddc8464c1584f2508a609c35f26e529fe279872a856f139c8ca943a839746542954075a2ce01d40e583ab056e0ae41588bf314f22f945fb8bf517e229fc2ee96e2981b1be46f641cb839601d415b82b905620e045f98a7917ce2dac0c980dd14fe3cba5fecb5328f6053253fc4f109e613ac5f58c1517e11db607a90ae875f189c31c8772839701d41d783ad07b2072c15c82b117ee2fcc37c8be51e163d0c33b8ec705da3bf4170862b222501d615b82b905621db403a8bf314f229fc5b5914d23022bdc5f287d517e2423444891930a562fda53fc2b1056e29e415c8bf3019e2fb45fa86d109d62fdc53ec0d90df20d1645a872685bf0d748968362854f0a9c53f84e714f90a9e27984e9181901d60e582b705720ac403a4187830e0d146b183411d9501d65f98a7912962f9c5fe82a717ca304c5b580751e0235bc16f4c15a49a2fb2609c0dd2e362fdc40988e90a550a9e5f38bf3054e2dac0c98bf70f6e45a25fecbe7072e0e745f282a716d51f6627993b08edb) (ReplayFast.packedGroup 6 0x137cb934bc187723c72489cb1f0fa22f0491f811b0fa2244a0ddc845109621bc8c988b92a6e34fc69581bb19ad244e8c0908106f630a42f485f91a72538c2b287130ea61bbc6c990d31225420618e8c669a7317a403984cb06f630a48c08367079a21244258801117242046708adf02a647ac69c924d2a2635243a99536a1030efc2f4837b23020d9c69b82cb1bbe3cdcabb4d37aa261c4c92d411b86f6357c840918118ca1df4a8494e30aca34dc6a9811b1a8942068c08c65071e30a41df8adb0fca34dc92682cb210148fe920923f1985496e3a982cb1de1494e135837ea497053c1785075a0ea33da625c559189621141e483810712492a625d1930caa312c1c0924baec6333255ccadf20ea2ae2920cbc1163e17a43e883671a06357c03983890f6e132c91dc5e9119631940b290c501a648ec56d950929c6159469b8d531a0a351291dc7092002354c42595130fde53f469b4bc1963e48ec9208cc30b3a0d9c5e092830a0e2e4c3a9963a97830dec61487d10bd20d9c0398aa324961c245e784f92a261bbc5e48bc10daa49460348deaa49730a41df8151072a18740de83c90b5616cc42388652276492c8eec2cb23b9492e92584f92a2634aa925cd3f249a34c2920ccc3247648fe1b3923da0ea31e291dc7d1197d0c061818300a46f05448894bc388162f0a8fad54b27ad473e6ef8ee908823bb2870c5f50efa4b7ca8650818ed60d2c77345e5835a179282bc5e3193941562f490930ade1842828c0d9108a4002696c0011bd50a7e14f8d2c860f0ca404d4305860a0c1a56cc7e115b138b606380c50ddd34be0899740899b34bc6998d41099a3532696d0551c5a11048284d259a4a34b20d0c15f0341414e1fa83f72101412e0089396a07b02b48fa4fe980a613227f1c00d003e05327d9c65b239d3eae05f917326453e0613582649eeb10d429248d1809e23427a5c0352b0501ae560806b1a1107c60f890e10c424eba73ed4a123ca5752711cfdf207a09bc7ba4a1b89e2286a6fcc2c7018a0b32116cdf9045a3eaa6fccdf904263d2c7ba4df99bf208447114e2f9f0209bc7f44e2b80ae360214fce2f20a6110c715429b853e0a6a717c43b087a38ba14fc29f1cc20a64733429f854a0a7c7ce4e319bf238c41378e0c853739f47d9829b1fc53dfe7bf90569efb3f8c7be826f209548be3108832814b0294a064d7b8a5a35ea7bfcfe704de3dfa912c0c52b9508d611a87a490f317f443c521fa536431290dc32f25c948660b08312a42300ec06790e0a417027c05185a52f4901260288031023e0122904c4350a3d106621a8418a403041407c40ab8062047405551f98d7e47de13c938288c317bc0c54307860e160a024c0ab013e114c2308048a3db47b451fc4e9147d2b3e30f82088fc31f8456751f384d6561a8f6d1ed09ce556a8f6cacf09da2b128f1cb1b063a318a8f0ca2d1925476613580d09aa300c4ace4d2da6ca34b42718d3a9a031be437d8d5099bf34041cb8cdea3a7474c06e80e9157d474e53680e11761444e0c99112826304c42ea519fa63a4e648de50898bc65a926a1cbaf0da22ee2627c3a1072a33aa361c6c3211131166228d5b284e350a622d19f189e1b4462251cd8da61b6c6a34619800218628e3cbab24722e728e2c6230c621baa489c0011e7917ce3db85f311c2244a8bec0690b222184400917ca367000478a51a784d60b2a8cfc6d30db635028ced21120f1466e1ec96e0a3330e9498c5191875224e4382936c9a17342c36986d51a19342e69086db1a15462eb018c7e92ef1b544bb5183874e567a8bfd28118f11c1e1bb83ab07c510fe19b815d0f061c1cbe0843f246934563688c7e99d3234c8c9915091c71be43828d14915733a46724363a17a0d8a416c8e3105a22aa820c3a5208145f69648528a2f70ddc9c6516d8df21c146555169873e3412408c4d110210b763c282dd249d2f0e2808bc32869456662c839b18d5100e3e98402a2a70ae41f2c7d307c934a615c94f88f0f1e1c694514d87220e4c5ca469d83da1a7289cc509227144f602280f31d1e276a77cc6f91df10d8e9d5836290e30e1c4384291899e0a42464c4ef1191186e2f1861a8d0b0e9c3424791805a1e4236cd50b0db144e6260941aa2630f6cbac41078052041a0ecc5bb03b112662878498824f00f409349dd8a022772858c4cd216126b607389ac891b177c2464dc78c565e0a6e2cdc71b8944b621a973c9f3f3e7cb5550d386f6434a7ffc57b23c138f60308e3c890f17e4926960f090d2f0e2be878525a11f9e0708bc28e130384384411b8e0a1f9c08d47098e0a0e4c8008fff0a9a21142af85b12b99097e384825f1e0944a62fd87872ca9447e25d85828c0f1c1430347518dea1d42761c3f507ee3b0a889c387037944460b381ff0625441627496c6a1ff011428484c0a1cb165c3b896c4a00b1a9480250e38642454a6aac38f1aa9436e3c991c8a13b5ca484e4f27834a17f479350bb8726376285cc067064205d27b3c7051ecd42d68cf96fa9e4f1e0c79345eb8a5a233c2f590afa17a5dc2856c781239642f495c4607899e181c9f450a3a3c61eec85e91cb2ca9427e14482ca918b14ac46296ee862f1e0c2cb852d062e0c4284cc7830b2e0cbcbe140a1a99a0282682c7050fce51d267ccd050df633e2848c52d242243ca18bc317065e)))) (q (q (ReplayFast.packedGroup 6 0x16742f480730bf20ed40b28783218a2dec48a8a952a12433ca7185652b46322c21988e31b7a160a48ac91529c6322c4718f08922b2b0c56080cf0df22af436890488a7f167498685e900e65a8c0cc838106ce306c29f81ad157e159494e8d0b2b36245255fcac114b21b4cacd453f8b3a17e436386ef1e0e159427c8ac315822a7455f87b10bc21bdc29f4c4f8fa2459c62782891dc524ce8b387d1126616740dd837b1836217c1a585e900e63a44820835b20aa4eec72050559d8a1a8a820c5e900e61bbc2888a949d231f448b3893306f6313a499c85f22ce0ee246acae9167a2d0446a80df0ac624ca46acb2f15d2064c5748b3d16821bdc9c344f5a49a13e42888d091a2e13d4560485fa2ce17a40dd87d10bf223540cc9055212618342ba85811d220dec60d90db2082217c6915041a0aa5c0cbb1911319a65f2c37c9040a2270dec42f8c1a9d2323548b381bb19165d8c8ac8f00989f04141658ee293e3313c69148d5a2ce17a446a807303760dec60d8ee32226459c0dd87d10a2227c47485113a2ce1f44bdc50db90a64aec83c4f078a5a4672748cd0b1e0d23568b381bb11a9313e6278bb891ab2e1463588d51915256e59783a115d123561d08f0090bf1b4c783454b8da658740de85ab11a9124627880690596386a0ddc4912a12152c2f481bb0fa216744c18cc1139a01cc64c91d10996141c6528caf0bc61b4423a842110be2c84748929d1729217e4ad885e9d23330465286d1233e31ec1bd86ef1bd70484777461b80d22e1a248c54b0bd206ec1df87d106ce3304552849100e6132c30d837f18f621b4423916b263a033c652486d82162c841e683c9063a0e04bb18c688c37042c590836706f646046158c6902a60c741e68847109221948b588012c1247ac652924d193112462a58367172a186c2488c7a8c37064c8898f3902a231a48508b20892306ec2a58aa521b632dc2f087d10bd201cc2658cc106ce0dec61586d3092249344368c99195e186c59090a12d7231a230dc0690de637aa248ccc118561b4c1df85e900e6132c1b38ca50dde12440d68f3918d2428430d8e911641436e2a587d1198217a40dd85f906ce14b44ad8b2102a2444c63d819f06f630ac36990db249a233c64c907924a1436e4ad8b210b3a17a43e885f9212206b486d959aa1030594a978f2f03913a0e98188b48c373bbc30d8f0699b717a4436c4f900e5186e19782ce8a9706ec3e883670b3a21b41bd854b2506474428384cb2102186c74190a12dbe336a30dcc210c36307a741ce832302336ca86945711c93a0e5e483951d0542062ce92830996141c8e887b1184e328465593d708ea236c435956a8a9706ec3e887b10bd20d9c2a580730996042c465cf931195152e2a590a12101448e37b84df2989434e3689088a1030d9c3e881bb10da0dec6fe859d0bd2291c8408c39072a2dd457186d32c1e544c3779251170d30e61bd87b106ce0f242a68845108e1bd4080919322d630e45ba93d72c1e2e2261cd2990ac630e40e085ab01a65a94bb79354a103299c5418a55072a1b4c0a883c9037a211c2d5935a948f1ec45238e83072a2dd45c586d30dee137ca6288b5116e21bc8c9916b0f8e5a942af964a9d071ec41e4854d108a211c37b810122d62e2c6108b1724861b4c2d596a4948f299c54d8395148d37f63d88aa11722309c1ca83c90a9a211442386f50202464c8b5929927ae158c65081c101a6037cbb78caa8a9721b41bd81bb0fa216742f483670a96357ca89960f0dde4d546fe895b26625b7c62d8c5d251e31826fed6df1bd62a44586806918b5357eb6f8c648a971ec46af96df17020e542a54d5f954231945c896891955354e43f931c90db06ec43683671f2534fe3b688789a63016405984330c5218ac3de4cdb98ba186c62f4cd590465b7c62b4bc99716186c5c44a4daa522934b078bc910462e241e48c4da4264c725e4cc6f07921b44423916b21112936a9487b112ee291c4118b8a948f1bdc2a6497795262e0c30e8c708a97317c5c0854b152121b61df87d110da428463297651225256ea8a81490f260602489cb91250231da436c1bb0fa216743d8886d2a124a0c8e88507192a32846558c4d1a0921b60dd87d10f6217a41b3886d00e6132c465c1990bd22c7455088cb18ca05940e480d30e124004655884b2a261fbca7e8c9490db06ec3e88b91104631da0ddc913278617a42cf87d10376056425f930d24e25eac23b814702821e74b518b7b10da357c5268f2f23f61d4c8918ef090db17a493896a3097e056423b859f261a21b44bb931b29c607740ed895b0ea637f24bbd1232b7121b625f8141028e056423b97ab24e2167c98693c3148e3cbc8fd8d5322461c1477841bb92261f4465f8cc321424f0c265836721a60dec614848d03760c640c0813502922e4c1e294772a12141c8408cdb19ae33544bb8cd8878b0f141e491ef10890f16741961f10d906ee24693c309962f241e294772a12141ca8c81ba891b0e3c1ca8b9c8377211442381bb23261bdc66c8d3f1a62352c8c785b109192f269e1923f14ea2e741c783c5108a211c8c9865510ca463c5e785a90b6213e489d8bc8a47f0e541e28845108e21948f78e83a786132c558861d19b213fc27c8cd52a32335c66d86d51d05434e8508b9322fe195c6665081995a328cba28c969a73) (ReplayFast.packedGroup 6 0x2c845ca923718f50dfe08d87d1078a0dec1bf8cc106ce2c845ca8c2b02a20e442a543c5892a0dfc1e281bb0be6493408d836718f63294626886c892b1f4408d8cc0878b046c3e8837f037617cc926843506f6150437791cd06f61f54aee437f8236330a144c7cb0f9a1ec43db877d1999046e08d8185837605ee2f4811f00e5046e0d6811b11960f142fc81bb0faa17a42cf817b2a2612341db837f03562e7c1b3852f00620a2405e84952a62061499797a502ae008c32b898e892b00c43c783391b4e482a246c78302ba5b448ab83310de6570c0d4948f187e12b21e2c1bb02361f440bd837b035a167cb0793c30bd2544ca8c8c0b0bf200c4b98973301a21204baa80a9067254c40c2932f25a615fc3dd87b909924c5c3d48a492e0d05ee3e888cb02364f0c2cf81bb0bf20d9c246851f0132020c2318453078a05ec0be8179075e12544558cd517910ebe3c187a90b065bd4567897882f70f1408d93c303761f44246851f08b2491c2298463011e10d402287d51196167c2fc9157173e0edc0bd8185265e1ea486a83af0bd23ffa0bdc17b0f1e1e4c2c18dc3187e35d46df8dbb0eaa1e421e2c1ad0fa2046c0dd93c3091a147c04c837b0faa0b3c21a85410dde023c46585e90bf20d9c8ab83c51abe0e4c36989771b660d3496948ab92263192243c59f0f063eecadb8c3f090d123624680cf1155195e32b892e91571f541bf46f380a225e4bd244ad8baa1d74ad844959726195c455448d835a046c46587d10faa0dec24693c3229a5e84389804522ae0eec24a979f203512563e8811b22ae0d9c6af86d306f6067c9e1859f0bd21f542fc84950de612b41a685d50aea36ccbd882ce895b4f0c0cf85e9092a06ec01886d306f6167c3ea85f912ee3704167822f048a175404097b11f7240fc1a78157207212b496049778da6406229fc49f248d12363e888cb0a7d0f162468cbf078a2e4a471cecf0791232e085811b9196046c4718977161e208c571497791c61f44465811b06ce25dc91b83671f262e424bbc59d06ce293463b48e38fa2046c1b3923d197d232e47181bb0bd217cc2cd861109964bbc1b388ca91c717a40dd85f30b36184426592ef2a26046c1b38b1f11c641d46258ab891c7340c3db83892475046e47187d10b3a046c1bd8a4712ee238c3e8811b06f60d9c52c49778fa217a403988e302360dec0dd836712ee336c27f92c6948f2dd41ca837b06ce37f461c8a4694b30e543d8961d108a464c3e485630a9637f24bbca471721238e3e8811b0a7f06ec030836717262a8c65f83950c3a14fc6568cdb1945046e0dd83670be6166c977811b0bd2184426588cb8f62232a08dc1bb0bd217cc977837b0faa34dc08d8b64915725dc63b47c7809e014c86545f38be6005c4d845f39362412c0038015009a487a2f2c7d1168d16be06e8e4a8a7f13ac1e497dd022112fe97f88b483d7064c2f941bb8a7e07aca8491670bd206ec1b387c700e6132c28385e5191231fc25f8c8b18fa16bc64044bf9a3a1ec425f429596962d2459f8b4110220a523e3c56503d5156e6768ce311565e3c67244bf9a3a32742ad8d10852b2d2c5a48b3f167a2d0c2d78b408517322c3e384df190107ae8b381bb0fa2321c0dd916711c62b0c25f8a590fa217a4039860d173205948628b7b191234541bd8b9902ca43143c18367063217a403984cb033217e42978295097635ec2c18c8b0a6625e48408dc721fa07ac6c7828b04aa19f463f90d311b222e49c8429590b20a5479e4b9986ce0dec6448c8b22b2574c63f8b2fa1a6234c8c992da9587459c0dd87d1190e29644719167037632240dd9167191606ec8b38d1522ce06ec14a837b224e2f022abd5d31a1e2eec6768d190bc6064c2ab4abd95862af467490d294b3459c3e881bb11c61bbc60d8d0b2bb9156e37b855b21a5238e06788e285cb574c37c91270f96239c8aa82e517624bec67242e598d60b945c248e3a2ce06ec3e88c8722ce1f440dd85e900e6132c2ce960f0bf2322c6448c1b0da60dfc0cf836711c61f1e3d886d30df2531445a88b710de464c8b587c72d4a157c2d385e1095e34424c5ca5916962d245748b4122461bdc741495b99021ec489188b5232634e44c580df173123565a5895b14b22d2c59787b711a92afe0b68dde93071b4c70948e39e0e577242fc7b722d112fe25f853f83761f4427ad167190d12fe8b385e903761f4429f84f50f3a01cc25f898302424a740ee81db2866238a25fc7d122ce13d429f879d0376427c2f480730de612fc1bd8c1b10be3bba25fc1ad097e06642f485f906fe14bc05e80cb051e2afc19d8be91f825d8a55fc32f28660ed4554d29b212524ce524881a91c738044a844f589ea459c0dd88e3018a2a52471d1670fa217a403986f309ea06ec60d89331bd62a5226aca6d15862b045548a9d23ae178426a485991c62162499cd0b0da6144456044f58a7e459c3ce81bb09ea0dec144828f12660cbc48a8be892670edc6628ee6922b377c77682211d3d095e6418c6b18b231f464085890326095a27ac53f22ce1f443ce81bb0bd201cc3798c1b020a13d42f480730de606b460d859d03060ce416781ef122a342c36989d1019a02fc5099304922b2fa48168e1f04423dba42fc6d3191113d6aee8d0b0da62ee427a8b488a7f313c499885f22ce06ec3e8853f06f6)) (q (ReplayFast.packedGroup 6 0x10a448f92c4814314244ad857f02be02824adc0f3234a41b248fc5a12461050e0a182de90b3513cb10404b8e0a012a148c70505212056268881484671c6442c40498466012211ac695046922ae06388aa9227023c78a48ff867239a2266cd250999238e0828a1a91bf059cb24425f8f76097a089c1131aa102ae12280aa91b3023c8d148d58bf6428a465c1651e4d22c62f18c52893312644c0430d86560c32303c5db0c0d22aea6f8ea890db1e046e3486b811e3c32415c3a51ecd02ce2bb80b28a8f083c2a347ed80de351a3ecd2152e1d0746a50820502c60742144c6f905111f469b38c2c8f8f372c44a45ad872a16b22adc3950ab51f1616184030fa60ef448f47b9a55a48e23c8c5ef0a5e4b02379d0431b8a08447c446578bce5a9230ac5871539179e4698dd711b517961c491248b5b0f242adc845140604048c985ab0b52539a2abd695109a0f2229fc3d12cbd13f60b280b50001135684a8a9c895b0c74a5944958ec20dfa246c1df271e22c2243d1652b5111f62ee8f3e86ff17741bf44538a5a165c7d3431f83260c7a1dbd5670afe13f21bfd693281d0d36b7d90b32df613a444988652c110d2e2ee95a909b64ec21a4c5dd0fb256a21a3c25928963f2c1088f9a863f0e741a342e5832623fcab742cf80023d0214ac31f00da0b5c415817485170e5453341bb842a38220d4d17d0fda061603495e482f34604632411b8f0605741988312811f023cbb441038bce1852047c1bb0faa046c0c28103011e545ca8485e90bca01cc2838294811f040c14597df05164f0c2cf8103023617a43ea81bb0bf20d9c04787d102f2147c0d4848d191631fc6448b85190e434c4699193059d06a628f819925e614bc23e41798fa2023c14593c30b3e040c08d85e90faa06ec2fc83670132020ca89846308a612541a58c8b18fe33140bc95d3165e321a0bccceb1a42346c68b81eb1771023e0dd828b2786040c60584cb0b3e046c3ea837b0fa2023c27f8c8703520dec60d8d0b099605e45c28c7f075e31f464183fb25ea238464582cfa3ae31620d4cc1b1a161bbc5608d1b1a1234342ef83fb2a7a408c9a3867d059e09140d68761265e1ea20bcc1ad0691023e08d87d506f6306c08187d11a161bbc14593c30bd206ec2fc83670a3e026404782cf1b6606b496980d122ae0d3405492451cea135464080df1709040e0c2811b0faa040ca3b8b10820705e4081853f2785040e0bc924d0bd216740dd88df020606dc0c2811b0faa17940d4809d25c2235412bc053218d05e608181b702361f540dd828b2786142c27c82e506fe05040bc8c8b04ae2a520bcc17902fa0ee4243437f8faa0b9408d87d102060a2c9e184f9190e06dc8ab8cc5076e474c38980ff10b23a02172c3670faa046c3e881030516321c0dd837b18360ebc64593c309f20dfc17243af835a455a1bfc6d3036e256c26a42e5a78613e426580611582345c06f8a368517061408d87d5162106a63ea81850236179408181b706f6336c4c58c1a8207061408d87d5037606a49e1853f03761f5408d818503521f446438103170a1f5493883b52786142c2f497ab16f605640cc87d509f216743e8811b0bf21e0c42c8d311e55040e1b387d502361f440dd818503524f0c27c837b1836042c0818bb883530ebc5744185830a12b40d4837f02361f541b385ad157a16b42f487d506fe1f442ce81bb0516237c25681510352046c1b382e50bc61b4427586572ba61f1446988db100a155ca89928b026a14a463e4557aba606dc2ab94e90ab5195e145859d035205a42f481bb06f601cc0d68657258d0b960d4811b0faa31fa145c4ad03521f441bf8169023617a43ea81bb06ce0f1454a8c7f190e1b44379837b18360b9414546f3aba6322c3e288d329d231aa256c11b0faa12b454a465788b25362256c4ad03520dfc08d87d506ce16b432b8baf1a862eec84488d323261bcc9b38ba08de70d9c08d87d5095a16b432b8bbb06fe06a45d78d432112236445c88db10d620445d884eb0bd2164c0dd88df02d20dec60d956b298a544c23986f5013a4b847f446578faa0dfc2f481bb035205a408d85f32a26322c63f8811190116b63ea87d10236321a256c37f03520f143e88169023617a43ea81bb06ce2e1463f85f300e6544c2658c870da20a2c60d837b2ba6322c2d68c80878b178482b42e5aa264b1a0d4c169023617a43ea81bb0bf20ebc2ce82e50a5a237c467924d013a4b8400a801700a61f1c86387890f0647240d490ad198a0edc8e98e4e85cb16740dd8169075e1f4408d87d5152a1f5408d837f190e322c1e2960f05c90f161b387d502360dfc1bd8cdb0516306a081cbb7177629b45d98bb10da617840819122875f49342f9437f8faa046c644417baa5e521c90c411b837605ec08d434b82ba0eba08dc3c506960dfc2cf811b0bd21f540dd85f906ce2e545528c7b03260e1c79c950518d21234657447da4e211f4b6883b4892b5eac026815924e20ed41d7c331075d11f60ac851f06924d2c8b943c582160dfa1a5c7d50fa20dec08d8cc11856330c369834b0dde57721a5c11b154a0d2c5ca837f2786132c0dd806106ce336c65780df0722238a1a5c7d506f6067c1bf93c30996046c0dd806106ce49c4bd5838106960d340268b7b2f42034c2fc88e31b062a3c23e876a86ff046c1b383c506fe) (q (ReplayFast.packedGroup 6 0xfa62ee81b715ca4d741f44ab98c2e2cec58f80cf06fa02acb9b8d2907aa2d1c55c84e90b0e5b1c6ac4b3b8c2e2cec0678b21189e2c5259dc0cf2e6e2d2c2c38c9d16765bea5a5d60b167755fc4484b39815637a230bc1b706fa02ac59c8aa32b822954067837d01565cdc69483e7153a0e042c3861715412ce63e98aa314aa2ce4552895b15421be447288b9019e3ccc54c4b39ae6e033c54e858715420e8c30bc5dd154a185c54c4603a95e180c0e04b339986319cb488b9296531ec4bbc4333819e0cca572cc770f033b6c5c146c38c561a543c0978084d31b0c1344add8e4240323b9c7730f552abe0408efa954f0e945e34a7795660e8c53b4a3187ea0fdc0228a310e6d29ae279810e8fff1ffc2944a37815645ea38ac7a50e2a3d2c3bc482f9f2a411c10e8e42900b489c96c47ed874a56ec5ee47d9874a1be43ec466394921322301cab701ba2ea21f4cedb1981053e0a7937287af1b443be8ef88433086475c43d58bb659e216bd3fb1dc10a9e2738a9884ef0e8465240ab8156097615c82078fa63bd20e8c14922922d2a055c1d106560cdc19a80ab019e03145fa8be715ee2f948b38bf10bba163c15386031122464c91c8bf6815703141039167197602ac0628207019e0cdc1958319163e09dc5588cd704ba0b5a13bc337019e03141038b1f154601bc6514207840e459c195827718c6459c4188cbc84ef459c19b8b1a840f02ac067832b0632081c63283d5152209dc62e43d586560cdc586427792f209769258804840f02ac067820704ba163c13b8de10fda2b7213bc58f0bba5a645528a990efa0e6c51b425d866e0cd419581d104ba0f5c1ea882e84bb424c0b1970327de02a4487890d0196008a103c5dd066a0cac0e88663019e459c19b81d1166e11c459986d116761be4a8d852a815703148b38337065607440558c65040e2f7c6ad8d0316ca2b6c1cc87fd03a9081e1958c6522ce0cdc18c8b1d1972314c5c840ab8156459c19b832b03a20c6410380cf04ba335c66e8ccd19c252e45ce425d84ba2f6c67f92811ab909760a9827716c65a4453a420796c22ce45798a6303fa2da2055c0ab07aa0f5c77a40aba2ce0cd419b832b06fa074418c80cf07d20f8453585ed0b2e081c12e813529b606d487390f50b8e032c3c5972f2c8602ac553420783f2081ca428dc4954f446404d43e9a2ce0cd419b832b0632461c1f4879f14d6439c09a8aa715ca2abc6314ae596522b945b98a56954f2a9c5db85dd2d32554c5334aa7961e2db458d4a6b878a29ac5868c630b1e2a9c302889102022e040a8819324862d8ca604a6b878a2e645358bb7997a31d49408b8e94d75a6454e8a6b1a4e299a535ca6b232e2aea5cccb1b29522db65718b2103fa295212ec25d1d0e3c8a12ec31904ba554c5b68b8084bb09745b68ae516e72cb40fe8b2296db4f24b8f4b638b1e019c3f1908c954f2c8c5538bf919962e5c0a89352969754740ce4acf89d22b3a56fcff1207520be0fd882e94f7034c4bc482f905e3ea2447c3a519bd20be447867729423f6c81b82a31ced1a1626184c5085e445a2dfcb6315dd07468b381d0840f081ca5895af0c3e1e046be425d94ca298c5e48a5683a30744195825d066a2fc45c78cbb18c60c644168cbc86ef081c102862b22390b5e6328979156109de6708d4900de2b7a12ec2d703a30eb419a91e503a24fe49f8819f06ee0b7c12e89fd00ea09dc60a97952c85097684d856f27e20eb4a85819f06ee1e4c12e918d0b7e4ea436c83f3285d097684d91e5075a0ddc31b80cb04b90b5e1958335063229ec34282d7173a2ffc0a880cf19ae20140628ab0900b176c62542d78d0a29ec19a8b4b16e22f8416b882f100a07540628a749697033c0628a8095f755444a74a818b1e2edcb4885db1a911a1653d8685066e2caa342ca7b0d0a0cdc5794685866a0c6419b8afb0d0a2da253dcc4d1502031453d4aafaaa62e0253dc33506322e042c7960b112217745cc8aaf14f603646004aaf8b1e582c448810100ce01b45598aab07523accb4f96b52cfe319455786f516952a060628c4d066a0c642c780cf18722db4b0593f311222a04abf8b729873314c4188c3898a71774b488b9900ce2a92626c337189a2c32627c0d91bb5313619b833515c62bdc19b8319105a2c82625c4e929c130e65e5806f14ed30561bb8c1527b52f264168a50978f0ea453442f382aa0e9c17991d68d0b07ec342483185ae0e944189318905b055441691d697830e945724bb795722b7c9c08ab0973f28c44ed44538f06114a5ccc58f02a21f8ca054b7b8b1e0544b54940a9697034c90b4b4795a2335c76d8d44967b45f444a470d8d661c32597cb8317021ee45ca4acf89e62f1a561ccc123de3192560cc17270230aa55ec37722a52ae630288910202109c06c8ce0951f4d7c59d4a6d954a3acc5504a5997222e1c5ca8b6b09db1be42764a4d803a530a523c3ff0a7928de27393fe9303215c12f8980943718b4319870f0981280e37c86728fb31f64295468b81c21a2a276c60109da19fcb1e42ed9e163bf41768ec693171c6c8144663952631dc5f3969918ad15169a686a7057e566433181f70a8a001c106946e930307b431d497980ce358a4bbc0611ac50976b1c81a502be4a6c12e82de92b72a4c552936715411a2e26e87050d15114e2298314923f) (ReplayFast.packedGroup 6 0x324c64f806909ca4daa144c25d03aa0a2406780d9116a0cca0fccc0d26cd053e0ea8289029e09740678c7506fa02ac6948cb926ce239445c8332829f0a2403a878304ba07548f280ab07562af41588b5f22a21be406e85bf11ca239c4129155055e07e40a783148513075465e425d953e075603a81d5154609742c782d707d2033c170828903fa53a42ed88911a8a5af49ce8d2a87d301d41d580ab157a033c6278d45144e423216bc1d5198509760ea8aa300ea097416b80cf07d24d7417043e98bb60f549068b5485c3313c67a42d780ea033c1588c4f16a90ac61d580ab056109760ea8aa300ea0b5c5b4920d019e35642c3825c85af01d405583ab16d20ac6bc382b108e1075616b85dd03aa502c44882e101b21774a058891020255bc63d42e180ea17741d5837d01561c1c60a8b39026a019c5bd41d585ae01d41be80ab03aa0fa41c08615019e34a42ee935d05c2313c679461586fa02ac69486152142018466080dd09e623b45354615951e35bc5b343e980ea17741be80ab22a60b4c1f4935d05c22cda1f4c0ab06fa454c06783e885a71e0c2d2815d22ae050416988cc87d32a3c52e880a83ab0b5c03a878306fa02ac1d58abd03aa0fa42d2815d08e20c543c396d687d3033c52e8a272d01075603a83ab01562af406782d70f0617741f482b108e22bf452e8b6703aa2d5cb4086d11126227444b950310ca45ac3f988b9169e4dac53f85a10852018433e87a925d211b21f4c0752f0e2c8216bc3e90bba0b5ca058891020255cc291d35d15250fa603a83ab01562af42ee82d7281629b444842d780ea0df405582d71a52033c52a82b7a41a2a742c38aa112b60adc54c42d780ea0eac0558abd019e0fa415882d708e31e0c2d2815d241a428418a886d293d0fa6bc382d794ca298452e82d68513181444880d904bb35249588d0680eb459c03a41d596ae2d9c4be8b5a80eb01d4631807506fa02ac12e8d2918ca07546708ab105122cac30a8eb719990a261be80ab1a52319437c80cf19ae27a44f580cb2a165eac0ac916308e205042918f2f19b1075603a837d015609746948c65019e17741f484f3051249d444b88b90c2a075432587d98df23cca325ceb7199118561d693f914f62ce2144c37d015634a463284f3019e185432587d90da20a2459186f92a364d9a144c19924de0e0437c951b05111f6640b8b268c97542c5864615902e2cb21f4cab3155a1be440b8a570b1e09f6a1c889711723cca12ec07504ba33745588b9d019e335c6278ce084bb01d4631807506fa02ac0ea825d04fa34a4632427d8bba163c302889123261ec413e85dd0b1e181444b88b90df20b8494a80cf173509f68d68a6884bb09743d885dd18ca2e7c13e8b8105c313cc16bc7b11d9646b213ec37d015629a452b88f7019646b447391bf0c022aacbb0819d230a033c54e8aad09ce4dc20eacc6900eb01d465d837d015609f469480cf05ae01d40ea82e1111e4c6447288b9153e0cce64f8a4b19710b861be88ea85af0df4055827d1a52033c03a81d502162d7c52f8def16a109f61be80ab1a52075403a80cf153e1fb465c931911ca22e437c9295193d075665e807586fa02ac13e8d29019e07542c7807519860b5c3be858f074a3bdc59c83ad28560cca16bc77d15b62b441d286f90bb6139c339427d80ea0fa45c941d580ea0754067837d015634a416b82e104fa1df458f847186fa02ac6948199019e032c93797ab2e22458c1c083d502820ccc2a88587147628e46ab8c9d286e594c6a543338646340cab48d44864713cc50142e18efa298c56d8ad1074a1be4b8885db09ce1854339427daa160eb49fc8b6504fa2ce216bc0751985075603a83e906fa02ac5f08af3128a29d44a380cb0b4a34a45ef84f303aa471c47391bf26e20ccc5ea41d58efa5cdc0678bd507aa161c0ea427d81a61f6203ac4710b1e230c03a41d58df20e94339407588e2163c191837d0156033c6948aa52c16225444b88011172075403a8cc118f632945fb86d11ac229fc777867d2b465634acc82e104fa0b5a238c37d015634a4238877d0646192c067882b102e39c458a8ab9163920ae40b8a548c9711c419183e914ce0df432541d183a24612325c5dd01560ef49e683e316724c6415888e5104a22e45c88a590df21f64415929501a62e2c8558b8888e30fa42388b94866746140a4833303a24cfa238c81716410c8e1be80ab08e2163c32588ff0646454a47fc64b08e223fc1be877d2f160e042c7960b112a20040ea8b3891ff192c23883e90f621df42c785dd06fa033c4fd88eb875a20c459c464b87d211c4552858f06fa582c44a880103aa192c59c447187d20df405588ff1a521df40cf837d0156033c5379737282e11c44758a73075a2a041f14a7395e22bb45e086d12a82292a475c5ed2e6e294447586d894df1ec42ee8a6f06fa033c572950b075a4fe42388b3901a629cc3ec8b5c95cb1df45678a7317a632741d28ab98df237b49c94a738f621df42ee8587288129be54e8587019e1df44fd950b08e251024fdcaa714e64ef453748ff87d202ac47f89fb172923fe0cf837d015623fc1ec8c15150309e497b48ff87c6192e1d68b9487d3192c1f480cf1502163c5a5464b87d25a4455246178d56192c47f8099262a4dba1f4c617036e0df40558ab9077a454c1f4917f1985)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc072909917c6381c90e40e582fe163cb0588912326543460b40db89de2cf4b5e40d796ea25944b0918880c723dc57f402d81ae2bfc031802d230204da031c06301af042c016c02d16e9018e031802d16ea05fc2c385d90c0a22448c992390232306c1c487b702fe161c2ec86051122464c60b816501ae431407994751841018e0bf85870bb21814448919310de00b408c8c1b16f206640318b0301b630b40b281c901a626d461a80f301ad018e016810b16f100b601687b1185100b6016876101ca258408c8c1b072a05fc2c385d90c0a22448c987c90eea157434386f52d7e034c7618101036e12cc8d69677018e309c61092690a12227c03184c50afe10c457f848122e646ba072c119183605fc2ad83952d1d00b608c8c1b072a05fc2c385d90c0a22448c987c90eee1dec8ad818f0322224c8b586892d7e1a1c9e0853b005a30a43e0895f0d5e19241f780e5000904de0bf81191836305c06dc5870bb2181444e884f071e46ea032c58700c9035e57f817f0b0e1764302889d0fe6213c44a880110c2224c8b588912326046460d896312be2a0c60c87b707121f2c2ae87c90abe1dec3bb83eb0dfe111460e8065ade201a427780650a52035c06d8447026e0ff2222d1350ec246c461443eb97c6381c1e5406382fe046460d8687072a161c2ec8605112a2004430889310ca22448c9810102a2555c9218c1d12c6257c60f80650abe1dec3bb85b30322063c27083fb06861114223848b0c82018caec88ac864f1a1cb5f86f5214d046608c8c1d064e0fac62a91e502fe161c2ec860509db12cc44843eb864e1e0c195937515fe05fc1f584d7ad2e309a1f5c3eb064d0dd647187c0864f30a460b83271122464c8cc4327a12a05fa08cc32709da05fc2ec81190c0222448c9852b0fa10c9e276832702fe176408c8601113a1fcc4489193185214e40bf852b09ae2a14a85970306ea2c0229cc3ad09ad13b61f5817f0bb204643008eb311210fae8f28b74864f05fc2ec81190c0222448c98c2907d64794193915126ce2de2193c17f064e13b45f143eb985205fc2ec81190c0222448c983eb09af45442958b7687d705fc9b3852b185a031c29c8c3106a230ca11ac3ad0285046621a8c2709ae04643e9817f0bb208d44fa8335057e4d341b383eb0ec230a41c085e7229d08d65f180a3046a294c8768df0846b2a1c6f841198c86309c16187d302320de4a008b748233309c3e982c316ea06648d490cf0f8a08d419a83cf023230b41cf901c846b1f4c1618715046a151238acbe3040a0b8487587148f8b06648d487d31ff627d41c08c290f62028408c80c7186634146184643984e190c0bf85d926ba3062321c7d318520de47fd94fb13ea0eac18c8be3105a305a26bcc2711ee06dc26b85419d7e0de43e244d791ee05fc2ec8a83144e226a0bfcc250c8630ac0bf8c251852167489f88ff0aca4a0c2a084cb0a0e0e543d8979f0f96239443a88b909ae311c9958c4889af135c61d872691ff309447f894527862bfa4a2c4cb184a30ac0bf913f185215044a38a8d0df20b9c47288751172135c4a24947984a05fc89f81b7077e0b2c06e8e4b01fe552427c92f0928b2a2c39384f9140d23fe5418c25227e309c0bf8c2b18520e5447f967f102623a417348ff81ba05fe6128c2918561ec42f48541086a23dc47f836b16ea25142f9859d2192251c5298b0316164604580918f1bde239458388752c1e05fc5844947928a2a0c61285e9219225142a083bf23b925166128541185230ac3d8856529c601141c98945253a4a124a2c9711a0a25d247fcc25077e17a4047859d219218449dd8ee491ef042c5ba48ed86d648da475c5f12459238e3b087bf1f4923362ee956486bf5a1c1af96e88b4f13741c9868b0b52169c6f1855f259d1f1e03496bd09de1f1a447d0cf24b1209686b849f299103ae075814290174e545f147ed908a213443791bf2901116e19b91fc889f113c22d85828e473e0c3918f9904e23d7a391c26d04e63fe2383c14927d91af602e83048c97390c1098fc28c2b367c6e882211ad9180e3019025205a1c7481746038c061c8438f90328c07262c813424b8582092a156c6f904b24d9c1cf82ac8b7f3a7c1398eee89672a0c61580d916e90f9619583e488e352d4096443fa96a514a1f4c6bd09650df62a98fa2866717743d885e70f810a560a9829485c33884a4e8ea280eb031403a42d789a2205437b88b50e450b4e3b7875e8573002c010812f24310a2614491ed153d0ade5538a768397072cb3842b18b52460a144ca3f0511053e842967e80eb459c03a40ab8b3e2abc8b94075829e01d48f28b9301560df46948075056247940a78b8e85630ac403a814f019e0adc8f28b90856f01d415b858f0bba181444b88b923ca1f645c442b7a3ca2e52158c14f00ea479415b8a7117b22bbc0678bc517ba0ac40fc8ba8856f053c067807523ca0adc5788af515da1be43ec88b5117a464c8df92d90aa650e215bc07523ca2e7c0a782b7019e2b3c1be80ab0b4a4834158843f05a60f6415c85251dd50ae68ab96d12ec202f48b942b780ea479452880cf05620ada157c5a5241a10fa0ead1ab2cfd053e0a781d519750a264718d3309ca350212ec0cb2a89053e12e814f02a2075403a91e506fa02ac14482b90fa64e748a98a370702180c40787ef019e) (ReplayFast.packedGroup 6 0x22448c987cb0f62547a04fc09d1d1e034c89e8a451292031c1c8967f145e040420884e12cad027604e89bd142206c204ec8f501a2266c04e89c903620ff41eb858f2c1622448c9889d0fe61ec41c9824b0f9502764e481b107fa0f5c02283f707ea2894481806909de217444e87f3013a1cdc069810e813b272448181b107fa2894277885d113a1fcc1eb8069013e003c00b809d008a38fc27d8185145d0ff602283f31f890fae2c783952d2a36d447387cb0dea130476184cb01a628ac30441b183620f5e04f890e874303740a741b1938a06c42f4859d01a201145cf88a92c1e184426589db01a60e841f58903120223e41c983d711f90fae08687e90fde464c425881913d60b9c4f643a191f6285c50a89d91bde282a0d8c1b11389092e37a8ec301a65bc44d141b18362033c12589a90da22722125c8f5137a092c2c59671112e22e427983f314fe1c9c33e86f509823b0cb9a80d312ed092e4de81b1019e26a44e4841111ea163cb388897117222743f9889322d613cc1d083f30da20fac53f87270cfa1bd476180d3021e1d6412543eb808a17ec1f983f729e21d843e087af0f6628f40cf8992874323d44e285a11346165c2d0824b013e003c00b809d03620fcc03484f1019e5cb471d83fb1351092e50e8a3510b24232105c7b11aa906c631986250dd65ccc0688a4d13a2092c008417f84e63dca08cc3ad2845034603a83eb02fe459c319863701a21ef408c874905922e7c35597150bde149208cc4c10e6a286a068c119033201d400783eb008a17ec00e852f0bde034208cc017004201d400e800f07d652ec0bf80450bf60fcc31986370c4a1ef408c81b107b60f7ca6d820a823301d4008800f0c6618941d081f3118e046437843eb80ea003c31281f700ea05fcb9985ef0c6618941f586eb033e3abc1bc8011003a0ff49d988c687fb05fc03a97330bde0b241f5c04507e60fd4852872f2cc505fe03a800f003a03440bf80750022003c010801d002e0faca5d81b887d70fac19591e687d70de40cf80750042007411a8118878f06e4008417f80ea01142fd8633003a189400b86f10dd617bc3e9817f01f206644fe852e87430afc5cf424b8fae0b3a0e6c36f2dbd071e8098fdb04e240d20c8c9e30efa29120bfc04513b613ec829413784f60a3c1ae409f813e042c08cc045173e13ec4b4409f813e042c5188b9e813f046404f810b12d104662d283f30232491c31283390d4e1dca04fc0450b4a0fcc00e800f01a204647e8947b00ea18b400b85fb29aa083401096230216005c007809f099601141fb83f5003a03e426486f50e761ccc700895312b2249c4ae80fb12a904660858b9e81e311ec87884a881d70de49f883ad01d64fe2076ca3d278d02ce2ca85fd02ca14b4215920f0f0635ec97190bd0165039644c960a81af0c748f84063909e0f2a023c03f212900b628c968c802330ac031802d18460044023920d15fd011e0088063008e00b46118aff182e5cdc396401182fe163c008804701ad018e008804702fe018c2c780d7985213b4b05406398362bfc076802d184617b40bf951502921d84614950722ee06349d2404f8ab60e541e34011808e2dd40bf8c290bba4d7460c8011005a308c2f6817f033e4f6c60d83951852165c2a48761274a4572008c04716ea25840d680c7005a308c0a48011009e05fcb4880630bb630c44b995ce80c7004403189652b9d018e0bf802d1846052400881ad009e163c560404f8afe011c0168c2302fe2b84484890724b2059c0278b01018e2c1c2ed93812d8e163426584e7160a2c2c35297cc802306b40168c2302922bfc07680e500c6035c0168c23028a052c0a481350bda05fc2c7969102a221046da96950ffa05c418c88e700c21f2c37a8ec324b2004460b859707d2046460d8e0717c607fc078824b22d904660bf94fb09ad03b60238b7481cb011c1d48b7480c7011c0f081df1252018c1ca83a1070203b206bc04701ae0e0407281e103be24a41ca83a101db306c42d896a81cb034c0168c23028a052c023817f0752039206bc0d3005a308c0a2814b029205fc03180d7121203b45848607018e2c1a06bc0d7005a308c0a5814501a6011c0bf80e5925603b45bf8607018e2df206bc17f0b1e034cb3f810111220462031c02d1846052409a804702fe241c49496910ffa253c4b383190f0654ba023c02d184605fc02390cf18521ec4031858f2c1622448c980e501ae559c8d29093008a1b3c1c0947512e9035e0bf80471852018c2c7819902ca035c0e6838127e6305a06bc1b7038e035a072c17f00c6163c61487b1033200b461185ed036a0d9c23e87610b2e1522023c04700c706dc0314047833200b461185ed008e47940728379282e0eb436c92f7003a43044b640e59832011c8f2896512c205fc2c781690f6e0394542839f1d6e279c09b8c2f0be601a43e98df0826f00b4611852d0b2a452409b8891232651d43e487cb18661dd437a84291a7d04de0bf8119ac1630a2072c17f0b1e0e6c9f98c28808f30a40168c230b2e306c0bf858f033217b429687b12c16224444e91930fe6543407287610ee211f40238a8312ca258460b83b1241e05940698119065e1e1c85e88ca823325844b2802d184605fc5f1880b12f213742748c27184204f460f40e582fe163cb05889d109e00b46118c1b02d2)) (q (ReplayFast.packedGroup 6 0x1fbca8986111956132c070810c81230f5c58e80eb190e33044e189bf012202cc63b8ed7197d02ce0078399172203ac643824b07ae2c7466082cb18ca05941c9819902f232ac2fd8091196617b44e083b1241e03dc07a86cf06f60f2c18c832105ba2fcc2cb94d701661e1c2a485eb2e5d0dee0758c8719820e4c422884d232646fc2558cbe8597163c40c8eb11aa9092e0078091196627041bd82cb04962e42165c00f02f232ac4e090cf2ace057c92b4179801e024465989c105962a840bc837ba8ba2c720bcc2cb154205e463280eb190e163c40c884d237e56241fa42cb82f231940758c8701c213741bd87ed10322c720bcc00f012232cc0758c87138205e458e810b172251741c89605154105e60078091196603ac64389c102f2092c5c884112312433c42283812d864962125c0eb190e0e8c1c88c772fb232fa0bcc0eb190e2a842d38cc0812303ac643909502f231dc0488cab078e042c58e8891082231949038cbe82f303ac64383c702162c7484a889d109e20640bc40919982003c0758c87078e042c58e909504962a8444e87f3109e206463283fd241e034cb788c9508520ec40b281990bfa024431886290c4227041c9900106ce0d8c16587830b42400a1fec0eb190e425444e884f07fa31da208d19310de03ac2088c86812302446559095113a213c448919310de03ac64383c702162c7440c8c65082305948628cc101a626d2048d095112204041258aa101222e441d1935f18ed024684a824b1542024444e87f3109e03ac643810b163a20646328165082231dc1d8920f01a65bc464a800f085217ec0758c8713821e0c2d085830a6218ec215843987263302215c3cb1b4e0c643c382cc882303ac6439095113a213c1fec3f72ecd092e44e884f01d6321c1e3810b2ace2c740b2824a8123003c0758c87149233041c983991722042c58e8623212a22743f9884f0bfe270440c83cb18ca0c64190816517e6559c3c1931715420ff463b920f249e034c16d96f1286e325420780910852596c2d0973508cd0ff60758c870726161c2ec977707ef0dac65f43f389ba0fae033876681d70f5c1f5807507e62e448f2819901d60fcc5c883eb13ce31dc1cb8075197e0044660931911c245acab883f5818e32821f9ccbf163a01d400883a305ca31da1f5ccbf07d62e444f38b1d0b1e230c66043eb874631dc55080750022244465f43d782160f1e5c88399878e33021bdc10b17220e8c63b819307324c1c93b810119662244b7d96bd06f50f1e1d18c77292e32fa1d1c3a315420f1c643807500220f5c58e80c71942176ca05889119822b0c65f86ef07561b6c1d48f1c87af003c1e38c8707462a844e0845a878f0f5c58e83eb078d0f5e1eb83c7878e00421ebc58f197e17741eb43eb997e003c4e083a31542517465985d90b0e0f5e1b79068878f0e8c0628aa087470f1c65f85dd19820e8c6599737163a289ca0543c7990e32fc660855b072a587400880cf189e32821d1ccc10b0e32fc513960a86f73254b0c8ca0858b21144268101237e5f6c0e0426582a232fc1328cb90bd2167430884cb19821ec41628cab2a26141c64a8aa1063701a42cc42658bfe0efc3eb8ef48497206463241b18ef23d2c3d4409f86d2417c18d4045801e271c8fe81b1196a0114644810b17260ce41988bf518ce064465d94772a12027a0c8c155071a161c475409f9946027c65f833917ea06c40c88c9710aa19fc27181210bed06c600789c728b9064604f8cbf018a031c716942881a3031c651409f938e57e404f8cbb138e0344455809f197603440638c971946215427093311e4903ee1bd801081a30bbc65a84cb0a32144c2849371192e328c656889307f62194858409f8a364f0a04ec0c50021011600789c708b500861c691ba803b0db41bf401786de244a007c3f7013a0fd40229451002e027400786ec802f02740628633003a09941e3400f808a1414068809f0042005c04e8e8f01a644f4063800f141e24ec50583a9082213849fa967e801f027406380450bf6003c319862500ea00441618e9b0de207dc0968379035606cc29740d18042005c022809d0a1218cc3128a45142e01d400882c3149e031c51786f109c2558204fc017013a44f404f891d0a82283a04fc021002e011404e913d0a1217ec1f980c7013e535492385410776276450594d109c241841d1893a813f02740638021002e011428486330c4a153c48b84e100ea00443e986f112461b6c83d4021802e027487f86f5227a30f45048a1f127a28941d48a230f621f2c47385412d2a246200bc09d21fe1bd489e8c3d07e6005c50f893d144a0fac3438919248e287200bc3bf008a027489e8c3d0bf60fcc04f8017124a2524a6a80c7248e0e441dd94cf1e35005e04f83bf013a0e4c00b80d121fe1bd489e80c7004103461df809f008a02741c980170b1a43fc37a913d0bf6104427080fb0ce624143be94d5126d00861f9891b127e491c3438c9c802f17d4022809d21fe1bd489e85090bf60fcc010801d0c5a005c48e894129aa491c06381b113c6064410683bb146a28a40aa87cf0a4e0fec2c488e71f6e41843fa81fb0872255c71a409f813a3a3c06990ff0dea44f42c8809f072603444a0967f102623a43e581b18f62290a068c09d072643fc37a913d001e008400e801707d6031c49f84110c0a) (q (ReplayFast.packedGroup 6 0x3ca1b448d801e12320bdc00f02f5153e0078bc28a93003c7d54541801e21e229fc00f243d0d8e00783628a77003c8574539801e1a32297c00f11a914ae00791ca8a4b003c42b4519801e5f42287c00f2535141600791fc89f7003c36c44f7801e1a3a27ac00f2b8d13b6007925689af003c37044d3801e3e7a260c00f2bdd04f6007813c8967003cae7412b801e04aa249c00f260911ee00786ce82c3003c0b0445b801e4c5a222c00f0d2d10e6007929c8857003c9914411801e49aa1fec00f22e50676007819c87ef003c85e43f5801e42fa1ebc00f0c75008e0078022878f0cdc1d1c00f002a47f21ccc6272c5d0dee6f98f47042e3d5a183c273060e389c1088e04860f08741098fae85db20bc176821f044238a2176c8831ef50bae03a938285ab01d42388010852f17941ce8bba850316943d4427fa772080c25284a104fe01d414b91c105010b2e05f80cd05590a0610184851dd23a7c7758ee305023bb214bc203094a1284253827f035636146c180f085031944017821f08764d3c322427f8406126c253829700ea4714b5383df1f660b540d5827f1f660a0483c42ad801e2aa214bc203094a06b449a4281891215cc3d341318bde30fc098427f8ad215e43d3426580ea52d43e9838104c701d4008974d049b3ad41368ede84970de403a81a2825b36146c7812c840701d404893550926384a096c07506f203e686e80ad035606cc731407980f203e409684d309ba3502096cad900f301e409684db09be2b32096c079159613cc69d40f99a9a1f842748d3c819f0b3c00840c58f060ed200ac015132e03e4062898f139a033c49781932a0e271a067c0c5131e27341c480f9021624342c7812d01ca271a062c9cd040624bc1258011019e269c07c80c5189e23c2125c0f9138e080c49783950ab65872101c9c701f2042c4e6890d0f62163cb0588912326463c8c0898683c3033c00841798bba152c2aa977682df0e4c8bc82e6825b042c48681dd03c20c6418e898702ca5fba07cc015132e03e44dc89cd025a24bc2ce816f25065b44486801502f202cc101812111e1080e265861d135613fc18d899e82f317a428785050c1e403c28a851b134e26ac486899f09ee23c20b7c987025a023c4e3950d11ce45544c3892f002a4c1c1dd880c825b042c486812d130e35543d889c6825b0054075810b1fc6435c00f800d17fa1d2c0ee81e102ca1e0c6fc832f062503e64dc81df03b6023c00d85e90b3a03be31a86270c22184c2508a8880370a5c0968010802b18d400a80ef07ba189c1ef807503b6077400d86eb0e7a09342a3894a8037003c31a801f002a03bc1ee800d0036189c31c83d304060f7c03a801103be076c0f08e411ec23944175898681df003c31a801f002a3bd41ed800d0036189c31c83d10406261c0ee81e105d9005600a8075002218d40ef81db0c4e1bac463401580ea004431a81df03b6189c4e38015058604b406386f0802b01d4008801b03c2005447880ef131e20341d583ad130e24bc07c80dd02de07ec4a58335057e39b4737416f83be076c0ee8e5f1cc209b472c40ef80ea00440ef81db001a077400a836d04b23e747ac8fcd057e252c0fd82110426261c7ef83071c1903b603a801101da03bca0294b50dde39e2077c00f01da03ac8f28075002202440778c6719760e5c2c7816f198605e4156801901a6487a0bcc0eb197606642fe809119861e443db877d194650ac9de416fa19e2a8c75b8cc281df03b48f280750022024436980ef04c6068c140827f0c520f3caae959a81df01d400880ef07a614fa077c00f2e064fbc077909300aa50dca0640ed801e04ac03a85fd02160664076801104b25f4c03a85fd021606640769167012201d400882592faa0db40b740eda1ba56cc076826082df003c0858cc319763adc1568aa301a6223c9e3921e8123024465c824b0faa02ca05ec0bd002102ce0bc8b1d190e05bc5c880b31982400440c8c6523020fdc63b417982de042c5c8416f812232e42f48cbf02de321c0bc8aa10b3a184466084cb2fc105e60488cb90bd233043d8859d0c2205e41c095090aca141c64a8ca11a0a32aa0bcccbf001e092c66083951b16024465c808f1e1a17a42fc89c10f620dac1b7807318ee0044306819f018a57ac05e80cf02f22c748b982651e421efc77395911e3909960ad87890f265e940c44179801e00e46608395012232e404789c102f21e243c98f0104ca0c8418e959517e631941ae90ef26d1092e0489769197105e600780b3012232e404789c10796355418c832118ca2fcc3c1875f0d421ea434a8362816702cc0b78439190d05be0489167197102ce0598845012232e40758b9111b2067c66094e918ed03ae2f4808f27d902ce0488cb909ea003c4228091197227040598b1d02164f0c5c884cb158603ac55091df214103ae42587ef2ad902ce0488cb9026a212c3f78849100221148c9810101660c74632859d01d62e440a892432cfe16d466096b50f921bd42a9817102de2a84941812104c905be0698091197201a406f8c95215232aa075c00f012232e42f489c10332059430881c909964a74069810d154102ce0078091197217a409a88491002211c344808f138202cc55090d10aca32546508591276a48ac659888f172102ce09a8849100205bc0348c95012232e42cd85e91096) (ReplayFast.packedGroup 6 0x42c03a8b1f03660244101834b076d07960f282750366031c101427583ca1124085876918d609d406380a1090f31fc64095891122322c3db95e884eb31ac063809106ce09d21cfc0c718fd09d663f8d61191107960f284491916042c3b481e518f6000600083d107a63bd2000c07506ce092c00096691985079622481e518e6320c8f282ef090e31820f2c44902161da41b387b903ca479463590951122464c13a8c892cd20dfc3b18765270a0e7c54a878302ca26544cc877b212a22448c987b70f961abc44388a70abe2254430936728ea02cc36f8c8109d21a0c63e86810b421a942808dc924a909d684a889310424794635836704b213f413a47b98bb21124085876906ce121c6358075212a31e444993f322d60e04b52824b0001121e08587690f7107960cc836718b2315c03a8c672cd20dfc24380010ec2024412581e50fa60f3c91081c888932174224887918c231cc9038cb490f30d9c43c831d18a2468243cd095113a213c1b3976718ad2176085885d16310ede1db8b1690bb042c5878367212a227442797668ed3161c2c78b1888930594849838102160d9c22489af13662c6465b8769196911260b2909307021122256c5870bb25dda224c5d90b0e0d9cbbb4403803a100c22484ad06f2042c42dc08f05e912b625685d90b0e0d9c1c997768a5f0d9c58f8ebb18cd12b60858367164212b463444b587164682224c36718c20de40858c83196a21e458c4403a30200721d1cbf506422c7a00ec08f171e00745c2844907461d84a8a8b8d0b0e100c5c943a390b611240ae801d10ba494c19885a5170a067c0478b8f1726177400a83a314ce0d345c485ef10fe2e3429692472c32233c25a83f9170e14bc0308f8b171521fe0478b8f17260d9c2c3847d0f622e521d1c3310745217600e8b8501f62e54a94808f171e2e4c1b38dd8889300740478b93170a2e3c571858f080717741b3914d2eed00765c9885b011e2e3c03a837917062e543c1832b003a02ac0489375170e5df40638b88803b216c0478b8f08060cac3c18ae30b1e0de45c180751726177453383490c0a007404888950ec24dd43e9886110022e1c8a587a500d213bc2248b8c88072e4c42d808f171e0de45c18075241a0f1c5c68a670b0e0d24201809090b72e4c5c08367011e2e3c42e8ae310b62e1443cc31d244659f242dc08f171e21745c985dd15c6163c42d485d90ba2e145c0808f171e2e543be838f10f22e342c3830f172521e65c0885d170a0e3c0478b8f06ce54543b0915d172521765c08b93172a21740478b8f0bba0d9c1bc951517064f4c3b085e7281d21760478b8f172617745c6858710b70de4597485999122e145888ed318d51afe552828b1529099e35f826690af197c880460fa00e183c80c48538cbe0e62304c72b28aa1822417c50f039120b62958d7a89531a9c3a742ab880a12a20d9c0a1018e47941bc80150bfa06b40d98589055649ea413d2530139209604791e31909207e5998b1e901b457cad2480b8a665ca425d85408ffb03ac0b290c5028a052c05490cb00b2008a2fbc0a907f909ae13585f681f309ac07c47f584d64eea1ccc26b222904de1358398802304dc008447184d611c212ec25d002110fe135843e87d309ac1f4469d8d3a00422b9c573002101d603a80108fc309ac978454584d6151227ec26b09f9050e13581428fa309acb1847cf84d63c1a248c26b092107c613581f08f8b09ac81e47bd84d631123d7c26b23891186135846084bf097c008436386c600423d3c26b20f114e629c80108ee73c0c008417784d605da3b3c26b1d111d667aa8010861b09ac18640b584d602d20d1c26b03451cf613594b48e6f09ac42945258a4a0042399c26b103d1cbe1359644800709ac001472d84d6537238ac26b21f11a8e13586a28de357ac00846ef84d65e82360c26b0d811bb613595b28dd709ac9b0436184d60d82373c26b104d1b8e135888c8dc309ac99346d984d652aa367c26b21d51a8613592ca8d2f09ac86c469584d64d520f2c26b03c91a3e13593d08d1b09ac939468784d64512339c26b21bd194613590dc8c9309ac86045f584d6422a149c293002107de13581f6851f0a3c008427b84f60042143c28700210a36146801085070a0c00840cb8196004213cc27900210306060801083e709ac0f942c784d60b1a164c26b059109861358260884b1b8c00842bb8576004215ac2b50021108e13586ee856709ac378426784d6099a0f6c1ed0021065e3738010831709ac0c541958566004205dc0bb002104e61b791f480ef11d42c585270bc60dac3d885f52a1a45d487088e10eca1d8c21184250d1245ac03b9089032a065c36580050272291a064c0c900211206240847a8c8b09aca5a8fcc8c5744bc17186230c561dfc35682808a9303342a44643802a0ff231dc08f2a2a491c0a481d1104a5cba31cc1590bfa0134bc981c9252e031446b46378a561ea2319cd7f1b4609b46cc462d8b7e3b9474f91411d41189613693ad1d91183e1388fce8c0340b41388fd4819f01d406745f7815a11846d242d580ea513416a45bf8b7e3b9211ac0752302069411a45f38d320f5a2f5c58d162517963c18161062902ae055839f26ce16acbbf40ab90fe51aa007c00f01551626007927c8af3003c44741d1801e074212ec00f04b915ce00789808ad3)))) (q (q (ReplayFast.packedGroup 6 0x16343ee404b835a012a1b3d6e50bc90ae600a8636813f0e0c04f401980320ae21b1c2b50d390d7e2fd891e852b164414a41e38756466a017c02f2c3507760ee81e284bf109412f434f8bda1c1a1a5cf8100e9021e043807b033a06d40a084ec835313940d4434986de152a18bd63906c50c36074870506bd079638581e485e313940a742e187720f02162c3bb25ed0a1600a81992f524f1c29f42819afe368c1388db284ff0dbc0f04275ace652fa02fc05f004509966e9860e84af388c12b8f5704e63f8212bc26d04e23de2125cd99047f368c1398db284071bac34b970a83cb10bc348867a83c702a402b8022836736bc6d885d4835b08fc0f141ab8f060a020a4c435020a05a427c84911362013412b412d8202224440788752b12154493f41098436385a07dc5a5029903e617c837681a337941108f628183051c1fe97a50a3102ce2758090809700d476281f6803b17741ca86568003023c0008cbb011e000400e804b18c6321465e83672dbd012e000808f00960ebc58d404b8002023c0258b8f02a200746428367246e31d407d8cbb197a0e543d8854d0792152c37a8845108e02cc080916b2cfe4f5c0698c9f23d259dc654404b811e000400e8c8502162c6c0688a9f00962094631815306ce03040968ca907160f0c424880123d6324c2d0884b0fde034c07c85010d4a45bc030810881f3023c000801d190a012c631836701223cdc65e404b8002023c025918118e9012e07c801d009503e6000808f0f060074642810b1636034454f836701f631d465d83850f6632f47c99001186e02cc422884710922fc40f0919322d621841978c9f2532178cafa85530abe12643b08c932132139407c413189be12fc891412d8002023c00e8c8501a22a7c1b38709197903e63418cb08183023c000801d190a5c0c862816518c60d9c0858381104a0f0c422919301810346068808f000232f400e8c8502162c6c1b3918119765dcc63140d1803a209a060c08f000200746428cbb2a1a32f2025c33d24a50076000808f00ea32ec02580910da600741ee827f1be9012e3e9801d8002023c1bc8c75003a2e3c1ce974a803b0004047837918ea5d2403a91e504964f64631400181a2012c00080c1011e03e400e81b30bfa14b42cb810b0bda0bd446583b102ca0d3c18b40f98096030464485dd01a22a5407c889b2df6502c84a8c7d18fe2c44b0c8c8281f303040258c8b01a2289c54a40d1809603040008c891916177407d836701a2320c84a889322d65a9436d839e81a3012c0608c8919161ec400a83672bf2165c588858f08fa1d84068404b86f200060a480010096030464594971911012e07c80010292012c1ce87d304ca3c8a025c0f90fa601d409682bf07b6012a096c0750292000407c87d3036e04c41c083cf025a578c9a6413180ea0c346b9901c825b01d438a86cf203a0f3c3d240f980ea04b4898827f1b2e365407c82ce825b080c0968015035a06ac06694d30af6056c0ab8790825b01d41ee827f07be0f4c1018091000206dc05f81b91b0a04b48a1865101f21b0436981311c92207a025c2850e5a1e92000c00124a602740a481e500ea030400e8c8902162a54047827518fa0bd4060801d02162c442c7836700962fa424a913480971e0c00e81650182042c5888c8b009606cca1a8c8084eb030403a801d191217740858b11152a226c44e87f304ea059417896f084eb030403a885a83cb000492941bd90e6226a0a4c0c118d600040de8b0f078e2a4c06e972318de052463990951122036463d4149866e16941e3801502920794b0c965129a64cfc040857b02ae06743c84001803a00040d941bd818231ac63c85dd28162244449916b18f6464c63c83670f624544b4380d907525a940488c7115261f2c36387d30a120b0c3a840ed85022c32060c0ed018200741b381bd04ea1774438855707925ddc5878847058a20242c680fb22d6034c07485b516264f5c58b90ab162909d60de8b1f01da030400e83670aad06f6060801d06ce06f40228aa320a2330a0dec0ed06ce5b24060801d2c16155484a85dd01da0d9c6ec83c9037a211c2da916b0f861d84a8a8cb682f305e404840ed81820e4400e40c5829614b423d853f00b21502060c1b70366042c0628b2101da2c3c1c480c106ce09d48ae40c5818259f4449916b018a0d9cb3682758ec2165c068c1ad21cd0316060967d113a213c07697c518f50306661810b163e03b41b3858f0182176c63c83892eed030608580c50182059429740c5836e06ca060c0d1194603b42fe83bf002a09d484990c5018a35ec02c847b24a6030213ac5ed0b1e042c2fe94d7228e14bc55183f9192e1e0c27796bd00d235ec44a841f23a903b60858275021603b4590967d113a213c8c0881918d109d666191810a5d03b61b390ba8157160406290928003165c03a97110bda47941f480ab0b1e03b413a87d30b1e47941b380011ce25d3213acc5718f2230c63d40ed8bda00540cc80750bfa024410187cf03ca03b44c18c7883cb052c20940aba3ca01d45878b1f161a0e5c0f2809101562c820f2d1e500ea1f4c7fe831907e2151457b86f307a20b820d9c01d06ce100c0858769089207945888b19161e01d48f285d9163e2c340d98a55069202443e98b2124721df41cd88e127fe3ff48b584ef0632453c9248b128367) (ReplayFast.packedGroup 6 0x3241ca8077008a207c2f387b1018e5a4423e40058192018c09a804500ee1da40028029018e0e54a158605270222445868c5d18c2464c420929f2aae0c6462d877524d100a63b48ae31702011c5c64005808a1da4031813500ee1e0c0028ae3171a176484a88930d1214f41fc8029018e3ec2014d269005a0c6403085bc800b027c3af8783008a1da40648063026a031c1ca942b0c0a224444981012326174cb5f868903aa228c29e83ef07f21934014890b162a4a7c1ff8b13064e49a40168b17163e075c07387010dfa038c3b18125000900a61f780d30dea1e0c00a884116f6490caab83190052063c3bb9269089214242e8889f098a15ac23f85f321f51126224929f133a26b46474449934a26b464d41d5819201143b480c72856181444896bf01a6174c37a9193072a1e0c0318135193a2c646da88412aae0c64190855f24d22fbc64886a709c243ec41b856b113e329a064c063026a011403b8b951642031ca158ca515f60c6418e832118d22fdc353913521f632642cb88ae80c7011406481d5018e50ac224864f0ed212343028b2118d2227418e838d00c512360ea8077008a032440f83950bce1ec4063942b0ed24e0423ecc5d27ae0272224c077008a032440f81d5018e1d84199c09d06de00749cf917718d10756064804500ee2e545718b810b1e0e3c9f98b92819301dc0648b9303aa1bd403b80c9172a0114571858f080622448c987b1229a1f2a0eac077013e03245ca804515c6163c201889d109e224c8b58891232600548a681d51f8e2e2c5b5850905820794353874f0d8e2e4c19985dd0ec25a943af836f0a49100eb058b9283ab01dc5ca914d28ea1ec45c940c9818e032428481d5194a04b465741d5872a032428480c7026601140ea8c9b07a20272099c0c7089101c609c809c803b0dbc590807100390326063804500ee453409980d30806224423e839d163e0324a05447d96425554652440382025afcb3f8b20826704cc2014449994604b465641338bae01142f687690c0a22744278077229a027c0cf801501720274259906902660f2c1b787310745100e170809e87ab006c6cd823e816f02dca0c801a86ff067c44f84310afe04cc27642e1833e0aee00081b481cb01dc07241939f8e2daa022c193013a00040228ee4832701dc00a82bb080645341df800107763c34022c36f0089027e03b8001013e0b040c983bf06720b820c9c19306fe0e1eb6e8cbc86ff0f540c98b2100ee2e541c397d91985064e0c983d500ee44fc5c788231975064e1ea87b700ee54a404f82c1041e1c640c98931125a2b8c2c78449171a176484a8b2f1122224c44a919322d621843c1832f0f961f2437a855f0eee1decbda8b9306fe59a424c87650d8e1abc5c384a9257e144c1bc8b88889301dc49689310a6a3b5c5c9419387aa4d74064c0c72855027e1ea80770192112404f8ae31642064ca838b1e813f11241ea8001002a57e404f847d196e16dc634815d066242848ab91ff010e04d464c85ef277d11f60c99507008911261ea80c9227e01dc00a8b1b171e32f49408c6308070cc4282409f81920f5403b8b9516d62b8c89f8b8f013a000400a809f1702057419890a123fe021c5c98b870bde5df45c440e5a27e2e3a064c0c907aa01dc2248b9516d644fca9480e50805112603b8449070e5f6489f8402889305a41d19543172503261ea807701925b74201cbf1171e438c65d40c981920f5403b858f285618144488101237a2e545b597b506422302072c3210b1e03945c943d5877e01dc5c1839100020ee478683cf18f101de06380a107aa01dc201847d0f621124637829118e1112605083d500ee100c23e8001002a15e4063844907121ec464d8c9d2d3a425223ec07701420f5420180c7194632b463c83890f6e5de2224c001002a02e404e80c30a7e034c08a84490c0e31c2224c36904b21912201c10b000200542bc8769018e31ec6578ca52b12224c8b58403198501de03b913f197901de1ea80010216076405080c7002a15e42fe913f18ea26dc4dd8b1b1962327c65483890f6e11d465d807718c61e0c0b290c501a6217c3829475192623942d088752d9a160a1eac0010216460405080c7002a15e423e876907aa1124302889d109e20646338c5d18d2317c1c98b2888fb5b74000810b2302028406380150af232f458d8cb1193e32a46318cbb0f62149c2c5883121c214dc5f8841f192616844a6444996422c5458b86b1161910961b7836918f1104e1b78f18880755c404e43f1a76a4a9474243dd8fd24d643f5423fa75a02b47c0818b0c4208fc3518d9887b706d401c86e087a70ad4292801b0196123206ac5b3031e03541ff908e81ab03543fb43d18bce22ca1e7c36f01390f0e0aa858f0be200820eac39101d204b458a81d52cf90ede54c812d15350ebe0008f18825b11d4267839101d204b40e096590ac212c21bac31906e90e76b0584ab0aaa4ad21cdc9dd0a5a1654a1a91290f0a153c27b94ca83cf0c841e58845109221348c98801237e079c2aa85630f924a642d4860519760e7c19083cb108a464c424880103ce158c9c941e780c20c84107817503ce154c3e6929907360e741cfd13f01210e762c78169012234d437a839d0e0a353a1cec113242d0e6e2a99392872f05441ca83cb240a211442485b52326200477f87c886f3)) (q (ReplayFast.packedGroup 6 0x325c6468139ac3a0782076cb8117262e1c1c7840081cb000400a81d081b731a45ca8caf071a581206ac01d2856042c06a8ca3220a2e4a06ac38f003a543447388e9237e213cb8b96fb245a326c2d18bec80ef00740028001002a01dc2c6858f152e074452a402f803a00140178077008a16342c785ed25c61dc4a8a8a5a805f007401785ed25c61dc4a8a864f29e204d41fc80d501ca01bc62d80db1619039664c80db164101be1c7806e81ab325c06d8b1e80df1df49f9978b0bd500be00e802f0aaa154c2c38769196e32d408587b1259a2e32017c01d05de00bc31186210c0a22444498895113a0404432868922d6200442780d501ca1d843c996b301da04e40318cb7278200845ca81e102163294590806f063a054c5fb8175056a01842694139803a31a463081e118ba0d0c62d8fc50253169c62f40ed81c604941b7961d2cda04cc63440d5803a0bbc302889d109e04e41fc801d05de181444e884f11261a2443280d518c2319cad281e1003a31742748c6907f2123c3df900081ab00741778605113a213c44a880111261a2443288910202018c65b853d00422e540858b2103c20c740a9816b0f8e32940ba8bf7193201842d093a32be232ba010c9cf1396008484b963f01aa078465240638c0a227442788912326018c9c0950d02162e4a072c01d05de1814072889d109e2254400889123261a64333819303da03b46338cc30eae2fd2076c0ed2a1a2fdc916816b025103b66348be50f62065c5c08395253215741e5877521720c64076419797ca31a40858fc71619064e44e884f003a04e6071812506de5874099900118d104ce1c7831d02530e34590810b172904966338125063a039e5c9810b163d039644988651122464c00e86c70dca065c0538c671986328c8c784e9266d029e1a6836f194a5b7c62e402f803a00bc37281971f66196c32e942b063253c407280e3021621343b49340808b2a742c38076805f00740028001005e0114053810b01cb0394073812598ce5b2c66140e78002104a072cb95170207345c940a7803a0004002802f008a0bbc34c86230c421da4302889d109e038c18c87a52d661c8c05680a681c74dfc1e580c998ce0e3c66140a79f021c8a04fcf191e8209cc75a4077954a2a444b78aa280e302b47c040458bda165c1f488cf0e46504c370402f8d320efc01780450ee21e9419d82b51de901160178699003a0bbc3b486051122225444e91931002213c0228063161a319c3d88393000a2a443e5855d0dea42e43a682b517c9018e1c793f323762c7a022c01d05de001401787690c0a2254400869900022a946348cb716420c740a9816b23d649745fb8c9900c20ad40f685a12746093c3a6947f003500be01787712a2900be2d2810b0d3218f431183bf0e3245341dd906720d60114b5986611f12418c017881d1086018c6e2833906c5018e10a964c808b000482785a50216001483787a30f4a4c943df877506322fd45518b930252319a00ec005227e2a7c0228cbd003a2e3c65d836f20a1011689f8cbd003a2e3c1ca8005153e00540228c630f0632ec3d891c32e7203641868c7506322114654825f00c614b42cb82d321ca0f5c0f2912917e205747e38b1a80c744fc65e8cbb0f6200745c78395000a0c3465481e1193e2a7c06c887d2e720c640228c6301ba32c403182b500e22c6c725887b2a92053474589e5157d01c635381ab0b461d848f04063a27e32f465d87b1003a2e3c1ca8005061a32a40f08c9f153e036443e8845238631d40228c630f0600045f88fc71636169429c815d0ec228b464980478d4a5bdc33094ca808b44fc00e8b8f000a2a7c65e8427102623a4a868cba80530e548f788452459007689f8cbd0726001454f810b1636000400a8cbb0f62355463181650f06007490783b100522fc419782dd0f0e493c87782db005a04e41b78c9f0e1232a40668568805b066418b81ed07a500a6014913f197a042c58d8005153e1ec46aa8c630f0605941c98321186e019c0f389f706de377c6b481e119521d2c64f97d71c6e13946494029a27e32f41c98005153e042c58d8001209e40741b782b517e2019c0f38e38803b44fc65e8cbb0f620e4c0028a9f02162c6c63a836b2002153461b8845108e1bfc381919322d64a643bb801d227e2fc4353836b137626dc38c800103c20ad464f900d2bea190495f401da27e32f465d8c7506d6042c58d87b11aaa318c0b2800104b21d9a002c005070e031c002913f193e001489f8cbb0f6203941ca8070800b00b400e8005018e1d8402280770666207a00ec02d018e011400e809f005a031ca158063026a00143b088a3002a2bec5bd8319064201840148ca5196e2fdc2f685970ede0b04353825304aa0fa4100812d0ae632ba014c02d018e50ac031813516f6018457d8321063200143b088a300522fbc16086a7244a0952014c02d018e50aca0588912d7e034c2e986f5112645ac0318005002a05140a58029227204ca014c761005100b60028761008a01dc5ca8ae30b1e100c449916b17261774014c3cf229d00162ff804500ee0efc064800500522b8c5c9967d112222748c9884f2a1a2e0484c819280530014a7885970192018c09a80c7072a00a43c1802d10820c6493480a721f500b60638045003b007458f4029818e011403b881f0052007600e809c8053) (q (ReplayFast.packedGroup 6 0x2a4c1c4935d06d6179c53390891182042c36b86cb06321e0c52a84992cfa5e2c1908ed7152e22542af87770ef64afc4308378805b00bc0028a99154600740108783005a4254aaa9681153a2954abc84cf02ba50d454d402d800a00bc552801d15462a640168a672a0e16cc1df86bf0f621774448889323265afc2e988650f92034c37a87770ef60edc37f85ad242e2a5cb8c80472a322a744bd8342808f0074002802f154a0efc551802d0d7e0f44533855b11de23cc52a8fc700ee29e2016c021005e00143c18aa515461ec400e8001002a042c0b283b1241e2954069967d1122224c44e886f232645ac42793d7136a3f1c54d8a7903ca03dc19782dd06220b6c016404584423672017c02f008a2e4c0238b89172a007413f90ba808f00bc0228b9517261ec400e892d126213a4b7d834d112222748c9884f00c601948a692990f961ddc3bd86ff008e083c03bc6a7056a1c647758ef51dda1d0495f86d71ddd011e5ca80210f0600740008b6b1f8e2b8c2d2815d0a721d840238485170e54641a18b8c80cb5ed4a9483c880c700740178045172a169c5c54045808a330c00e8065194a13a4031889d0fe655b2032c01d00c62274427802f03c24534b0e4063adf65af484a967d194a326465b9619164101160108783003a0054b328045195a17ec51396fb2d7a42546518c9709ea32d2022c3951d1a007201fc0d911220e72017c02f063200840b2810b003a000400a8783007e01140f280630762483c92782dd05b643bc069802d0ad219b403287e90fde464c44b96bd1932325c1c984aa80cb01941b790bb00ed019658f96f1192d018e010803f0d4e1e0c017831902160efc00e85ff00c649a487d90990b0a0bbc05386051122225444e919310c2200442787f300ca330c58f8c79192e036c034938509de4a8a032d7c518f62644587898d18da0e4c18787b10ac6157c3bb877b0f961bfc0324063808a042c00e876100c61da4177860511262274344884f014e56941fc8fc501b65f1406a839318f5036e63c88552cea078465140d5803a548cb0e8c6d03c20d0c63740a7996e32d40538c7280c7008402281650216007400a85350736018c2c696bd113a1fccb108b21163e2c3c053c3932a45018e64c8c97162626844ce8ed718d9011600e85ff077e00fc0108005000200bc3c1804507020ec405383c9109a46fc84a80632132165c2f683190332504c0da8165033243dc0a281c903ba0c4a053c06f0b4e330c1b58c7a80ef2c84b788c9880df32b41b58c7080c732dc2d38ca6808b0c640b281cf21de503201fc021005e007408583a30f060c640b285fd007e2fdc57b90bb2cfa0dac44e8be70fe60ec4907831508a6034c87e96f110da16845f5403f82160e8c2ee8783063205942fe8321164242ec1b58b0f0762483c18a845301a643f4464886d0b422c4a017c01d004200bc0b28015007e0e4c1e58845109a464c8df96bd212a12ac64b839b196900fe00e8021021600bc0b28b211986163cb05889d109e1fcc1e5937f070207840e78ca501a613a4b78810f07d63264030866b17ed00be085801d005e32bc58b83930b1e0f2c42691bf2c1632b2017c10b000a00742d384dd01c21fb401783cb079a0e041c2909d18f600840b28001002a1e0c19782dd0f0e43bc661836f005900be5908caf17ee163c1f9402982162952010c063003a001401f8045004200a462e84e918ce029c6309095113a213c44a88611122464c2c38c69005e0e4c06c929917020f2c2af810b06322c343418fc718b62f942d086a529960ad436193152b31018e00e8005007e0114010812918d100a600e803f0042318484a889d109e319c6348a0d03c10086002801d007e01140108063021601bc2c68587196e2e34648966500521a942868ca714422fba037c021003a00fc1778605113a213c03780e303c101be44e884f0042007401f8125026604e2031c021003a00fc17787690c0a227442781e101c60494099961c8043007401f82ef00421da40378063198501be00e803f05de00843b48605113a213c44891932a1a20645904021800a007401f8045021601bc65b8cc3194a2e5406d8587212a029c1c681550be22244449922d020221945fb80210b463ef2037c10b000a007401f804501aa05ac076403f803a01dc072806f02e200fc09a864f228e1d840b9817519862c7c63c87b71aa905d6a158175164257cc58741758b1e481c0318c7a82e701dc0728171007e04d42f682e0807f007401f8cc3163e35542c781730b524eda01fc01d007e2c841c7950d11ce23a48df884f2df658740f08b14807f163c01f967c82e300742cb807701ca01bc29a802f18d226144c48c67161a1774b3e8ed71126315c4328175026a05c20bac19f0bda007400a94d9228e0fe462e95f1211e317c239850113ba13020b8cc67003a0394586967d112a2004448919318d2163c3d8859700ee01bc0c98171217201845f293a3025101be29a800102ea01bc4c2898918ce316c58687b10b1a5af40348ed71122225462b91931002067ca16813502e2064e1c9855c80df01bc64b8b1f063a054c4ff417598d2330c64c8b210bba0c747a440e580ee007408580e5032631a46618c99172a05542c6838d0be205d20c9c10b003a03b41ca855b02d6319c0bad61d03c254620b5c55b072a47bc44896fb2d7a) (ReplayFast.packedGroup 6 0x340478b814f02d62b4c538416babfa03845e6416180ea02fc066816b02c20d9cbc681ff085604bc011416b8e2605c40b9905902d641320b8c71302e205ce08c84f309b61be456b417182e209b47fa816b1fdd05c67c38f8f02d713cc15b414f9cba09b4735414381fe5edc165413daec20ff209dc56d0afa2abc50c84c882730f6409c802f027a089409d413d807647cc03a413b8c3201d209cc07523ee188435141339f723e14108903e825339ec72d82111cc9049665d84f31545046676a8f1104da3aaa076ceab1e6209cc788405f8aea15c4299805e8117022c7be40e584ae08b418380db06f6085c1388f4e81c73dfc071827104e63d72071cff304da3e3206dcdf304e237ea06acff720ba09b47cb40a78e7a067c1ed40a3825603aa031d6bb01c22f42012c6eb06b2007637586ed221e0982005c6b906950016012801d0016001403a804783723b2413693b91d3d0096023800b0002018c1ae80250eba3682012c001008e002c031835d004a421cacb800480c7001415f8075083600141ec83810016098a00ec0470016018c0128005003a0414000806d057e3b741ae8377053621ec0cf82de80db00047724047800a01d4005806d0002011a036d3b900d9022e045827104da3e12045cf5b04e63fb2036c00500ea002c0368001004a018c9e5860f057e106c023406d80c600941de4065800216fa005c06d000a0cdc002807501160afc0f88001275a019400540a1806200e40c0400b800a02b403a808b0e7a009400e810500020284005819f028502868fb863100ea1cf4aca96d30bde421c9ed408b800a01d404580a103ee188403840a18076022e0028075003a01b40828001275a366c03a823f0bde06bc3e2818080ff00041f1407797e22f945b58e4715ed01b60028075003a04140128001275a02b439e8f810c421a8c2df8d9103b2067c23091d90016050c032c3d9013d018e0008005005a01d400e81050e7a011c01782bf0ed606e43739404808f231c3168743006f093478c402f883601d2012c00523ca00bc01b85ef003a00148b3832b273a1f4c03a8015055e00946498cbb008e244426584d918ea32a40cf8479027a585c26b84c1265a5a0a012c01d01ba018c2c6802509de2c7c2ee888a80c7001403a80011626325c172824718d900de017800522ce4e743e982af006e007406e9723003a324c2728047803a037458d8069029e0ea465e403f80d20bc201bc01d191a327c0128b14805f00140179167171d00be0028037065200ba01bc02f000a00dc0f1803e805f00bc571403f800a00043e983e6806f001401b800107ca2dac03a800107562e0c16a841b04b21b8c7e5944b068e087410f8e15086e10fa01bc005000227d2017c005003a4e7430d800523ca007403a939d170e00bc2f785ed17123ec45c98b8d0db621a2017c037000a1f4c00e84ef0002009401f901313ea01d4000802e807f10d40b4800500ea007408282bf014600fc27d8de70e7a1d14696403f97022e5414a8b6a806f00143e9801d09de10d40b48075020a00048f2832b004a00fc15f80a316d63c6401b804703e238fc3a482ec808f379c71c8e110e760a847224037800a479401b8074807f001403a80010fa60f94809803787562e0c1b68b92804b054406e81bd255e5bc2002c005004a2e142fe803f227e321400e80151916322417a85dd0f0605943458c81008e31f42d086a50a0245bc7e2844f06be00dc2998568808f001400e913f190a00fc023889d0fe658845884047800a44fc642803f1622163cb374025800a44fc642803f1622163c00e8151191600949b9403f800a322400e810b170a037489f8c8519160ea401f402582022244b37401d808e00146448047000a322c023801d000a1ec4012851b0a12144c6428c81052231fa012c7b100c6011c00e8005002a019464285dd00ee2e1406383a918fe5de46408025190657e458896912816316444881012d6a59fc37a80d3098e13141bf84310901009602380050f6201946428077170a0ea400e80c718fe5de464085fb002a028462c8783004a1684352926301161a6c214807f02c248cc0114025800a011c3d88065190a01dc5c2801d00c6031c63f80a118b2161c1d49779190226644ca8719002a31f48c5812309c24a7c1a18891112a233409a87650ec604048c988610ac6157c3bd87cb06f2111c37a86ff004a0dfc95f888901a601b43ef81c3031e04ea050c5870a4e0ea42ee87b1008e0074002877d2d224d0c46e8b11083e13848028c7c80ef018c023801d000a460405080c718b232043fc8c7e80cb5b7400e4063808e007400280632dba3212031c005008e322c023800500c601946414063800a011c6358063003a0054afc885880cb011c0028c6b00c652445c24063808e00740028001002a15e4063810b01421da42434047803a0b0c103402f883616fc3128e9e805b4fc4016401d800a2a5400e8a6700024794548810b154a2954551883113ea29e2016d1e5033201d427d83ad023200240a1401d9546001454a801d22ce2a7a00ecaa5000a2a5403a801d15225a448eb8a5511c2239c41c91bf063e2a4cb9b84d4803b0ea42ee8523000a2a541d58005152a1f4c7914005805e00145528393005e0014551801d154a00b413f8dd8805b007401780051546177455288ef11e6008438c8a99005a))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec219406b800a024202ec7b10da20b5a02dc4750dee134445d925e80a7017402d845d2b5d012e0ed81df003500462508422801f01ac2f490c928f64f0c0478015012204240538087001e012c00380130102020c02890cd00a61e0c3c6835b17d218ac2a387790836442c52497a70022374a029c5e921920054053800f011e021c025808128f64f0c86680510106014c08489e500d6167c2fc88d10b9235c48e984c91492440c0d88be88097005403580a1009606741fe88d8814f0054035947b0b3e17e40538181158e012c060400f802a042403585e92192023c043800f033e0ee41e082cd010202340ce400f8bd2023c00a8087021201aca3d93c30b3e17e446c804b07fa003c02890cd07820eec1ad813d023603040f084a10d1a0a02025c015021202f405f813d00950426035859f033203ac937930d2f5218e42fb406b82820ce4198947b002a01ac3c7813b0f3a167c2fc810b077645340b09017021205520b0c5e921920ce46fc41559b4e44cc7d0414186720cc42f490c9012201ac18c8bf502162dac5fb8be502aa480c0b783cf14f101ae19c8be928f61e3c00a813b0662167c0358a9523a2012c04e413b8b3e17a404785f902fa00c40b081b480d751ec9e18339020a43343ce8915083602f400a808f0076167c20884930bd24324a3d87930f1e0ce49e185f9242204ec9dc806b0b0504ee00984312242147a035c05f1aca36e4035404b8bd24324a3d808f0846012c053813b06720b1c20d83d4827700549e1859f011e17e4986818103122b1c0a3815b0182067405681e4814f1e3c988404b8bd2432421180150c764f0c2cf808f010e469c053803b035a106c0fb804b0c2e02045248581265e147c0ce83fd26960794ae1813a814f17a404780a7003504f62f490c92786167c04790a10f06279409e80bd015a108c02587f5003504f62f4808f002a4284043915702820cc43c1815d03a218ec86493c30b3e17e41fe800f018205ec09e80530b92147c2648a492206553c87d41e587761fd4162826483c715fc86241d78452528a0eac32f21f5052e2f680070296070a0e8c15d0662051c8d741cf87520c320e6d515248e0744b9741c3836a504c0ce40db9c62036c139826d1c1d06f624f803d2b29035671780d4834713a408887ef112e5bea0cbcf951ea6086c6ff419380121bba0a7c239029d05e61b58c6c82eb21d425b417380023faa0b8c001202505ae0268022804320ac1df8a5502d605c41b786bf004205e4533417182d617740108a9114ce02440f082a72d8d05ae2ee87b1077e17fc14585e70f060cc453380050122156c3eb961d2e1207843b0965c82c31734468819c81ff00040ec402b850e00ac01d80ff0a5a14cc563814d000205aa08bd5e3050d03fe14382390b7607bc2e6872f036902ee2e685cb23ee0d9202fc05f080a017c29681e12629021605e802280bf15c42b3808500be2754143802b08d9021601d852d0a6615c42ba8567029a021404c97bd048211b2042c52d0a6600ec0a681db0ae2159c20d9725017a020c1fe405fa77200ec04281db0b96172429885710ace058423684692e4a1aa432c844504561a8c13d86c501fe045c05d805e81ff05c49f584bd01d603fa0b8c0bd00bd058604285710ace090c233811f02c20a3c0b5c5cd0b7606d20b0d5fb0ed502160ed85330ace078401d841b0d4619640428170829f08f43d5414380123c6209cc635056504ce0fd8cdc82530004be4411380ea03b6002842280ff000403f800907cd03968f982aa81c7088c45240798e3e01e2045c001005901e67ec901104da3dc203bc009000200b403a404786ae0d54895402d808e3b92004c07907b20f7c03a802d27de002411a81a2805b00b416180750e6600b48b382bd078e0b0c09c83d907c20f7c03a811d024204548fb86210c52022c356879b0f1a02b4324873d0dd6030c063819f06c201dc07280e32a4d03962bf85710aee3e9c116830701221a540998129054a3d3a03bc19f0c921bac0ef8d91147a549c89082db00ed022e03a80ad0c921bac342873d0186031c0cf808b01c7364451e408ba20e11ac26680ec80f30f7c09c802d058601d471688c6805b05ac016807902720f841ef80750116039415f8113015256d44f295d501c610c412892890cde231a089c8c72b2211e4b3586b302c10396016813907be01d40a182c88117053c016807902720f641f083df00ea5c0c93891e501ea05cc16481131cfa1d0c04580e5180505ce1ec90930afe5c0c0b58079057e038c16592890c5e18d438740e3857e05ac01687d502720f7c03a87e12b2200c401e91610512038a0b5c74b005a04e41ef807502d61284463416bab22231a0a7c02d00f21f5409c83d907c20f7c03a963928460d746d093db0eba173c3dd8039025604bc0a781610e9605acaaf957d02e302fc011416b8e9629241cc88c682c3130c262842f0e721c3a0a7c0a913ca57540a787390e965c2a0a7c2c908b60942016c3df00ea1cf40168075015a192403c85fb0dd61cf40cf83df275a47e43ea813904061d2c0b095b5029e09aa0b0d62d2abd050e3a188c680f300140a187d502720f7c03a81610a4201e407641618bde02fc4638d910316053e6c78d7904e6361a0a1c7d502720f641f083df00ea1d0c9d69591026e1284164814301225c0c389807502c2) (ReplayFast.packedGroup 6 0xca60048d1c864f0024673431f80122d0a18bc0091a2d0c560048d1e8627002468d431180122fa2187c009180d0c360048b3e860f00245a442f580122d12178c00916490bbe0048c6a85d7002467142e5801227ba170c00915290b7e0048c8885bb002464142db80122c4216bc0090fad0b5600483b885a700245da42cb80122eca164c00917410b1e0048bb8858b00245c242c380122ba2160c00907750afe0048c8a857b002467642b7801233aa159c00919a10a963df8f40835b17b40d6426d8bde03b400485ef0bd2001404587d71e81022e34a806a805b022c016806481174eb40454095812a003a0e7c36f03e5070609f801a837f11ac00740998132003a074c39101d2136c37d960d038206fcb2c85610b6612c20bac1cf0b6a03a40e78939232216c4407855f02e905fe23c8179a672003a0aac42306de05fa06bc0d72525044e1c893628023108c2f7801100e5003e0078c98802f1b440f9400f8012044c0078b1300d6044c2f4859d0c2601cc64b82a5002e1b4c1b7815503e5005e08985e900e6132c64b87b1002e0a940f0809d191a2a5c3688d5518b6460453e8b868227325c64982a5022601ac589967d1122464c1734113802e09b41524017800a05e41528c97002e0acc15b811319e22b248e18bbe8227044c15982b7054a0af45d18d5317790af6152815105560a9455a919f15890ade1528091170e0e540a8834901390ace004800f054a2cc44118aea822700242ce800f054a1594b078c8f170e044c1cf861d14a9044e1528b87072a07840a882a5069223b46784017992e05e42f48073054a005c0f084a106de1cf41454017992e00140bc85e900e6044c15282b301d600e43d8859d0a3e0adc4f98cf119de35543688cc7002e1e0c0b280bd218a202c2b442b7854a0dac0358f9305490ace00482b302f217a4039800f054a0e7c598836b040e07e45a642b382f200142f48073054a024455a836b0566081e0f084a1040d0ace15280911aa62b12089c113018e04840f24179992e0a940bc82b1801200143eb83ae855f00241da42ab98260b9a153c28d1de90a960048c7c84db324c1368c97212a22448c9829f85ce01aa136c19f04e23242042c0cb0109077e00491a6838f5b6c035417f8db607ca0aac7410021050e0cf826c82730024642411388724a1203ac1db03be01d4068410380123162067c009067501d63138138805f00e429f401d87660026017801d018e044c0048075019e071c01d8154805f007400480c7022601d415e802f013d00760048075003a027c03a801d275a00da067c17102fe40d203fc0050591007600e802e8057120c0dc401d80ea050c03f801d020600ac03a85f90bd2009400480ce803b01d414f801d0bea0baa00ec29f035e0afc0048075003a067c0158d97059e197c3d3429f801201d400e819f00760aec2f781130dc20b3a03fc33500fd0006000829e80ef000403b400b8002002a0b0c00102c106d600081b4828300040a041e5800207920d6c001035904f6000813c829700040a540d580020352025c001009501e600080788177000405d41cd800207320e1c00103850a06000828081b7000406d40b7800202da14dc0010a910a560008da0852300049fe428f80020d3a145c00123650a26000875884ff000475641878002061a13dc001078109ce000945284e300048c2426d80020fd2135c0011cfd09a60008fe484cb0004804426380023c3a130c0011f69097e000901084af0004719424d80023c5a125c0011d49006e000801a848f00046c3424380023622120c001201908fe000900a846b0004701422d80020d92115c00106b908960008fe68437000473341fd800237520ecc0011c990496000905a803b000403a801d0232049400490128287106c19a821a824b000400e80750286046663a80e786da32ea00ec009003a000403a806b0da63d0478c93b92282093200ecc79003a039c00e8119078e2c7a08ccaa300d607f4661401d801200040b481d90456365c2f78c7900d601d400e8e7902320894092422b80d601d408986951e8108960638112823300049dc84a10231086e000821a843f387c1388e0a83db171c0f6421b80120fb2103c6d303e500de00080368407000478842018002128400d41fb863a23120e2c73b2f9502c605881c506b209a20fbc6cf04f507ce0008f1483af00d40eb82290c3e07ca0f8c0010a6218cc0ef86b907ad01c60008f12805b000401d81f70c4201c401641c78002071a0f7c00108e1027e000809e83db17042e6819f0039034600088c681830344060416b806202a40b541e7a06240d438d903683cb189c31a86e90095005e211801683a3211445a88d306ea0f2a0dace991d2e09cc74a41b1a2ce003a0d6c0bd08f6070a081c0090226128408141ab8d72440202cc0590b0505f6635836d191105ee5a48bb919a6347cb488d2282df2be45b78c09180a5a445fd41619b36092c230415580ea07dc31082ea82833f4c138900a80ef002c30082710e423f4a005cadd2015002603b80ad001201d4000800b0b7e00ec1a5862103ed04f684181b5025e4ea209dc5fb223d046e0a2864e814b1684beb80a48213394c72b871b1ca9030671291db1bed029e19881aa814317d47c04013802650340d0408fad8e16ac15840878ad214fa041c19f0bde14ea02cc05908a2)) (q (ReplayFast.packedGroup 6 0x2e0c8348c74809b01340278cfa809b31d402684b513f10136026818d18ea17740e38028831b31d425a8c75166a4e7c5d3404d809a013e1c591a118e9013663a804d174e013c67e404d80525eac9388381234242d464e81e105360134000417181e605c20a9c31d02a6480a06bc31d01ae0e3412085e9070604d415d818d2c490e0e2f483832bb648aa1c1c5850b220da611986108483024463a40d780522e0a048c0d7013a163c18e8153012209041ca838306d21f6c0308000872b00a45d540d780d613cc1c580d68487091c1ba800e848309040308242871f4bcc321413b827603f2011c5fd004644dc29f409b91a2026a1c3c3750985041608287fa870b0414904437f820a3dd204dc10501350b3608291d88563041429040fd820a03f2113c105059901fe082807e80430ac40104097812e008204ac0950041027604e8020843f144401042078a0e0082063c0c7004104860908020823b0474010411f823e0082044c089004106560ca802080fb01f401040c38186008205cc0b9004101ee03d8020805300a401042038bc64baa0bbc2031c7905860bb816082fb08a40be40778d8e01da009c0290025070e2f681c280df01bc19b40e58b72039208ac587022905562428154803f087c0004019803e00620a5c03d040d03e611380f8801b00340a541bd824206f21bcc43508290d9621a8416801f11bc007436388ce003a1a9c469001d0d26206800e861b140400742fb88ae003a173c459001d0b86203800e8563140c00742ad889a003a04bc097001d0aa6205800e852f1024007428b881e003a137c693001d09b634f800e84d7117c007426988c6003a132c455001d09862ca800e84bf10b400742478b42003a121d67d0b1e054c18e87e284830dbc0004213abf200820ddc2131c7d065e0cb864b044206ea11fc6ab001d08ce00785170041014e0298208846314540074093812600820bac70502e90896285800e8017002c0f94217833a0aea0d9c2fd05f5017e36c805f001e17342e58da91b5610ec0d9406588d6003c10b822500ca386a112c43b0886386210bc46b001e409470e843d204102d613f8273087602d47538f68842741dc2209070840f127c883420384063d347c882170f3a3dda101c21d04263efc3ce8fac83fb0da400041f1820a091a0a0c141204d077e27f800e825f16443ff853c81f704bc07d87a921f61d6a07dc59701f5038e00d86b50d6e18a431081f11b0a1752060c0c101c6379470e41d9833e08b20c9d48b052e0d8a0b9c97f001d04562ec92aa820f0dac5fa40db83ce01aa06ac23300d5019680f844120490006120806d0002275406a400180da01948fc80010e6a0a2c3298398800301b403282410002048439d81de80cb01b4120806501ab0004090824680cb01b4032823f03bd0196036811500ca08c40fe80d500da01949d68231022a090412680db04d60aa4130406580ca0eba06dc1f3022a0484101810703b1035606a824300da077c1218e2c81ab092c03681f301aa09bc0b980db0242064a06dc1f304de01b412080db02e600041128747040e04540ef4257820a077a121c24100da1d1439f8000848309041214247800a077a120c24103e6031c0454243800a077c0364241894a03b211ac46d001d03962e180e483fb08d412b82a903f908fe3a383ae83172f94035831117da2bdc4a18bf082530194166806c81e70194079806c80cb062c04e802b02524eb40324129813a030c232402b805604a210dc23f0e3a097a103c269020e086a0c5c121023a030c05c809d06be090c12387430e8e0a2c0c58001245e47da09fc30d0da20c1a079c07f051902de1018263087601c205ac23f048210ec132407584da0aea000c46b0002003a004c425001100a605c802901860ab429f8589022a03cc21c850f018e027403a93b902ee04a203ac0750d4604fc30f86210e2e02c6301806a80eb14cc2fe80b7003602c405a8353035e49ea014c0c700ea0272010c029152200841708aa504162a8a010c2e1154600841038a5483a3551c0074091871a0f0a014c2b114aa02443c182e100522a8c5338a9f00d60544942859d154a0d9426587b10692078454c85e30da23acc0e88f6c85630244103c1b1153d02461708aa3012200860108aa481230b84551967d1122464c03582e7154900a61708029154a2a8c1058091152102961b587b3070a22c4035409182ca2a8c8c090c505c202ac00a82b106f20dac12383af000a05942fe8aa305ae4a14048859d040e029409d851e86f302ac86285fd156e2aec00285e901d601cc048859d007202a4be5880b0df2008c6c99108856305948629181015600541bc8a9d05c22a8c84a889123260ac414f8aba85630b8455185ff06d60ac21bdc00505ad0de60cc85ed0b2e0aec05480c486ef47c494943758852003a1b9d7d7001d073e36981ce86db166c00743678c8e1efc1b986dc82fb00d4ac28ad4801300240be417b801205ea0b7c00902dd0526004814881570024055436580121afa14bc009052d0d8e004975a86c300244f84233801208ca1afc0091bf10d760048d0a86b700241ad435980125e8a1abc0092ba50d560048a12869f00244a842cd80120b321a6c00919a50d2e00489d6868f002463f433b80122eba19bc00919010cd60048b4086670024672433180122ec2195c0091a25) (q (ReplayFast.packedGroup 6 0x2720a4c71303cd050e16b87a4809301241d74133a26e4802098c143002104ae00a812a804704c401140598f361e343388058816702cc0df413195be0d0419f8fdc80ab0154900411983660b8a07cc1df00d613ac03e40e9843607ca019c0330209037e308807d09e20db2067c15b02ae0212061c0052b2102de38c8256816713c40dd40a3995a0dbc19b40978dee0cda049c68703710236279806a811300ac0f0807d000a01ac05984f3193d00de77a80370112001414680c70845022601b806b011a027201bc06b00fa1c6427880371e821c8479d823f06bd00de146970d1b2e36541d7807d00fe083c002806b016613c42798119033e02242f7808d0fa21cdc2528f3b006e1c7c88b8f42811b182c8fc82ce8113108c3de8f40806f3cb40df823b1d6a00dc0e9407d9e6a013e002928505ad00d60028226805717a41b68610800f001c107804f00560a241078483006901d616a804c809f013c01ac0071dea1e7477180351d72084474f404f800e083c0fb40498f7e3d1201ac20f000e096c0038675041e3a7c01a8ee3043a527c6ef40359b0636140038675041e52c410487a10d79001e0278eed000e3dac75c82151d3e00d4107910d041e085474f94b7005620a4779864100da3bbc3df80491dc20a443aa883e8093083ca5b88291de601b477787bf1d9200ac030809d03c2012417b82991dcd012610780cf181e06c40d18132800f360c6c2804f041e01f400382ff009a52dc48a8051291a4eb402480b0800f01f4036820f293a081433b8915000e3bc403a8483296e560c777881b05223bcc357836680fb013c10782f901f2527448a40758cf2075c33991cf02e5013e03a8eed1dc6088c0278dde80eb3bb410c8ee2809f05f4b80404d830e008e115801080330dd401083528023004404e80750022027400c820f023a023200cc01117ce0054049808900fa00642f68217017211ea00ccbe70022024c03e808900460cbc3c18015009a013c0b480970012028c10b814d0032031c08f823706ca02da051c5ef05de31bc002815518f1025e008809c8127004403a809c809b00440268c75012317a4040404d847e091c048804d0ec2075401140918022025c03a8195047e024c197825303fe31cc00a8247035901be3c1913711bd01360088097047e1764027858f002200a440682ef00d62e0c1fc906901d206fc010806e8027139c0354011809e0044009806717cd004e0088be7009e004c63a806b211a13cc44e87f30221004e02782ef064200540098b83072e31ea009c0eb014604d4af340118022004c0e34011800a008c027806b002231d4846889d0fe6013416b921b2c4208fa026c04f00d6004463a908d113a1fccb108246802301ac011832f0026013c2ce8011056e0bac1ab86d3009a0ccc0a484f9047e0dd41b190fb07f20b843b083270b16030a026c2b7057a1b4c172834502620e0406f80a30591004600980111a0e33d4004804d00d616741e488450caa583c67b404d94020e041d480a317550046035836f0da600440f94013836e091c11f801300460dec90d4023809a315a009c1b7047e091c026801313a6333c89f806b09d60abc051820b172d004e0db848500d613ac00986d1047e0cbc12390fb0cd21e0c01182d50122064c0ef824080474bb494280eb0152077c87b911101f9004e334806b09d606dc11f8783048e341c50086f9043e4bb494280eb2f9602a40ef80391b26004c011421f848e2eac105c0910b32077c1ba8270836f013c0db8c7500d2068a0dbcc7900d6082c33e859d043e0cbc87d87610f061b44272804f00d206dc502829b0ffa4d1c67e429b809e2eb40c983a0836f1b442f1804f0f621f040db88da843f13940278069009a333c4e982af0b32028c5cb420b80d6087c68384e5009e082c9c8421f80d61b44272804f0e56082e45e81b78fe2061206bc6d100d50136174804f01ae0bbc0268015036e082c5d682af014506de06b8b8305de0134035804f0052341c94285590fca077c67b4153a45208d206bc0d7009a0bba06bc1b700d60ba402785e92796054c03d8081250a087c06b82bd0666517c1754153809e054c177427b86da0894308427180c2003a120d0652b224052109c4eb07220f74ab641ef8df20e4c3e58fc70f6a5bcc39487270ef618fc36491b482e311e41c340c38bc22142040c36d06d1013e587804f036231d2027c093161e205c587804f01860204030817100fe068c0e3c1e118dd05c60408061011a078402781a318dd023620d800902e207ba040c01500c2013c0408099011a5af4277819d113a1fcc0e38213009e4dac5d2421381020a6a0e3c04f2d7a22743f9889510c213bc0e3804f04e24dac5d341c78b1a0d0c1fd8761089619f405341918e96089a061cb0f2142024e2ff82ef009a315a048c06b03260b543898f1f0df233e203dc5e90b3a081c308407580120002027c015013a02e40618009000201ec1fe819d00e9013663c80930052013463a836f002a2e0c0488b0f042631cc0c88be7032a013c19c835904f5024e63c81c718ea1774035810b0f0101360268093051e071e1208b0e831b078420c4093809a0054049821318ea063463a939f161d06360488ae6812731d45c1838d00d63b342d58884809f024c23b404d871631d4027804d063a205c2568b34809f31cc63a85d90b0e) (ReplayFast.packedGroup 6 0x5fc0514001818e00040e0807f047a0342000c0c709e2137c2798043094e000c0bf804700fe092413d80011a9e0dbc19540478ca604dc0af8075020a126c25384a5018e13c40218055019a04c40be80e30912039402386d90ae20d4a008c04303c202dc6d68dab035a09fc0a081db0cb2052c0af80108323194c0c841ad815a078402180b71b5636b423040b7816e031a0d5c36d06c5010e02181e0834f08fc0d2c25f0469067e38c870c82871c640a1419d8e320dfa0cbc7190a39064e38c838482531c6415840838e3204a2008c0830021011e023801083231c640d54009867a00220c6c71903c9062e38c8710830f1c6442941838e32215a0bec295002105b619e826681570cf405541678e32108a0b0c6f1002104de38c813682bf1c643e84157867a0d820a6c71906bd052e38c87ae827b1c641ae411b8e32424208cc9df0021041638c933c81f71c6487940f38e325f2a06dc7192f8d030638c8f64814f1c6424b40a180221c64ad3408fa41e004203ac3f7002101c60d2801080af1c643874055833e0042026c33d05a9011619e82ae8087031c0f884a10bde010c15d81ed0371010e05f8043014212840dc4005800a2922021c1610401008e0818139057e023c162401d91a20412006c01d001a099401185e90c2602f4022823303be08c411285f905f60ab41738043009a03ac0cc812b00820054417850f01fa015c07f858301561e3c4ef8251044e006a026c01d009a0034011823303be08c411282fb0e2601ac03a827501ba015200ec00d04ca008c2f480bd046208942fc82ad008601c4ad0828d018214b484881e5035a02240cc8193003902260b3845c803b00747734055867625f4198404d801a099401185e9017a08cc0ef8231044a17e4021804d00e20a3402a4071833e424420e40558cba0044ad080c10a5a43cc0cc948900da0dac13a8e4a809b0034011823100d6077c17d804d0e26206a026c04501fe013200bc36b002d01360068023046208cc1138265017a01ac0ef822505f60ab4173804300aa01c43898075009a022413a86d11e7a0a8413c8ed8811317a42fc827506d61b440088f3d1e3a277c1518ed880eb52240844071a91201ac0388713021101c606e87e680ab03ac02085e90c26005429f85411c56055a026c071011207ca022c1b10045009e8c080108047009c00682e1002a07340118027001a0b842968045013a0ab41328005056217ec0c5801504ba1172011c04d001a009c17082a9065e008c0cf81a7033200749e590e90f263c8a011c027002a0134021800d04ca0b9c15682fb013a0aa41a482e10bda14b401180550bf60c34450882d05761eb416b8fc880ab00141584023817a008c15880fd056a57da011c0bd002a015419785ed0a5a17ec25c85d500de093c13c8d7b105a1e3c3c5877f0f760ebc873811b01f60abc01140558a1e0152037c05703ba310c0af9200809b02f401385ed001a0b841a482a90a5a03cc04e82fb055a0b9c132804304a2095443b8279056a0ac42fd804d00de18a445086bb00ae07747829201041a057c0a685c480df009c2f6800d05520bec13282b90a860aea026c5fb0a5a067c0cd81a70332067400890e900de44bc00e82d72891009e0a58627004e033c3118075001a0bec1738265014e060c843804c804f01ac01380bb8e320b5a013c14b0c7a188c0f0807501b603cc04e800d05ce132c021804d027a06bc1d78f411d6a3d146f88e93004e1efc07a914d03d101d6330814a809b001404e8127044e036c00682fb055a0b9c132804300ea52242fd814b017a09e4310920100ae094402682d50176046203ac005013a01d424f82b080eb049c06d816d04f201d20b6c005024e067c00682ad029609e411685cf0cc5049e00282d71de9036e002809d01b6078415840db8296066400686270516036c2ba85330ad2072206dca490086003413282e7055a0bec04e80f305ae198414580db0c4e06643b6882e81eb32ec16f8b1f1946068c0b6837681b7189c1d7806b097a15a407a80db02be15041138127029b05f4128830b061205320bec2fd06060536095927a824f41fc2fe8c4304a20ce41528126820f02f428740c981920b7a079c00d029a0c342fd849d0cba00f40a588330a5a03cc0d390f281e70a9c32e803d10660a34006849d008a0bec17380430de243a4008879304aa041c07941578f1e09420aac6b32e55053604e849d05621d143a08ef48183107400d4045813a003417d82e70086083c0aa809d001a0bec15682e704ca010c0228043001a0b9c17d8d670182083c1568265029a36bc6cc82211ac905567008191032d011610782270e960bb430a814d1b9e01146b5414d860a56ba083c10706210036006809c82330c04160400d800a00340f0837e801b046432e849d08320de42c9800c8233027408c8661007a063208cc119029300f40f083648233078408c4127963e0b7c66181fb18cd046600a859321ce010420c8623024e00141c29279028a14b42fc81bd017a0214043843101f601d421881d90456173c52484c906b644da07dc11901f5049e002849f007a1064093893300d5022638d824c8087001402182d7050e3bd2021c08900d60a1c14986650086078420c928503be0524332804303c210640358089250a077c14382932906206a044c6650086078420c82fb0112)))) (q (q (ReplayFast.packedGroup 6 0x1f2032c1df0055011e05d80e4808317e42f4809d01da01cc10381211b0606e408c8ee68037020c02080b100ca020400d967d1122040403a81130139006e00d80a28083006c1bd80290036019402f807d033a01d400682a71dea3cb47a0828701d24d4475a401b80ca006c1b59285008201ac023404180ca01d400684cb011a038c040801b06d6073c075802902560e04b09826300da0f243b282871096092c3f78ebd26a1006e040806500ea027400d87b11aaa01dc01381e900810236032859300ea435c0068081018a0054a648b53017a023402081e90035031601e806481030204066408d805203143c480b6810303d40328075013a03340328075011a01f4006924701c6161c2ff819d0022020409a8147114604543b0876502864d4433e823f03ea092c3df81e48103005406791ae809f048477a404982aa3ecc0734011809200441bd403d80ea0272008c0490bd206c400880750f3e00f43c78015013a02f4065804f01d60a14083861101fe0202027c01100ea02740d8804f019a05ac590404f802201d404e83190f2a0106058816b172900f6024879f002201d401e942f001a013c024401180920dec0248011007a010209dc1b3063d04ce194831f06360b2a081c0310039027e0d880ff01d600543fe816525da4f1c040d2610275010603282bf00820b1401480810206026e0ee8026810300a40ea806480830afc3d880650bc6035c18c804102060bcc1d3877d26322384432916b2d4a1f043aa9281230616cc0c782d9100e20ec1b8819100f6059c19b404180ca1e3c3cf879d06320cbc188804105ba020403280d7057e027405d81ba8103035c2f480ed0266027c04d8080826743d4076800701a206f4942409b81da01fc7774041862206c416d82bf00ca14b4a78864f03660fe4020833700f602ec04d806703f607446e5800d10ce0b42024c049026603b47a041338092045e3b98ef4816f50bc7a8819d04c1012601e804881670dd40ef81aa813f02dc839403d83fe030c3c9879703fe04cc0a7803d2ed2045c0c3809f0166027201ec0150f2e1e4c3cc877129b617b401e81f703860aec1d7825f00aa0024006800e829f07fc122814c82671e4c0ff87990f16053c0ca8132816705cc059419581da027a099c13303fe1e5c3c98201032a0914059976902e508060a681ff8f263bd20b9c19d02e5053e0a79636838b196c073411f813a047c076813d20f505e62f480bd00e6032c0e2882e82d704140b89227053d029e32e80a702d605e20f4c15103d107ee01a8e1a82e704a4006837502e5070608680d3105d03d60d880a281cb04a403e406b871207040724011802201aa00bc01700d5000600080f48287050c03541ef83de01aa0fcd38900d507de0008418833b00040ce806a832f01ac0008196832701ac000819283db0004166412980d6000409441eb842601aa06fc0df00d502ce059806a827f000409f806a83d30aac035408b8002022a084c10900d5063603580010319017602e806a80b7016c03541e787e201aa0e6c0010399062e0c5806a83cb182403540ed800203b20f0c27d00d507760fc806a8397072c03541dbad2e01aa0ecc32300d5075e3ec806a83ab37bc03541d3902a01aa0e7c0010789071e0008c0a829b053403541c1800209da0dfc1eb00d504f603580010279025e04b806a823701ac000811a837729f403541b78e4a01aa0d9c81100d504660008118835f3adc03541ad8ea601aa0cfc35100d503ee035800101f5066e30e806a81e703cc03540db8002036c03540c1818201aa0c8d13b00d5061e0009592814f029c03540a18002028403540c38002030a0c1c97d00d505fe9f3806a82fb54dc0354171a52a01aa0b6d26700d505ae035800128d9059e9a2806a82bf46e40354159a72201aa0a5d36700d505068a8806a826f46b4035413380021eb2098d47d00d5041637c806a81e31b5403540e98d9a01aa073c001223601aa072c0011795038e0008c9c819b000458a40c789a201aa05fc4e300d502ee275806a81731c9c03540b78cfe01aa05ac6fb00d502c60008b888147000464f40838002328a03cc05f00f901de0008c5c80eb00040358167039d0196000834680af015c035405f80d6000426584f309e213ac0158c9e80970514043404382b24d2c1c7401b80023292005c001007a0d9420c86612391000e05c83fc80030784001806b0002010c063805f0162002c27886870281002e021800100be02c434380430002017c058800b007a0a0403b903500ca012c00d80e528fa128c01e82970086031c0b883750152015435d80bb0a560db42a0813280cb010c02f800100ee09647eb400b8086000402f800b018e01d40a084df00ca0dd4051407580be010c00086870161017e9d68043000212940af805f016a09fc139807900ca0dd40cf40658002010c123836280bf010c00084a500ca00c424d84a7026e060c0c3848301ca017c0788229033605acbab4047809a21aa000c1e10002000e05b806a800300040218036800301ac00080c70bde010c06f4001800601ac0f08191008600049dc827e800301ac0f08001018e13cc27880e7047e020a008c5f90175000e0f0806b0002010c05f81b902da0024074400180d60784063801109e2137c0218001032202dc001868701d1000e02180030d4205c405140038086) (ReplayFast.packedGroup 6 0x6a00bc01b000a01e404e80ed01e2409c05f8013012232ea002c0030036035c03a80310bf2005c01380bb0bd200f402a8005001a409c6d580a0800b006c0018027007a015401885e902d602ec00b85f901ae00148138dab203e43c406d81c51ea2009405983fb006603741c880230089009600d8017000a009c05d8183004a522473980dd1715001600d80270306009400294891716009c00b85ae800b00c400281de8067006c0018049004d001600d803d00aa00c42f480170bf2035c7778d8321e203ec06d91cf000a000c03a8031004e17a401e81610362005c01289e500660144bab4017800601d404e8003003601d4146803102d6005c01280d701f252240318e54802f000c00d80bf008e01d405e80cb006217a406b828d002e00dc2fc816100fa1dcc6c781930c1a012c05b8145002a1d840428203086222dc044803f02e1012e001801b01ae02fc023803102d6178c02581eb0089012e00d8003006e01d414680d7017e011c79483fb009305ac0128bd6808f048403e404583622c8201ec003014a006a01bc003006201d400690d7029200aa013c03d0005009600d8003006e005c03880d7006200942fe8075005217a401380bd01be363c77780cb0c1a00fc79e81790d7618bc02b403f8006006c06b8eef00ea09e476c8d8f053a0a8c760806f1ca900de0018031004a17f403a8029033217a405e80df0196030c141806d1b0618340c68ec906d603ec417850f004e00146218ef1053a3ae2018c37b004b006c001807501ae045a00fc01f01d5008e01f801a803f006c09a81e700c9006611f80348007000c15f4011808e006a005c0bf00f9000e00582db000600540e64003802200640d881390036004405d800326e222448c9814a8033006c00181dd0625004600d80290006002c00880190586007c03d8335037e04ea00fc01b003200a400582c3000600442f1935d05e9006600d81b10032004c09c401983620dec014811f2142008a008c01b0052000c3db800b060e0d540ab81b1039a0dec18a83130bb6004c2c388dd023e1df4850834c8007006c00c80bf003e00a4012837b023e00c400880150b4a06240c0815b000500c600d800b060e0bd41618123232a0502012c01b003e00a400c80bf001606c4183813f0586041405c92270281007e00d8019017e002c00f81b1060e04fc3d881050172011445a877d23260bc409b80270585007e00d8019017e002c1bd8031004a06741748037024a007c107832d208a0c9441a883d06e1006600c813101aa0124048837b1e85012600d800b009206c41838183066901261bd8048803301941bd8019004200c4012815d246a3b443c1826d2dea0dca012c031004a016c18a40258036176c012834d189e1df41d282c703b20a3c2c38312808b006c4028170804b009400d40318036002c18382f5004b04140eb81e106fa22d200cc01b00ca0dec1ba8247001600641218363014e009405d8013012a0bd2012c11f20f600dc04c813e8033006c11f826f0cfa17ec123837b004a004c6e68053006e047c00c8e3f006243d40bb830e806f00d481540258036002c17a8315020a1ec40db88b5232604dc3e589e105a5007e076813d06f641ea007c00f001a08d2008c01105bd002e00585fd0052066401b85e900e603ac01c8045004e01748b88067003e019404b8131004a02f4006882f0a1e34bc07e81a7034a05346db8058804b03b409e81f12065007e0058029006e0114013806700ba03ac09585e90bfa05a4034804b218a06842ba858102c6040c04280ed03e2009400f406780360d540ea834a809717a403980eb002a006c0148193007202a409a804b05be035c0f382dc80bb00dc00585e900e606642b7860d00ba0722022c00b006e03ac09585e900e600a402292ed00ba1834055809e80bb00dc2f48073001600a407980eb02d245c41b6819300d203dc01981051c8900de00d800b005200dc04d801b006e002c01480bb00b6163ca1d88971172075a02dc01b03aa0aca024c01b017604a404b813120f900de0058029062a163c01b81cb069900de0058029035e009a005c01b0016012401b80910176016c06b805d03760cc202ec01b0f62178c048847503a6218c0fc40378092002c01b805b858e05d418b4037803600dc198819f05a500de1bd8037099604a402e811f00b501760ed832a80b7006c3d885e301ae091c23a805d03a619f443188d309161f041fc87611d3a08d201bc37b006d012600d800b017e01240cb807c8093006c05f800b0bd201cc0c98049062e1c140af886f116a05f404e40498036035c2f183370036108402d400b80160b12018c01b048e008400c80a702d9002e00d85fb02a2002c032837506f600dc2658021048e00c4030826900ce035c3d88f4100ee00441bd80490f56034c3c18d77056501de00d85e301ae163ca1d80af11260c648b590b70285019e00d837b02d20c540bd85db015e1e0c8db403186f637c40338037006236540b4817304de08fc136834f02de0974060400b8016013e00d80bf06f60074027807c806303b409e8f40803b006c05f819d00f9002e00d81510bf617a40398207003a002c09a852910061fbc0c2400b803602fc0b4800b299204ca00ec01b00d217a40a881690a6a177c1fd912d025e071c09a8d8d1e5a0aec30680550062310400e406b840e)) (q (ReplayFast.packedGroup 4 0x9400b801b0031002604580ed1dde000400480130046011a009c013007e00ea011c0ed0116017c0948022801303b404581f3001201542f4836d012200b403f82bb007207b405680d1047608e411e84050d1e054a001c1130005001600282748037006c096800280b706a400d4059800a06b202bc19b0005014e9da801a80a305fc00d404b82fa006a024c3fb0035011623a801a80870014490403f818e006a01ec0bf0035004e009801a807700146a74037800a2da2019c005146500c60028b58804f00145794021800a32d200cc0051959002e1c88002800f00145e740018016077c093801b00060014000800b0042077c26581f102e60a1c13c8061006a026411790c3034604445208b610fd21fbc3f99193109622fc0f78d5c800300640038375000202f43b680ed012500060018005031a002c01081df04d209ac00380310cfa132c01380d3005e00cc065803b01da07f40da808f01920002019c007031a002c26581df004219f401380d30a7d00c60218ddc804f006c002810d2e461fcc45f81591ab900660058019004100960028cba800f08fc0a68005004a08fc0038b70804b08fc005802103be009400d80dd2e45009600280071821008e0f89026802f00145c9400b8016008c00b823f0299008e0058243002e01e408e400b8016) (q (ReplayFast.packedGroup 3 0x2c000803d00d601640988041009a3c7a002c001007a000c0358007008a108405a84af10de22d4025809c8007000401e800500d2000a002c1b1000200f401380dd006e03643f4810c8007000c9b5801680071fa40808003002d000600080110122017c006806100120014009810f0fd20404437800300a2001a004c00d002202441b685e900120004007802b1a5e03bc0c5803304d20384084400f81d602f4697802e801b0044048800100b204c40069489000a395a006c00102620164008809106da00240158ef1001a00d411f81a7001e36040f14013802202440d88001004e00c402b80368023000400880290002) (ReplayFast.packedGroup 2 0x1800501d600e42f48029033217f400080df0326001c2c981450236005404380ad017a07c40dc40078042000c0148001000a17a406f819301d600e409a810b033200f400f804900a6022c02d8881017a010c3f781c0800b00a400e8000800700040278003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34176 : (runProg 6 (evenMask 217) (s34176,get4 s34176 0) p34176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h64 h70 h78 h80 h87 h90 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R Z7647 u24 24),(R u1 Z3 1)⟩,⟨Z971,(R Z4546 u126 126),Z971,Z971⟩,⟨Z1754,(R Z5362 u127 127),Z1754,Z1754⟩,⟨(R Z2456 u64 64),(R Z6794 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3712,(R Z7850 u64 64),Z175⟩,⟨Z1130,(R Z4798 u127 127),Z1130,Z1130⟩,⟨(R u109 Z1931 109),(R (R Z5610 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2649 u60 60),Z7149,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4044 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1392,Z4954,Z1392,Z1392⟩,⟨Z2081,(R Z5746 u127 127),Z2081,Z2081⟩,⟨Z2804,(R (R Z7354 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R Z612 u80 80),(R Z4364 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1572,(R (R Z5235 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u107 Z2240 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7458,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R Z7668 u24 24),(R u65 Z32 65)⟩,⟨Z1005,Z4608,Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R (R Z5436 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3767,Z191,Z191⟩,⟨(R u23 Z1163 23),(R (R Z4834 u26 26) u90 90),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u70 Z1985 70),(R (R Z5628 u26 26) u90 90),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u124 Z2669 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4114 u126 126),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1430,(R (R (R Z4990 u26 26) u90 90) u127 127),Z1430,Z1430⟩,⟨Z2099,(R Z5784 u126 126),Z2099,Z2099⟩,⟨Z2852,(R (R Z7375 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4435 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1588,Z5258,Z1588,Z1588⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6428,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3098 124),(R Z7504 u24 24),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,Z7745,(R u65 Z70 65)⟩,⟨Z1030,(R Z4703 u126 126),Z1030,Z1030⟩,⟨Z1853,(R Z5480 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6875,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 Z283 70),Z3842,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1246,(R Z4866 u126 126),Z1246,Z1246⟩,⟨Z2043,(R (R (R Z5649 u26 26) u90 90) u127 127),Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4236,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1468,Z5014,Z1468,Z1468⟩,⟨Z2195,Z5828,Z2195,Z2195⟩,⟨Z2880,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4454 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1626,(R Z5283 u126 126),Z1626,Z1626⟩,⟨(R u109 Z2317 109),Z6614,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),Z7558,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3654,Z7797,Z141⟩,⟨(R Z1089 u87 87),Z4747,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1881,(R (R Z5592 u26 26) u90 90),Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3882,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1302 u90 90),Z4922,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2060,(R (R Z5707 u126 126) u127 127),Z2060,Z2060⟩,⟨Z2763,(R (R (R Z7332 u16 16) u24 24) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4318 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1515,(R Z5049 u126 126),Z1515,Z1515⟩,⟨(R u43 Z2223 43),(R (R Z5965 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R Z7423 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4492,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1669,(R (R Z5312 u126 126) u127 127),Z1669,Z1669⟩,⟨(R u45 Z2335 45),(R (R Z6769 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,Z7593,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7653 u24 24),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),Z4556,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1769,(R Z5381 u127 127),Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6805 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3721,Z179,Z179⟩,⟨(R u70 Z1135 70),Z4805,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1955,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1955,Z1955⟩,⟨(R Z2653 u60 60),(R (R Z7175 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),Z4064,(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨Z1401,Z4959,Z1401,Z1401⟩,⟨Z2085,(R Z5759 u126 126),Z2085,Z2085⟩,⟨Z2816,(R (R Z7359 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4423 u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1576,(R (R Z5239 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u43 Z2244 43),(R (R Z6260 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3079 124),(R Z7467 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R Z7675 u24 24),(R u1 Z39 1)⟩,⟨Z1018,Z4632,Z1018,Z1018⟩,⟨(R u107 Z1815 107),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R Z6847 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3799,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u23 Z1167 23),Z4839,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1990,(R (R Z5633 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2673,(R (R Z7300 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z429,Z4194,Z429,Z429⟩,⟨Z1445,Z4997,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5792,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7379 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4440 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u23 Z1592 23),Z5263,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2300 45),(R Z6466 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3102 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7763,(R u1 Z91 1)⟩,⟨Z1034,(R Z4716 u126 126),Z1034,Z1034⟩,⟨Z1862,Z5490,Z1862,Z1862⟩,⟨(R u49 Z2528 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3848,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1250 u87 87),Z4872,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2048,Z5655,Z2048,Z2048⟩,⟨Z2737,(R (R (R Z7320 u16 16) u24 24) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z498 78),(R Z4252 u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1493,(R Z5019 u126 126),Z1493,Z1493⟩,⟨Z2204,(R (R Z5837 u126 126) u127 127),Z2204,Z2204⟩,⟨Z2885,(R Z7399 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4464 u26 26) u90 90) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5290 u126 126),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2322 109),Z6654,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R Z7567 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3675,Z7812,Z159⟩,⟨(R Z1094 u87 87),Z4772,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1885,(R (R (R Z5597 u26 26) u90 90) u127 127),Z1885,Z1885⟩,⟨Z2575,Z7099,Z2575,Z2575⟩⟩,⟨⟨(R u23 Z320 23),Z3886,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1360,Z4927,Z1360,Z1360⟩,⟨Z2064,Z5713,Z2064,Z2064⟩,⟨(R Z2781 u126 126),(R (R (R Z7336 u16 16) u24 24) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z565,Z4324,Z565,Z565⟩,⟨Z1521,(R (R Z5056 u126 126) u127 127),Z1521,Z1521⟩,⟨(R u107 Z2227 107),Z5998,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7427 u24 24),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4506 u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1675 u80 80),(R (R Z5342 u26 26) u90 90),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6774 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3392,Z7602,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7657 u24 24),(R u65 Z24 65)⟩,⟨Z991,Z4576,Z991,Z991⟩,⟨Z1774,(R Z5410 u126 126),Z1774,Z1774⟩,⟨(R Z2483 u80 80),(R Z6817 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z183,Z3758,Z183,Z183⟩,⟨Z1139,(R (R Z4826 u26 26) u90 90),Z1139,Z1139⟩,⟨(R Z1967 u6 6),(R (R Z5619 u26 26) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2661,(R (R Z7184 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u24 24),Z4076,(R (R (R Z379 u6 6) u16 16) u24 24),(R (R (R Z379 u6 6) u16 16) u24 24)⟩,⟨Z1409,(R (R Z4981 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2090,Z5768,Z2090,Z2090⟩,⟨(R Z2836 u87 87),(R (R Z7364 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4427 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1580 23),(R (R Z5243 u26 26) u90 90),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u43 Z2251 43),(R (R Z6280 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3087 124),(R Z7478 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3579,(R (R Z7681 u24 24) u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1022,Z4656,Z1022,Z1022⟩,⟨(R u107 Z1828 107),Z5446,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),Z6852,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,(R Z4847 u126 126),Z1238,Z1238⟩,⟨Z2018,(R (R Z5638 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u49 Z2688 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4203 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 Z1449 124),Z5003,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5800 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,(R (R Z7384 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4446 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1610,Z5270,Z1610,Z1610⟩,⟨(R u45 Z2309 45),(R Z6476 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3108 45),Z7528,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7776,(R u65 Z117 65)⟩,⟨Z1039,Z4734,Z1039,Z1039⟩,⟨Z1869,(R Z5502 u127 127),Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3868,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1254,(R Z4881 u126 126),Z1254,Z1254⟩,⟨Z2052,Z5667,Z2052,Z2052⟩,⟨Z2748,(R (R Z7324 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u43 Z519 43),Z4274,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1501,Z5031,Z1501,Z1501⟩,⟨(R u43 Z2212 43),(R Z5846 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2890,Z7408,Z2890,Z2890⟩⟩,⟨⟨Z776,(R (R (R Z4468 u26 26) u90 90) u127 127),Z776,Z776⟩,⟨Z1653,(R Z5297 u127 127),Z1653,Z1653⟩,⟨(R u109 Z2326 109),(R Z6688 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3307 124),(R Z7571 u24 24),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z163,Z3682,(R Z7822 u64 64),Z163⟩,⟨Z1104,Z4779,Z1104,Z1104⟩,⟨Z1889,(R (R Z5601 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R Z7110 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,(R (R Z3998 u26 26) u90 90),Z333,Z333⟩,⟨Z1382,Z4933,Z1382,Z1382⟩,⟨Z2068,Z5721,Z2068,Z2068⟩,⟨(R Z2785 u126 126),(R (R (R Z7340 u16 16) u24 24) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4338,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5206 u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2232 107),(R Z6122 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2986 124),(R Z7431 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z931 u90 90),Z4516,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5347 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3397,(R Z7611 u64 64),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7663 u24 24),(R u65 Z28 65)⟩,⟨Z998,Z4592,Z998,Z998⟩,⟨Z1780,(R (R Z5432 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2490 49),(R Z6822 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z187,Z3762,Z187,Z187⟩,⟨(R u23 Z1159 23),(R (R Z4830 u26 26) u90 90),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u70 Z1976 70),(R (R (R Z5624 u26 26) u90 90) u127 127),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2665 124),(R Z7234 u24 24),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z385,Z4088,Z385,Z385⟩,⟨Z1413,(R (R Z4985 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2094,(R Z5773 u127 127),Z2094,Z2094⟩,⟨Z2840,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4431 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1584,Z5248,Z1584,Z1584⟩,⟨(R u107 Z2272 107),(R Z6302 u24 24),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3094 124),(R Z7485 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,Z7708,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1026,(R Z4686 u126 126),Z1026,Z1026⟩,⟨Z1844,Z5473,Z1844,Z1844⟩,⟨(R u113 Z2519 113),(R Z6862 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3829,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1242,(R Z4857 u126 126),Z1242,Z1242⟩,⟨Z2026,(R (R Z5643 u26 26) u90 90),Z2026,Z2026⟩,⟨(R u113 Z2714 113),(R (R (R Z7308 u16 16) u24 24) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z474,Z4214,Z474,Z474⟩,⟨(R u124 Z1459 124),(R Z5010 u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2175,(R (R Z5816 u126 126) u127 127),Z2175,Z2175⟩,⟨Z2875,(R (R Z7390 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z736,(R (R Z4450 u26 26) u90 90),Z736,Z736⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5275 u126 126),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2313 109),(R Z6486 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),Z7542,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7784,(R u65 Z127 65)⟩,⟨(R u23 Z1044 23),Z4741,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1876,(R (R Z5588 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z7068,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z305,Z3877,Z305,Z305⟩,⟨(R Z1279 u26 26),Z4894,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2056,(R Z5691 u126 126),Z2056,Z2056⟩,⟨Z2753,(R (R Z7328 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u107 Z545 107),Z4296,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1506,(R Z5040 u126 126),Z1506,Z1506⟩,⟨(R u43 Z2217 43),(R (R Z5862 u126 126) u127 127),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),Z7414,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1660,Z5303,Z1660,Z1660⟩,⟨(R u45 Z2330 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z7575 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z167,Z3688,Z7837,Z167⟩,⟨(R u70 Z1124 70),(R (R Z4786 u26 26) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1918 109),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),Z7129,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4004,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1388,Z4942,Z1388,Z1388⟩,⟨Z2077,(R Z5737 u127 127),Z2077,Z2077⟩,⟨(R u23 Z2796 23),(R (R Z7345 u16 16) u80 80),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z593,Z4350,Z593,Z593⟩,⟨(R u78 Z1548 78),Z5211,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2236 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3015 43),Z7449,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨Z1731,Z5352,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6784,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3417,(R Z7629 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R Z7648 u24 24),(R u1 Z9 1)⟩,⟨Z982,(R Z4548 u126 126),Z982,Z982⟩,⟨Z1755,(R Z5372 u127 127),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6797,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3713,(R Z7851 u64 64),Z176⟩,⟨(R u70 Z1131 70),(R (R Z4800 u26 26) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1939,(R (R Z5611 u26 26) u90 90),Z1939,Z1939⟩,⟨(R Z2650 u60 60),Z7160,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4048 u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1393,Z4955,Z1393,Z1393⟩,⟨Z2082,(R Z5748 u126 126),Z2082,Z2082⟩,⟨(R u23 Z2805 23),(R (R Z7355 u16 16) u80 80),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4368 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1573,(R (R Z5236 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u107 Z2241 107),(R (R (R Z6246 u16 16) u24 24) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7460 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7669 u24 24),(R u65 Z34 65)⟩,⟨Z1009,(R Z4616 u126 126),Z1009,Z1009⟩,⟨(R u43 Z1801 43),(R (R Z5437 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2508 113),Z6839,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z3773,Z192,Z192⟩,⟨(R u23 Z1164 23),(R (R (R Z4836 u26 26) u90 90) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u70 Z1987 70),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2670,(R (R Z7297 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z404 u80 80),(R Z4116 u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1434 u26 26),Z4991,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2100,(R (R Z5788 u126 126) u127 127),Z2100,Z2100⟩,⟨(R Z2861 u64 64),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4436 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1589 23),Z5259,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u107 Z2277 107),(R Z6458 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3099 124),(R Z7506 u24 24),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7747 u64 64),(R u65 Z71 65)⟩,⟨Z1031,(R Z4704 u126 126),Z1031,Z1031⟩,⟨Z1856,Z5481,Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R Z6877 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3843,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1247,(R Z4867 u127 127),Z1247,Z1247⟩,⟨Z2044,(R (R (R (R Z5652 u26 26) u90 90) u126 126) u127 127),Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,Z4240,Z489,Z489⟩,⟨Z1471,Z5015,Z1471,Z1471⟩,⟨Z2201,(R Z5830 u126 126),Z2201,Z2201⟩,⟨Z2881,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z750,(R (R Z4455 u26 26) u90 90),Z750,Z750⟩,⟨(R (R Z1646 u16 16) u24 24),Z5285,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u109 Z2319 109),Z6622,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),(R Z7560 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z150,Z3671,(R Z7802 u64 64),Z150⟩,⟨(R Z1090 u87 87),(R Z4749 u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1882,(R (R Z5593 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z7087,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z3883,Z315,Z315⟩,⟨(R Z1304 u90 90),(R (R Z4924 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2061,Z5709,Z2061,Z2061⟩,⟨Z2764,(R (R (R Z7333 u16 16) u24 24) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4319 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1516,(R Z5050 u127 127),Z1516,Z1516⟩,⟨(R u43 Z2224 43),(R (R Z5967 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2952,(R Z7424 u24 24),Z2952,Z2952⟩⟩,⟨⟨Z883,Z4496,Z883,Z883⟩,⟨(R Z1672 u80 80),(R (R Z5314 u26 26) u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u45 Z2337 45),(R (R Z6770 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,Z7597,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7654 u24 24),(R u65 Z21 65)⟩,⟨Z986,Z4560,Z986,Z986⟩,⟨Z1771,Z5382,Z1771,Z1771⟩,⟨Z2475,(R Z6806 u24 24),Z2475,Z2475⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨Z1136,Z4806,Z1136,Z1136⟩,⟨Z1964,(R (R (R Z5616 u26 26) u90 90) u127 127),Z1964,Z1964⟩,⟨(R Z2654 u60 60),(R (R (R Z7176 u16 16) u24 24) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R (R Z4069 u26 26) u90 90),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1404,Z4962,Z1404,Z1404⟩,⟨Z2086,Z5764,Z2086,Z2086⟩,⟨Z2819,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4424 u26 26) u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u23 Z1577 23),(R (R Z5240 u26 26) u90 90),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u43 Z2246 43),(R (R Z6262 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3082 124),Z7474,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7677 u24 24) u64 64),(R u1 Z43 1)⟩,⟨Z1019,Z4636,Z1019,Z1019⟩,⟨(R u107 Z1818 107),(R (R (R Z5442 u26 26) u90 90) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z6849,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3800,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R u23 Z1169 23) u24 24),Z4840,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z1996,(R (R Z5634 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u124 Z2674 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1446 124),(R Z5000 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5794 u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7380 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4442 u26 26) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1599,(R Z5266 u126 126),Z1599,Z1599⟩,⟨(R u45 Z2301 45),(R Z6470 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3103 124),Z7522,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z7772,(R u1 Z92 1)⟩,⟨Z1036,(R Z4720 u127 127),Z1036,Z1036⟩,⟨Z1863,(R Z5492 u126 126),Z1863,Z1863⟩,⟨(R u49 Z2529 49),(R (R (R Z7056 u16 16) u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3854,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1251 u87 87),Z4876,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2049,Z5657,Z2049,Z2049⟩,⟨Z2742,(R (R Z7321 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4262 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1494,(R Z5020 u127 127),Z1494,Z1494⟩,⟨Z2205,(R Z5841 u126 126),Z2205,Z2205⟩,⟨Z2886,Z7402,Z2886,Z2886⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4465 u26 26) u90 90) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5291 u127 127),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2323 109),Z6664,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R Z7568 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3677,(R Z7814 u64 64),Z160⟩,⟨Z1095,Z4773,Z1095,Z1095⟩,⟨Z1886,(R (R Z5598 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z7104,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3976,Z328,Z328⟩,⟨Z1361,Z4928,Z1361,Z1361⟩,⟨Z2065,(R Z5715 u126 126),Z2065,Z2065⟩,⟨(R Z2782 u126 126),(R (R (R Z7337 u16 16) u24 24) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z568,Z4326,Z568,Z568⟩,⟨Z1523,(R (R Z5195 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u107 Z2228 107),(R Z6026 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2971 u26 26),(R Z7428 u24 24),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z921,(R Z4508 u126 126),Z921,Z921⟩,⟨(R Z1676 u80 80),(R (R Z5343 u26 26) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u109 Z2360 109),(R (R Z6775 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,(R Z7604 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R (R Z7659 u24 24) u64 64),(R u65 Z25 65)⟩,⟨Z992,(R Z4582 u126 126),Z992,Z992⟩,⟨Z1775,(R Z5411 u127 127),Z1775,Z1775⟩,⟨(R Z2484 u80 80),(R Z6819 u24 24),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z184,Z3759,Z184,Z184⟩,⟨(R u70 Z1140 70),(R (R Z4827 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1969 u6 6),(R (R Z5620 u26 26) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u124 Z2662 124),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u70 Z380 70),Z4080,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1410,(R (R Z4982 u26 26) u90 90),Z1410,Z1410⟩,⟨Z2091,Z5769,Z2091,Z2091⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7365 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4428 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1581 23),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u107 Z2269 107),(R (R Z6282 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3091 124),Z7480,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R Z7682 u24 24),(R u65 Z63 65)⟩,⟨Z1023,(R Z4666 u126 126),Z1023,Z1023⟩,⟨Z1833,Z5447,Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z6853,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1239,(R Z4848 u127 127),Z1239,Z1239⟩,⟨Z2020,(R (R Z5639 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u113 Z2708 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R (R Z4204 u26 26) u90 90),Z455,Z455⟩,⟨Z1456,Z5004,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5807,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R (R Z7385 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4447 u26 26) u90 90),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1619 u87 87),Z5271,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2310 45),(R Z6478 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3115 45),Z7531,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z7777,(R u65 Z118 65)⟩,⟨Z1040,Z4736,Z1040,Z1040⟩,⟨Z1870,(R Z5505 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1270,Z4884,Z1270,Z1270⟩,⟨Z2053,(R Z5670 u126 126),Z2053,Z2053⟩,⟨Z2749,(R (R Z7325 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u43 Z522 43),Z4276,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1503,Z5032,Z1503,Z1503⟩,⟨(R u43 Z2213 43),(R Z5848 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2892,(R Z7410 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1655,Z5299,Z1655,Z1655⟩,⟨(R u109 Z2327 109),(R (R Z6732 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3308 124),(R Z7572 u24 24),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z164,Z3683,Z7823,Z164⟩,⟨Z1113,Z4780,Z1113,Z1113⟩,⟨Z1890,(R (R Z5602 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R Z7112 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,(R (R Z3999 u26 26) u90 90),Z335,Z335⟩,⟨Z1383,(R Z4935 u126 126),Z1383,Z1383⟩,⟨Z2069,Z5728,Z2069,Z2069⟩,⟨(R Z2786 u126 126),(R (R (R Z7341 u16 16) u24 24) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4340,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5207 u127 127),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2233 107),Z6148,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7433 u24 24) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z932,Z4518,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5348 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6780,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3399,Z7619,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7664 u24 24),(R u65 Z29 65)⟩,⟨Z999,Z4596,Z999,Z999⟩,⟨Z1781,(R (R Z5433 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2496 49),(R Z6823 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z188,Z3763,Z188,Z188⟩,⟨(R u23 Z1160 23),(R (R Z4831 u26 26) u90 90),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u70 Z1979 70),(R (R Z5625 u26 26) u90 90),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2666,(R (R Z7293 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,⟨Z1418,(R (R Z4986 u26 26) u90 90),Z1418,Z1418⟩,⟨Z2095,(R Z5777 u126 126),Z2095,Z2095⟩,⟨Z2841,(R (R Z7370 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4432 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1585,Z5250,Z1585,Z1585⟩,⟨(R u107 Z2273 107),(R Z6304 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3095 124),(R Z7489 u24 24),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3598,(R Z7711 u64 64),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1027,(R Z4688 u126 126),Z1027,Z1027⟩,⟨Z1849,Z5474,Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z6863,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3830,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1243,(R Z4858 u127 127),Z1243,Z1243⟩,⟨Z2029,(R (R (R Z5645 u26 26) u90 90) u126 126),Z2029,Z2029⟩,⟨(R u113 Z2718 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4216,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1460 u90 90),(R Z5011 u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2176,Z5818,Z2176,Z2176⟩,⟨Z2876,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4451 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5276 u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2314 109),Z6502,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R Z7545 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7786 u64 64),(R u65 Z128 65)⟩,⟨(R u23 Z1045 23),Z4742,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1878,(R (R Z5589 u26 26) u90 90),Z1878,Z1878⟩,⟨(R u113 Z2553 113),Z7078,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3878,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1292,(R Z4899 u126 126),Z1292,Z1292⟩,⟨Z2057,(R Z5696 u126 126),Z2057,Z2057⟩,⟨Z2754,(R (R Z7329 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z547 107),(R Z4306 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1507,(R Z5041 u127 127),Z1507,Z1507⟩,⟨(R u43 Z2218 43),(R Z5864 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),Z7415,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4480,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1662,(R Z5305 u126 126),Z1662,Z1662⟩,⟨(R u45 Z2331 45),(R (R Z6765 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3324,(R (R Z7577 u24 24) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z172,Z3691,(R Z7839 u64 64),Z172⟩,⟨(R u70 Z1127 70),Z4787,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1924 109),(R (R (R Z5607 u26 26) u90 90) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,Z7133,Z2626,Z2626⟩⟩,⟨⟨Z348,Z4012,Z348,Z348⟩,⟨Z1389,(R Z4950 u126 126),Z1389,Z1389⟩,⟨Z2078,(R Z5741 u126 126),Z2078,Z2078⟩,⟨(R u23 Z2797 23),(R (R Z7350 u16 16) u80 80),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z599,Z4352,Z599,Z599⟩,⟨(R u78 Z1553 78),Z5213,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2237 107),(R (R Z6235 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3016 43),(R Z7452 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u23 Z941 23),Z4532,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1742,Z5353,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6789,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3418,(R Z7639 u24 24),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R (R Z7651 u24 24) u64 64),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),(R Z4550 u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),Z6802,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3716,(R Z7852 u64 64),Z177⟩,⟨Z1132,Z4801,Z1132,Z1132⟩,⟨Z1943,(R (R Z5612 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2651,(R (R Z7173 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,⟨Z1394,Z4957,Z1394,Z1394⟩,⟨Z2083,(R Z5749 u127 127),Z2083,Z2083⟩,⟨(R u23 Z2807 23),(R (R Z7357 u16 16) u80 80),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4421 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u23 Z1574 23),(R (R Z5237 u26 26) u90 90),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨Z2242,(R (R (R Z6248 u16 16) u24 24) u80 80),Z2242,Z2242⟩,⟨(R u107 Z3041 107),Z7464,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z7673 u24 24),(R u1 Z37 1)⟩,⟨Z1016,(R Z4620 u127 127),Z1016,Z1016⟩,⟨(R u43 Z1802 43),(R (R Z5438 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2509 113),Z6843,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z3793,Z193,Z193⟩,⟨(R u23 Z1165 23),(R (R (R Z4837 u26 26) u90 90) u127 127),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u70 Z1988 70),(R (R (R Z5631 u26 26) u90 90) u127 127),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u124 Z2671 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z406,(R Z4120 u127 127),Z406,Z406⟩,⟨(R Z1438 u60 60),Z4992,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2101,Z5789,Z2101,Z2101⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7377 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4437 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1590 23),Z5260,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6460 u24 24),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3100 124),(R Z7507 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z7758 u64 64),(R u1 Z89 1)⟩,⟨Z1032,(R Z4708 u127 127),Z1032,Z1032⟩,⟨Z1858,Z5483,Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R Z6882 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3845,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1248 u87 87),Z4868,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2046,Z5653,Z2046,Z2046⟩,⟨Z2731,(R (R Z7318 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z492 78),(R Z4246 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1477,Z5016,Z1477,Z1477⟩,⟨Z2202,(R Z5833 u126 126),Z2202,Z2202⟩,⟨Z2882,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z764,(R (R Z4456 u26 26) u90 90),Z764,Z764⟩,⟨(R (R Z1647 u24 24) u64 64),Z5287,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2320 109),(R Z6626 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z7561,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z156,Z3672,Z7804,Z156⟩,⟨(R Z1091 u87 87),(R Z4750 u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1883,(R (R Z5594 u26 26) u90 90),Z1883,Z1883⟩,⟨(R u113 Z2558 113),Z7091,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3884,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1305 u90 90),Z4925,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2062,Z5710,Z2062,Z2062⟩,⟨Z2772,(R (R (R Z7334 u16 16) u24 24) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4320 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1517,(R Z5052 u126 126),Z1517,Z1517⟩,⟨(R u43 Z2225 43),(R Z5982 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2963,(R Z7425 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z906,Z4498,Z906,Z906⟩,⟨Z1673,(R (R Z5340 u26 26) u90 90),Z1673,Z1673⟩,⟨(R u109 Z2356 109),(R (R Z6772 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,Z7598,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7655 u24 24),(R u65 Z22 65)⟩,⟨(R Z988 u87 87),Z4568,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,Z5393,Z1772,Z1772⟩,⟨Z2478,Z6809,Z2478,Z2478⟩⟩,⟨⟨Z181,Z3735,Z181,Z181⟩,⟨(R u70 Z1137 70),Z4809,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1965 u6 6),(R (R Z5617 u26 26) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u124 Z2659 124),(R (R Z7181 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),(R (R Z4070 u26 26) u90 90),(R (R (R Z377 u6 6) u16 16) u24 24),(R (R (R Z377 u6 6) u16 16) u24 24)⟩,⟨Z1407,(R (R Z4979 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2087,(R Z5766 u126 126),Z2087,Z2087⟩,⟨(R Z2834 u127 127),(R (R Z7362 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z618,(R (R Z4425 u26 26) u90 90),Z618,Z618⟩,⟨Z1578,(R (R Z5241 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u43 Z2247 43),(R (R Z6266 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3083 124),Z7475,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7678 u24 24),(R u1 Z44 1)⟩,⟨Z1020,(R Z4644 u126 126),Z1020,Z1020⟩,⟨(R u107 Z1819 107),Z5443,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3810,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u23 Z1172 23) u24 24),Z4841,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2006,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2006,Z2006⟩,⟨Z2677,(R (R Z7302 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4201 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5001 u127 127),Z1447,Z1447⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4444 u26 26) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1601,(R Z5267 u127 127),Z1601,Z1601⟩,⟨(R u45 Z2305 45),(R Z6472 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3104 124),Z7525,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7773,(R u65 Z115 65)⟩,⟨Z1037,(R (R Z4730 u126 126) u127 127),Z1037,Z1037⟩,⟨Z1864,(R Z5493 u127 127),Z1864,Z1864⟩,⟨(R u49 Z2530 49),(R (R Z7059 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3861,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1252 u87 87),Z4878,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2050,(R Z5661 u126 126),Z2050,Z2050⟩,⟨Z2745,(R (R Z7322 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4264 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1496,Z5021,Z1496,Z1496⟩,⟨Z2206,Z5843,Z2206,Z2206⟩,⟨Z2888,Z7405,Z2888,Z2888⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4466 u26 26) u90 90) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5293,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2324 109),(R Z6670 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3236 u64 64),(R Z7569 u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3679,(R Z7816 u64 64),Z161⟩,⟨Z1100,Z4774,Z1100,Z1100⟩,⟨Z1887,(R (R Z5599 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z7107 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3992,Z330,Z330⟩,⟨Z1362,Z4929,Z1362,Z1362⟩,⟨Z2066,(R Z5716 u127 127),Z2066,Z2066⟩,⟨Z2783,(R (R (R Z7338 u16 16) u24 24) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z579,Z4334,Z579,Z579⟩,⟨Z1528,Z5196,Z1528,Z1528⟩,⟨(R u107 Z2229 107),(R Z6028 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7429 u24 24),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z922,(R Z4512 u127 127),Z922,Z922⟩,⟨(R Z1677 u80 80),(R (R Z5344 u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6776 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3394,Z7608,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7661 u24 24),(R u65 Z26 65)⟩,⟨Z993,(R Z4584 u126 126),Z993,Z993⟩,⟨Z1778,(R Z5414 u127 127),Z1778,Z1778⟩,⟨(R Z2485 u80 80),(R Z6820 u24 24),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z3760,Z185,Z185⟩,⟨(R u70 Z1141 70),(R (R Z4828 u26 26) u90 90),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1973 70),(R (R Z5621 u26 26) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u124 Z2663 124),(R Z7190 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u70 Z382 70),Z4082,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1411,(R (R Z4983 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2092,Z5770,Z2092,Z2092⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7366 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4429 u26 26) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1582,(R (R (R Z5246 u26 26) u90 90) u127 127),Z1582,Z1582⟩,⟨(R u107 Z2270 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3092 124),(R Z7482 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R (R Z7684 u24 24) u64 64),(R u65 Z64 65)⟩,⟨Z1024,Z4676,Z1024,Z1024⟩,⟨Z1837,Z5457,Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6856,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1240,Z4850,Z1240,Z1240⟩,⟨Z2021,(R (R (R Z5641 u26 26) u90 90) u126 126),Z2021,Z2021⟩,⟨(R u113 Z2712 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨(R u124 Z1457 124),Z5006,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2155,(R Z5809 u126 126),Z2155,Z2155⟩,⟨Z2873,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4448 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5272,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2311 45),(R Z6480 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3117 45),Z7532,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z7782,(R u65 Z125 65)⟩,⟨Z1041,(R (R Z4738 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1874,(R (R Z5508 u126 126) u127 127),Z1874,Z1874⟩,⟨(R u113 Z2550 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z302,Z3874,Z302,Z302⟩,⟨(R Z1275 u26 26),Z4885,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2054,(R Z5678 u126 126),Z2054,Z2054⟩,⟨Z2750,(R (R Z7326 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u43 Z531 43),Z4280,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1504,(R Z5034 u126 126),Z1504,Z1504⟩,⟨(R u43 Z2214 43),(R (R Z5852 u126 126) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),(R Z7411 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4472,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1656,(R Z5301 u126 126),Z1656,Z1656⟩,⟨(R u109 Z2328 109),Z6739,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3309 124),(R Z7573 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z165,Z3684,Z7827,Z165⟩,⟨(R (R Z1119 u6 6) u24 24),(R Z4782 u126 126),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R u45 Z1892 45),(R (R Z5603 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R Z7114 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,(R (R Z4000 u26 26) u90 90),Z341,Z341⟩,⟨Z1385,(R Z4936 u127 127),Z1385,Z1385⟩,⟨Z2072,(R Z5730 u126 126),Z2072,Z2072⟩,⟨Z2787,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z590 u16 16),Z4342,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5209 u26 26) u90 90),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2234 107),Z6202,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,Z7444,Z2999,Z2999⟩⟩,⟨⟨(R Z933 u90 90),Z4520,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6781 u24 24),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3401,Z7620,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R (R Z7666 u24 24) u64 64),(R u65 Z30 65)⟩,⟨Z1003,Z4600,Z1003,Z1003⟩,⟨Z1782,(R (R Z5434 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u49 Z2505 49),(R Z6824 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,⟨(R u23 Z1161 23),(R (R Z4832 u26 26) u90 90),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1981,(R (R Z5626 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2667,(R (R Z7294 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u70 Z391 70),Z4104,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1419,(R (R Z4987 u26 26) u90 90),Z1419,Z1419⟩,⟨Z2096,(R Z5778 u127 127),Z2096,Z2096⟩,⟨Z2843,(R (R Z7373 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4433 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u23 Z1586 23),(R Z5256 u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6346 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3096 124),Z7492,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3599,Z7737,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1028,(R Z4692 u127 127),Z1028,Z1028⟩,⟨Z1850,Z5477,Z1850,Z1850⟩,⟨Z2522,Z6869,Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3831,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1244,Z4860,Z1244,Z1244⟩,⟨Z2032,(R (R (R Z5646 u26 26) u90 90) u127 127),Z2032,Z2032⟩,⟨(R u113 Z2719 113),(R (R Z7311 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4220,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1466,Z5012,Z1466,Z1466⟩,⟨Z2177,Z5819,Z2177,Z2177⟩,⟨Z2877,(R (R Z7392 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4452 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5277,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2315 109),Z6558,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7552,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7791,(R u65 Z130 65)⟩,⟨Z1076,Z4743,Z1076,Z1076⟩,⟨Z1879,(R (R Z5590 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z7079,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3880,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1293,(R Z4900 u127 127),Z1293,Z1293⟩,⟨Z2058,(R Z5700 u126 126),Z2058,Z2058⟩,⟨Z2756,(R (R Z7330 u16 16) u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u107 Z548 107),(R Z4312 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1513,Z5043,Z1513,Z1513⟩,⟨(R u43 Z2221 43),(R (R Z5868 u126 126) u127 127),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),Z7417,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1664,(R Z5306 u127 127),Z1664,Z1664⟩,⟨(R u45 Z2332 45),(R (R Z6766 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,(R Z7587 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,Z3707,(R Z7841 u64 64),Z173⟩,⟨Z1128,Z4791,Z1128,Z1128⟩,⟨(R u109 Z1925 109),(R (R Z5608 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,Z7137,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u87 87),Z4020,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1390,(R Z4951 u127 127),Z1390,Z1390⟩,⟨Z2079,(R Z5742 u127 127),Z2079,Z2079⟩,⟨Z2801,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z605,Z4354,Z605,Z605⟩,⟨(R u78 Z1559 78),Z5214,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2238 107),(R (R Z6236 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),Z7453,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z960,Z4536,Z960,Z960⟩,⟨Z1745,Z5358,Z1745,Z1745⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6790,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3432,(R Z7644 u24 24),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R Z7652 u24 24),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),(R Z4552 u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1768,(R Z5380 u126 126),Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),Z6803,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R u70 Z1133 70),Z4804,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1949,(R (R Z5613 u26 26) u90 90),Z1949,Z1949⟩,⟨(R Z2652 u60 60),(R (R Z7174 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,⟨Z1395,Z4958,Z1395,Z1395⟩,⟨Z2084,(R (R Z5752 u126 126) u127 127),Z2084,Z2084⟩,⟨Z2808,(R (R Z7358 u16 16) u80 80),Z2808,Z2808⟩⟩,⟨⟨Z615,(R (R Z4422 u26 26) u90 90),Z615,Z615⟩,⟨Z1575,(R (R Z5238 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u43 Z2243 43),(R (R Z6258 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),Z7465,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R Z7674 u24 24),(R u1 Z38 1)⟩,⟨Z1017,Z4624,Z1017,Z1017⟩,⟨Z1807,(R (R Z5439 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2510 113),Z6844,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1166 23),Z4838,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u70 Z1989 70),(R (R Z5632 u26 26) u90 90),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u124 Z2672 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4192,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1444,Z4994,Z1444,Z1444⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5791,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7378 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4438 u26 26) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1591,Z5262,Z1591,Z1591⟩,⟨(R u45 Z2299 45),(R Z6462 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3101 124),(R Z7509 u24 24),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z7762 u64 64),(R u1 Z90 1)⟩,⟨Z1033,(R Z4714 u126 126),Z1033,Z1033⟩,⟨Z1859,Z5484,Z1859,Z1859⟩,⟨(R u49 Z2527 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3847,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R Z1249 u87 87),Z4871,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2047,Z5654,Z2047,Z2047⟩,⟨Z2734,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z496 78),(R Z4248 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1490,Z5017,Z1490,Z1490⟩,⟨Z2203,(R Z5834 u127 127),Z2203,Z2203⟩,⟨Z2884,Z7398,Z2884,Z2884⟩⟩,⟨⟨Z767,(R (R (R Z4462 u26 26) u90 90) u126 126),Z767,Z767⟩,⟨(R (R Z1648 u16 16) u64 64),Z5288,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R Z6628 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),(R Z7565 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3674,(R Z7811 u64 64),Z158⟩,⟨Z1093,(R (R Z4771 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1884,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1884,Z1884⟩,⟨Z2574,Z7098,Z2574,Z2574⟩⟩,⟨⟨Z318,Z3885,Z318,Z318⟩,⟨Z1306,Z4926,Z1306,Z1306⟩,⟨Z2063,Z5711,Z2063,Z2063⟩,⟨Z2773,(R (R (R Z7335 u16 16) u24 24) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z558 107),Z4322,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1519,(R Z5053 u127 127),Z1519,Z1519⟩,⟨(R u107 Z2226 107),(R Z5984 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7426 u24 24),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z907 u26 26),Z4500,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1674 u80 80),(R (R Z5341 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u109 Z2357 109),(R (R Z6773 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z7656 u24 24),(R u65 Z23 65)⟩,⟨Z989,Z4572,Z989,Z989⟩,⟨Z1773,(R Z5395 u126 126),Z1773,Z1773⟩,⟨Z2482,Z6814,Z2482,Z2482⟩⟩,⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R u70 Z1138 70),(R Z4812 u127 127),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1966 u6 6),(R (R Z5618 u26 26) u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2660,(R (R Z7183 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4072 u26 26) u90 90),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1408,(R (R Z4980 u26 26) u90 90),Z1408,Z1408⟩,⟨Z2089,(R Z5767 u127 127),Z2089,Z2089⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7363 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4426 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1579,(R (R Z5242 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u43 Z2249 43),(R (R Z6278 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3085 124),Z7476,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R Z7679 u24 24),(R u1 Z45 1)⟩,⟨Z1021,(R Z4648 u127 127),Z1021,Z1021⟩,⟨(R u107 Z1827 107),Z5445,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3814,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u23 Z1173 23) u24 24),Z4842,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2017,(R (R (R Z5637 u26 26) u90 90) u127 127),Z2017,Z2017⟩,⟨(R u49 Z2682 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4202 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1448 124),Z5002,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,(R (R Z7383 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4445 u26 26) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1604,Z5269,Z1604,Z1604⟩,⟨(R u45 Z2306 45),(R Z6474 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,Z7527,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7775 u64 64),(R u65 Z116 65)⟩,⟨Z1038,(R (R Z4732 u126 126) u127 127),Z1038,Z1038⟩,⟨Z1867,Z5499,Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3866,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1253,Z4879,Z1253,Z1253⟩,⟨Z2051,(R Z5662 u127 127),Z2051,Z2051⟩,⟨Z2746,(R (R Z7323 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z512,Z4268,Z512,Z512⟩,⟨Z1499,(R Z5028 u127 127),Z1499,Z1499⟩,⟨(R u43 Z2210 43),(R Z5845 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2889,Z7407,Z2889,Z2889⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4467 u26 26) u90 90) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1652,(R Z5296 u126 126),Z1652,Z1652⟩,⟨(R u109 Z2325 109),(R Z6686 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R Z7570 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z162,Z3680,(R Z7817 u64 64),Z162⟩,⟨Z1102,Z4776,Z1102,Z1102⟩,⟨Z1888,(R (R Z5600 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R Z7108 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,(R (R Z3997 u26 26) u90 90),Z331,Z331⟩,⟨Z1381,Z4932,Z1381,Z1381⟩,⟨Z2067,Z5717,Z2067,Z2067⟩,⟨(R Z2784 u126 126),(R (R (R Z7339 u16 16) u24 24) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4336,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1534,Z5198,Z1534,Z1534⟩,⟨(R u107 Z2230 107),(R (R Z6108 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2975 124),(R Z7430 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4514,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5346 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6777 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3395,Z7609,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7662 u24 24),(R u65 Z27 65)⟩,⟨Z997,(R Z4588 u127 127),Z997,Z997⟩,⟨Z1779,(R (R Z5431 u26 26) u90 90),Z1779,Z1779⟩,⟨(R Z2486 u80 80),(R Z6821 u24 24),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z186,Z3761,Z186,Z186⟩,⟨Z1143,(R (R Z4829 u26 26) u90 90),Z1143,Z1143⟩,⟨Z1975,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1975,Z1975⟩,⟨Z2664,(R Z7229 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u70 Z383 70),Z4084,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1412,(R (R Z4984 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2093,(R Z5772 u126 126),Z2093,Z2093⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7367 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4430 u26 26) u90 90),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u23 Z1583 23),Z5247,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3093 124),Z7483,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R (R Z7686 u24 24) u64 64),(R u65 Z65 65)⟩,⟨Z1025,Z4680,Z1025,Z1025⟩,⟨Z1840,(R Z5463 u127 127),Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1241,Z4854,Z1241,Z1241⟩,⟨Z2022,(R (R (R Z5642 u26 26) u90 90) u127 127),Z2022,Z2022⟩,⟨(R u113 Z2713 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z463,Z4208,Z463,Z463⟩,⟨(R u124 Z1458 124),Z5008,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2170,(R Z5812 u126 126),Z2170,Z2170⟩,⟨Z2874,(R (R Z7388 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z724,(R (R Z4449 u26 26) u90 90),Z724,Z724⟩,⟨(R Z1621 u127 127),Z5273,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2312 45),(R Z6482 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3121 45),Z7539,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7783,(R u65 Z126 65)⟩,⟨Z1042,Z4739,Z1042,Z1042⟩,⟨Z1875,(R (R Z5587 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3875,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1278 u26 26),(R Z4888 u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2055,(R Z5685 u126 126),Z2055,Z2055⟩,⟨Z2751,(R (R Z7327 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z542 107),Z4294,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1505,(R Z5035 u127 127),Z1505,Z1505⟩,⟨(R u43 Z2216 43),(R Z5858 u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),Z7413,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1658,(R Z5302 u127 127),Z1658,Z1658⟩,⟨Z2329,(R (R Z6748 u16 16) u80 80),Z2329,Z2329⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7574 u24 24),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z166,Z3686,(R Z7836 u64 64),Z166⟩,⟨Z1122,(R Z4783 u127 127),Z1122,Z1122⟩,⟨(R u45 Z1904 45),(R (R Z5604 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2614 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z344,Z4002,Z344,Z344⟩,⟨Z1387,(R (R Z4939 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2076,(R Z5736 u126 126),Z2076,Z2076⟩,⟨Z2795,(R (R Z7344 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R Z591 u16 16),Z4344,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1547,Z5210,Z1547,Z1547⟩,⟨(R u107 Z2235 107),(R (R Z6233 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3011 43),Z7447,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z934 u90 90),Z4524,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6783,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3412,Z7627,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7667 u24 24),(R u65 Z31 65)⟩,⟨Z1004,Z4604,Z1004,Z1004⟩,⟨Z1784,(R (R Z5435 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2506 113),(R Z6825 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3765,Z190,Z190⟩,⟨(R u23 Z1162 23),(R (R Z4833 u26 26) u90 90),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u70 Z1982 70),(R (R Z5627 u26 26) u90 90),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u124 Z2668 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u70 Z392 70),Z4108,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1421,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1421,Z1421⟩,⟨Z2098,(R Z5781 u126 126),Z2098,Z2098⟩,⟨Z2846,(R (R Z7374 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4434 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u23 Z1587 23),(R Z5257 u127 127),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u107 Z2275 107),(R Z6348 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3097 124),(R Z7502 u24 24),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,Z7744,(R u65 Z69 65)⟩,⟨Z1029,Z4696,Z1029,Z1029⟩,⟨Z1851,(R Z5479 u126 126),Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R Z6873 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3832,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1245,Z4861,Z1245,Z1245⟩,⟨Z2035,(R (R (R Z5648 u26 26) u90 90) u126 126),Z2035,Z2035⟩,⟨(R u113 Z2720 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4224,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1467,Z5013,Z1467,Z1467⟩,⟨Z2178,(R Z5821 u126 126),Z2178,Z2178⟩,⟨Z2879,(R (R Z7393 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4453 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,Z5281,Z1625,Z1625⟩,⟨(R u109 Z2316 109),Z6602,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,(R Z7556 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z139,Z3653,(R Z7793 u64 64),Z139⟩,⟨Z1077,Z4746,Z1077,Z1077⟩,⟨Z1880,(R (R Z5591 u26 26) u90 90),Z1880,Z1880⟩,⟨(R u113 Z2555 113),Z7082,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨(R Z1301 u90 90),(R (R Z4903 u126 126) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2059,(R Z5701 u127 127),Z2059,Z2059⟩,⟨Z2757,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4317 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1514,Z5047,Z1514,Z1514⟩,⟨(R u43 Z2222 43),(R (R Z5871 u126 126) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R Z7422 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4490,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1666,(R Z5308 u126 126),Z1666,Z1666⟩,⟨(R u45 Z2334 45),(R (R (R Z6767 u16 16) u24 24) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3326,Z7588,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z174,Z3708,(R Z7848 u64 64),Z174⟩,⟨(R u70 Z1129 70),Z4795,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u109 Z1930 109),(R (R Z5609 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,Z7138,Z2647,Z2647⟩⟩,⟨⟨(R Z350 u87 87),Z4036,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1391,(R (R Z4953 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2080,(R Z5745 u126 126),Z2080,Z2080⟩,⟨(R u23 Z2802 23),(R (R Z7353 u16 16) u80 80),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z607,Z4356,Z607,Z607⟩,⟨(R (R Z1567 u90 90) u126 126),Z5215,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2239 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7455,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z970,Z4540,Z970,Z970⟩,⟨Z1749,(R Z5361 u126 126),Z1749,Z1749⟩,⟨Z2435,(R Z6792 u64 64),Z2435,Z2435⟩,⟨Z3433,(R Z7646 u24 24),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34176 ok34176)
